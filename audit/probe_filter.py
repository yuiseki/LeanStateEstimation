"""Runs the audited gate filter on small inputs and prints what it does next to what the theorems say.

    python audit/probe_filter.py <checkout of m5-stampfly-fpv-autonomy>

Nothing is written into the checkout. A variant of the filter is made by replacing one line of its source in memory;
the replacement fails loudly if the line is no longer there."""
import importlib.util
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(sys.argv[1])
sys.path[:0] = [str(ROOT / "sim")]
sys.dont_write_bytecode = True
from stampfly_fpv import gate_filter as GF  # noqa: E402

SRC = (ROOT / "sim/stampfly_fpv/gate_filter.py").read_text()


def variant(old, new):
    assert SRC.count(old) == 1, f"not there exactly once: {old!r}"
    spec = importlib.util.spec_from_loader("stampfly_fpv.gate_filter_variant", loader=None)
    m = importlib.util.module_from_spec(spec)
    m.__package__ = "stampfly_fpv"
    sys.modules[spec.name] = m
    exec(compile(SRC.replace(old, new), "variant", "exec"), m.__dict__)
    return m


def flight_class():
    spec = importlib.util.spec_from_file_location("audited_tests", ROOT / "sim/tests/test_gate_filter.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


T = flight_class()
LINE = "x, C = self._scalar(x, C, H[j], r[j], sd)"
FRESH = variant(LINE, "x, C = self._scalar(x, C, H[j], r[j] - H[j] @ (x - x_lin), sd)".replace("x_lin", "self._lin"))
# where the residuals are computed, remember the state they belong to
_old = "                r = np.r_[vel[:2] - x[K] * vt - x[[BX, BY]]"
assert SRC.count(_old) == 1
SRC2 = SRC.replace(LINE, "x, C = self._scalar(x, C, H[j], r[j] - H[j] @ (x - lin), sd)").replace(_old, "                lin = x.copy()\n" + _old)
exec(compile(SRC2, "variant", "exec"), FRESH.__dict__)

out = {}


def filt(mod=GF, x=None, C=None, vel=(0, 0, 0), height=None, n_tel=60):
    f = mod.GateFilter(T.CFG)
    f.x = np.zeros(12) if x is None else np.asarray(x, float)
    f.x[GF.K] = f.x[GF.K] or 1.0
    f.C, f.t, f.last_fix = np.asarray(C, float), 1.0, 1.0
    for i in range(n_tel):
        t = 1.0 + 0.02 * i
        f.tel.append((t, np.zeros(3), np.asarray(vel, float), f.hgate if height is None else height, True, True, None, 0.0))
    return f


# ---- A. residuals computed once, applied one after the other
C = np.diag(np.full(12, 1e-12))
C[3, 3] = C[4, 4] = 1.0
C[3, 4] = C[4, 3] = 0.9                       # the two horizontal velocities are strongly correlated
x = np.zeros(12)
a = filt(GF, x, C)._advance(x + np.eye(12)[GF.K], C, 1.0, 1.02, True)[0]
stale = filt(GF, x, C, vel=(0.4, 0.4, 0))._advance(x + np.eye(12)[GF.K], C, 1.0, 1.02, True)[0]
fresh = filt(FRESH, x, C, vel=(0.4, 0.4, 0))._advance(x + np.eye(12)[GF.K], C, 1.0, 1.02, True)[0]
out["A1 both velocity rows 0.4, prior 0, correlation 0.9: as it is"] = stale[3:5].round(4).tolist()
out["A1 the same with innovations recomputed"] = fresh[3:5].round(4).tolist()

runs = {}
for name, mod in (("as it is", GF), ("recomputed", FRESH)):
    T.GateFilter = mod.GateFilter
    e = [T.Flight(seed=s).run(6.8) for s in range(4)]
    runs[name] = e
    late = np.concatenate([q[q[:, 0] > 2.5] for q in e])
    out[f"A2 made-up flights, {name}: rms position, velocity"] = [float(np.sqrt((late[:, 1:4] ** 2).mean()).round(5)),
                                                                float(np.sqrt((late[:, 4:7] ** 2).mean()).round(5))]
assert all(len(p) == len(q) for p, q in zip(runs["as it is"], runs["recomputed"]))
d = np.max([np.abs(p[:, 1:7] - q[:, 1:7]).max(0) for p, q in zip(runs["as it is"], runs["recomputed"])], 0).round(5).tolist()
out["A2 largest difference between the two (position 3, velocity 3)"] = d
T.GateFilter = GF.GateFilter

# ---- B. the same telemetry, asked for more often
for hz in (41, 200, 1000):
    f = filt(GF, None, np.diag(np.full(12, 0.04)), n_tel=60)
    f.orders.clear()
    for i in range(1, hz + 1):
        f._frame(1.0 + i / hz, np.zeros((8, 2)), np.zeros(8, bool))
    out[f"B1 1 s of 50 Hz telemetry, pictures without corners at {hz} Hz: sd of vu, vw, pw"] = \
        np.sqrt(np.diag(f.C))[[3, 5, 2]].round(4).tolist()

# ---- C. going back in time
f = filt(GF, None, np.diag(np.full(12, 0.01)))
f.t = 2.0
for i in range(41):                                             # what it believed on the way: 1 m/s. It stood still all the time ...
    f.went.append((1.0 + i / 40, np.array([1.0, 0, 0])))
f.x[:6] = 0.0                                                   # ... and by now corners have told it so, exactly
f.x[0] = -0.2
cam = np.array([-0.2, 0, 0]) + f.off
out["C1 way back over 0.4 s, now known to stand still [m] (true: 0)"] = f._way_since(1.6).round(4).tolist()
out["C1 way back by the model behind H [m]"] = (f.x[3:6] * 0.4).tolist()


def residual(f, t, cam, x):
    att = f._at(t)[1]
    keep, f.x = f.x, x
    r = np.asarray(cam) - GF.body_rot(att[0], att[1], att[2] + x[GF.PSI]) @ f.off - (x[:3] - f._way_since(t))
    f.x = keep
    return r


J = np.array([(residual(f, 1.6, cam, f.x + 1e-6 * e) - residual(f, 1.6, cam, f.x)) / 1e-6 for e in np.eye(12)]).T
out["C2 -d residual / d (vu, psi) of the code, u row"] = (-J[0, [3, 6]]).round(4).tolist()
out["C2 -d residual / d (vu, psi) of the code, v row"] = (-J[1, [3, 6]]).round(4).tolist()
out["C2 H of the code for vu"] = -0.4
f2 = filt(GF, None, np.diag(np.full(12, 0.01)))
f2.t = 10.0
for i in range(100):
    f2.went.append((10.0 - (99 - i) / 41, np.array([0.0, 0, 0]) if i else np.array([0.5, 0, 0])))
out["C3 5 s back with 2.4 s of history, oldest speed 0.5: way [m]"] = float(f2._way_since(5.0)[0].round(3))

# ---- D. the mounting angles, put back to the same value with the same variance after every picture
f = GF.GateFilter(T.CFG)
f.mount_known, f.locked, f.sharp = (-0.2, 0.0), True, 99
true = np.array([-1.5, 0.0, 0.0])
off = np.radians(0.3)                                           # wrong by what it takes for one standard deviation
for i in range(int(20 * 50)):
    t = i * 0.02
    f.telemetry(t, np.zeros(3), np.zeros(3), f.hgate - true[2])
    uv, z = GF.GC.project(f.P, true + f.off, GF.camera_rot(-0.2 + off, 0.0), f.cam)
    if i:
        f.frame(t - 0.02, uv, np.ones(8, bool))
    if i in (100, 400, 999) and f.ready:
        e, sd = f.x[:3] - true, np.sqrt(np.diag(f.C))[:3]
        out[f"D1 standing still {t:.0f} s, mounting pitch 0.3 deg off: error / sd of u, v, w"] = \
            [e.round(4).tolist(), sd.round(4).tolist()]

# ---- E. clipping the flow's scale: x moves, C does not
C = np.diag(np.full(12, 1e-9))
C[GF.K, GF.K], C[3, 3], C[3, GF.K] = 0.09, 0.09, -0.08
C[GF.K, 3] = -0.08
x = np.zeros(12)
x[GF.K], x[3] = 1.25, 1.0
g = filt(GF, x, C, vel=(1.9, 0, 0))
x1, C1 = g._advance(x, C, 1.0, 1.02, True)
out["E1 scale and speed after a clipped update; sd of the scale; scale * speed against the measured 1.9"] = \
    [float(x1[GF.K].round(4)), float(x1[3].round(4)), float(np.sqrt(C1[GF.K, GF.K]).round(4)), float((x1[GF.K] * x1[3]).round(4))]

# ---- F. three positions from the map that agree, all wrong by the same
f = filt(GF, None, np.diag(np.full(12, 1e-4)))
f.used = 0
for i in range(3):
    f.position(1.0, np.array([0.3, 0.0, 0.0]) + f.off, sd=0.03)
out["F1 true u = 0; after three positions wrong by 0.3 m: u, sd"] = [float(f.x[0].round(3)), float(np.sqrt(f.C[0, 0]).round(3))]

# ---- G. the outer frame's corners taken for the opening's
f = GF.GateFilter(T.CFG)
f.mount_known = (-0.2, 0.0)
true, rows = np.array([-1.5, 0.1, 0.05]), []
swap = np.r_[f.P[4:], f.P[:4]]
for i in range(8):
    t = i * 0.02
    f.telemetry(t, np.zeros(3), np.zeros(3), f.hgate - true[2])
    uv, _ = GF.GC.project(swap, true + f.off, GF.camera_rot(-0.2, 0.0), f.cam)
    use = np.arange(8) < 4                                       # four corners, called the opening's, are the frame's
    if i:
        f.frame(t - 0.02, uv, use)
        one = f._alone(t - 0.02, uv, use, min_corners=4)
        if one is not None:
            z, _ = f._predict_uv(np.r_[one[0], 0, 0, 0, one[1], one[2], one[3], 1.0, 0, 0], np.zeros(3))
            rows.append([*one[0].round(3), float(np.abs(z - uv)[:4].max().round(3))])
a, b = abs(f.P[0, 1]), abs(f.P[4, 1])
front = np.array([f.P[0, 0], 0, 0])
out["G1 true position"] = true.tolist()
out["G1 the theorem's position (camera, half widths a / b)"] = (front + a / b * (true + f.off - front) - f.off).round(3).tolist()
out["G1 one image: position and largest residual [px]"] = rows[-1] if rows else None
out["G1 started, and where"] = [bool(f.ready), None if f.x is None else f.x[:3].round(3).tolist()]

# ---- H. landing: the integral adds 0.02 e per call
from types import SimpleNamespace as NS  # noqa: E402
from stampfly_fpv.landing import LandPhase  # noqa: E402

for hz in (25, 50, 100):
    s = NS(p=np.array([-0.8, 0.0, 0.0]), v=np.array([0.0, 0.0, -0.1]), yaw=0.0, age=0.0)
    ph = LandPhase(NS(n=0, state=lambda now: s, filter=NS(used=8)), 0.6, (-2.0, 0.0), 0.8)
    for i in range(hz):
        ph.step(i / hz, None)
    out[f"H1 climb rate wrong by 0.1 m/s for 1 s, step() at {hz} Hz: integral (0.1 is right)"] = float(ph.sum[2].round(4))
s = NS(p=np.array([-0.8, 0.0, 0.0]), v=np.array([0.0, 0.0, 0.0]), yaw=0.0, age=0.0)
ph = LandPhase(NS(n=0, state=lambda now: s, filter=NS(used=8)), 0.6, (-3.0, 0.0), 0.8)
for i in range(100):
    act = ph.step(i / 50, None)[1]
out["H2 2 s with a horizontal error of 0.6 m/s, the vehicle not following: integral, tilt [rad] of 0.3"] = \
    [float(ph.sum[0].round(3)), round(float(act[2] * np.radians(30)), 3)]

print(json.dumps(out, indent=1))
