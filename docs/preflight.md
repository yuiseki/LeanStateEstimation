# Preflight repair of Goal.lean (2026-12-06)

The distributed `Goal.lean` (SHA-256
`ac8fbd376fae6270172b7d871e4809a57c07e0cd5497b7bc1e267592e93457fb`) did not
elaborate: Lean could not synthesize `IsFiniteKernel (stepJoint B T O)` in
the definition of `filterStep`, nor `IsFiniteMeasure (predict B T h)` in the
statement of `filterStep_ae_posterior`.

Repair: two instances were added before `filterStep`, stating that
`predict B T` and `stepJoint B T O` are Markov kernels when `B`, `T`, `O`
are. Both are proved (no `sorry`). No definition and no theorem statement was
changed, and no hypothesis was added: the instances only let Lean find facts
that follow from the Markov hypotheses already present. After the repair
`lake env lean Goal.lean` exits 0 with the 21 target `sorry` warnings only.

Frozen SHA-256 after the repair:
`242db8babe5b3c0575c00714f27f9634f86e5ac09903b4f6460165ecc3ed0379`.

Exact diff:

```diff
@@ -46,6 +46,19 @@
 def nextObservation (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y) : Kernel H Y :=
   O ∘ₖ predict B T
 
+/-- Preflight repair (instances only): prediction by Markov kernels is Markov. -/
+instance instIsMarkovKernelPredict (B : Kernel H X) (T : Kernel X X)
+    [IsMarkovKernel B] [IsMarkovKernel T] : IsMarkovKernel (predict B T) := by
+  unfold predict
+  infer_instance
+
+/-- Preflight repair (instances only): the joint step law is Markov. -/
+instance instIsMarkovKernelStepJoint (B : Kernel H X) (T : Kernel X X) (O : Kernel X Y)
+    [IsMarkovKernel B] [IsMarkovKernel T] [IsMarkovKernel O] :
+    IsMarkovKernel (stepJoint B T O) := by
+  unfold stepJoint
+  exact Kernel.IsMarkovKernel.map _ measurable_swap
+
 /-- A jointly measurable Bayesian update, not a pointwise choice of posteriors. -/
 def filterStep [StandardBorelSpace X] [Nonempty X]
     [MeasurableSpace.CountableOrCountablyGenerated H Y]
```
