// The audited floor step detector over a floor that rises steadily while the vehicle keeps its height.
//     g++ -std=c++17 -I <checkout>/firmware/app audit/probe_floor.cpp -o /tmp/probe_floor && /tmp/probe_floor
#include <cstdio>
#include <initializer_list>
#include "floor_step.hpp"

int main()
{
    for (float slope : {0.05f, 0.1f, 0.2f, 0.28f, 0.35f, 0.5f}) {       // [m/s] how fast the floor below rises
        sfa::FloorStep f;
        const float height = 1.0f;
        uint32_t us = 0;
        float ground = 0.0f, worst = 0.0f;
        for (int i = 0; i < 400 * 7; i++) {                             // 400 Hz accelerometers, 1/30 s range
            f.predict(0.0f, 0.0025f);
            us += 2500;
            const float t = us * 1e-6f;
            ground = t < 4.0f ? 0.0f : slope * (t - 4.0f);
            if (i % 13 == 0) f.update(height - ground, i ? f.height() : height, 0.0f, us);
            worst = std::fmax(worst, std::fabs(f.climb()));
        }
        printf("floor %.2f m/s for 3 s: true height 1.00, own %.3f, floor %.3f (true %.3f), climb rate up to %.3f m/s\n", slope,
               f.height(), f.floor(), ground, worst);
    }
}
