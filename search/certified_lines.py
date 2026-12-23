#!/usr/bin/env python3
"""The 3142 lines of the two certified curves, and how nearly the inequalities of the proof are equalities (section 7).

    make -C search
    python3 search/certified_lines.py          about two minutes for each curve

Numerical illustration, used in no proof. Needs only the standard library.
"""
import json
import math
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent

for number in (48, 61):
    data = json.loads((HERE.parent / "certificate" / f"cone_{number}.json").read_text())
    V = [[c / data["s0"] for c in v] for v in data["V"]]
    s = [1.0]
    for a, b in zip(V, V[1:]):
        s.append(s[-1] + math.dist(a, b))
    out = subprocess.run([HERE / "lines_of_curve"], input="\n".join("%.15g %.15g %.15g" % tuple(v) for v in V),
                         check=True, capture_output=True, text=True).stdout.splitlines()
    print(f"cone_{number}: {len(out)} line(s) of type 3142")
    E = math.exp(math.pi * data["k"][0] / data["k"][1] / 2)
    for line in out:
        x = line.split()
        t1, t2, t3, t4 = [s[int(e)] + float(a) * (s[int(e) + 1] - s[int(e)]) for e, a in zip(x[1::2], x[2::2])]
        print(f"  arc lengths / that of the thin end: {t1:.3f} {t2:.3f} {t3:.3f} {t4:.3f};  t1/t4 = {t1 / t4:.4f}")
        print(f"  (4) t4 + t1 >= E (t3 + t1): left/right = {(t4 + t1) / (E * (t3 + t1)):.4f}")
        print(f"  (5) t3 + t4 >= E^2 (t1 + t4): left/right = {(t3 + t4) / (E**2 * (t1 + t4)):.4f}")
