#!/usr/bin/env python3
"""Run the search for steep knotted cones from many random starts (Table 2 of the paper).

    make -C search
    python3 search/run_search.py                       all runs of the paper; writes search/results/cones_found.csv
    python3 search/run_search.py --quick               a short trial that writes nothing

Every start is a random deformation of a standard knot, cut open at an extreme point. It is generated here, and
cone_search improves it. Seeds and numbers of attempts are fixed, so a rerun on the same machine gives the same table;
on another processor rounding differs and the values change slightly. Needs numpy.
"""
import argparse
import csv
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
TORUS = [(2, 3), (3, 2)]
MIXED = [(2, 3), (3, 2), (2, 3), (3, 2), "figure-eight", (2, 5), (5, 2), "lissajous"]
# end-width ratio: (first taper tried, vertices, knots, starts)
RUNS = {1.2: (0.013, 120, TORUS, 16), 2: (0.05, 120, TORUS, 16), 3: (0.07, 120, TORUS, 16), 5: (0.09, 120, TORUS, 16),
        9: (0.11, 120, TORUS, 16), 20: (0.13, 120, TORUS, 16), 100: (0.06, 150, MIXED, 100)}


def closed_knot(kind, rng, n=1200):
    """A standard closed knot, distorted by a random linear map and a few low harmonics."""
    t = np.linspace(0, 2 * np.pi, n, endpoint=False)
    if kind == "figure-eight":
        X = np.c_[(2 + np.cos(2 * t)) * np.cos(3 * t), (2 + np.cos(2 * t)) * np.sin(3 * t), np.sin(4 * t)]
    elif kind == "lissajous":
        a, b, c = [(3, 2, 7), (3, 2, 5), (3, 4, 7), (2, 3, 5)][rng.integers(4)]
        X = np.c_[np.cos(a * t + rng.uniform(0, 6)), np.cos(b * t + rng.uniform(0, 6)), np.cos(c * t)]
    else:
        p, q = kind
        r = rng.uniform(0.35, 0.6)
        X = np.c_[(1 + r * np.cos(q * t)) * np.cos(p * t), (1 + r * np.cos(q * t)) * np.sin(p * t), r * np.sin(q * t)]
    if rng.random() < 0.5:
        X[:, 2] *= -1
    X = X @ (np.eye(3) + 0.3 * rng.normal(size=(3, 3)))
    for m in range(1, 4):
        X += 0.1 / m * np.outer(np.cos(m * t + rng.uniform(0, 6)), rng.normal(size=3))
    return X


def write_start(path, kind, ratio, vertices, k, rng):
    """Cuts a closed knot at an extreme point, adds two straight ends and prescribes arc lengths from 1 to ratio."""
    X = closed_knot(kind, rng)
    direction = rng.normal(size=3)
    direction /= np.linalg.norm(direction)
    X = np.roll(X, -np.argmax(X @ direction), axis=0)
    if rng.random() < 0.5:
        X = X[::-1]
    unit = lambda v: v / np.linalg.norm(v)
    out0, out1 = unit(direction - 0.6 * unit(X[1] - X[0])), unit(direction + 0.6 * unit(X[-1] - X[-2]))
    end = rng.uniform(0.1, 1.0) * np.ptp(X, axis=0).max()
    a = np.linspace(1, 0, 60, endpoint=False)[:, None]
    C = np.vstack([X[0] + a * end * out0, X[8:-8], X[-1] + (1 - a[1:]) * end * out1])
    arc = np.r_[0, np.cumsum(np.linalg.norm(np.diff(C, axis=0), axis=1))]
    s = np.linspace(1, ratio, vertices) if ratio < 1.3 else ratio ** (np.arange(vertices) / (vertices - 1))
    Y = np.c_[tuple(np.interp(s, 1 + arc / arc[-1] * (ratio - 1), c) for c in C.T)] * (ratio - 1) / arc[-1]
    with open(path, "w") as f:
        print(vertices, k, file=f)
        np.savetxt(f, np.c_[s, Y], fmt="%.10g")
        np.savetxt(f, [out0, out1], fmt="%.6g")


def run(ratio, start, attempts):
    k, vertices, kinds, _ = RUNS[ratio]
    rng = np.random.default_rng([round(10 * ratio), start])
    kind = kinds[rng.integers(len(kinds))]
    with tempfile.TemporaryDirectory() as folder:
        write_start(f"{folder}/start.txt", kind, ratio, vertices, k, rng)
        out = subprocess.run([str(HERE / "cone_search"), f"{folder}/start.txt", str(attempts), str(start), f"{folder}/out.txt"],
                             check=True, capture_output=True, text=True).stdout.split()
    name = kind if isinstance(kind, str) else "torus(%d;%d)" % kind
    return [ratio, start, name, float(out[1]), int(out[3])]


def main():
    parser = argparse.ArgumentParser(description="Search for steep knotted cones (Table 2).")
    parser.add_argument("--attempts", type=int, default=120, help="attempts to raise k from each start")
    parser.add_argument("--quick", action="store_true", help="two starts for three ratios, and no output file")
    args = parser.parse_args()
    jobs = [(ratio, i) for ratio in RUNS for i in range(RUNS[ratio][3])]
    if args.quick:
        jobs, args.attempts = [(ratio, i) for ratio in (2, 9, 100) for i in range(2)], 20
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        rows = list(pool.map(lambda job: run(*job, args.attempts), jobs))
    for ratio in dict.fromkeys(row[0] for row in rows):
        k, det = max((row[3], row[4]) for row in rows if row[0] == ratio)
        print(f"ratio {ratio}: largest k {k:.4f} (determinant {det})")
    if not args.quick:
        (HERE / "results").mkdir(exist_ok=True)
        with open(HERE / "results" / "cones_found.csv", "w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["ratio", "start", "start_knot", "k", "determinant"])
            writer.writerows(rows)


if __name__ == "__main__":
    main()
