# Numerical searches

These programs produce the numerical evidence in Section 7 of the paper. No proof uses them. Build with `make`.

| program | purpose | recorded result |
|---|---|---|
| `run_search.py`, `cone_search.c` | Raises the taper of a knotted cone as far as it can, from 196 random starts (Table 2) | `results/cones_found.csv` |
| `certified_lines.py`, `lines_of_curve.c` | Finds all 3142 lines of the two certified cones, and how nearly the inequalities of the proof are equalities on them | `results/certified_lines.txt` |
| `reduce_lines.c` | Deforms knotted polygons at random and tries to remove all their 3142 lines | `results/reduced_lines.txt` |

A *3142 line* is a straight line that meets an arc in four points whose order along the line is 3, 1, 4, 2, where the points are numbered
along the arc.

All random numbers come from fixed seeds. A rerun on the same kind of processor with the same compiler repeats the recorded
results; elsewhere rounding differs, and a search that starts from the same shape can end at a slightly different taper.

In `cones_found.csv`, `ratio` is the width of the thick end divided by that of the thin end, `k` is the largest taper reached from that start
(0 if no admissible knotted shape was found), and `determinant` is the determinant of the knot. The certified cones in `../certificate`
come from shapes found by `cone_search` that were refined to 320 vertices and a smaller tolerance and then rounded to integers.
