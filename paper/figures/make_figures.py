#!/usr/bin/env python3
"""Draw the three figures of the paper.

    python3 paper/figures/make_figures.py          (needs numpy, scipy and matplotlib)

Writes ceiling.png, model_lines.png and certified_cone.png next to this file. The figures illustrate; no proof uses them.
"""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BLUE, RED, ORANGE, GREY = "#2F5D8A", "#B5472F", "#D98E04", "#6B6B6B"

plt.rcParams.update({"font.size": 9, "axes.labelsize": 9, "legend.fontsize": 8, "xtick.labelsize": 8, "ytick.labelsize": 8,
                     "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False,
                     "savefig.dpi": 400, "savefig.bbox": "tight", "savefig.pad_inches": 0.03})


# ---------------------------------------------------------------- Figure 1: proved bounds and cones found by the search

def bound_main(R):
    """Largest k allowed by inequality (3) of the paper."""
    beta = 1 / R
    return brentq(lambda k: np.exp(1.5 * np.pi * k) * (1 + beta) - (1 + beta) - np.exp(np.pi * k / 2) * (1 - beta), 1e-9, 1)


def bound_middle(R):
    """Largest k allowed by inequality (6) of the paper."""
    beta = 1 / R

    def f(k):
        e = np.exp(0.75 * np.pi * k)                       # E^(3/2)
        return e * (e * (1 + beta) - 1 + k / 2 * (1 + beta) + beta) - (1 + beta)
    return brentq(f, 1e-9, 1)


def search_results():
    """Best taper found for each end-width ratio."""
    rows = np.genfromtxt(ROOT / "search" / "results" / "cones_found.csv", delimiter=",", names=True)
    return {R: rows["k"][rows["ratio"] == R].max() for R in np.unique(rows["ratio"])}


def figure_bounds():
    fig, ax = plt.subplots(figsize=(4.6, 3.0))
    R = np.exp(np.linspace(np.log(1.02), np.log(400), 300))
    ceiling = np.array([min(bound_main(r), bound_middle(r)) for r in R])
    found = search_results()
    ax.fill_between(R, ceiling, 0.2, color="#E9E4DA", lw=0, zorder=0)
    ax.plot(R, ceiling, color=RED, lw=1.6)
    ax.axhline(0.179017, color=GREY, lw=0.9, ls=(0, (4, 2)))
    ax.plot(list(found), list(found.values()), "o", color=BLUE, ms=4.5, label="best knotted cone found (search)")
    ax.plot([99.9], [0.1605], "D", color=ORANGE, mfc="none", ms=9, mew=1.4, zorder=4,
            label="knotted cone checked in exact arithmetic")
    ax.set_xscale("log")
    ax.set_xlim(1, 400)
    ax.set_ylim(0, 0.2)
    ticks = [1, 2, 5, 10, 20, 50, 100, 300]
    ax.set_xticks(ticks, [str(t) for t in ticks])
    ax.minorticks_off()
    ax.set_xlabel("width of thick end / width of thin end")
    ax.set_ylabel("taper k (width / arc length)")
    ax.text(1.12, 0.1835, "limit for any length: 0.1790", fontsize=8, color="#505050")
    ax.text(1.12, 0.135, "excluded for\n$c_2\\neq0$")
    ax.legend(loc="lower right")
    return fig


# ---------------------------------------------------------------- Figure 2: the 3142 lines of the two model arcs

def trefoil(t):
    return np.array([t**3 - 3 * t, t**4 - 4 * t**2, t**5 - 10 * t])


def figure_eight(t):
    return np.array([t**3 - 3 * t, t**5 - 5 * t**3 + 4 * t, t**7 - 42 * t])


def polyline_crossings(P):
    """Crossings of the projection of the polyline P to its first two coordinates, as (position over, position under)."""
    D = np.diff(P, axis=0)
    out = []
    for i in range(len(D) - 2):
        j = np.arange(i + 2, len(D))
        o = P[j, :2] - P[i, :2]
        with np.errstate(divide="ignore", invalid="ignore"):
            den = D[i, 0] * D[j, 1] - D[i, 1] * D[j, 0]
            a = (o[:, 0] * D[j, 1] - o[:, 1] * D[j, 0]) / den
            b = (o[:, 0] * D[i, 1] - o[:, 1] * D[i, 0]) / den
        for h in np.nonzero((a >= 0) & (a < 1) & (b >= 0) & (b < 1))[0]:
            zi, zj = P[i, 2] + a[h] * D[i, 2], P[j[h], 2] + b[h] * D[j[h], 2]
            here, there = i + a[h], j[h] + b[h]
            out.append((here, there) if zi > zj else (there, here))
    return out


def with_gaps(P, crossings, gap, window):
    """Coordinates of P with the lower strand interrupted at each crossing."""
    keep = np.ones(len(P), bool)
    index = np.arange(len(P))
    for _, under in crossings:
        c = P[int(under), :2]
        keep &= ~((np.hypot(*(P[:, :2] - c).T) < gap) & (abs(index - under) < window))
    return np.where(keep, P[:, 0], np.nan), np.where(keep, P[:, 1], np.nan)


def draw_model(ax, curve, parameters, half_range, title, offsets, gap):
    P = curve(np.linspace(-half_range, half_range, 3000)).T
    ax.plot(*with_gaps(P, polyline_crossings(P), gap, 250), color="#4C6A8A", lw=2.2, solid_capstyle="butt")
    Q = curve(np.array(parameters)).T
    a, b = Q[Q[:, 0].argmin()], Q[Q[:, 0].argmax()]
    d = 0.4 * (b - a)
    ax.plot([a[0] - d[0], b[0] + d[0]], [a[1] - d[1], b[1] + d[1]], color=RED, lw=1.1, ls=(0, (5, 2)), zorder=3)
    for i, (x, y, _) in enumerate(Q):
        ax.plot(x, y, "o", ms=5, color=RED, mec="white", mew=0.7, zorder=4)
        ax.annotate(str(i + 1), (x, y), xytext=offsets[i], textcoords="offset points", ha="center", va="center", zorder=5)
    ax.set_title(title, fontsize=9)
    ax.set_axis_off()
    ax.margins(0.06)


def figure_model_lines():
    r1, r2 = np.sqrt(2 + np.sqrt(2)), np.sqrt(2 - np.sqrt(2))
    p, q = np.sqrt((9 - np.sqrt(41)) / 4), np.sqrt((9 + np.sqrt(41)) / 4)
    fig, axs = plt.subplots(1, 2, figsize=(5.7, 2.7))
    draw_model(axs[0], trefoil, [-r1, -r2, r2, r1], 2.12, "Trefoil", [(-7, -9), (8, -9), (-9, -9), (8, -9)], 0.22)
    draw_model(axs[1], figure_eight, [-q, -p, p, q], 2.13, "Figure-eight", [(8, -16), (12, 10), (-12, -10), (-9, 15)], 0.17)
    fig.subplots_adjust(wspace=0.12)
    return fig


# ---------------------------------------------------------------- Figure 3: the certified cone

def load_cone(name="cone_48.json"):
    data = json.loads((ROOT / "certificate" / name).read_text())
    V = np.array(data["V"], float) / 1e9
    s = data["s0"] / 1e9 + np.r_[0, np.cumsum(np.linalg.norm(np.diff(V, axis=0), axis=1))]
    u = np.linspace(np.log(s[0]), np.log(s[-1]), 3000)
    unit = [np.array(data[e], float) / np.linalg.norm(np.array(data[e], float)) for e in ("E0", "E1")]
    return CubicSpline(np.log(s), V)(u), data["k"][0] / data["k"][1] * np.exp(u) / 2, unit


def render_balls(P, radius, view, n=900):
    """Shaded picture of the union of the balls, and the map from space to picture coordinates."""
    Y = P @ view.T
    lo, hi = (Y[:, :2] - radius[:, None]).min(0), (Y[:, :2] + radius[:, None]).max(0)
    scale, centre = n / ((hi - lo).max() * 1.04), (hi + lo) / 2

    def to_picture(X):
        X = np.atleast_2d(X) @ view.T
        return np.c_[(X[:, :2] - centre) * scale + n / 2, X[:, 2] * scale]
    depth, normal, colour = np.full((n, n), -np.inf), np.zeros((n, n, 3)), np.zeros((n, n))
    for j, (cx, cy, cz) in enumerate(to_picture(P)):
        r = max(radius[j] * scale, 1.3)
        x0, x1, y0, y1 = max(int(cx - r), 0), min(int(cx + r) + 2, n), max(int(cy - r), 0), min(int(cy + r) + 2, n)
        yy, xx = np.mgrid[y0:y1, x0:x1]
        dx, dy = (xx - cx) / r, (yy - cy) / r
        h2 = 1 - dx**2 - dy**2
        h = np.sqrt(np.maximum(h2, 0))
        m = (h2 > 0) & (cz + h * r > depth[y0:y1, x0:x1])
        depth[y0:y1, x0:x1][m] = (cz + h * r)[m]
        normal[y0:y1, x0:x1][m] = np.stack([dx, dy, h], -1)[m]
        colour[y0:y1, x0:x1][m] = j / len(P)
    light = np.array([-0.45, 0.55, 0.7]) / np.linalg.norm([-0.45, 0.55, 0.7])
    image = np.array(plt.get_cmap("YlOrBr")(0.15 + 0.5 * colour))[..., :3] * (0.34 + 0.66 * np.clip(normal @ light, 0, 1))[..., None]
    image[normal[..., 2] < 0.2] *= 0.5
    image[~np.isfinite(depth)] = 1
    return np.clip(image, 0, 1), to_picture


def three_crossing_view(P, rays, tries=1500, seed=0):
    """Among random views in which curve and rays cross three times, one with crossings far from each other and from the ends."""
    rng = np.random.default_rng(seed)
    coarse = np.vstack([P[0] + 50 * rays[0], P[::12], P[-1], P[-1] + 50 * rays[1]])
    best = (-1, None)
    for _ in range(tries):
        view, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        view *= np.sign(np.linalg.det(view))
        Y = coarse @ view.T
        X = polyline_crossings(Y)
        if len(X) != 3:
            continue
        points = np.array([Y[int(o), :2] + (o % 1) * (Y[int(o) + 1, :2] - Y[int(o), :2]) for o, _ in X] + [Y[1, :2], Y[-2, :2]])
        size = np.ptp(Y[1:-1, :2], axis=0).max()
        gaps = [np.hypot(*(points[i] - points[j])) for i in range(5) for j in range(i)]
        inside = np.abs(points[:3] - Y[1:-1, :2].mean(0)).max() < 0.8 * size
        score = min(gaps) / size if inside else 0
        if score > best[0]:
            best = (score, view)
    return best[1]


def figure_cone():
    P, radius, rays = load_cone()
    fig, axs = plt.subplots(1, 2, figsize=(5.8, 2.9))
    # left: a view that hides little of the tube
    rng = np.random.default_rng(4)
    views = []
    for _ in range(120):
        view, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        view *= np.sign(np.linalg.det(view))
        picture, _ = render_balls(P[::12], radius[::12], view, 120)
        views.append(((picture < 1).any(-1).mean(), view))
    views.sort(key=lambda v: -v[0])
    axs[0].imshow(render_balls(P, radius, views[0][1])[0], origin="lower", interpolation="bilinear")
    # right: curve and rays with three crossings
    view = three_crossing_view(P, rays)
    picture, to_picture = render_balls(P, radius, view)
    axs[1].imshow(1 - (1 - picture) * 0.22, origin="lower", interpolation="bilinear")
    far = [np.linspace(1, 0, 1500)[:, None] * r * 3 + e for r, e in zip(rays, (P[0], P[-1]))]
    knot = to_picture(np.vstack([far[0], P, far[1][::-1]]))
    X = polyline_crossings(knot[::3])
    x, y = with_gaps(knot[::3], X, 17, 80)
    a, b = 500, 500 + len(P) // 3
    axs[1].plot(x[a - 1:b + 1], y[a - 1:b + 1], color="#7A2E0E", lw=1.6, solid_capstyle="butt")
    for part in (slice(0, a), slice(b, None)):
        axs[1].plot(x[part], y[part], color=BLUE, lw=1.3, solid_capstyle="butt")
    for over, _ in X:
        axs[1].plot(*knot[::3][int(over), :2], "o", ms=12, mfc="none", mec="black", mew=0.8)
    for e in (0, -1):
        axs[1].plot(*to_picture(P[e])[0, :2], "o", ms=4, color="black")
    print("crossings in the right panel:", len(X))
    for ax in axs:
        ax.axis("off")
        ax.set_xlim(-60, 960)
        ax.set_ylim(-60, 960)
    fig.subplots_adjust(wspace=0.04)
    return fig


if __name__ == "__main__":
    for name, draw in (("ceiling", figure_bounds), ("model_lines", figure_model_lines), ("certified_cone", figure_cone)):
        fig = draw()
        fig.savefig(HERE / f"{name}.png")
        plt.close(fig)
        print("wrote", name + ".png")
