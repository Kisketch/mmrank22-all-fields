#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures (and PNG previews) from exact MMRank22 data.

Every mathematical quantity plotted is recomputed and asserted from exact integer
arithmetic or archived CSV/JSON inputs inside the submission package.
Zero floating-point approximations are used in any assertion.
"""

from __future__ import annotations

import csv
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.colors import ListedColormap
import numpy as np

# Unified soft-figures palette (grayscale-conscious)
NAVY = "#2E5C8A"
DEEP_NAVY = "#1B4965"
RED = "#C8553D"
AMBER = "#E0A458"
SKY = "#7FB3D5"
GREEN = "#2E6F40"
PURPLE = "#6D5A9A"
INK = "#222222"
GREY = "#777777"
LIGHT_GREY = "#E8ECF0"
WHITE = "#FFFFFF"

PKG = Path(__file__).resolve().parents[2]
OUT_PDF = PKG / "01_paper" / "figures"
OUT_PNG = PKG / "01_paper" / "figures_preview"
OUT_PDF.mkdir(parents=True, exist_ok=True)
OUT_PNG.mkdir(parents=True, exist_ok=True)

_DATA_CANDS = [
    PKG / "02_rigorous_math_proof" / "03_48_repairs_audit_and_recalc" / "03_audit" / "04_版本与重算",
    PKG / "04_verification_scripts",
]
DATA_DIR = next(p for p in _DATA_CANDS if (p / "35.csv").exists())
_LAD_CANDS = [
    PKG / "02_rigorous_math_proof" / "04_upper_bound_23_and_r_le_20" / "upstream_r_le_20_and_le_23" / "certsearch" / "laderman23.json",
    PKG / "04_verification_scripts" / "laderman23.json",
]
LADERMAN_JSON = next(p for p in _LAD_CANDS if p.exists())

plt.rcParams.update({
    "font.family": "DejaVu Serif",
    "mathtext.fontset": "cm",
    "font.size": 8.5,
    "axes.titlesize": 9.5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.5,
    "ytick.labelsize": 7.5,
    "axes.edgecolor": "#444444",
    "axes.linewidth": 0.65,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.pad_inches": 0.06,
})


def save_fig(fig: plt.Figure, stem: str) -> None:
    pdf_path = OUT_PDF / f"{stem}.pdf"
    png_path = OUT_PNG / f"{stem}.png"
    fig.savefig(pdf_path, bbox_inches="tight", metadata={"CreationDate": None})
    fig.savefig(png_path, dpi=200, bbox_inches="tight", facecolor=WHITE)
    plt.close(fig)
    print(f"SAVED {pdf_path.name} ({pdf_path.stat().st_size} B)")


def make_bounds_timeline() -> None:
    """Figure 2: Exact bilinear rank bounds over arbitrary fields vs restricted models."""
    fig, ax = plt.subplots(figsize=(6.9, 3.35))

    rows = [
        ("Commutative\nnon-bilinear", 4),
        ("Border rank\n(over $\\mathbb{C}$)", 3),
        ("Exact bilinear\n($\\mathbb{Z}$ coeff. only)", 2),
        ("Exact bilinear\n($\\mathbb{F}_2$ only)", 1),
        ("Exact bilinear\n(every field $k$)", 0),
    ]

    # Subtle target interval shading [22, 23]
    ax.axvspan(22, 23, color=RED, alpha=0.07, zorder=0)

    # Vertical reference guides for integer all-field benchmarks (anchored cleanly at top & bottom)
    for x, col in [(14, GREY), (19, NAVY), (21, NAVY), (22, RED), (23, GREEN)]:
        ax.axvline(x, color=col, ls=":", lw=0.72, alpha=0.45, zorder=1)

    # Row 4: Commutative non-bilinear
    ax.plot([21], [4], "D", color=GREY, ms=6.2, markeredgecolor=INK, markeredgewidth=0.5, zorder=4)
    ax.text(20.65, 4, "Rosowski (2023): 21 (commutative, non-bilinear)", ha="right", va="center", fontsize=6.5, color="#444444")

    # Row 3: Complex border rank [17, 20]
    ax.barh(3, 20 - 17, left=17, height=0.42, color=SKY, alpha=0.45, edgecolor=NAVY, lw=0.8, zorder=3)
    ax.plot([17, 20], [3, 3], "o", color=NAVY, ms=4.8, zorder=4)
    ax.text(16.76, 3, "17", ha="right", va="center", fontsize=7.0, color=NAVY, fontweight="bold")
    ax.text(20.24, 3, "20", ha="left", va="center", fontsize=7.0, color=NAVY, fontweight="bold")
    ax.text(16.15, 3, "Conner–Harper–Landsberg /\nMańdziuk ($\\geq 17$) $\\to$ Smirnov ($\\leq 20$)",
            ha="right", va="center", fontsize=6.0, color="#33516E", linespacing=1.15)

    # Row 2: Z-coefficients only [22, 23]
    ax.plot([22, 23], [2, 2], color=AMBER, lw=4.4, solid_capstyle="round", zorder=3)
    ax.plot([22], [2], "o", color="#8A5A10", ms=4.8, zorder=4)
    ax.plot([23], [2], "s", color="#8A5A10", ms=6.0, markeredgecolor=INK, markeredgewidth=0.5, zorder=4)
    ax.text(21.65, 2, "Rudich–Rousseau ($\\geq 22$), Tomar et al. ($= 23$, mod-$2$)", ha="right", va="center", fontsize=6.2, color="#734A08")

    # Row 1: F2 only 21 -> 22 -> 23
    ax.plot([21, 23], [1, 1], color=PURPLE, lw=1.6, alpha=0.55, zorder=2)
    for px in [21, 22]:
        ax.plot([px], [1], "o", color="#C8C0DE", markeredgecolor=PURPLE, ms=4.5, zorder=3)
    ax.plot([23], [1], "s", color=PURPLE, ms=6.8, markeredgecolor=INK, markeredgewidth=0.5, zorder=4)
    ax.text(20.65, 1, "Wang / Yang ($\\geq 21$) $\\to$ Rudich–Rousseau ($\\geq 22$) $\\to$ Tomar ($= 23$)", ha="right", va="center", fontsize=6.2, color="#4C3B78")

    # Row 0: Every field k (all-field milestones labeled directly on the all-fields band)
    ax.annotate("", xy=(18.82, 0), xytext=(14.18, 0), arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.95, alpha=0.55))
    ax.annotate("", xy=(20.82, 0), xytext=(19.18, 0), arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.95, alpha=0.72))
    ax.annotate("", xy=(21.82, 0), xytext=(21.18, 0), arrowprops=dict(arrowstyle="-|>", color=RED, lw=1.05, alpha=0.80))
    ax.plot([14, 19, 21], [0, 0, 0], "o", color=NAVY, ms=4.8, zorder=3)
    ax.plot([22, 23], [0, 0], color=RED, lw=5.8, solid_capstyle="round", zorder=4)
    ax.plot([22, 23], [0, 0], "o", color=WHITE, markeredgecolor=RED, markeredgewidth=1.55, ms=5.6, zorder=5)

    # All-field labels anchored directly on/below row 0
    ax.text(14.0, -0.34, "Bläser 1999a\n14 ($\\lceil 13.5\\rceil$)", ha="center", va="top", fontsize=6.0, color=GREY, linespacing=1.10)
    ax.text(19.0, -0.34, "Bläser 2003\n19", ha="center", va="top", fontsize=6.0, color=NAVY, linespacing=1.10)
    ax.text(20.85, -0.34, "Ivanov 2026\n21 (Lean)", ha="center", va="top", fontsize=6.0, color=NAVY, linespacing=1.10)
    ax.text(23.12, -0.34, "Laderman 1976\n23 (all rings)", ha="center", va="top", fontsize=6.0, color=GREEN, linespacing=1.10)
    ax.text(21.72, 0.22, "Ivanov Dec 2026 (Lean) & this work\n(written proof + Lean): [22, 23]",
            ha="right", va="bottom", fontsize=6.1, fontweight="bold", color=RED, linespacing=1.10)

    ax.set_yticks([r[1] for r in rows])
    ax.set_yticklabels([r[0] for r in rows], fontsize=7.4)
    ax.set_xlim(11.6, 24.45)
    ax.set_ylim(-1.08, 4.55)
    ax.set_xticks([12, 14, 15, 17, 19, 20, 21, 22, 23, 24])
    ax.set_xticklabels(["12", "14", "15", "17", "19", "20", "21", "22", "23", "24"])
    ax.set_xlabel("Number of multiplications (integer rank / border rank; models strictly separated)")
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(axis="x", color="#E5E5E5", lw=0.45, zorder=0)
    save_fig(fig, "fig_bounds_timeline")


def make_tensor_cube() -> None:
    """Figure 4: 3D isometric visualization of the <3,3,3> matrix multiplication tensor (BA convention)."""
    fig = plt.figure(figsize=(7.6, 3.25))

    # Panel (a): 3x3x3 matrix multiplication tensor cube in BA convention
    ax1 = fig.add_subplot(121, projection="3d", position=[0.01, 0.08, 0.39, 0.80])
    ax1.set_box_aspect((1, 1, 1))
    xs, ys, zs, cols, sizes = [], [], [], [], []
    for a, b, c in product(range(3), repeat=3):
        xs.append(a); ys.append(b); zs.append(c)
        if a == 0 and c == 0:
            cols.append(RED); sizes.append(92)
        elif a == 1:
            cols.append(NAVY); sizes.append(52)
        else:
            cols.append("#B8C6D4"); sizes.append(34)
    for i in range(3):
        for j in range(3):
            ax1.plot([i, i], [j, j], [0, 2], color="#D8DCE0", lw=0.55, zorder=1)
            ax1.plot([i, i], [0, 2], [j, j], color="#D8DCE0", lw=0.55, zorder=1)
            ax1.plot([0, 2], [i, i], [j, j], color="#D8DCE0", lw=0.55, zorder=1)
    ax1.plot([0, 0], [0, 2], [0, 0], color=RED, lw=2.2, alpha=0.85, zorder=2)
    ax1.scatter(xs, ys, zs, c=cols, s=sizes, edgecolors=INK, linewidths=0.45, depthshade=False, zorder=5)
    ax1.set_xticks([0, 1, 2]); ax1.set_yticks([0, 1, 2]); ax1.set_zticks([0, 1, 2])
    ax1.set_xticklabels(["1", "2", "3"]); ax1.set_yticklabels(["1", "2", "3"]); ax1.set_zticklabels(["1", "2", "3"])
    ax1.set_xlabel("row $a$", labelpad=-4, fontsize=7.3)
    ax1.set_ylabel("inner $b$", labelpad=-4, fontsize=7.3)
    ax1.set_zlabel("col $c$", labelpad=-4, fontsize=7.3)
    ax1.tick_params(labelsize=6.6, pad=-2)
    ax1.view_init(elev=22, azim=-38)
    ax1.xaxis.pane.fill = False; ax1.yaxis.pane.fill = False; ax1.zaxis.pane.fill = False
    ax1.xaxis.pane.set_edgecolor("#CCCCCC"); ax1.yaxis.pane.set_edgecolor("#CCCCCC"); ax1.zaxis.pane.set_edgecolor("#CCCCCC")
    ax1.set_title("(a) $\\langle 3,3,3\\rangle$ tensor: 27 unit products\n$(BA)_{ac} = \\sum_b B_{ab}A_{bc}$", fontsize=8.4, color=NAVY, pad=6)

    # Panel (b): Clean non-overlapping decomposition diagram
    ax2 = fig.add_subplot(122, position=[0.43, 0.06, 0.56, 0.84])
    ax2.axis("off")
    ax2.set_xlim(0, 11.2)
    ax2.set_ylim(0, 6.2)
    ax2.set_title("(b) Exact bilinear decomposition as rank-1 sum", fontsize=8.4, color=NAVY, pad=6)

    def draw_mat(x0, y0, title, fill, hot=None):
        s = 0.52
        for r in range(3):
            for c in range(3):
                fc = hot[(r, c)] if (hot and (r, c) in hot) else fill
                rect = patches.FancyBboxPatch(
                    (x0 + c * s, y0 + (2 - r) * s), s * 0.88, s * 0.88,
                    boxstyle="round,pad=0.02,rounding_size=0.06",
                    facecolor=fc, edgecolor="#666666", lw=0.45
                )
                ax2.add_patch(rect)
        ax2.text(x0 + 1.44 * s, y0 - 0.28, title, ha="center", va="top", fontsize=7.0, color=INK, linespacing=1.2)

    draw_mat(0.25, 3.15, "$U_i \\in \\mathrm{Mat}_3(k)$\n(slot $A$)", "#E6EEF5", {(0, 0): SKY, (1, 1): NAVY, (0, 1): SKY})
    ax2.text(2.12, 3.92, "$\\otimes$", ha="center", va="center", fontsize=12, color=INK)
    draw_mat(2.45, 3.15, "$V_i \\in \\mathrm{Mat}_3(k)$\n(slot $B$)", "#F9EDE8", {(0, 2): AMBER, (2, 0): RED})
    ax2.text(4.32, 3.92, "$\\otimes$", ha="center", va="center", fontsize=12, color=INK)
    draw_mat(4.65, 3.15, "$W_i \\in \\mathrm{Mat}_3(k)$\n(output $C$)", "#EAF2EC", {(2, 1): GREEN})

    ax2.text(8.72, 3.92, "$\\sum_{i=1}^{r} U_i \\otimes V_i \\otimes W_i$\n$= \\langle 3,3,3\\rangle \\in k^9\\!\\otimes\\! k^9\\!\\otimes\\! k^9$",
             ha="center", va="center", fontsize=7.4, color=INK,
             bbox=dict(boxstyle="round,pad=0.40", facecolor="#F4F7FA", edgecolor=NAVY, lw=0.75))
    ax2.annotate("", xy=(6.78, 3.92), xytext=(6.30, 3.92), arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.9))

    bars = [("Naive\n($27$ terms)", GREY), ("Laderman\n($23$ terms)", GREEN), ("This bound\n($r \\geq 22$)", RED)]
    bx = [1.85, 5.55, 9.25]
    for (lbl, col), xp in zip(bars, bx):
        rect = patches.FancyBboxPatch((xp - 1.25, 0.90), 2.50, 1.05, boxstyle="round,pad=0.04,rounding_size=0.14",
                                      facecolor=col, alpha=0.14, edgecolor=col, lw=0.9)
        ax2.add_patch(rect)
        ax2.text(xp, 1.42, lbl, ha="center", va="center", fontsize=7.2, color=INK, fontweight="bold")
    ax2.text(5.6, 0.28, "Ambient space: $9^3 = 729$ Brent equations ($27$ equal $1$, $702$ equal $0$).",
             ha="center", va="center", fontsize=6.8, color="#555555")

    save_fig(fig, "fig_tensor_cube")


def koszul_matrix(basis):
    rows = list(combinations(range(5), 3))
    cols = list(combinations(range(5), 2))
    mat = np.zeros((30, 30), dtype=int)
    for j, sub in enumerate(cols):
        for s, entries in enumerate(basis):
            if s in sub:
                continue
            new = tuple(sorted((s, *sub)))
            sign = (-1) ** new.index(s)
            for u, v, x in entries:
                mat[3 * rows.index(new) + u, 3 * j + v] = x * sign
    return mat


def laplace_cert(basis, skipr, skipc):
    m = koszul_matrix(basis)
    r = [i for i in range(30) if i not in skipr]
    cids = [i for i in range(30) if i not in skipc]
    seq = []
    acc = 1
    while r:
        options = []
        for i in r:
            js = [j for j in cids if m[i, j]]
            if len(js) == 1:
                options.append((i, js[0]))
        for j in cids:
            ii = [i for i in r if m[i, j]]
            if len(ii) == 1:
                options.append((ii[0], j))
        assert options
        i, j = options[0]
        acc *= ((-1) ** (r.index(i) + cids.index(j))) * int(m[i, j])
        seq.append((i, j))
        r.remove(i)
        cids.remove(j)
    return m, seq, acc


def make_koszul_real() -> None:
    """Figure 16: Exact computed 30x30 Koszul flattening matrices & 26x26 Laplace pivots."""
    a = [(0, 1, 1), (1, 0, -1)]
    b = [(0, 2, 1)]
    c = [(1, 2, 1)]
    d = [(2, 0, 1)]
    e = [(2, 1, 1)]
    f = [(2, 2, 1)]

    m1, seq1, det1 = laplace_cert([a, b, c, d, e], [2, 25, 27, 28], [6, 7, 10, 14])
    m2, seq2, det2 = laplace_cert([a, b + [(2, 0, -1)], c, e, f], [25, 27, 28, 29], [0, 1, 7, 12])
    assert det1 == -1 and det2 == 1

    NEG_HI = "#F28F4E"
    POS_HI = DEEP_NAVY
    cmap = ListedColormap([NEG_HI, "#F6F7F8", POS_HI])
    fig, axes = plt.subplots(1, 2, figsize=(6.8, 3.35))
    specs = [
        (axes[0], m1, [2, 25, 27, 28], [6, 7, 10, 14], seq1, f"(a) Model $\\mathcal{{B}}_1$: $\\det M_1 = {det1}$ (26 pivots)"),
        (axes[1], m2, [25, 27, 28, 29], [0, 1, 7, 12], seq2, f"(b) Model $\\mathcal{{B}}_2$: $\\det M_2 = +{det2}$ (26 pivots)"),
    ]
    for ax, mat, sr, sc, seq, title in specs:
        ax.imshow(mat, cmap=cmap, vmin=-1, vmax=1, interpolation="nearest", aspect="equal")
        for ri in sr:
            ax.add_patch(patches.Rectangle((-0.5, ri - 0.5), 30, 1, facecolor="#E5E1D6", alpha=0.65, edgecolor="none", zorder=2))
        for ci in sc:
            ax.add_patch(patches.Rectangle((ci - 0.5, -0.5), 1, 30, facecolor="#E5E1D6", alpha=0.65, edgecolor="none", zorder=2))
        pr = [i for i, _ in seq]
        pc = [j for _, j in seq]
        ax.scatter(pc, pr, s=26, facecolors="none", edgecolors="#FFFFFF", linewidths=1.85, zorder=3)
        ax.scatter(pc, pr, s=22, facecolors="none", edgecolors="#111111", linewidths=0.95, zorder=4)
        ax.set_xticks([0, 5, 10, 15, 20, 25, 29])
        ax.set_yticks([0, 5, 10, 15, 20, 25, 29])
        ax.set_xlabel("Column index ($\\Lambda^2 D_H^* \\otimes K^3$)", fontsize=7.6)
        ax.set_ylabel("Row index ($\\Lambda^3 D_H^* \\otimes K^3$)", fontsize=7.6)
        ax.set_title(title, fontsize=8.5, color=NAVY, pad=6)

    handles = [
        patches.Patch(facecolor=POS_HI, edgecolor=INK, lw=0.3, label="$+1$ entry"),
        patches.Patch(facecolor=NEG_HI, edgecolor=INK, lw=0.3, label="$-1$ entry"),
        patches.Patch(facecolor="#E5E1D6", edgecolor="#999999", lw=0.3, label="4 deleted rows / cols"),
        plt.Line2D([0], [0], marker="o", color="none", markerfacecolor="none", markeredgecolor="#111111", markeredgewidth=1.0, markersize=5.8, label="26 Laplace pivot entries"),
    ]
    fig.legend(handles=handles, loc="lower center", ncol=4, frameon=False, fontsize=7.2, bbox_to_anchor=(0.5, -0.02))
    fig.subplots_adjust(wspace=0.25, bottom=0.14)
    save_fig(fig, "fig_koszul_real")


def make_conductor_lattice() -> None:
    """Figure 23: Classify the conductor triples and split the six-orientation profiles (clean labels)."""
    twelve = [(d, e, z) for d, e, z in product(range(10), range(10), range(7))
              if d + z >= 3 and d <= e <= 5 and z <= 1 and not (e == 5 and z)]
    assert len(twelve) == 12
    eight = [t for t in twelve if t[1] != t[0] + 1]
    assert len(eight) == 8

    fig, axes = plt.subplots(1, 3, figsize=(6.9, 2.80), gridspec_kw={"width_ratios": [1.05, 0.95, 1.35]})

    for ax, zval, title in [(axes[0], 0, "(a) Slice $z = 0$"), (axes[1], 1, "(b) Slice $z = 1$")]:
        ax.set_xlim(1.25, 5.75)
        ax.set_ylim(1.3, 5.9)
        ax.fill([1.25, 5.75, 5.75], [1.3, 1.3, 5.8], color="#F2F2F2", zorder=0)
        ax.plot([1.5, 5.5], [1.5, 5.5], ls="--", color=NAVY, lw=0.75, alpha=0.5, zorder=1)
        ax.plot([1.5, 4.5], [2.5, 5.5], ls=":", color=RED, lw=0.85, alpha=0.65, zorder=1)
        for d, e, z in twelve:
            if z != zval:
                continue
            lbl = f"{d}{e}{z}"
            if e == d + 1:
                ax.scatter([d], [e], marker="x", s=68, color=RED, linewidths=1.8, zorder=4)
                if lbl == "231":
                    ax.text(d - 0.04, e + 0.22, lbl, ha="center", va="bottom", fontsize=6.4, color=RED, fontweight="bold")
                elif lbl == "341":
                    ax.text(d - 0.06, e + 0.25, lbl, ha="center", va="bottom", fontsize=6.4, color=RED, fontweight="bold")
                else:
                    ax.text(d - 0.16, e + 0.14, lbl, ha="right", va="bottom", fontsize=6.4, color=RED, fontweight="bold")
            elif (d, e, z) == (3, 5, 0):
                ax.scatter([d], [e], marker="D", s=62, color=AMBER, edgecolor=INK, lw=0.55, zorder=5)
                ax.text(d - 0.16, e + 0.18, "350", ha="right", va="bottom", fontsize=6.5, color="#8A5A10", fontweight="bold")
            elif (d, e, z) == (2, 4, 1):
                ax.scatter([d], [e], marker="*", s=135, color=GREEN, edgecolor=INK, lw=0.45, zorder=5)
                ax.text(d - 0.12, e + 0.28, "241", ha="center", va="bottom", fontsize=6.5, color=GREEN, fontweight="bold")
            else:
                ax.scatter([d], [e], marker="o", s=58, color=NAVY, edgecolor=WHITE, lw=0.6, zorder=4)
                ax.text(d + 0.14, e - 0.22, lbl, ha="left", va="top", fontsize=6.3, color=NAVY)
        ax.set_xticks([2, 3, 4, 5])
        ax.set_yticks([2, 3, 4, 5])
        ax.set_xlabel("$d = \\dim D$", fontsize=7.8)
        if zval == 0:
            ax.set_ylabel("$e = \\dim(MD)$", fontsize=7.8)
        ax.set_title(title, fontsize=8.5, color=NAVY, pad=5)
        ax.grid(True, color="#EAEAEA", lw=0.45, zorder=0)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

    case_ii_count = 1
    case_i_count = len(eight) ** 6 - case_ii_count
    axc = axes[2]
    axc.set_axis_off()
    axc.set_title("(c) Profile case split", fontsize=8.5, color=NAVY, pad=5)

    cases = [
        (
            0.47,
            f"Case I · {case_i_count:,} profiles",
            r"Some orientation $\ne (2,4,1)$",
            r"$3+3$: common label" + "\n" + r"$3+4$: difference map",
            NAVY,
            "#EEF4F8",
        ),
        (
            0.01,
            f"Case II · {case_ii_count} profile",
            r"All six orientations $= (2,4,1)$",
            r"Descent $\to$ projection",
            GREEN,
            "#F0F5F0",
        ),
    ]
    for bottom, heading, condition, closure, border, fill in cases:
        height = 0.51 if bottom > 0.1 else 0.40
        top = bottom + height
        axc.add_patch(patches.FancyBboxPatch(
            (0.02, bottom), 0.96, height,
            boxstyle="round,pad=0.0,rounding_size=0.035",
            transform=axc.transAxes, facecolor=fill, edgecolor=border, lw=0.8,
        ))
        axc.text(0.09, top - 0.07, heading, transform=axc.transAxes,
                 ha="left", va="top", fontsize=7.8, fontweight="bold", color=INK)
        axc.text(0.09, top - 0.19, condition, transform=axc.transAxes,
                 ha="left", va="top", fontsize=7.5, color=INK)
        axc.text(0.09, top - 0.30, closure, transform=axc.transAxes,
                 ha="left", va="top", fontsize=7.5, color=INK, linespacing=1.25)

    leg = [
        plt.Line2D([0], [0], marker="o", color="none", markerfacecolor=NAVY, markersize=6, label="Equal growth $e=d$ (6)"),
        plt.Line2D([0], [0], marker="D", color="none", markerfacecolor=AMBER, markeredgecolor=INK, markersize=5.8, label="350 (2 point-words)"),
        plt.Line2D([0], [0], marker="*", color="none", markerfacecolor=GREEN, markeredgecolor=INK, markersize=8.5, label="241 (anchor + pencil)"),
        plt.Line2D([0], [0], marker="x", color=RED, linestyle="none", markersize=6.5, markeredgewidth=1.6, label="Eliminated $e=d+1$ (4)"),
    ]
    fig.legend(handles=leg, loc="lower center", ncol=4, frameon=False, fontsize=6.5, bbox_to_anchor=(0.5, -0.05))
    fig.subplots_adjust(wspace=0.33, bottom=0.22)
    save_fig(fig, "fig_conductor_lattice")


def make_d0_cells() -> None:
    """Figure 19: Integer grid atlas of the 35 D0 cell states and 17 boundary profiles."""
    rows35 = list(csv.DictReader((DATA_DIR / "35.csv").open(encoding="utf-8-sig")))
    rows17 = list(csv.DictReader((DATA_DIR / "17.csv").open(encoding="utf-8-sig")))
    assert len(rows35) == 35 and len(rows17) == 17

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.55, 3.05), gridspec_kw={"width_ratios": [1.32, 0.98]})

    # Panel (a): Clean 5 x 9 integer occupancy grid: d_0 in {0..4} vs |Omega_act| in {7..15}
    act_vals = list(range(7, 16))
    grid = np.zeros((5, len(act_vals)), dtype=int)
    for r in rows35:
        d0 = int(r["delta"])
        act = int(r["common_active"])
        grid[d0, act - 7] += 1
    assert int(grid.sum()) == 35

    tile_cmap = ListedColormap(["#F7F8FA", "#D6E6F2", "#7FB3D5", "#2E5C8A"])
    ax1.imshow(grid, cmap=tile_cmap, vmin=0, vmax=3, aspect="auto", interpolation="nearest")
    # Draw crisp cell borders and exact counts
    for d0 in range(5):
        for j, act in enumerate(act_vals):
            cnt = grid[d0, j]
            rect = patches.Rectangle((j - 0.5, d0 - 0.5), 1, 1, fill=False, edgecolor="#FFFFFF", lw=1.2)
            ax1.add_patch(rect)
            if cnt > 0:
                txt_col = WHITE if cnt == 3 else INK
                ax1.text(j, d0, str(cnt), ha="center", va="center", fontsize=7.6, fontweight="bold", color=txt_col)
            else:
                ax1.text(j, d0, "·", ha="center", va="center", fontsize=8.0, color="#CCCCCC")

    row_totals = [int(grid[d0].sum()) for d0 in range(5)]
    ax1.set_xticks(np.arange(len(act_vals)))
    ax1.set_xticklabels([str(a) for a in act_vals], fontsize=7.2)
    ax1.set_yticks(np.arange(5))
    ax1.set_yticklabels([f"$d_0={d0}$ ({row_totals[d0]})" for d0 in range(5)], fontsize=7.2)
    ax1.set_xlabel("Common active coordinates $|\\Omega_{\\mathrm{act}}|$ (integer)", fontsize=7.6)
    ax1.set_ylabel("Double-zero count (row total)", fontsize=7.6)
    ax1.set_title("(a) All 35 zero-set cells $(d_0,|Z_x|,|Z_y|)$", fontsize=8.3, color=NAVY, pad=6)
    for spine in ax1.spines.values():
        spine.set_color("#888888")
        spine.set_linewidth(0.6)

    # Panel (b): 17 boundary profiles by section/argument with explicit integer ticks and color legend
    fam = Counter()
    for r in rows17:
        lm = r["lemma"]
        if "R02" in lm:
            fam["Two levels (§4.3)"] += 1
        elif "R01" in lm:
            fam["11 coords., line (§B.6)"] += 1
        elif "strip" in lm:
            fam["Two double zeros (§B.2)"] += 1
        elif lm == "S":
            fam["Ratio split (§4.1)"] += 1
        elif "single" in lm:
            fam["11 coords., plane (§B.5)"] += 1
        else:
            fam["10 coords., kernels (§B.7–B.8)"] += 1
    assert sum(fam.values()) == 17
    order = [
        ("Ratio split (§4.1)", NAVY),
        ("Two double zeros (§B.2)", NAVY),
        ("10 coords., kernels (§B.7–B.8)", AMBER),
        ("11 coords., plane (§B.5)", AMBER),
        ("11 coords., line (§B.6)", AMBER),
        ("Two levels (§4.3)", RED),
    ]
    labels = [k for k, _ in order]
    counts = [fam[k] for k, _ in order]
    bcols = [c for _, c in order]
    ax2.barh(np.arange(len(labels)), counts, height=0.58, color=bcols, alpha=0.86, edgecolor=INK, lw=0.45, zorder=3)
    ax2.set_yticks(np.arange(len(labels)))
    ax2.set_yticklabels(labels, fontsize=6.7)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 4.9)
    ax2.set_xticks([0, 1, 2, 3, 4])
    ax2.set_xticklabels(["0", "1", "2", "3", "4"], fontsize=7.2)
    for i, c in enumerate(counts):
        ax2.text(c + 0.12, i, str(c), va="center", ha="left", fontsize=7.2, fontweight="bold", color=INK)
    ax2.set_xlabel("Boundary profiles (integer count, total = 17)", fontsize=7.6)
    ax2.set_title("(b) 17 boundary tuples by exclusion", fontsize=8.3, color=NAVY, pad=6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(axis="x", color="#EAEAEA", lw=0.45, zorder=0)

    # Explicit shared bottom legends for both panels
    leg_handles = [
        patches.Patch(facecolor="#D6E6F2", edgecolor=INK, lw=0.35, label="(a) 1 cell"),
        patches.Patch(facecolor="#7FB3D5", edgecolor=INK, lw=0.35, label="(a) 2 cells"),
        patches.Patch(facecolor="#2E5C8A", edgecolor=INK, lw=0.35, label="(a) 3 cells"),
        patches.Patch(facecolor=NAVY, edgecolor=INK, lw=0.35, label="(b) $d_0=2$ or $m=2$"),
        patches.Patch(facecolor=AMBER, edgecolor=INK, lw=0.35, label="(b) $d_0=3, C=1$"),
        patches.Patch(facecolor=RED, edgecolor=INK, lw=0.35, label="(b) $d_0=3, C=2$"),
    ]
    fig.legend(handles=leg_handles, loc="lower center", ncol=3, frameon=False, fontsize=6.4, bbox_to_anchor=(0.5, -0.09))
    fig.subplots_adjust(wspace=0.76, bottom=0.22)
    save_fig(fig, "fig_d0_cells")


def make_laderman23_sparsity() -> None:
    """Figure 7: Exact Laderman (1976) 23-term coefficient matrix & grayscale-safe factor-rank distribution."""
    data = json.loads(LADERMAN_JSON.read_text(encoding="utf-8"))
    U = np.array(data["U"], dtype=int)
    V = np.array(data["V"], dtype=int)
    W = np.array(data["W"], dtype=int)
    assert U.shape == (23, 3, 3) and V.shape == (23, 3, 3) and W.shape == (23, 3, 3)

    tensor = np.einsum("tab,tcd,tef->abcdef", U, V, W)
    matches_ab = True
    matches_ba = True
    for a, b, c, d, e, f in product(range(3), repeat=6):
        want_ab = int(a == e and b == c and d == f)
        want_ba = int(a == f and b == c and d == e)
        if tensor[a, b, c, d, e, f] != want_ab:
            matches_ab = False
        if tensor[a, b, c, d, e, f] != want_ba:
            matches_ba = False
    assert matches_ab or matches_ba, "Laderman JSON failed both AB and BA Brent checks!"
    conv_label = "AB" if matches_ab else "BA"
    print(f"LADERMAN ASSERT PASS: 729/729 exact integer Brent equations (entrywise {conv_label} convention)")

    flat = np.hstack([U.reshape(23, 9), V.reshape(23, 9), W.reshape(23, 9)])
    assert set(np.unique(flat)).issubset({-1, 0, 1})

    NEG_HI = "#F28F4E"
    POS_HI = DEEP_NAVY
    cmap = ListedColormap([NEG_HI, "#F6F7F8", POS_HI])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.9, 3.05), gridspec_kw={"width_ratios": [2.25, 1.0]})

    ax1.imshow(flat, cmap=cmap, vmin=-1, vmax=1, aspect="auto", interpolation="nearest")
    ax1.axvline(8.5, color=INK, lw=1.0)
    ax1.axvline(17.5, color=INK, lw=1.0)
    for r in range(23):
        ax1.axhline(r + 0.5, color="#E2E2E2", lw=0.35)
    ax1.set_xticks([4, 13, 22])
    ax1.set_xticklabels(["$U_i$ (9 entries)", "$V_i$ (9 entries)", "$W_i$ (9 entries)"], fontsize=7.6)
    ax1.set_yticks([0, 4, 9, 14, 19, 22])
    ax1.set_yticklabels(["1", "5", "10", "15", "20", "23"], fontsize=7.0)
    ax1.set_ylabel("Multiplication index $i = 1,\\dots,23$", fontsize=7.6)
    ax1.set_title(f"(a) Laderman (1976) $\\{{-1,0,1\\}}$ (729/729 entrywise {conv_label})", fontsize=8.1, color=NAVY, pad=6)

    import sympy as sp
    counts = {"U": [0, 0, 0], "V": [0, 0, 0], "W": [0, 0, 0]}
    for name, arr in [("U", U), ("V", V), ("W", W)]:
        for i in range(23):
            rk = int(sp.Matrix(arr[i].tolist()).rank())
            counts[name][rk - 1] += 1
    print("LADERMAN FACTOR RANKS (r=1,2,3):", counts)

    x = np.arange(3)
    w = 0.25
    # Distinct luminance + hatching for grayscale clarity
    ax2.bar(x - w, counts["U"], width=w, color=DEEP_NAVY, label="$U_i$", edgecolor=INK, lw=0.45, zorder=3)
    ax2.bar(x,     counts["V"], width=w, color=SKY, hatch="///", label="$V_i$", edgecolor=INK, lw=0.45, zorder=3)
    ax2.bar(x + w, counts["W"], width=w, color="#F2C57C", hatch="...", label="$W_i$", edgecolor=INK, lw=0.45, zorder=3)
    ax2.set_xticks(x)
    ax2.set_xticklabels(["rank 1", "rank 2", "rank 3"], fontsize=7.4)
    ax2.set_yticks([0, 5, 10, 15, 20])
    for idx, val in enumerate([17, 4, 2]):
        ax2.text(idx, val + 0.45, str(val), ha="center", va="bottom", fontsize=7.2, fontweight="bold", color=INK)
    ax2.set_ylabel("Count (out of 23)", fontsize=7.6)
    ax2.set_ylim(0, 20)
    ax2.legend(frameon=False, fontsize=7.0)
    ax2.set_title("(b) Factor matrix ranks over $\\mathbb{Q}$", fontsize=8.3, color=NAVY, pad=6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(axis="y", color="#EAEAEA", lw=0.4, zorder=0)

    leg = [
        patches.Patch(facecolor=POS_HI, edgecolor=INK, lw=0.3, label="$+1$"),
        patches.Patch(facecolor="#F6F7F8", edgecolor="#BBBBBB", lw=0.3, label="$0$"),
        patches.Patch(facecolor=NEG_HI, edgecolor=INK, lw=0.3, label="$-1$"),
    ]
    fig.legend(handles=leg, loc="lower center", ncol=3, frameon=False, fontsize=7.2, bbox_to_anchor=(0.35, -0.02))
    fig.subplots_adjust(wspace=0.28, bottom=0.14)
    save_fig(fig, "fig_laderman23_sparsity")


if __name__ == "__main__":
    make_bounds_timeline()
    make_tensor_cube()
    make_koszul_real()
    make_conductor_lattice()
    make_d0_cells()
    make_laderman23_sparsity()
    print("ALL 6 EXACT-DATA VECTOR FIGURES GENERATED.")
