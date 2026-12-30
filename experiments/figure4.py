"""Compiler accuracy and running time."""

import csv
import os

from common import RUNS

ROOT = RUNS / "timing"
DEST = RUNS
os.environ.setdefault("MPLCONFIGDIR", str(DEST / ".cache"))
os.environ.setdefault("MPLBACKEND", "Agg")
os.environ.setdefault("XDG_CACHE_HOME", str(DEST / ".cache"))

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

mpl.rcParams["font.sans-serif"] = ["Arial", "Helvetica", "DejaVu Sans"]
mpl.rcParams["axes.unicode_minus"] = False
mpl.rcParams["mathtext.fontset"] = "stix"
mpl.rcParams["pdf.fonttype"] = 42
mpl.rcParams["ps.fonttype"] = 42
mpl.rcParams.update(
    {
        "text.color": "#161616",
        "axes.edgecolor": "#292929",
        "axes.linewidth": 0.68,
        "xtick.color": "#292929",
        "ytick.color": "#292929",
        "hatch.linewidth": 0.45,
        "axes.axisbelow": True,
        "legend.fancybox": False,
        "legend.borderpad": 0.4,
        "legend.handlelength": 3.1,
        "legend.handletextpad": 0.65,
        "legend.facecolor": "white",
        "legend.edgecolor": "none",
        "legend.framealpha": 1.0,
    }
)

BLUE = "#244966"
TEAL = "#007C71"
ORANGE = "#BA551B"


def save_all(fig: plt.Figure, stem: str) -> None:
    for ext in ("pdf", "png", "svg"):
        kw = {"dpi": 320} if ext == "png" else {}
        fig.savefig(DEST / f"{stem}.{ext}", bbox_inches="tight", pad_inches=0.08, **kw)
    plt.close(fig)
    print(f"Saved {stem}.pdf/.svg/.png")


def read_csv(rel):
    with (ROOT / rel).open(newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def draw_fig4():
    precision = read_csv("precision.csv")
    paired = read_csv("benchmark.csv")
    haar = [r for r in precision if r["family"] == "Haar"]
    near = sorted((r for r in precision if r["family"] == "near"), key=lambda r: int(r["p"]))
    assert len(haar) == 81 and len(near) == 6
    assert all(0 < float(r["op"]) <= float(r["b"]) < float(r["envelope"]) for r in precision)
    assert sorted(int(r["id"]) for r in paired) == list(range(64))
    assert all(float(r["best_op"]) <= 2**-27 and int(r["successes"]) >= 1 for r in paired)
    p_haar = np.array(sorted({int(r["p"]) for r in haar}))
    groups = [[r for r in haar if int(r["p"]) == p] for p in p_haar]
    assert all(sorted(int(r["target"]) for r in group) == [0, 1, 2] for group in groups)

    def sample(key):
        return np.array([[float(r[key]) for r in group] for group in groups])

    haar_error = sample("op")
    op_haar_min, op_haar_med, op_haar_max = np.percentile(haar_error, [0, 50, 100], axis=1)
    b_haar_med = np.median(sample("b"), axis=1)
    t_min, t_med, t_max = np.percentile(sample("wall_s"), [0, 50, 100], axis=1)
    p_near = np.array([int(r["p"]) for r in near])
    op_near = np.array([float(r["op"]) for r in near])
    eps = np.exp2(-p_haar.astype(float))
    envelope = 0.263 * eps

    fig = plt.figure(figsize=(13.8, 5.55), facecolor="white")
    gs = fig.add_gridspec(1, 2, width_ratios=[1.08, 1.0], wspace=0.23)

    ax1 = fig.add_subplot(gs[0, 0])

    f64_eps = 2.220446049250313e-16
    ax1.axhline(f64_eps, color="#666666", lw=0.9, ls=":", zorder=2)
    ax1.text(
        96,
        f64_eps * 4.5,
        r"Binary64 precision ($\approx 2.2\times 10^{-16}$)",
        fontsize=7.7,
        color="#262626",
        ha="center",
        va="bottom",
        bbox=dict(boxstyle="square,pad=0.1", fc="white", ec="none"),
        zorder=10,
    )

    ax1.semilogy(
        p_haar,
        eps,
        ls=(0, (5.5, 2.8)),
        lw=0.95,
        color="#222222",
        label="Target tolerance",
        zorder=3,
    )
    ax1.semilogy(
        p_haar,
        envelope,
        ls="-",
        lw=0.92,
        color="#777F88",
        label="Analytical worst-case bound",
        zorder=4,
    )
    ax1.semilogy(
        p_haar,
        b_haar_med,
        ls=(0, (4.5, 2, 1, 2)),
        lw=0.95,
        marker="s",
        markevery=[i for i, p in enumerate(p_haar) if p % 20 == 0],
        ms=4.0,
        color=TEAL,
        mfc="white",
        mew=0.85,
        label="Certified bound (Haar median)",
        zorder=7,
    )
    ax1.fill_between(p_haar, op_haar_min, op_haar_max, color="#B8CDDE", linewidth=0.0, zorder=4)
    ax1.semilogy(
        p_haar,
        op_haar_med,
        ls="-",
        lw=1.4,
        marker="o",
        markevery=[i for i, p in enumerate(p_haar) if p % 20 != 0 and p not in p_near],
        ms=4.3,
        color=BLUE,
        mew=0.5,
        label="Haar-random SU(8), median",
        zorder=6,
    )
    ax1.semilogy(
        p_near,
        op_near,
        ls=(0, (1, 1.5)),
        lw=0.95,
        marker="^",
        ms=5.2,
        color=ORANGE,
        mfc="white",
        mew=0.95,
        label="Target near the identity",
        zorder=8,
    )

    ax1.set_xlim(6, 258)
    ax1.set_ylim(1e-80, 1e-1)
    ax1.set_xticks([10, 50, 100, 150, 200, 250])
    ax1.set_xlabel(
        r"Target precision $p = \lceil \log_2(1/\varepsilon) \rceil$",
        fontsize=9.6,
        fontweight="bold",
        color="#111111",
    )
    ax1.set_ylabel(
        r"Operator-norm error $\|W_p - U\|_{\mathrm{op}}$",
        fontsize=9.6,
        fontweight="bold",
        color="#111111",
    )
    ax1.set_title(
        "(a) Error and compilation time", fontsize=10.4, fontweight="bold", color="#111111", pad=9
    )
    ax1.grid(True, which="both", ls=":", lw=0.6, color="#BFBFBF", alpha=0.8)
    ax1.legend(loc="upper right", fontsize=8.0, framealpha=1.0)

    ax1_in = ax1.inset_axes([0.112, 0.09, 0.39, 0.29])
    p_rt = p_haar
    ax1_in.fill_between(
        p_rt,
        1000 * t_min,
        1000 * t_max,
        facecolor="#E4EFF5",
        edgecolor="#96AEBD",
        hatch="////",
        linewidth=0.45,
        label="Range",
    )
    ax1_in.plot(p_rt, 1000 * t_med, "-o", color=BLUE, lw=1.2, ms=2.3, label="Median")
    ax1_in.set_title("CZZD runtime (Haar)", fontsize=7.5, fontweight="bold", color="#111111", pad=3)
    ax1_in.set_xticks([10, 50, 100, 150, 200, 250])
    ax1_in.set_xlabel(r"Precision $p$", fontsize=7.3, labelpad=1)
    ax1_in.set_ylabel("Time (ms)", fontsize=7.3, labelpad=2)
    ax1_in.tick_params(labelsize=6.9)
    ax1_in.grid(True, ls=":", lw=0.5, color="#BFBFBF")
    ax1_in.legend(loc="upper left", fontsize=6.7, framealpha=1.0, handlelength=2)

    ax2 = fig.add_subplot(gs[0, 1])

    def times(key):
        values = np.array([float(r[key]) for r in paired])
        return values

    det_t = times("compiler_s")
    lb_first_t = times("first_success_s")
    lb_16_t = times("all16_s")
    det_med, first_med, all_med = map(np.median, (det_t, lb_first_t, lb_16_t))
    starts = np.array([int(r["first_success_start"]) for r in paired])
    assert np.all((1 <= starts) & (starts <= 16))
    ks = np.arange(1, 17)
    rates_k = np.array([100 * np.mean(starts <= k) for k in ks])
    single_hit_rate = rates_k[0]
    assert all((det_t > 0) & (lb_first_t > 0) & (lb_16_t >= lb_first_t))
    # Plot exact right-continuous empirical CDFs on their joint event grid.
    x0 = min(0.012, det_t.min() * 0.65, lb_first_t.min() * 0.65)
    x1 = max(3.2, lb_16_t.max() * 1.12, det_t.max() * 1.12)
    t_grid = np.unique(np.r_[x0, det_t, lb_first_t, lb_16_t, x1])

    def cdf(t):
        return 100 * np.searchsorted(np.sort(t), t_grid, side="right") / len(t)

    cdf_czzd, cdf_lb_first, cdf_lb_16 = map(cdf, (det_t, lb_first_t, lb_16_t))

    ax2.axhline(single_hit_rate, xmax=0.53, color="#666666", lw=0.90, ls=(0, (2, 2)), zorder=3)
    ax2.text(
        det_med * 1.36,
        single_hit_rate - 5.0,
        f"First start {single_hit_rate:.1f}%",
        fontsize=7.4,
        fontweight="normal",
        color="#242424",
        ha="left",
        va="bottom",
        bbox=dict(boxstyle="square,pad=0.13", fc="white", ec="none"),
        zorder=10,
    )

    ax2.semilogx(
        t_grid,
        cdf_czzd,
        drawstyle="steps-post",
        lw=1.90,
        color=BLUE,
        label="Deterministic CZZD",
        zorder=6,
    )
    ax2.semilogx(
        t_grid,
        cdf_lb_first,
        drawstyle="steps-post",
        lw=1.4,
        color=ORANGE,
        ls=(0, (4.4, 1.8)),
        label="Multi-start L-BFGS-B, first hit",
        zorder=5,
    )
    ax2.semilogx(
        t_grid,
        cdf_lb_16,
        drawstyle="steps-post",
        lw=1.55,
        color=TEAL,
        ls=(0, (4, 1.4, 1, 1.4)),
        label="L-BFGS-B, all 16 starts",
        zorder=5,
    )

    ax2.scatter([det_med], [50.0], color=BLUE, edgecolor="white", linewidths=0.6, s=40, zorder=10)
    ax2.scatter(
        [all_med],
        [50.0],
        facecolor="white",
        edgecolor=TEAL,
        linewidths=1.1,
        s=32,
        marker="D",
        zorder=10,
    )
    ax2.annotate(
        "",
        xy=(det_med, 50.0),
        xytext=(all_med, 50.0),
        arrowprops=dict(arrowstyle="<->", color="#3A3A3A", lw=0.85, shrinkA=4, shrinkB=4),
        zorder=9,
    )
    ax2.scatter(
        [first_med],
        [50.0],
        facecolor="white",
        edgecolor=ORANGE,
        linewidths=1.1,
        s=26,
        marker="s",
        zorder=11,
    )
    ax2.text(
        np.sqrt(det_med * first_med),
        53.5,
        f"Ratio of median times\n{first_med / det_med:.2f}× first hit   |   {all_med / det_med:.2f}× all 16",
        fontsize=7.55,
        fontweight="normal",
        color="#141414",
        ha="center",
        va="bottom",
        bbox=dict(boxstyle="square,pad=0.12", fc="white", ec="none"),
        zorder=10,
    )

    ax2.set_xlim(x0, x1)
    ax2.set_ylim(0, 117)
    ax2.set_yticks([0, 20, 40, 60, 80, 100])
    ax2.set_xlabel(
        "Compilation runtime per target (s, log scale)",
        fontsize=9.6,
        fontweight="bold",
        color="#111111",
    )
    ax2.set_ylabel(
        r"Targets solved within $\|W-U\|_{\mathrm{op}} \leq 2^{-27}$ (%)",
        fontsize=9.5,
        fontweight="bold",
        color="#111111",
    )
    ax2.set_title(
        "(b) Deterministic CZZD vs. multi-start L-BFGS-B",
        fontsize=10.4,
        fontweight="bold",
        color="#111111",
        pad=9,
    )
    ax2.grid(True, which="both", ls=":", lw=0.6, color="#BFBFBF", alpha=0.8)
    from matplotlib.lines import Line2D

    lines, labels = ax2.get_legend_handles_labels()
    handles = []
    for line, marker, face in zip(lines, ["o", "s", "D"], [BLUE, "white", "white"]):
        handle = Line2D([], [])
        handle.update_from(line)
        handle.set_marker(marker)
        handle.set_markersize(4.3)
        handle.set_markerfacecolor(face)
        handle.set_markeredgewidth(0.9)
        handles.append(handle)
    ax2.legend(
        handles,
        labels,
        loc="upper left",
        bbox_to_anchor=(0.235, 0.996),
        fontsize=8.0,
        framealpha=1.0,
    )

    ax2_in = ax2.inset_axes([0.703, 0.11, 0.195, 0.232])
    ax2_in.set_zorder(12)
    ax2_in.bar(ks, rates_k, color="#F4D7BA", edgecolor="#B48C6D", lw=0.5, width=0.72)
    ax2_in.bar(
        [1], [rates_k[0]], color="white", edgecolor=ORANGE, hatch="////", lw=0.75, width=0.72
    )
    ax2_in.plot(ks, rates_k, "-o", color=ORANGE, lw=1.1, ms=2.6)
    ax2_in.axhline(100.0, color="#5D5D5D", lw=0.76, ls="--")
    ax2_in.set_ylim(0, 112)
    ax2_in.set_xticks([1, 4, 8, 12, 16])
    ax2_in.set_title("Cumulative success", fontsize=7.3, fontweight="bold", color="#111111", pad=3)
    xl_obj = ax2_in.set_xlabel(r"Starts $k$ (including first)", fontsize=7.1, labelpad=1)
    xl_obj.set_bbox(dict(boxstyle="round,pad=0.06", fc="white", ec="none", alpha=0.94))
    ax2_in.set_ylabel(
        "Success (%)",
        fontsize=7.2,
        labelpad=2,
        bbox=dict(boxstyle="round,pad=0.10", fc="white", ec="none"),
    )
    ax2_in.tick_params(labelsize=6.8)
    ax2_in.grid(True, axis="y", ls=":", lw=0.5, color="#BFBFBF")

    save_all(fig, "fig4_compiler_benchmark")


if __name__ == "__main__":
    draw_fig4()
