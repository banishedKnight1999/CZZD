"""Plot the precision sweep and paired benchmark from measured CSVs.

Run with python3 generate_fig4.py [results directory].
The two input sets are separate experiments with different timing protocols.
"""
from __future__ import annotations

from pathlib import Path
import os, csv, sys
HERE = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/"results"
DEST=HERE/"results"/"figures"
DEST.mkdir(exist_ok=True,parents=True)
os.environ.setdefault("MPLCONFIGDIR", str(DEST/".cache"))
os.environ.setdefault("MPLBACKEND", "Agg")
os.environ.setdefault("XDG_CACHE_HOME", str(DEST/".cache"))

import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

mpl.rcParams["font.sans-serif"] = ["Arial", "Helvetica", "DejaVu Sans"]
mpl.rcParams["axes.unicode_minus"] = False
mpl.rcParams["mathtext.fontset"] = "stix"
mpl.rcParams["pdf.fonttype"] = 42
mpl.rcParams["ps.fonttype"] = 42

def save_all(fig: plt.Figure, stem: str) -> None:
    for ext in ("pdf", "png", "svg"):
        kw = {"dpi": 320} if ext == "png" else {}
        fig.savefig(DEST / f"{stem}.{ext}", bbox_inches="tight", pad_inches=0.08, **kw)
    plt.close(fig)
    print(f"Saved {stem}.pdf/.svg/.png")


# ============================================================================
# FIGURE 4: Compiler Benchmark (Arbitrary-Precision Scaling + vs L-BFGS-B)
# ============================================================================
def read_csv(rel):
    with (ROOT / rel).open(newline="",encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def draw_fig4():
    precision=read_csv("precision/summary.csv")
    paired=read_csv("benchmark/summary.csv")
    stats={row["metric"]:row for row in read_csv("benchmark_stats.csv")}
    haar=[r for r in precision if r["family"]=="Haar" and r["branch"]=="local"]
    near=sorted((r for r in precision if r["family"]=="near"),key=lambda r:int(r["p"]))
    assert len(haar)==81 and len(near)==6
    assert all(0<float(r["op"])<=float(r["b"])<float(r["envelope"]) for r in precision)
    assert sorted(int(r["id"]) for r in paired)==list(range(64))
    assert all(float(r["best_op"])<=2**-27 and int(r["successes"])>=1 for r in paired)
    p_haar=np.array(sorted({int(r["p"]) for r in haar}))
    groups=[[r for r in haar if int(r["p"])==p] for p in p_haar]
    assert all(sorted(int(r["target"]) for r in group)==[0,1,2] for group in groups)
    def sample(key):
        return np.array([[float(r[key]) for r in group] for group in groups])
    haar_error=sample("op")
    op_haar_min,op_haar_med,op_haar_max=np.percentile(haar_error,[0,50,100],axis=1)
    b_haar_med=np.median(sample("b"),axis=1)
    t_min,t_med,t_max=np.percentile(sample("wall_s"),[0,50,100],axis=1)
    p_near=np.array([int(r["p"]) for r in near])
    op_near=np.array([float(r["op"]) for r in near])
    eps=np.exp2(-p_haar.astype(float))
    envelope=0.294*eps

    fig = plt.figure(figsize=(13.8, 5.55), facecolor="white")
    gs = fig.add_gridspec(1, 2, width_ratios=[1.08, 1.0], wspace=0.23)

    # ---------------- Panel (a): Arbitrary-Precision Scaling ----------------
    ax1 = fig.add_subplot(gs[0, 0])

    f64_eps = 2.220446049250313e-16
    ax1.axhline(f64_eps, color="#64748B", lw=1.15, ls=":", zorder=2)
    ax1.axvspan(53, 258, color="#F1F5F9", alpha=0.65, zorder=0)
    ax1.text(
        103, f64_eps * 2.8,
        r"Binary64 machine epsilon ($\approx 2.2\times 10^{-16}$)",
        fontsize=7.7, color="#475569", ha="center", va="bottom",
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#CBD5E1", lw=0.7, alpha=0.94),
        zorder=10,
    )

    # Offset only the placement of glyphs. Every line uses all measured points.
    ax1.semilogy(p_haar, eps, ls="--", lw=1.2, color="#64748B", label="Target tolerance", zorder=3)
    ax1.semilogy(p_haar, envelope, ls="-", lw=1.65, color="#C65D17", label="Analytical worst-case bound", zorder=4)
    ax1.semilogy(
        p_haar, b_haar_med, ls="-.", lw=1.4, marker="s", markevery=[i for i,p in enumerate(p_haar) if p%20==0], ms=4.2, color="#1F4E79",
        label="Certified bound (Haar median)", zorder=5,
    )
    ax1.fill_between(p_haar, op_haar_min, op_haar_max, color="#1D7358", alpha=0.22, zorder=4)
    ax1.semilogy(
        p_haar, op_haar_med, ls="-", lw=1.65, marker="o", markevery=[i for i,p in enumerate(p_haar) if p%20!=0 and p not in p_near], ms=4.4, color="#1D7358",
        label="Haar-random SU(8), median", zorder=6,
    )
    ax1.semilogy(
        p_near, op_near, ls="-", lw=1.45, marker="^", ms=4.4, color="#5B4699",
        label="Near-degenerate target", zorder=6,
    )

    ax1.set_xlim(6, 258)
    ax1.set_ylim(1e-80, 1e-1)
    ax1.set_xticks([10,50,100,150,200,250])
    ax1.set_xlabel(r"Target precision order $p = \lceil \log_2(1/\varepsilon) \rceil$", fontsize=9.6, fontweight="bold", color="#0F172A")
    ax1.set_ylabel(r"Operator-norm error $\|W_p - U\|_{\mathrm{op}}$", fontsize=9.6, fontweight="bold", color="#0F172A")
    ax1.set_title("(a) Arbitrary-precision error scaling and runtime", fontsize=10.4, fontweight="bold", color="#0F172A", pad=9)
    ax1.grid(True, which="both", ls=":", lw=0.6, color="#CBD5E1", alpha=0.8)
    ax1.legend(loc="upper right", fontsize=8.0, framealpha=0.95, edgecolor="#CBD5E1")

    ax1_in = ax1.inset_axes([0.112, 0.09, 0.39, 0.29])
    p_rt=p_haar
    ax1_in.fill_between(p_rt, t_min, t_max, color="#1F4E79", alpha=0.18, label="Range")
    ax1_in.plot(p_rt, t_med, "-o", color="#1F4E79", lw=1.35, ms=2.6, label="Median")
    ax1_in.set_title("Local CZZD runtime (Haar)", fontsize=7.5, fontweight="bold", color="#1E293B", pad=3)
    ax1_in.set_xticks([10, 50, 100, 150, 200, 250])
    ax1_in.set_xlabel(r"Precision order $p$", fontsize=7.3, labelpad=1)
    ax1_in.set_ylabel("Time (s)", fontsize=7.3, labelpad=2)
    ax1_in.tick_params(labelsize=6.9)
    ax1_in.grid(True, ls=":", lw=0.5, color="#CBD5E1")
    ax1_in.legend(loc="upper left", fontsize=6.7, framealpha=0.9)

    # ---------------- Panel (b): Local CZZD vs Multi-Start L-BFGS-B ----------------
    ax2 = fig.add_subplot(gs[0, 1])

    def times(key):
        values=np.array([float(r[key]) for r in paired])
        assert np.isclose(float(stats[key]["median"]),np.median(values))
        return values
    r4_t=times("local_s")
    lb_first_t=times("first_success_s")
    lb_16_t=times("all16_s")
    local_med,first_med,all_med=map(np.median,(r4_t,lb_first_t,lb_16_t))
    starts=np.array([int(r["first_success_start"]) for r in paired])
    assert np.all((1<=starts) & (starts<=16))
    ks=np.arange(1,17)
    rates_k=np.array([100*np.mean(starts<=k) for k in ks])
    single_hit_rate=rates_k[0]
    assert all((r4_t>0) & (lb_first_t>0) & (lb_16_t>=lb_first_t))
    # Plot exact right-continuous empirical CDFs on their joint event grid.
    t_grid=np.unique(np.r_[0.048, r4_t,lb_first_t,lb_16_t,3.2])
    def cdf(t):
        return 100*np.searchsorted(np.sort(t),t_grid,side="right")/len(t)
    cdf_czzd,cdf_lb_first,cdf_lb_16=map(cdf,(r4_t,lb_first_t,lb_16_t))

    ax2.axhline(single_hit_rate, color="#DC2626", lw=1.35, ls="--", zorder=3)
    ax2.text(
        0.051, single_hit_rate + 2.1,
        f"First start only {single_hit_rate:.1f}%",
        fontsize=7.4, fontweight="bold", color="#B91C1C", ha="left", va="bottom",
        bbox=dict(boxstyle="round,pad=0.18", fc="#FEF2F2", ec="#FCA5A5", lw=0.75, alpha=0.96),
        zorder=10,
    )

    ax2.semilogx(
        t_grid, cdf_czzd, drawstyle="steps-post", lw=2.2, color="#1D7358",
        label="Local CZZD", zorder=6,
    )
    ax2.semilogx(
        t_grid, cdf_lb_first, drawstyle="steps-post", lw=1.7, color="#C65D17", ls="-.",
        label="Multi-start L-BFGS-B, first hit", zorder=5,
    )
    ax2.semilogx(
        t_grid, cdf_lb_16, drawstyle="steps-post", lw=1.7, color="#5B4699", ls="-",
        label="L-BFGS-B, all 16 starts", zorder=5,
    )

    ax2.scatter([local_med], [50.0], color="#1D7358", s=46, zorder=8)
    ax2.scatter([all_med], [50.0], color="#5B4699", s=46, marker="D", zorder=8)
    ax2.annotate(
        "",
        xy=(local_med, 50.0),
        xytext=(all_med, 50.0),
        arrowprops=dict(arrowstyle="<->", color="#165B45", lw=1.35),
        zorder=9,
    )
    ax2.scatter([first_med],[50.0],color="#C65D17",s=24,marker="o",zorder=11)
    ax2.text(
        0.921, 53.5,
        f"CZZD speedup (median times)\n{first_med/local_med:.2f}× first hit   |   {all_med/local_med:.2f}× all 16",
        fontsize=7.55, fontweight="bold", color="#165B45", ha="center", va="bottom",
        bbox=dict(boxstyle="round,pad=0.22", fc="#ECFDF5", ec="#6EE7B7", lw=0.85, alpha=0.95),
        zorder=10,
    )

    ax2.set_xlim(0.048, 3.2)
    ax2.set_ylim(0, 117)
    ax2.set_yticks([0, 20, 40, 60, 80, 100])
    ax2.set_xlabel("Compilation runtime per target (s, log scale)", fontsize=9.6, fontweight="bold", color="#0F172A")
    ax2.set_ylabel(r"Targets solved within $\|W-U\|_{\mathrm{op}} \leq 2^{-27}$ (%)", fontsize=9.5, fontweight="bold", color="#0F172A")
    ax2.set_title("(b) Local CZZD vs. multi-start L-BFGS-B", fontsize=10.4, fontweight="bold", color="#0F172A", pad=9)
    ax2.grid(True, which="both", ls=":", lw=0.6, color="#CBD5E1", alpha=0.8)
    ax2.legend(loc="upper left", fontsize=8.0, framealpha=0.96, edgecolor="#CBD5E1")

    ax2_in = ax2.inset_axes([0.529, 0.11, 0.322, 0.265])
    ax2_in.set_zorder(12)
    ax2_in.bar(ks, rates_k, color="#E2E8F0", edgecolor="#475569", lw=0.7, width=0.72)
    ax2_in.bar([1], [rates_k[0]], color="#FCA5A5", edgecolor="#B91C1C", lw=0.8, width=0.72)
    ax2_in.plot(ks, rates_k, "-o", color="#B8521E", lw=1.2, ms=2.8)
    ax2_in.axhline(100.0, color="#1D7358", lw=1.1, ls="--")
    ax2_in.set_ylim(0, 112)
    ax2_in.set_xticks([1, 4, 8, 12, 16])
    ax2_in.set_title("L-BFGS-B cumulative success", fontsize=7.3, fontweight="bold", color="#1E293B", pad=3)
    xl_obj = ax2_in.set_xlabel(r"Starts $k$ (including first)", fontsize=7.1, labelpad=1)
    xl_obj.set_bbox(dict(boxstyle="round,pad=0.06", fc="white", ec="none", alpha=0.94))
    ax2_in.set_ylabel("Success (%)", fontsize=7.2, labelpad=2,
                      bbox=dict(boxstyle="round,pad=0.10",fc="white",ec="none"))
    ax2_in.tick_params(labelsize=6.8)
    ax2_in.grid(True, axis="y", ls=":", lw=0.5, color="#CBD5E1")

    save_all(fig, "fig4_compiler_benchmark")


if __name__=="__main__":
    draw_fig4()
