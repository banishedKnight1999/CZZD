"""Fidelity thresholds, simulations and error sources."""

import os

from common import RUNS

HERE = RUNS
os.environ.setdefault("MPLCONFIGDIR", str(HERE / ".cache"))
os.environ.setdefault("XDG_CACHE_HOME", str(HERE / ".cache"))
import matplotlib as mpl
import numpy as np
from bounds import threshold_percent

mpl.use("Agg")
import csv

from matplotlib import pyplot as plt
from matplotlib.patches import Patch

ROOT = RUNS / "noise"
mpl.rcParams.update(
    {
        "font.sans-serif": ["Arial", "Helvetica", "DejaVu Sans"],
        "mathtext.fontset": "stix",
        "axes.unicode_minus": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "font.size": 8.4,
        "text.color": "#161616",
        "axes.edgecolor": "#292929",
        "axes.linewidth": 0.68,
        "xtick.color": "#292929",
        "ytick.color": "#292929",
        "hatch.linewidth": 0.52,
        "legend.fancybox": False,
        "legend.edgecolor": "none",
        "legend.facecolor": "white",
        "legend.borderpad": 0.4,
        "legend.framealpha": 1.0,
    }
)
navy = "#111111"
slate = "#4a4a4a"
dark = "#244966"
teal = "#007C71"
orange = "#BA551B"
ink = "#161616"
W, H = 869.156, 379.026


def read(name):
    return list(csv.DictReader((ROOT / name).open()))


def graph():
    f = plt.figure(figsize=(W / 72, H / 72), facecolor="white")
    a, b, c = [
        f.add_axes([x / W, 1 - 337.699 / H, w / W, 277.2 / H])
        for x, w in [(37.56, 227.61), (324.15, 234.44), (617.58, 245.81)]
    ]
    for ax in [a, b, c]:
        ax.tick_params(labelsize=8.25, length=3.3, pad=3)
        ax.set_axisbelow(True)
        ax.grid(alpha=1, color="#D4D4D4", ls=":", lw=0.6, axis="y" if ax == c else "both")

    def labels(ax, top, btm, ylab, title):
        x = np.linspace(0, 1, 6)
        ax.set(xlim=(0, 1), xticks=x)
        ax.set_xlabel(btm, fontsize=9.35, weight="bold", color=navy)
        ax.set_ylabel(ylab, fontsize=9.25, weight="bold", color=navy, labelpad=4)
        ax2 = ax.secondary_xaxis("top", functions=(lambda v: 100 - v, lambda v: 100 - v))
        ax2.set_xticks(100 - x, labels=[f"{100 - v:.1f}" for v in x])
        ax2.set_xlabel(top, fontsize=8.6, color=slate, labelpad=3)
        ax2.tick_params(labelsize=8.1, labelcolor=slate, length=3)
        ax.text(
            0.5,
            1.183,
            title,
            fontsize=10.6,
            fontweight="bold",
            color=navy,
            ha="center",
            va="center",
            transform=ax.transAxes,
        )

    labels(
        a,
        r"Two-qubit gate fidelity $F_C$ (%)",
        r"Serial two-qubit infidelity $\bar r_C=1-F_C$ (%)",
        r"Parallel $ZZ$ layer infidelity $r_A=1-F_A$ (%)",
        "(a) Fidelity dominance region",
    )
    a.set(ylim=(0, 1), yticks=np.linspace(0, 1, 6))
    x = np.linspace(0, 1, 501)
    rc = 0.9 * x / 100
    # The threshold curves use r_K = r_1 = 1e-4.
    r_local = 1.0e-4

    # h is set to 1 for exact synthesis, for which the analytic comparison is defined.
    def threshold(m, dep):
        return np.maximum(0, threshold_percent(rc, m, dep, r_local))

    d19, d14, p14 = threshold(19, True), threshold(14, True), threshold(14, False)
    a.fill_between(x, 0, p14, color="#E2F2ED", lw=0, zorder=0)
    a.fill_between(x, p14, d14, color="#FADCC2", lw=0, zorder=0)
    a.fill_between(x, d14, d19, color="#E3EBF4", lw=0, zorder=0)
    for y, cl, style, width, txt in [
        (d19, dark, "-", 1.45, "19-CNOT Block-ZXZ, depolarizing"),
        (d14, orange, (0, (5.5, 2.5)), 1.1, "14-CZ bound, depolarizing"),
        (p14, teal, (0, (4.5, 2, 1, 2)), 1.15, "14-CZ bound, worst-case Pauli"),
        (x, "#646464", (0, (1, 1.7)), 1.0, r"Equal error rate $r_A=\bar r_C$"),
    ]:
        a.plot(x, y, ls=style, lw=width, c=cl, label=txt)
    for u, v, rot, text, color in [
        (0.28, 0.70, 70, "2.375", dark),
        (0.42, 0.79, 63, "1.750", orange),
        (0.53, 0.80, 59, "1.556", teal),
        (0.55, 0.51, 49, "1.0", ink),
    ]:
        a.text(
            u,
            v,
            r"$\kappa=" + text + "$",
            ha="center",
            va="center",
            rotation=rot,
            color=color,
            fontsize=8.3,
            bbox=dict(fc="white", ec="none", alpha=0.94, pad=0.2),
        )
    a.text(
        0.76,
        0.44,
        "CZZD dominance\n" + r"$F_->\overline{F}_m$",
        color=ink,
        weight="normal",
        ha="center",
        va="center",
        fontsize=8,
    )
    a.legend(
        loc="lower right",
        fontsize=7.1,
        framealpha=1,
        labelspacing=0.35,
        handlelength=3.35,
        handletextpad=0.60,
    )
    labels(
        b,
        r"Two-qubit baseline fidelity $1-p_2$ (%)",
        r"Two-qubit baseline error $p_2$ (%)",
        "Average state fidelity (%)",
        "(b) Dual-platform fidelity scaling",
    )
    b.set(ylim=(69.5, 100.6), yticks=np.arange(70, 101, 5))
    curves = read("three/curves.csv")
    cold = read("neutral/curves.csv")
    mids = {}
    for scheme, name, cl, acl, m1, m2 in [
        ("czzd", "CZZD", dark, teal, "o", "^"),
        ("zxz", "Block-ZXZ", orange, "#615B56", "s", "D"),
    ]:
        for platform, source in [("ion", curves), ("atom", cold)]:
            vec = sorted(
                (r for r in source if r["scheme"] == scheme and float(r["p2"]) > 0),
                key=lambda r: float(r["p2"]),
            )
            X, Y, L, U = np.asarray(
                [[100 * float(r[k]) for r in vec] for k in ["p2", "avg", "lo95", "hi95"]]
            )
            assert len(X) == 22
            mids[(platform, scheme)] = Y[np.argmax(np.isclose(X, 0.5))]
            ision = platform == "ion"
            b.fill_between(X, L, U, alpha=0.26, color=cl if ision else acl, lw=0)
            if ision:
                b.plot(
                    X,
                    Y,
                    color=cl,
                    ls="-",
                    marker=m1,
                    markevery=[0, 3, 5, 8, 11, 14, 17, 21],
                    ms=3.95,
                    lw=1.38,
                    mew=0.50,
                    label=f"{name}, trapped-ion",
                    zorder=6,
                )
            else:
                # Serial ion and atom fidelities nearly coincide. Interleave markers.
                b.plot(
                    X,
                    Y,
                    ls=(0, (3.35, 2.75)),
                    lw=1.20,
                    marker=m2,
                    color=acl,
                    mfc="white",
                    ms=4.10,
                    mec=acl,
                    mew=0.94,
                    markevery=[1, 4, 6, 9, 12, 15, 18, 20]
                    if scheme == "zxz"
                    else [0, 3, 5, 8, 11, 14, 17, 21],
                    label=f"{name}, neutral-atom",
                    zorder=7,
                )

    def pct(key):
        return 100 * (1 - (100 - mids[key, "czzd"]) / (100 - mids[key, "zxz"]))

    b.annotate(
        "",
        xy=(0.5, mids["ion", "czzd"]),
        xytext=(0.5, mids["ion", "zxz"]),
        arrowprops=dict(arrowstyle="<->", lw=1.0, color=dark, shrinkA=0, shrinkB=0),
        zorder=9,
    )
    b.annotate(
        "$p_2 = 0.5\\%$  ·  less infidelity\n"
        + f"Trapped-ion   {pct('ion'):.2f}%\nNeutral-atom {pct('atom'):.2f}%",
        xy=(0.5, 92.7),
        xytext=(0.565, 98.85),
        va="top",
        fontsize=7.4,
        weight="normal",
        color=ink,
        arrowprops=dict(arrowstyle="->", color=dark, connectionstyle="arc3,rad=.10", lw=0.95),
        zorder=12,
    )
    b.legend(
        loc="lower left",
        fontsize=7.1,
        labelspacing=0.35,
        framealpha=1,
        handletextpad=0.62,
        handlelength=3.2,
    )
    c.set_title(
        r"(c) Physical error breakdown at $p_2=0.5\%$",
        fontsize=10.6,
        weight="bold",
        color=navy,
        pad=22,
    )
    c.set(ylim=(0, 26.8), yticks=np.arange(0, 26, 5), xlim=(0, 245.81))
    c.set_xlabel(
        "Compilation scheme & entangling steps", fontsize=9.3, weight="bold", color=navy, labelpad=4
    )
    c.set_ylabel(r"Circuit infidelity $1-F_{\rm av}$ (%)", fontsize=9.25, weight="bold", color=navy)
    c.axvline(122.7, ls="--", c="#999999", lw=0.65)
    xs = [23.66, 58.78, 93.90, 151.54, 186.65, 221.77]
    c.set_xticks(xs, labels=["QSD\n20", "ZXZ\n19", "CZZD\n8"] * 2)
    for j, t in enumerate(c.get_xticklabels()):
        t.set(fontweight="bold", fontsize=8.15, color=dark if j % 3 == 2 else navy)
    for xx, txt in [
        (59, "Trapped-ion\nmulti-tone Raman"),
        (187, "Neutral-atom\nwith control errors"),
    ]:
        c.text(xx, 21.53, txt, ha="center", va="center", fontsize=7.85, weight="bold", color=ink)
    data = {r["scheme"]: r for r in read("three/ion_breakdown/summary.csv")}
    atoms = {r["scheme"]: r for r in read("neutral/breakdown.csv")}
    for key in ("czzd", "zxz"):
        assert abs(1 - mids["atom", key] / 100 - float(atoms[key]["base"])) < 1e-11
        assert abs(1 - mids["ion", key] / 100 - float(data[key]["vsz"])) < 1e-11
    colors = [dark, "#65B6A7", "#F8DBB9"]
    hatches = [None, None, "///"]
    for j, x in enumerate(xs):
        k = ["qsd", "zxz", "czzd"][j % 3]
        if j < 3:
            r = data[k]
            heights = [100 * float(r[y]) for y in ("phase", "scattering")]
            interval = [100 * float(r[y]) for y in ("vsz_lo95", "vsz_hi95")]
            assert abs(sum(heights) - 100 * float(r["vsz"])) < 1e-8
        else:
            r = atoms[k]
            heights = [100 * float(r[y]) for y in ("phase", "decay", "local")]
            if k != "czzd":
                heights.append(100 * float(r["shuttle"]))
            interval = [100 * float(r[y]) for y in ("with_local_lo95", "with_local_hi95")]
            assert abs(sum(heights[:3]) - 100 * float(r["with_local"])) < 1e-9
            assert abs(sum(heights) - 100 * float(r["with_move"])) < 1e-9
        total = 0.0
        for h, col, hatch in zip(heights, colors, hatches):
            c.bar(
                x,
                h,
                width=24.43,
                bottom=total,
                color=col,
                edgecolor=ink,
                hatch=hatch,
                linewidth=0.65,
                zorder=3,
            )
            total += h
        c.errorbar(
            x,
            total,
            yerr=[[total - min(interval)], [max(interval) - total]],
            capsize=3,
            lw=0.95,
            capthick=0.85,
            c=navy,
            zorder=5,
        )
        label = f"{total:.1f}%"
        offset = 0.42
        if len(heights) > 3:
            c.bar(
                x,
                heights[-1],
                width=24.43,
                bottom=total,
                color="white",
                hatch="xxxxxx",
                edgecolor=ink,
                linewidth=0.55,
                zorder=4,
            )
            label += f"\n+{heights[-1]:.2f} pp"
            offset += heights[-1]
        if j == 2:
            label += f"\n−{pct('ion'):.0f}%"
        if j == 5:
            gain = 100 * (
                1 - float(atoms["czzd"]["with_local"]) / float(atoms["zxz"]["with_local"])
            )
            label += f"\n−{gain:.0f}%"
            offset += 0.32
        c.text(
            x,
            total + offset,
            label,
            fontsize=7.55,
            ha="center",
            va="bottom",
            weight="bold" if k == "czzd" else "normal",
            color=dark if k == "czzd" else ink,
        )
    handles = [
        Patch(facecolor=co, ec=ink, lw=0.6, hatch=h, label=te)
        for co, h, te in zip(
            colors,
            hatches,
            ["Phase / pure dephasing", "Raman scattering / atom decay", "Local 1Q & echo pulses"],
        )
    ]
    handles.append(
        Patch(fc="white", ec=ink, lw=0.55, hatch="xxxxxx", label="AOD tweezer shuttling")
    )
    c.legend(
        handles=handles,
        ncol=2,
        loc="upper center",
        fontsize=6.75,
        columnspacing=0.9,
        handlelength=1.65,
        handletextpad=0.45,
        labelspacing=0.38,
        framealpha=1,
    )
    for ext in ("pdf", "png", "svg"):
        f.savefig(
            HERE / ("fig5_hardware_fidelity." + ext), dpi=300, bbox_inches="tight", pad_inches=0.08
        )
    plt.close(f)


if __name__ == "__main__":
    graph()
