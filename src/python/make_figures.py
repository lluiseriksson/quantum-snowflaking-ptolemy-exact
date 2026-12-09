#!/usr/bin/env python3
"""Generate 3 publication-quality figures (300 DPI) for:
Exact Snowflaking Phase Transitions, Euler-Schoenberg Sphere Embeddability,
and Ptolemaic Geometry of Quantum State Spaces.
"""

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
})

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIG_DIR = os.path.join(REPO_ROOT, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))

    # Panel (a): Unified Phase Diagram p_*(FP^{d-1}, d_BW) = max(0, 1 - beta*(d-2)/2)
    ds = np.array([2, 3, 4, 5, 6])
    p_real = np.maximum(0.0, 1.0 - 0.5 * (ds - 2))
    p_comp = np.maximum(0.0, 1.0 - 1.0 * (ds - 2))
    p_quat = np.maximum(0.0, 1.0 - 2.0 * (ds - 2))
    p_mub = np.array([1.0 if d == 2 else 2.0 * math.log(d / (d - 1)) / math.log(math.sqrt(d) / (math.sqrt(d) - 1)) for d in ds])

    ax1.plot(ds, p_mub, "--", color="#888888", lw=1.6, marker="x", ms=6,
             label=r"Previous MUB upper bound $p_{\mathrm{MUB}}(d) \sim 2/\sqrt{d}$")
    ax1.plot(ds, p_real, "-o", color="#1b9e77", lw=2.2, ms=7,
             label=r"Real $\mathbb{R}P^{d-1}$ ($\beta=1$): $1, \frac{1}{2}, 0, 0, \dots$")
    ax1.plot(ds, p_comp, "-s", color="#d95f02", lw=2.2, ms=7,
             label=r"Complex $\mathbb{C}P^{d-1}$ & $\mathcal{D}_d(\mathbb{C})$ ($\beta=2$): $1, 0, 0, \dots$")
    ax1.plot(ds, p_quat, ":^", color="#7570b3", lw=2.0, ms=7,
             label=r"Quaternionic $\mathbb{H}P^{d-1}$ ($\beta=4$): $1, 0, 0, \dots$")

    ax1.annotate(r"Unique fractional critical" "\n" r"exponent $p_*(\mathbb{R}P^2)=\frac{1}{2}$",
                 xy=(3, 0.5), xytext=(3.45, 0.57),
                 arrowprops=dict(arrowstyle="->", color="#1b9e77", lw=1.3),
                 fontsize=8.5, color="#1b9e77", fontweight="bold")
    ax1.annotate(r"Total collapse at $d=3$" "\n" r"$p_*(\mathbb{C}P^2)=0$",
                 xy=(3, 0.0), xytext=(3.35, 0.16),
                 arrowprops=dict(arrowstyle="->", color="#d95f02", lw=1.3),
                 fontsize=8.5, color="#d95f02", fontweight="bold")

    ax1.set_xticks(ds)
    ax1.set_ylim(-0.08, 1.15)
    ax1.set_xlabel(r"Hilbert-space dimension $d$")
    ax1.set_ylabel(r"Exact Schoenberg exponent $p_*(\mathbb{F}P^{d-1}, d_{\mathrm{BW}})$")
    ax1.set_title(r"(a) Exact Snowflaking Phase Transition on $\mathbb{F}P^{d-1}$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): CP^2 Jacobi mode sign-flip k*(p) vs p (showing exponential escape to k->inf as p->0+)
    ps = np.array([0.95, 0.90, 0.85, 0.80, 0.70, 0.60, 0.50, 0.40, 0.30, 0.25])
    ks = np.array([2, 2, 2, 4, 4, 6, 10, 20, 64, 166])
    ax2.semilogy(ps, ks, "-s", color="#d95f02", lw=2.2, ms=6.5,
                 label=r"First positive mode $k_*(p)$ on $\mathbb{C}P^2$ ($c_{k_*}(3, p) > 0$)")
    ax2.axvline(0.0, color="#333333", lw=1.0, ls=":")
    ax2.fill_between(ps, ks, 300, color="#d95f02", alpha=0.10, label=r"Unstable region ($c_{2m}(3,p)>0$)")
    ax2.set_xlabel(r"Snowflaking exponent $p \in (0, 1]$")
    ax2.set_ylabel(r"First violating Jacobi degree $k_*(p)$ (log scale)")
    ax2.set_title(r"(b) Exponentially Escaping Violating Modes on $\mathbb{C}P^2$")
    ax2.set_xlim(0.18, 1.0)
    ax2.set_ylim(1.4, 280)
    ax2.annotate(r"$k_*(0.25)=166$" "\n" r"($k^{-3}$ beats $k^{-(3+p)}$)",
                 xy=(0.25, 166), xytext=(0.35, 95),
                 arrowprops=dict(arrowstyle="->", color="#d95f02", lw=1.3),
                 fontsize=8.5, color="#d95f02")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig1_snowflaking_phase_diagram.png"), dpi=300)
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))

    # Panel (a): S^3 Chebyshev-Gegenbauer closed-form modes |a_l^{(S^3)}| (all strictly negative!)
    ls = np.arange(1, 25)
    vals = []
    for l in ls:
        sgn = 1 if (l % 2 == 0) else -1
        v = 0.25 * (1.0 - sgn * math.sqrt(2.0) / 2.0) * (1.0 / (l * l - 1.0 / 16.0) - 1.0 / ((l + 2) ** 2 - 1.0 / 16.0))
        vals.append(v)
    vals = np.array(vals)
    odd_mask = (ls % 2 == 1)
    even_mask = (ls % 2 == 0)
    ax1.semilogy(ls[odd_mask], vals[odd_mask], "o-", color="#1f78b4", lw=1.8, ms=6,
                 label=r"Odd $\ell$: $-a_\ell^{(S^3)} > 0$ (factor $1+\frac{1}{\sqrt{2}}$)")
    ax1.semilogy(ls[even_mask], vals[even_mask], "s-", color="#33a02c", lw=1.8, ms=6,
                 label=r"Even $\ell$: $-a_\ell^{(S^3)} > 0$ (factor $1-\frac{1}{\sqrt{2}}$)")
    ax1.set_xlabel(r"Spherical harmonic degree $\ell$ on $S^3 \supset \mathcal{D}_2(\mathbb{C})$")
    ax1.set_ylabel(r"$-a_\ell^{(S^3)}$ (log scale; all $a_\ell < 0$)")
    ax1.set_title(r"(a) Exact Negative $S^3$ Modes for $d_{\mathrm{BW}}^1$ on $\mathcal{D}_2(\mathbb{C})$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): RP^2 Ramanujan +420 induction ratio A_k/B_k > 2 vs Cauchy-Schwarz margin 1 + cs_rem/B_k < 4/3
    mp.mp.dps = 30
    ks = np.arange(1, 26)
    ab_ratios = []
    upper_ratios = []
    s = mp.mpf("0.25")
    w2 = (1 - 2 ** (2 * s - 3)) / (3 - 2 * s)
    for kv_np in ks:
        kv = int(kv_np)
        Ak = (2 ** mp.mpf("0.75")) * (mp.gamma(mp.mpf("1.25")) ** 2) / mp.pi * mp.gamma(2 * kv - s) / mp.gamma(2 * kv + s + 2)
        Bk = s / ((2 * kv - 1) * (2 * kv + 2)) * mp.binomial(2 * kv, kv) / (4 ** kv)
        L2_k = (mp.mpf(1) / ((4 * kv + 3) ** 2 * (4 * kv + 5))
                + mp.mpf((8 * kv + 2) ** 2) / ((4 * kv + 3) ** 2 * (4 * kv - 1) ** 2 * (4 * kv + 1))
                + mp.mpf(1) / ((4 * kv - 1) ** 2 * (4 * kv - 3)))
        cs_rem = (s * (1 - s) / (4 * kv + 1)) * mp.sqrt(w2 * L2_k)
        ab_ratios.append(float(Ak / Bk))
        upper_ratios.append(float(1 + cs_rem / Bk))

    ax2.plot(ks, ab_ratios, "-o", color="#1b9e77", lw=2.0, ms=5,
             label=r"$A_k / B_k$ (Ramanujan $+420$ step: strictly $\uparrow$)")
    ax2.axhline(2.0, color="#1b9e77", ls="--", lw=1.2, label=r"Certified floor $A_k/B_k > 2$ ($\forall k \geq 2$)")
    ax2.plot(ks, upper_ratios, "-s", color="#e7298a", lw=2.0, ms=5,
             label=r"$1 + \mathrm{cs\_rem}(k)/B_k$")
    ax2.axhline(4.0 / 3.0, color="#e7298a", ls="--", lw=1.2,
                label=r"Certified ceiling $1 + \frac{1}{3} = \frac{4}{3}$ ($\forall k \geq 1$)")
    ax2.fill_between(ks[1:], upper_ratios[1:], ab_ratios[1:], color="#1b9e77", alpha=0.12,
                     label=r"Guaranteed negativity gap ($I_{2k}(1/4) < 0$)")
    ax2.set_xlabel(r"Mode index $k$ on $\mathbb{R}P^2$ ($p = 1/2$)")
    ax2.set_ylabel(r"Normalized ratio relative to $B_k$")
    ax2.set_title(r"(b) All-$k$ Inductive Margin Certifying $p_*(\mathbb{R}P^2, d_{\mathrm{BW}}) = \frac{1}{2}$")
    ax2.set_ylim(1.0, 2.35)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig2_euler_schoenberg_and_rp2_margin.png"), dpi=300)
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))

    # Panel (a): Complete Ptolemaic Constant Hierarchy (Global vs Symmetric Parallelograms)
    labels = [
        r"$\mathcal{D}_2, d_1$" "\n" r"($d_{\mathrm{sin}}$ on $\mathcal{D}_2$)",
        r"$\Delta_2, d_1$" "\n" r"($\Pi_{\mathrm{sym}}$)",
        r"$\mathcal{D}_3, d_1$" "\n" r"($\Pi_{\mathrm{sym}}$ & $\Pi$)",
        r"$\Delta_2, d_1$" "\n" r"(global $\Pi$)",
        r"$\mathbb{F}P^{d-1}, \mathcal{D}_2$" "\n" r"($d_{\mathrm{BW}}$ exact)",
        r"$\mathcal{D}_d, d_1$" "\n" r"($d \geq 4$)",
    ]
    vals = [1.0, 1.25, 4.0 / 3.0, 4.0 / 3.0, 1.0 + 1.0 / math.sqrt(2.0), 2.0]
    colors = ["#4daf4a", "#377eb8", "#984ea3", "#377eb8", "#ff7f00", "#e41a1c"]
    x = np.arange(len(labels))
    bars = ax1.bar(x, vals, width=0.58, color=colors, edgecolor="black", linewidth=0.8, alpha=0.88)
    for bar, v, txt in zip(bars, vals, [r"$1$", r"$\frac{5}{4}$", r"$\frac{4}{3}$", r"$\frac{4}{3}$", r"$1+\frac{1}{\sqrt{2}}$", r"$2$"]):
        ax1.text(bar.get_x() + bar.get_width() / 2.0, v + 0.04, txt, ha="center", va="bottom", fontsize=9.5, fontweight="bold")
    ax1.axhline(2.0, color="#666666", ls=":", lw=1.0)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8)
    ax1.set_ylim(0.0, 2.28)
    ax1.set_ylabel(r"Exact Ptolemaic constant")
    ax1.set_title(r"(a) Exact Quantum Ptolemaic & Parallelogram Hierarchy")

    # Panel (b): Ancilla Tangent-Cone Collapse of d_sin on D_3(R) as t -> 0+
    ts = np.logspace(-5, -0.02, 200)
    s2 = 1.0 / math.sqrt(2.0)
    f_diag = 1.0 - ts
    f_adj = 1.0 - ts * (1.0 - s2)
    d_diag2 = 1.0 - f_diag * f_diag
    d_adj2 = 1.0 - f_adj * f_adj
    ratios = d_diag2 / (2.0 * d_adj2)

    ax2.semilogx(ts, ratios, "-", color="#984ea3", lw=2.3,
                 label=r"$\Pi_{\mathrm{ancilla}}(t)$ for $d_{\mathrm{sin}}$ on $\mathcal{D}_3(\mathbb{R})$")
    ax2.axhline(1.0 + s2, color="#ff7f00", ls="--", lw=1.5,
                label=r"Tangent-cone limit $1 + \frac{1}{\sqrt{2}} \approx 1.7071$")
    ax2.axhline(1.0, color="#4daf4a", ls=":", lw=1.5,
                label=r"Exact ceiling on $\mathbb{C}P^{d-1}, \Delta_{d-1}, \mathcal{D}_2$ ($\Pi=1$)")
    ax2.plot([0.01], [ratios[np.argmin(np.abs(ts - 0.01))]], "o", color="#e41a1c", ms=7,
             label=r"Exact-$\mathbb{Q}$ witness at $t=10^{-2}$ ($> 17/10$)")
    ax2.invert_xaxis()
    ax2.set_xlabel(r"Ancilla perturbation weight $t$ (decreasing $t \to 0^+$)")
    ax2.set_ylabel(r"Ptolemy ratio for $d_{\mathrm{sin}}(\rho, \sigma) = \sqrt{1 - F^2}$")
    ax2.set_title(r"(b) Ancilla Tangent-Cone Jump of $d_{\mathrm{sin}}$ in $\mathcal{D}_3(\mathbb{R})$")
    ax2.set_ylim(0.92, 1.80)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig3_ptolemy_hierarchy_and_dsin_collapse.png"), dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 figures cleanly in", FIG_DIR)
