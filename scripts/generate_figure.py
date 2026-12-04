"""
Generate publication-grade 2-panel figure for Cycle 20:
  Left panel:  Hierarchy of upper bounds on pi(K_5^(4)-) = pi(H_4^4) from Sidorenko (1982) 1/2
               and N=6 flag algebra down through the N=7 Total-Edge + (1,2)-transversal
               Wedderburn SDP ladder to the exact certified zero-float bound (< 47/100),
               compared against Sidorenko's iterated (2,2)-bipartite lower bound 3/7.
  Right panel: Finite-n Turan density envelopes ex(n, K_5^(4)-)/C(n,4) vs classical Cauchy-Schwarz
               (n-2)/(2(n-3)) and iterated KNS/Schonheim from Markstrom C_2(12,8,7) >= 242,
               highlighting the exact crossover n* where our certified bound beats ALL prior bounds.
"""
import json
import pathlib
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO = pathlib.Path(__file__).resolve().parent.parent
CERT = json.loads((REPO / "certs" / "cert_turan_k5_4minus.json").read_text(encoding="utf-8"))

U = CERT["U_num"] / CERT["U_den"]
K_den = CERT["K_den"]
K45 = CERT["K45_num"] / K_den
K24 = CERT["K24_num"] / K_den
K35 = CERT["K35_num"] / K_den
K56 = CERT["K56_num"] / K_den


def env_val(n):
    return U + K45 / (n - 5) + K24 * (2 * (2 * n - 7)) / ((n - 4) * (n - 5)) + \
        K35 * (2 * (2 * n - 9)) / ((n - 5) * (n - 6)) + K56 / (n - 6)


def comb4(n):
    return n * (n - 1) * (n - 2) * (n - 3) // 24


plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), dpi=300)

# --- Panel A: Convergence Ladder ---
labels = [
    "Sidorenko\n(1982)\n/ N=6 FA",
    "N=7\n(15, 8)",
    "N=7\n(14, 8)",
    "N=7\n(14, 7)",
    "N=7\n(13, 7)",
    "N=7\n(12, 7)",
    "N=7\n(11, 7)",
    f"Certified\n({CERT['E_cut']}, {CERT['E_flag_cut']})",
]
vals = [0.50000000, 0.48468814, 0.48066794, 0.47753839, 0.47471628, 0.47263491, 0.47068136, U]
xs = np.arange(len(labels))
colors = ["#6c757d"] + ["#4e79a7"] * 6 + ["#c0392b"]

bars = ax1.bar(xs, [v - 3 / 7 for v in vals], bottom=3 / 7, width=0.62, color=colors, edgecolor="#222222", linewidth=0.6)
ax1.axhline(0.5, color="#6c757d", linestyle="--", linewidth=1.0, label=r"Sidorenko (1982) barrier $1/2 = 0.5000$")
ax1.axhline(0.47, color="#d35400", linestyle=":", linewidth=1.1, label=r"Threshold $47/100 = 0.4700$")
ax1.axhline(3 / 7, color="#1e8449", linestyle="-.", linewidth=1.1, label=r"Iterated $(2,2)$-blowup $3/7 \approx 0.4286$")

for x, v in zip(xs, vals):
    ax1.text(x, v + 0.0016, f"{v:.4f}", ha="center", va="bottom", fontsize=7.6,
             fontweight=("bold" if x == len(xs) - 1 else "normal"),
             color=("#c0392b" if x == len(xs) - 1 else "#222222"))

gap_pct = (0.5 - U) / (0.5 - 3 / 7) * 100.0
ax1.annotate(
    f"Gap closed:\n{gap_pct:.2f}%",
    xy=(xs[-1], U),
    xytext=(xs[-1] - 2.35, 0.4535),
    fontsize=8.2,
    fontweight="bold",
    color="#c0392b",
    bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#c0392b", lw=0.8),
    arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0),
)

ax1.set_xticks(xs)
ax1.set_xticklabels(labels, fontsize=7.8)
ax1.set_ylim(0.422, 0.514)
ax1.set_ylabel(r"Upper bound on $\pi(K_5^{(4)-}) = \pi(H_4^4)$")
ax1.set_title(r"(a) Breaking the 44-year $1/2$ barrier via $N=7$ Total-Edge SDP")
ax1.legend(loc="lower left", frameon=True, framealpha=0.92)
ax1.grid(axis="y", alpha=0.25, linestyle="-")

# --- Panel B: Finite-n Envelopes & Double Covering Domination ---
ns = np.arange(12, 501)
cs_curve = (ns - 2) / (2 * (ns - 3))
kns_c2 = {12: 242}
for n in range(13, 501):
    kns_c2[n] = (n * kns_c2[n - 1] + (n - 4) - 1) // (n - 4)
kns_curve = np.array([(comb4(int(n)) - kns_c2[int(n)]) / comb4(int(n)) for n in ns])
our_curve = np.array([env_val(float(n)) for n in ns])
prior_best = np.minimum(cs_curve, kns_curve)

# Exact crossover n* where our C2 lower bound strictly exceeds max(KNS, CS)
n_cross = None
for n in range(12, 501):
    cn4 = comb4(n)
    ev = Fraction(CERT["U_num"], CERT["U_den"]) + \
        Fraction(CERT["K45_num"], K_den * (n - 5)) + \
        Fraction(CERT["K24_num"] * 2 * (2 * n - 7), K_den * (n - 4) * (n - 5)) + \
        Fraction(CERT["K35_num"] * 2 * (2 * n - 9), K_den * (n - 5) * (n - 6)) + \
        Fraction(CERT["K56_num"], K_den * (n - 6))
    our_c2 = cn4 - ((ev.numerator * cn4) // ev.denominator)
    cs_c2 = ((n - 4) * cn4 + 2 * (n - 3) - 1) // (2 * (n - 3))
    if our_c2 > max(kns_c2[n], cs_c2):
        n_cross = n
        break

ax2.plot(ns, cs_curve, color="#7f8c8d", linestyle="--", linewidth=1.3, label=r"Classical CS $(n-2)/(2(n-3))$")
ax2.plot(ns, kns_curve, color="#2980b9", linestyle="-.", linewidth=1.3, label=r"Iterated KNS from $C_2(12,8,7)\geq 242$")
ax2.plot(ns, our_curve, color="#c0392b", linestyle="-", linewidth=1.8, label=r"Certified finite-$n$ envelope $\mathcal{E}(n)$")
ax2.axhline(U, color="#c0392b", linestyle=":", linewidth=1.0, alpha=0.8, label=rf"Asymptotic limit $U = {U:.6f}$")
ax2.axhline(0.5, color="#6c757d", linestyle=":", linewidth=0.9, alpha=0.6)

mask = ns >= n_cross
ax2.fill_between(ns[mask], our_curve[mask], prior_best[mask], color="#e74c3c", alpha=0.14,
                 label=rf"New $C_2(n,n-4,n-5)$ bounds ($n \geq {n_cross}$)")

if n_cross is not None:
    yc = env_val(float(n_cross))
    ax2.scatter([n_cross], [yc], color="#c0392b", s=36, zorder=5)
    ax2.annotate(
        f"Exact crossover\n$n = {n_cross}$",
        xy=(n_cross, yc),
        xytext=(14.5, 0.482),
        fontsize=8.3,
        fontweight="bold",
        color="#c0392b",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#c0392b", lw=0.8),
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
    )

ax2.set_xscale("log")
ax2.set_xticks([12, 20, 40, 100, 200, 500])
ax2.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
ax2.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
ax2.set_xlim(12, 500)
ax2.set_ylim(0.460, 0.568)
ax2.set_xlabel(r"Number of vertices $n$ (log scale)")
ax2.set_ylabel(r"Upper bound on $\mathrm{ex}(n, K_5^{(4)-}) / C(n, 4)$")
ax2.set_title(r"(b) Finite-$n$ envelope & double-covering domination")
ax2.legend(loc="upper right", frameon=True, framealpha=0.94)
ax2.grid(True, which="major", alpha=0.25)

plt.tight_layout(pad=1.2)
out_dir = REPO / "paper" / "figures"
out_dir.mkdir(parents=True, exist_ok=True)
fig.savefig(out_dir / "turan_k5_4minus_bounds.pdf", bbox_inches="tight")
fig.savefig(out_dir / "turan_k5_4minus_bounds.png", bbox_inches="tight", dpi=240)
print(f"Saved figure to {out_dir} (n_cross={n_cross}, U={U:.8f})")
