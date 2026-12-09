# Exact Snowflaking Phase Transitions, Euler–Schoenberg Sphere Embeddability, and Ptolemaic Geometry of Quantum State Spaces

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete machine-checked verification artifacts, AST-pure exact-$\mathbb{Q}$ certificates, adversarial test suite, figures, and LaTeX manuscript for:

> **Lluís Eriksson (2026)**, *Exact Snowflaking Phase Transitions, Euler–Schoenberg Sphere Embeddability, and Ptolemaic Geometry of Quantum State Spaces*.

Complete self-contained proofs and machine-checked verification artifacts for the Schoenberg snowflaking phase transitions, Euler--Schoenberg sphere embeddability, and sharp Ptolemaic constants of the Bures--Wasserstein ($d_{\mathrm{BW}}$), trace ($d_1$), and sine-fidelity ($d_{\mathrm{sin}}$) quantum metrics across $\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}$.

## Main Theorems Certified

1. **Theorem 1 (Universal Euler–Schoenberg Sphere Theorem & Mixed Bloch Ball Exactness):**
   - $\sin(\alpha\theta)$ is of negative type on every unit sphere $S^n$ ($1 \le n \le \infty$) for all $\alpha \in (0, 1]$ via exact positive Euler power-series coefficients and Schoenberg's theorem on $S^\infty$.
   - $p_*(\mathcal{D}_2(\mathbb{R}), d_{\mathrm{BW}}) = p_*(\mathcal{D}_2(\mathbb{C}), d_{\mathrm{BW}}) = p_*(\mathcal{D}_2(\mathbb{H}), d_{\mathrm{BW}}) = p_*(S^n, 2\sin(\theta/4)) = 1$ ($\forall 1 \le n \le \infty$), together with closed-form negative $S^3$ Chebyshev–Gegenbauer modes $a_\ell^{(S^3)} < 0$.
2. **Theorem 2 (Exact Unified Snowflaking Phase Transition on $\mathbb{F}P^{d-1}$):**
   $$p_*(\mathbb{F}P^{d-1}, d_{\mathrm{BW}}) = \max\!\left(0,\; 1 - \frac{\beta(d-2)}{2}\right), \qquad \beta = \dim_{\mathbb{R}}\mathbb{F} \in \{1, 2, 4, 8\}.$$
   - Instantaneous complex/quaternionic/octonionic collapse: $p_*(\mathbb{C}P^{d-1}, d_{\mathrm{BW}}) = p_*(\mathcal{D}_d(\mathbb{C}), d_{\mathrm{BW}}) = p_*(\mathbb{H}P^{d-1}, d_{\mathrm{BW}}) = p_*(\mathbb{O}P^2, d_{\mathrm{BW}}) = 0$ for every $d \ge 3$ (via a single unified Rodrigues--Jacobi self-adjoint operator proof $\mathcal{L}_{\alpha,\gamma}^M$).
   - Unique fractional real critical exponent: $p_*(\mathbb{R}P^2, d_{\mathrm{BW}}) = \frac{1}{2}$ (proved in both directions by triple-cancellation double IBP, Ramanujan $+420$ cubic induction, and an all-$k$ degree-$8$ Cauchy–Schwarz polynomial certificate).
   - Real collapse: $p_*(\mathbb{R}P^{d-1}, d_{\mathrm{BW}}) = 0$ for all $d \ge 4$ via Chebyshev $U_{2k}$ and Riemann–Lebesgue.
3. **Theorem 3 (Trace-Distance Ptolemaic Rigidity & Quantum–Classical Parallelogram Separation):**
   - Complete dimension-exact ladder: $\Pi(\mathcal{D}_d(\mathbb{C}), d_1) = \Pi(\Delta_{d-1}, d_1) \in \{1, \frac{4}{3}, 2\}$ for $d = 2, 3, \ge 4$.
   - Strict parallelogram separation: $\Pi_{\mathrm{sym}}(\Delta_2, d_1) = \frac{5}{4} < \frac{4}{3} = \Pi_{\mathrm{sym}}(\mathcal{D}_3(\mathbb{R}), d_1) = \Pi_{\mathrm{sym}}(\mathcal{D}_3(\mathbb{C}), d_1)$.
4. **Theorem 4 (Pure Sine-Ptolemy Inequality & Exact Bures–Wasserstein Ptolemaic Constants):**
   - Triangle-inequality-free 6-variable algebraic lemma certifying $\Pi(\mathbb{F}P^{d-1}, d_{\mathrm{BW}}) = \Pi(\mathcal{D}_2(\mathbb{F}), d_{\mathrm{BW}}) = \Pi(S^n, 2\sin(\theta/4)) = 1 + \frac{1}{\sqrt{2}}$ ($\forall d \ge 2, 1 \le n \le \infty$), plus the same sharp ceiling for all orthogonal-support diagonal pairs in $\mathcal{D}_d(\mathbb{C})$.
5. **Theorem 5 (Ancilla Tangent-Cone Collapse of $d_{\mathrm{sin}}$):**
   - Exact tangent-cone rescaling $t^{-1/2} d_{\mathrm{sin}}((1-t)|0\rangle\langle 0|\oplus t\rho,\, (1-t)|0\rangle\langle 0|\oplus t\sigma) \to d_{\mathrm{BW}}(\rho, \sigma)$, yielding the discontinuous Ptolemaic jump $\Pi(\mathcal{D}_d, d_{\mathrm{sin}}) \ge 1 + \frac{1}{\sqrt{2}}$ ($\forall d \ge 3$) and total snowflaking collapse $p_*(\mathcal{D}_d(\mathbb{C}), d_{\mathrm{sin}}) = 0$ ($\forall d \ge 4$).

## Verification Stack (Reproducible End-to-End)

| Layer | File | Result |
|---|---|---|
| **Lean 4.36.0 (Init-only)** | `src/lean/QuantumSnowflakingPtolemy.lean` | **38/38** theorems, `-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`, `0 native_decide` |
| **Exact-$\mathbb{Q}$ AST-Pure** | `src/python/verify_zero_float.py` | **14/14** SHA-256 JSON certificates (`C01–C14` + `MANIFEST.json`), `0` floats/divs/pows |
| **Adversarial Suite** | `src/tests/test_adversarial.py` | **29/29** `pytest -W error` tests passed |
| **Manuscript** | `paper/paper.tex`, `paper/paper.pdf` | 18 pp A4, 3 publication figures (`300 DPI`) |

### Quick Reproduction

```bash
# 1. Exact-Q certificates (Python standard library only)
python3 src/python/verify_zero_float.py

# 2. Lean 4.36.0 standalone zero-import verification
lean -DwarningAsError=true src/lean/QuantumSnowflakingPtolemy.lean

# 3. Independent adversarial test suite
pytest -v -W error src/tests/test_adversarial.py
```

## License

MIT License. See [LICENSE](LICENSE).
