# Fixed-Depth Algebraic Hierarchies and Bell-Ricochet Separations

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)
[![CI](https://github.com/sjbevins/qldpc-depth-hierarchy-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/sjbevins/qldpc-depth-hierarchy-lean4/actions/workflows/lean_ci.yml)

A self-contained Lean 4 formalization (Lean `v4.36.0`, Mathlib4
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and companion REVTeX 4.2 manuscript
([`manuscript/main.pdf`](manuscript/main.pdf)) proving the exact three-tier
fixed-depth algebraic hierarchy governing quantum encoding circuits and the
exact 21.0% Bell-Ricochet depth separation. The bundled manuscript is being
prepared for arXiv submission, and feedback on the Lean proof or preprint is
welcome via [GitHub Issues](https://github.com/sjbevins/qldpc-depth-hierarchy-lean4/issues).

Every bound holds for **arbitrary** ancilla count $a \ge 0$ (zero
$a$-dilution) and arbitrary total gate count $G$, with zero `sorry`s, zero
custom axioms, and strict one-to-one alignment between prose and Lean 4
(see [`docs/formalization.md`](docs/formalization.md)).

## Main Formalized Results

| Tier | Gate Set | Exact Bound | Const. $c$ | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- |
| Tier 1 | $\mathrm{U}(2), \mathrm{U}(4)$ | $d \le 2^D$ | $1$ | `su4_single_codeword_depth_bound` |
| Partition | $`\mathrm{Sp}_4(\mathbb{F}_2)`$ | $72 + 72 + 288 + 288 = 720$ | — | `sp4_card_and_partition` |
| Tier 2 | All $`\mathrm{Sp}_4(\mathbb{F}_2)`$ | $`K d^{\alpha_{\ast}} \le N \tau^{\alpha_{\ast} D}`$ | $1.137$ | `sp4_tribonacci_depth_bound` |
| 3-axis | Balanced $\mathrm{Sp}_4$ | $K d \le N (5/3)^D$ | $1.357$ | `sp4_axis_balanced_walls` |
| $X/Z$-bal. | Class-III+0 | $K d^2 \le N (2 + (3/2)^{1/2})^D$ | $1.184$ | `sp4_axis_balanced_walls` |
| Tier 3 | Pure-CSS $`\mathrm{GL}_2(\mathbb{F}_2)`$ | $`K \max(d_X, d_Z)^2 \le N \varphi^{2D}`$ | $1.440$ | `gl2_golden_depth_bound` |
| JSR / Pol. | $k$-step & pol.-bal. $\mathrm{GL}_2$ | $`\lVert M_k \rVert_2 = \varphi^k`$, $(5/2)^D$ | $1.513$ | `gl2_kstep_jsr_and_polarity_wall` |
| Wrapper | Bell-Ricochet ($4m$ q.) | $`\widetilde{U}_V \lvert x, 0^{2m}\rangle = \lvert S_V x, 0^{2m}\rangle`$ | $+4$ | `bell_ricochet_phase_free` |
| Separation | Shift ($T \ge 14$) | $`D_{\mathrm{BR}} = 18 < 19 \le D_{\mathrm{GL}_2}`$ | $21.0\%$ | `depth_hierarchy_and_separation` |

Here $\varphi = (1 + 5^{1/2})/2$, $\tau^3 = \tau^2 + \tau + 1$
($\tau \approx 1.839287$), and
$`\alpha_{\ast} = 1 + \ln \tau / \ln(1 + \tau^{-1}) \approx 2.403530`$.

*Explicit scope discipline:* The leading constants $c$ in $D \ge c \log_2 N - O(1)$
apply to asymptotically good parameters ($`K = \Theta(N)`$, $`d = \Theta(N)`$),
derived from the exact finite-size inequalities above; Theorem 12 separates
reversible $`\mathbb{F}_2`$-linear bijections (using $2m$ clean ancillas).
Because every fixed constant $c \log_2 N$ is compatible with $D = O(\log N)$,
these theorems characterize fixed-depth algebraic windows and do not resolve the
unconstrained $O(N)$-gate, $O(\log N)$-depth good CSS qLDPC conjecture.
Conjectured liftings to quantum CSS codes and hypergraph products are discussed
strictly as outlook in Sec. VII of the manuscript (outside the Lean 4
formalization).

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — Root challenge specification with Mathlib-only imports and 8 target theorems ending in `:= by sorry`.
- [`Solution.lean`](Solution.lean) — Re-exports all 8 proved theorems with zero `sorry`s and standard axioms only.
- `QLDPCDepthHierarchy/` — Modular Lean 4 proof library (`Spec`, `Algebra`, `SU4LightCone`, `GL2Hierarchy`, `Sp4Classification`, `Sp4Hierarchy`, `BellRicochet`, `Separation`, `Main`).
- `manuscript/` — REVTeX 4.2 source (`main.tex`, `references.bib`, precompiled `main.bbl`) and compiled PDF (`main.pdf`).
- [`docs/formalization.md`](docs/formalization.md) — One-to-one prose-to-Lean alignment table and bookkeeping log.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml) — Verification and formalization metadata manifests.
- `scripts/` — Source-header checks, SHA-256 verification, axiom audit, and comparator runner.

## Reproducing the Verification

```bash
git clone https://github.com/sjbevins/qldpc-depth-hierarchy-lean4.git
cd qldpc-depth-hierarchy-lean4
python3 scripts/check_lean_sources.py
bash scripts/verify_all.sh
```

To rebuild the manuscript PDF (using the bundled `main.bbl`):

```bash
cd manuscript
pdflatex main.tex && pdflatex main.tex
```

See [`CITATION.cff`](CITATION.cff) and [`LICENSE`](LICENSE) (Apache-2.0) for citation and license details.

## Authors

- **Samuel Bevins** — Department of Physics, William & Mary
- **Yunus Bidav** — Independent Researcher

## Acknowledgments

This repository benefited from the Mathlib4 community and Lean FRO open-source
verification infrastructure. Automated formalization assistance, proof
simplification, and repository checks were performed using Gemini 4 Neon via an
Antigravity agent swarm; all mathematical statements, proofs, and manuscripts
were audited and verified against Lean 4 kernel checks.
