# Formalization Alignment: `QLDPCDepthHierarchy`

This document maps every mathematical definition, lemma, and theorem in
[`manuscript/main.tex`](../manuscript/main.tex) to its exact Lean 4 declaration
in `QLDPCDepthHierarchy` (Lean `v4.36.0`, Mathlib4
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `module` system,
`autoImplicit = false`).

## Verification Model

- `Challenge.lean` (root, `<= 300` physical lines, `<= 32 KiB`, Mathlib-only
  `public import`s) states all definitions and all 8 target theorems ending in
  `:= by sorry`.
- `QLDPCDepthHierarchy/Spec.lean` mirrors the specification definitions.
- `Solution.lean` re-exports all 8 proved theorems from
  `QLDPCDepthHierarchy/Main.lean` with 0 `sorry`, 0 `admit`, 0 custom `axiom`,
  0 `opaque`, 0 `implemented_by`, 0 `unsafe`.
- `comparator.json` lists all 8 theorem names with
  `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.

## One-to-One Theorem and Lemma Map

| Manuscript Result | Lean 4 Module & Declaration | Target Theorem |
| :--- | :--- | :--- |
| Theorem 2 (Tier 1 `U(4)` bound) | `SU4LightCone.su4_single_codeword_depth_bound_proved` | `QLDPCDepthHierarchy.su4_single_codeword_depth_bound` |
| Lemma 3 (Weight-1 forcing) | `Sp4Classification.wt1_forcing` | Helper for Theorem 4 |
| Theorem 4 (`Sp_4(F_2)` partition) | `Sp4Classification.sp4_card_and_partition_proved` | `QLDPCDepthHierarchy.sp4_card_and_partition` |
| Lemma 5 (Weighted convexity) | `Algebra.rpow_add_le_weighted` | Helper for Lemma 6 |
| Lemma 6 (Single-gate `F_Trib`) | `Algebra.F_trib_gate_bound` | Helper for Theorem 7 |
| Theorem 7 (Tier 2 `Sp_4(F_2)` wall) | `Sp4Hierarchy.sp4_tribonacci_depth_bound_proved` | `QLDPCDepthHierarchy.sp4_tribonacci_depth_bound` |
| Theorem 8 (Axis-balanced walls) | `Sp4Hierarchy.sp4_axis_balanced_walls_proved` | `QLDPCDepthHierarchy.sp4_axis_balanced_walls` |
| Theorem 9 (Tier 3 `GL_2(F_2)` wall) | `GL2Hierarchy.gl2_golden_depth_bound_proved` | `QLDPCDepthHierarchy.gl2_golden_depth_bound` |
| Theorem 10 (`k`-step JSR and polarity) | `GL2Hierarchy.gl2_kstep_jsr_and_polarity_wall_proved` | `QLDPCDepthHierarchy.gl2_kstep_jsr_and_polarity_wall` |
| Theorem 11 (Phase-free `Bell-Ricochet`) | `BellRicochet.bell_ricochet_phase_free_proved` | `QLDPCDepthHierarchy.bell_ricochet_phase_free` |
| Theorem 12 (Hierarchy and separation) | `Separation.depth_hierarchy_and_separation_proved` | `QLDPCDepthHierarchy.depth_hierarchy_and_separation` |

## Quantitative Constants

- Golden ratio: $\varphi = (1 + 5^{1/2})/2 \approx 1.618034$, giving
  $1 / \log_2 \varphi \approx 1.440420$.
- Tribonacci root: $\tau^3 = \tau^2 + \tau + 1$, $\tau \approx 1.839287$,
  $`\alpha_{\ast} = 1 + \ln \tau / \ln(1 + \tau^{-1}) \approx 2.403530`$,
  $`\eta = \tau^{3 - \alpha_{\ast}} - 1 \approx 0.438319`$, giving
  $1 / \log_2 \tau \approx 1.137467$.
- Separation ratio:
  $`0.21 < 1 - \log_2 \varphi / \log_2 \tau < 0.211`$ (exact value
  $\approx 0.210323$, a 21.0% depth reduction).
- Restricted `Sp_4(F_2)` walls: 3-axis balanced $(5/3)^D$
  ($1 / \log_2(5/3) \approx 1.356915$); Class-III+0 $X/Z$-balanced
  $(2 + (3/2)^{1/2})^D$ ($2 / \log_2(2 + (3/2)^{1/2}) \approx 1.184003$).
- Polarity-balanced `GL_2(F_2)` wall: $(5/2)^D$
  ($2 / \log_2(5/2) \approx 1.512942$).

## Bookkeeping Bridges and Specification Refinements

This list mirrors Appendix A of [`manuscript/main.tex`](../manuscript/main.tex):

1. **Index and packing equivalences:** Physical and ancilla register splits
   use `Fin.castAdd` and `Fin.natAdd`; two-qubit Paulis pack
   $`(\mathbb{F}_2^2)^2 \cong \mathbb{F}_2^4`$ via `packP2` and `unpackP2`; the
   `Bell-Ricochet` wrapper indexes $4m$ qubits as $`(\mathbb{F}_2^m \times \mathbb{F}_2^m)^2`$
   rather than `Fin (4 * m) → ZMod 2`.
2. **Layer fold ordering:** `applyCircuit`, `applyCliff`, and `applyGL2` fold
   layers left-to-right via `List.foldl`; backward energy induction peels the
   head layer and applies the linear/additive suffix map directly. Because
   `applyCliff` applies single-qubit Cliffords before two-qubit gates forward,
   backward layers feed slice-$`t`$ weights directly into each $`g \in \mathrm{Sp}_4(\mathbb{F}_2)`$
   and permute the outgoing weight triple afterward.
3. **Exact Bell-Ricochet block and Tribonacci form:** Both the manuscript and
   Lean 4 specification use the full $2m$-qubit block
   $`U_V := B^{\dagger \otimes m}(V^{\ast} \otimes V)B^{\otimes m}`$ with Bell
   preparation layer $`B = \mathrm{CNOT}_{0 \to 1} H_0`$, yielding total
   $2$-qubit depth $T + 4$ on $4m$ qubits. The Tribonacci depth bound is
   formalized directly in its exact inequality form
   $`K d^{\alpha_{\ast}} \le N \tau^{\alpha_{\ast} D}`$ (base $\tau$, exponent $`\alpha_{\ast}`$).
4. **Polarity-balanced gate orientation:** In `IsPolarityBalanced`, column-weight
   polarity conditions are tied directly to each shear or order-3 matrix's
   active addition row ($`E_{10} = E_{11} = 1`$ or $`E_{00} = E_{01} = 1`$),
   matching the non-polarized gate subset across all 6 elements of
   $`\mathrm{GL}_2(\mathbb{F}_2)`$.
5. **Zero-collision shift arithmetic:** Modular wrap-around in
   `tribShift_col_wt` tracks the virtual $B$-register coordinate
   $i \mapsto (i + n - (2^t - 1) \bmod n) \bmod n$ with explicit `Nat`
   subtraction guards; the bijection on `Fin (4 * 2 ^ T)` partitions inputs into
   $2^T$ offsets times the 4 basis input types. The full-circuit witness
   `tribShiftCircuit 14` gives $`D_{\mathrm{BR}} = 18 < 19 \le D_{\mathrm{GL}_2}`$
   unconditionally for arbitrary $a \ge 0$.
6. **Elementary rational brackets:** Numerical inequalities for
   $\tau \in (1.8392, 1.8393)$, $`\alpha_{\ast} \in (12/5, 29/12)`$, and the 21.0% ratio
   reduce to exact integer-power checks discharged by `norm_num`, with a single
   elementary mean-value monotonicity step in Case AB-1 via
   `exists_deriv_eq_slope` (`Mathlib.Analysis.Calculus.Deriv.MeanValue`).
7. **Scope discipline:** Conjectured liftings of the Bell-Ricochet
   linear-bijection separation to quantum CSS codes and hypergraph products are
   discussed strictly as outlook in Sec. VII of `manuscript/main.tex` and lie
   outside the Lean 4 formalization. All formalized results are
   fixed-depth-window theorems and do not resolve the unconstrained
   $O(N)$-gate, $O(\log N)$-depth good qLDPC conjecture.
