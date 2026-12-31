module

public import QLDPCDepthHierarchy.Spec
import QLDPCDepthHierarchy.SU4LightCone
import QLDPCDepthHierarchy.GL2Hierarchy
import QLDPCDepthHierarchy.Sp4Classification
import QLDPCDepthHierarchy.Sp4Hierarchy
import QLDPCDepthHierarchy.BellRicochet
import QLDPCDepthHierarchy.Separation
set_option autoImplicit false

/-!
# Main Export Module for `QLDPCDepthHierarchy`

Re-exports all 8 target theorems with signatures matching `Challenge.lean`
and `comparator.json` identically.
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

/-- Tier 1 (`SU(4)`): single-codeword preparation obeys `d ≤ 2^D` for arbitrary ancillas `a`. -/
theorem su4_single_codeword_depth_bound {N a d : ℕ} (Q : Submodule ℂ (QState N))
    (ψ : QState N) (χ : QState a) (C : TwoQubitCircuit (N + a))
    (hQ : IsCodeSubspace Q d) (hψ : ψ ∈ Q) (hnψ : ‖ψ‖ = 1) (hnχ : ‖χ‖ = 1)
    (hprep : applyCircuit C (WithLp.toLp 2 fun x => if x = 0 then (1 : ℂ) else 0) = tensorState ψ χ) :
    d ≤ 2 ^ C.length :=
  su4_single_codeword_depth_bound_proved Q ψ χ C hQ hψ hnψ hnχ hprep

/-- Exact `Sp₄(𝔽₂)` cardinality and passive-axis partition `72 + 72 + 288 + 288 = 720`. -/
theorem sp4_card_and_partition :
    Fintype.card Sp4 = 720 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 0).card = 72 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 1).card = 72 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 2).card = 288 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 3).card = 288 :=
  sp4_card_and_partition_proved

/-- Tier 2 (`Sp₄(𝔽₂)`): Tribonacci depth wall `K · d^{α*} ≤ N · τ^{α* D}` with zero `a`-dilution. -/
theorem sp4_tribonacci_depth_bound {N K d a : ℕ} {τ : ℝ} (hτ : IsTribRoot τ)
    (C : CliffCircuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hdist : ∀ (j : Fin K) (P : Pauli1), P ≠ (0, 0) →
      d ≤ physPauliWt N (applyCliff C (singlePauli (loc j) P))) :
    (K : ℝ) * (d : ℝ) ^ tribAlpha τ ≤ (N : ℝ) * (τ ^ tribAlpha τ) ^ C.layers.length :=
  sp4_tribonacci_depth_bound_proved hτ C loc hdist

/-- `Sp₄(𝔽₂)` axis-balanced walls: `3`-axis `(5/3)` and Class-III `X/Z`-balanced `(2 + √(3/2))`. -/
theorem sp4_axis_balanced_walls {N K d a : ℕ} (C : CliffCircuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hdist : ∀ (j : Fin K) (P : Pauli1), P ≠ (0, 0) →
      d ≤ physPauliWt N (applyCliff C (singlePauli (loc j) P))) :
    (IsThreeAxisBalanced N C → (K : ℝ) * (d : ℝ) ≤ (N : ℝ) * ((5 : ℝ) / 3) ^ C.layers.length) ∧
    ((∀ L ∈ C.layers, ∀ t ∈ L.gates, sp4Class t.g = 0 ∨ sp4Class t.g = 3) → IsXZBalanced N C →
      (K : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) * (2 + Real.sqrt ((3 : ℝ) / 2)) ^ C.layers.length) :=
  sp4_axis_balanced_walls_proved C loc hdist

/-- Tier 3 (`GL₂(𝔽₂)`): Golden-ratio depth wall `K · max(d_X, d_Z)² ≤ N · φ^{2D}` with zero `a`-dilution. -/
theorem gl2_golden_depth_bound {N K dX dZ a : ℕ} (C : GL2Circuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hX : ∀ j : Fin K, dX ≤ physBitWt N (applyGL2 C (Pi.single (loc j) 1)))
    (hZ : ∀ j : Fin K, dZ ≤ physBitWt N (applyGL2Dual C (Pi.single (loc j) 1))) :
    (K : ℝ) * ((max dX dZ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) * goldenPhi ^ (2 * C.length) :=
  gl2_golden_depth_bound_proved C loc hX hZ

/-- Exact `k`-step `GL₂(𝔽₂)` JSR `‖M_k‖₂ = φ^k` and polarity-balanced `(5/2)`-SOS wall. -/
theorem gl2_kstep_jsr_and_polarity_wall :
    (∀ k : ℕ, 1 ≤ k → let G := (gl2AltProd k).transpose * gl2AltProd k
      G.det = 1 ∧ G.trace = goldenPhi ^ (2 * k) + goldenPhi⁻¹ ^ (2 * k) ∧
      (∀ v : Fin 2 → ℝ, ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 ≤ goldenPhi ^ (2 * k) * ∑ i, (v i) ^ 2) ∧
      (∃ v : Fin 2 → ℝ, (∑ i, (v i) ^ 2) ≠ 0 ∧
        ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 = goldenPhi ^ (2 * k) * ∑ i, (v i) ^ 2)) ∧
    (∀ {N K dX dZ a : ℕ} (C : GL2Circuit (N + a)) (loc : Fin K ↪ Fin (N + a)),
      IsPolarityBalanced N C →
      (∀ j : Fin K, dX ≤ physBitWt N (applyGL2 C (Pi.single (loc j) 1))) →
      (∀ j : Fin K, dZ ≤ physBitWt N (applyGL2Dual C (Pi.single (loc j) 1))) →
      (K : ℝ) * ((dX : ℝ) ^ 2 + (dZ : ℝ) ^ 2) ≤ 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ C.length) :=
  gl2_kstep_jsr_and_polarity_wall_proved

/-- Exact phase-free `Bell-Ricochet` conjugation identity and symplectic CSS action. -/
theorem bell_ricochet_phase_free {m : ℕ} (V : Matrix.unitaryGroup (Fin m → ZMod 2) ℂ)
    (S : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
    (α : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) → ℂ)
    (hCl : ∀ a b, V.1 * xzPauliMat m a b * V.1ᴴ = α (a, b) • xzPauliMat m (S (a, b)).1 (S (a, b)).2) :
    bellRicochetMat m V.1 ∈ Matrix.unitaryGroup _ ℂ ∧
    (∀ x, bellRicochetMat m V.1 *ᵥ (fun q => if q = (x, 0) then 1 else 0) =
      fun q => if q = (S x, 0) then 1 else 0) ∧
    (∀ {n : ℕ} (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (x z z' : Fin n → ZMod 2),
      let U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := Matrix.of fun u v => if u = L v then 1 else 0
      U * pauliXVec n x * Uᴴ = pauliXVec n (L x) ∧
      ((∀ v, dotProduct z' (L v) = dotProduct z v) → U * pauliZVec n z * Uᴴ = pauliZVec n z')) :=
  bell_ricochet_phase_free_proved V S α hCl

/-- Strict 3-tier hierarchy, `21.0%` separation ratio, mirror lock, and `T = 14..∞` full-circuit separation. -/
theorem depth_hierarchy_and_separation {τ : ℝ} (hτ : IsTribRoot τ) :
    (1 < 1 / Real.logb 2 τ ∧ 1 / Real.logb 2 τ < 1 / Real.logb 2 goldenPhi) ∧
    ((21 : ℝ) / 100 < 1 - Real.logb 2 goldenPhi / Real.logb 2 τ ∧
      1 - Real.logb 2 goldenPhi / Real.logb 2 τ < 211 / 1000) ∧
    (gSymTribMat.transpose * omega4 * gSymTribMat = omega4 ∧ gSymTribMat.transpose = gSymTribMat ∧
      gSymTribMat⁻¹ = omega4 * gSymTribMat * omega4 ∧ sp4Class gSymTrib = 3) ∧
    (∀ k : ℕ, 1 ≤ k → tribMirrorStep^[k] ((1, 1, 1), (1, 1, 1)) =
      ((tribSeq (k + 3), tribSeq (k + 2) + tribSeq (k + 1), tribSeq (k + 2)),
       (tribSeq (k + 2), tribSeq (k + 2) + tribSeq (k + 1), tribSeq (k + 3)))) ∧
    (∀ {a : ℕ} (C : GL2Circuit (4 * 2 ^ 14 + a)),
      (∀ x, (fun i => applyGL2 C (fun j => if h : j.1 < 4 * 2 ^ 14 then x ⟨j.1, h⟩ else 0) (Fin.castAdd a i)) =
        tribShiftGL2Map 14 x) → 19 ≤ C.length) ∧
    (∀ T : ℕ, 1 ≤ T → ∀ {a : ℕ} (C : GL2Circuit (4 * 2 ^ T + a)),
      (∀ x, (fun i => applyGL2 C (fun j => if h : j.1 < 4 * 2 ^ T then x ⟨j.1, h⟩ else 0) (Fin.castAdd a i)) =
        tribShiftGL2Map T x) → (Real.logb 2 τ / Real.logb 2 goldenPhi) * (T : ℝ) - 1 ≤ (C.length : ℝ)) :=
  depth_hierarchy_and_separation_proved hτ
end
end QLDPCDepthHierarchy
end
