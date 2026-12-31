module

public import QLDPCDepthHierarchy.Algebra
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Fib.Basic
set_option autoImplicit false

/-!
# Tier 3 (`GL₂(𝔽₂)`): Golden-Ratio Depth Wall, `k`-Step JSR, and Polarity-Balanced Wall

Proves that every pure-CSS `GL₂(𝔽₂)` circuit of depth `D` on `N + a` wires
(arbitrary `a : ℕ`, zero `a`-dilution) satisfies `K · max(d_X, d_Z)² ≤ N · φ^{2D}`,
that the alternating `k`-step weight matrix has exact spectral norm `φ^k` for all `k ≥ 1`,
and that polarity-balanced circuits obey `K · (d_X² + d_Z²) ≤ 2N · (5/2)^D`.
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

private lemma gl2_col_weight_step (E : GL2) {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α → ZMod 2) :
    let o := fun i => E.1.mulVec ![u i, v i]
    let x := ((Finset.univ.filter fun i => u i ≠ 0).card : ℝ)
    let y := ((Finset.univ.filter fun i => v i ≠ 0).card : ℝ)
    let x' := ((Finset.univ.filter fun i => o i 0 ≠ 0).card : ℝ)
    let y' := ((Finset.univ.filter fun i => o i 1 ≠ 0).card : ℝ)
    x' ^ 2 + y' ^ 2 ≤ goldenPhi ^ 2 * (x ^ 2 + y ^ 2) := by
  intro o x y x' y'
  have hwt_add : ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) ≤ x + y := by
    have hsub : (Finset.univ.filter fun i => u i + v i ≠ 0) ⊆
        (Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => v i ≠ 0) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra h
      have h1 : u i = 0 := not_not.mp (not_or.mp h).1
      have h2 : v i = 0 := not_not.mp (not_or.mp h).2
      exact hi (by simp [h1, h2])
    have hc : (Finset.univ.filter fun i => u i + v i ≠ 0).card ≤
        (Finset.univ.filter fun i => u i ≠ 0).card + (Finset.univ.filter fun i => v i ≠ 0).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hr : ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) ≤
        ((Finset.univ.filter fun i => u i ≠ 0).card : ℝ) + ((Finset.univ.filter fun i => v i ≠ 0).card : ℝ) := by
      exact_mod_cast hc
    exact hr
  have hφ2 : 1 ≤ goldenPhi ^ 2 := by nlinarith [goldenPhi_gt_one]
  -- Enumerate all 6 matrices in GL₂(𝔽₂) via the entries of E.1
  have hdet : E.1 0 0 * E.1 1 1 - E.1 0 1 * E.1 1 0 ≠ 0 := by
    have := E.2.ne_zero; rwa [Matrix.det_fin_two] at this
  have hcases :
      ((E.1 0 0 = 1 ∧ E.1 0 1 = 0 ∧ E.1 1 0 = 0 ∧ E.1 1 1 = 1) ∨
       (E.1 0 0 = 0 ∧ E.1 0 1 = 1 ∧ E.1 1 0 = 1 ∧ E.1 1 1 = 0) ∨
       (E.1 0 0 = 1 ∧ E.1 0 1 = 1 ∧ E.1 1 0 = 0 ∧ E.1 1 1 = 1) ∨
       (E.1 0 0 = 1 ∧ E.1 0 1 = 0 ∧ E.1 1 0 = 1 ∧ E.1 1 1 = 1) ∨
       (E.1 0 0 = 0 ∧ E.1 0 1 = 1 ∧ E.1 1 0 = 1 ∧ E.1 1 1 = 1) ∨
       (E.1 0 0 = 1 ∧ E.1 0 1 = 1 ∧ E.1 1 0 = 1 ∧ E.1 1 1 = 0)) := by
    have hdec : ∀ a b c d : ZMod 2, a * d - b * c ≠ 0 →
        ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
         (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
         (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
         (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
         (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
         (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0)) := by decide
    exact hdec _ _ _ _ hdet
  have h0_eq : ∀ i, o i 0 = E.1 0 0 * u i + E.1 0 1 * v i := by
    intro i; simp [o, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1_eq : ∀ i, o i 1 = E.1 1 0 * u i + E.1 1 1 * v i := by
    intro i; simp [o, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxy_sq : ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) ^ 2 ≤ (x + y) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hwt_add 2
  have hfc : ∀ (p q : α → Prop) [DecidablePred p] [DecidablePred q],
      (∀ i, p i ↔ q i) →
      ((Finset.univ.filter p).card : ℝ) = ((Finset.univ.filter q).card : ℝ) := fun p q _ _ hpq =>
    congrArg (fun s : Finset α => (s.card : ℝ)) (Finset.ext fun i => by simp [hpq i])
  rcases hcases with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ |
    ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ |
    ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
  · have hx' : x' = x := hfc _ _ fun i => by simp [h0_eq, h00, h01]
    have hy' : y' = y := hfc _ _ fun i => by simp [h1_eq, h10, h11]
    rw [hx', hy']; nlinarith
  · have hx' : x' = y := hfc _ _ fun i => by simp [h0_eq, h00, h01]
    have hy' : y' = x := hfc _ _ fun i => by simp [h1_eq, h10, h11]
    rw [hx', hy']; nlinarith
  · have hx' : x' = ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) :=
      hfc _ _ fun i => by simp [h0_eq, h00, h01]
    have hy' : y' = y := hfc _ _ fun i => by simp [h1_eq, h10, h11]
    rw [hx', hy']; linarith [hxy_sq, golden_sos x y]
  · have hx' : x' = x := hfc _ _ fun i => by simp [h0_eq, h00, h01]
    have hy' : y' = ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) :=
      hfc _ _ fun i => by simp [h1_eq, h10, h11]
    rw [hx', hy']; linarith [hxy_sq, golden_sos y x]
  · have hx' : x' = y := hfc _ _ fun i => by simp [h0_eq, h00, h01]
    have hy' : y' = ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) :=
      hfc _ _ fun i => by simp [h1_eq, h10, h11]
    rw [hx', hy']; linarith [hxy_sq, golden_sos x y]
  · have hx' : x' = ((Finset.univ.filter fun i => u i + v i ≠ 0).card : ℝ) :=
      hfc _ _ fun i => by simp [h0_eq, h00, h01]
    have hy' : y' = x := hfc _ _ fun i => by simp [h1_eq, h10, h11]
    rw [hx', hy']; linarith [hxy_sq, golden_sos y x]

/-- Linearity of `applyTwoGL2` over `ZMod 2`. -/
private lemma applyTwoGL2_sum {W : ℕ} (t : TwoGL2Gate W) {ι : Type*} (s : Finset ι)
    (f : ι → Fin W → ZMod 2) (c : ι → ZMod 2) :
    applyTwoGL2 t (fun q => ∑ i ∈ s, c i * f i q) =
      fun q => ∑ i ∈ s, c i * applyTwoGL2 t (f i) q := by
  ext q
  by_cases h2 : q = t.q2
  · subst h2
    simp only [applyTwoGL2, Function.update_self, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> (congr 1; ext i; ring)
  · by_cases h1 : q = t.q1
    · subst h1
      simp only [applyTwoGL2, Function.update_of_ne h2, Function.update_self, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> (congr 1; ext i; ring)
    · simp only [applyTwoGL2, Function.update_of_ne h2, Function.update_of_ne h1]

/-- Column-action formula for composing a linear map `f` after `applyTwoGL2 t`. -/
private lemma applyTwoGL2_comp_col {W : ℕ} (f : (Fin W → ZMod 2) →ₗ[ZMod 2] (Fin W → ZMod 2))
    (t : TwoGL2Gate W) (q : Fin W) :
    f (applyTwoGL2 t (Pi.single q 1)) =
      if q = t.q1 then t.E.1 0 0 • f (Pi.single t.q1 1) + t.E.1 1 0 • f (Pi.single t.q2 1)
      else if q = t.q2 then t.E.1 0 1 • f (Pi.single t.q1 1) + t.E.1 1 1 • f (Pi.single t.q2 1)
      else f (Pi.single q 1) := by
  by_cases h1 : q = t.q1
  · subst h1; simp only [↓reduceIte]
    have heq : applyTwoGL2 t (Pi.single t.q1 1) =
        t.E.1 0 0 • Pi.single t.q1 1 + t.E.1 1 0 • Pi.single t.q2 1 := by
      ext r
      by_cases hr2 : r = t.q2
      · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, t.hne.symm]
      · by_cases hr1 : r = t.q1
        · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2]
        · simp [applyTwoGL2, hr1, hr2]
    rw [heq, map_add, map_smul, map_smul]
  · by_cases h2 : q = t.q2
    · subst h2; simp only [h1, ↓reduceIte]
      have heq : applyTwoGL2 t (Pi.single t.q2 1) =
          t.E.1 0 1 • Pi.single t.q1 1 + t.E.1 1 1 • Pi.single t.q2 1 := by
        ext r
        by_cases hr2 : r = t.q2
        · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, t.hne.symm]
        · by_cases hr1 : r = t.q1
          · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2]
          · simp [applyTwoGL2, hr1, hr2]
      rw [heq, map_add, map_smul, map_smul]
    · simp only [h1, h2, ↓reduceIte]
      have heq : applyTwoGL2 t (Pi.single q 1) = Pi.single q 1 := by
        ext r
        by_cases hr2 : r = t.q2
        · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Ne.symm h1, Ne.symm h2]
        · by_cases hr1 : r = t.q1
          · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2, Ne.symm h1, Ne.symm h2]
          · simp [applyTwoGL2, hr1, hr2]
      rw [heq]

private def applyTwoGL2_lin {W : ℕ} (t : TwoGL2Gate W) :
    (Fin W → ZMod 2) →ₗ[ZMod 2] (Fin W → ZMod 2) :=
  { toFun := applyTwoGL2 t
    map_add' := fun u v => by
      ext r; by_cases h2 : r = t.q2
      · subst h2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · by_cases h1 : r = t.q1
        · subst h1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2]; ring
        · simp [applyTwoGL2, h1, h2]
    map_smul' := fun c u => by
      ext r; by_cases h2 : r = t.q2
      · subst h2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · by_cases h1 : r = t.q1
        · subst h1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2]; ring
        · simp [applyTwoGL2, h1, h2] }

private lemma applyGL2_lin {W : ℕ} (C : GL2Circuit W) :
    ∃ f : (Fin W → ZMod 2) →ₗ[ZMod 2] (Fin W → ZMod 2), ∀ v, f v = applyGL2 C v := by
  induction C with
  | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
  | cons L rs ih =>
    rcases ih with ⟨fr, hfr⟩
    have hL : ∀ gs : List (TwoGL2Gate W),
        ∃ fg : (Fin W → ZMod 2) →ₗ[ZMod 2] (Fin W → ZMod 2),
          ∀ v, fg v = gs.foldl (fun s t => applyTwoGL2 t s) v := by
      intro gs; induction gs with
      | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
      | cons t ts iht =>
        rcases iht with ⟨ft, hft⟩
        exact ⟨ft.comp (applyTwoGL2_lin t), fun v => by simp [List.foldl_cons, ← hft]; rfl⟩
    rcases hL L.gates with ⟨fL, hfL⟩
    exact ⟨fr.comp fL, fun v => by simp only [LinearMap.comp_apply, hfr, hfL]; rfl⟩

/-- Single-gate backward Golden-ratio `ℓ₂` energy bound (zero `a`-dilution). -/
private lemma gl2_energy_step_gate {N a : ℕ}
    (f : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2))
    (t : TwoGL2Gate (N + a)) :
    ∑ q : Fin (N + a), (physBitWt N (f (applyTwoGL2 t (Pi.single q 1))) : ℝ) ^ 2 ≤
      goldenPhi ^ 2 * ∑ q : Fin (N + a), (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 := by
  have hterm : ∀ q : Fin (N + a),
      (physBitWt N (f (applyTwoGL2 t (Pi.single q 1))) : ℝ) ^ 2 =
      if q = t.q1 ∨ q = t.q2 then (physBitWt N (f (applyTwoGL2 t (Pi.single q 1))) : ℝ) ^ 2
      else (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 := by
    intro q; by_cases h : q = t.q1 ∨ q = t.q2
    · simp [h]
    · push Not at h; simp [h, applyTwoGL2_comp_col f t q]
  have hpair :
      (physBitWt N (f (applyTwoGL2 t (Pi.single t.q1 1))) : ℝ) ^ 2 +
      (physBitWt N (f (applyTwoGL2 t (Pi.single t.q2 1))) : ℝ) ^ 2 ≤
      goldenPhi ^ 2 * ((physBitWt N (f (Pi.single t.q1 1)) : ℝ) ^ 2 +
                       (physBitWt N (f (Pi.single t.q2 1)) : ℝ) ^ 2) := by
    let Et : GL2 := ⟨t.E.1.transpose, by rw [Matrix.det_transpose]; exact t.E.2⟩
    let u : Fin N → ZMod 2 := fun i => f (Pi.single t.q1 1) (Fin.castAdd a i)
    let v : Fin N → ZMod 2 := fun i => f (Pi.single t.q2 1) (Fin.castAdd a i)
    have h := gl2_col_weight_step Et u v
    have h1 : ∀ i : Fin N, f (applyTwoGL2 t (Pi.single t.q1 1)) (Fin.castAdd a i) = Et.1.mulVec ![u i, v i] 0 := by
      intro i; simp [applyTwoGL2_comp_col f t t.q1, Et, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : ∀ i : Fin N, f (applyTwoGL2 t (Pi.single t.q2 1)) (Fin.castAdd a i) = Et.1.mulVec ![u i, v i] 1 := by
      intro i; simp [applyTwoGL2_comp_col f t t.q2, t.hne.symm, Et, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw1 : (physBitWt N (f (applyTwoGL2 t (Pi.single t.q1 1))) : ℝ) =
        ((Finset.univ.filter fun i : Fin N => Et.1.mulVec ![u i, v i] 0 ≠ 0).card : ℝ) := by
      simp only [physBitWt]; congr 2; ext i; simp [h1 i]
    have hw2 : (physBitWt N (f (applyTwoGL2 t (Pi.single t.q2 1))) : ℝ) =
        ((Finset.univ.filter fun i : Fin N => Et.1.mulVec ![u i, v i] 1 ≠ 0).card : ℝ) := by
      simp only [physBitWt]; congr 2; ext i; simp [h2 i]
    rw [hw1, hw2]; exact h
  -- Rewrite sums by splitting out {t.q1, t.q2}
  have hsplit : ∀ (g : Fin (N + a) → ℝ),
      ∑ q : Fin (N + a), g q = g t.q1 + g t.q2 + ∑ q ∈ Finset.univ.erase t.q1 |>.erase t.q2, g q := by
    intro g
    have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ t.q1)
    have h2 := Finset.add_sum_erase (Finset.univ.erase t.q1) g
      (Finset.mem_erase.mpr ⟨t.hne.symm, Finset.mem_univ t.q2⟩)
    linarith
  rw [hsplit (fun q => (physBitWt N (f (applyTwoGL2 t (Pi.single q 1))) : ℝ) ^ 2),
      hsplit (fun q => (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2)]
  have hrest : ∑ q ∈ (Finset.univ.erase t.q1).erase t.q2,
      (physBitWt N (f (applyTwoGL2 t (Pi.single q 1))) : ℝ) ^ 2 =
      ∑ q ∈ (Finset.univ.erase t.q1).erase t.q2,
      (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have h2 : q ≠ t.q2 := (Finset.mem_erase.mp hq).1
    have h1 : q ≠ t.q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    simp [applyTwoGL2_comp_col f t q, h1, h2]
  rw [hrest]
  have hφ2 : 1 ≤ goldenPhi ^ 2 := by nlinarith [goldenPhi_gt_one]
  have hnn : 0 ≤ ∑ q ∈ (Finset.univ.erase t.q1).erase t.q2,
      (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma gl2_energy_step_layer {N a : ℕ}
    (f : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2))
    (L : GL2Layer (N + a)) :
    ∑ q : Fin (N + a), (physBitWt N (f (L.gates.foldl (fun s t => applyTwoGL2 t s) (Pi.single q 1))) : ℝ) ^ 2 ≤
      goldenPhi ^ 2 * ∑ q : Fin (N + a), (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 := by
  have hS_bound : ∀ (ls : List (TwoGL2Gate (N + a)))
      (pw' : ls.Pairwise fun x y => Disjoint ({x.q1, x.q2} : Finset _) {y.q1, y.q2})
      (S : Finset (Fin (N + a))),
      (∀ t' ∈ ls, Disjoint ({t'.q1, t'.q2} : Finset _) Sᶜ) →
      ∑ q ∈ S, (physBitWt N (f (ls.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1))) : ℝ) ^ 2 ≤
        goldenPhi ^ 2 * ∑ q ∈ S, (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 := by
    intro ls; induction ls with
    | nil =>
      intro _ S _
      have hφ2 : 1 ≤ goldenPhi ^ 2 := by nlinarith [goldenPhi_gt_one]
      have hnn : 0 ≤ ∑ q ∈ S, (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp; nlinarith
    | cons g' rs ihr =>
      intro pw' S hsub; rw [List.pairwise_cons] at pw'
      have hq1S : g'.q1 ∈ S := by
        by_contra hn; exact Finset.disjoint_left.mp (hsub g' (by simp)) (by simp : g'.q1 ∈ _) (by simpa)
      have hq2S : g'.q2 ∈ S := by
        by_contra hn; exact Finset.disjoint_left.mp (hsub g' (by simp)) (by simp : g'.q2 ∈ _) (by simpa)
      have hS_split : ∀ (h : Fin (N + a) → ℝ),
          ∑ q ∈ S, h q = h g'.q1 + h g'.q2 + ∑ q ∈ (S.erase g'.q1).erase g'.q2, h q := by
        intro h
        have ha := Finset.add_sum_erase S h hq1S
        have hb := Finset.add_sum_erase (S.erase g'.q1) h (Finset.mem_erase.mpr ⟨g'.hne.symm, hq2S⟩)
        linarith
      have hrs_S := ihr pw'.2 ((S.erase g'.q1).erase g'.q2) fun t' ht' =>
        Finset.disjoint_left.mpr fun x hx hxc => by
          have hd := hsub t' (by simp [ht'])
          have hxS : x ∈ S := by
            by_contra hn; exact Finset.disjoint_left.mp hd hx (by simpa)
          have hne1 : x ≠ g'.q1 := fun h =>
            Finset.disjoint_left.mp (pw'.1 t' ht') (by simp [h]) hx
          have hne2 : x ≠ g'.q2 := fun h =>
            Finset.disjoint_left.mp (pw'.1 t' ht') (by simp [h]) hx
          exact Finset.mem_compl.mp hxc (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hxS⟩⟩)
      have hskip' : ∀ q : Fin (N + a), q ≠ g'.q1 → q ≠ g'.q2 →
          applyTwoGL2 g' (Pi.single q 1) = Pi.single q 1 := by
        intro q h1 h2; ext r
        by_cases hr2 : r = g'.q2
        · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1.symm, h2.symm]
        · by_cases hr1 : r = g'.q1
          · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2, h1.symm, h2.symm]
          · simp [applyTwoGL2, hr1, hr2]
      have hrs_fix' : ∀ q, (q = g'.q1 ∨ q = g'.q2) →
          rs.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1) = Pi.single q 1 := by
        intro q hq
        have hnot : ∀ t' ∈ rs, q ≠ t'.q1 ∧ q ≠ t'.q2 := fun t' ht' => by
          have hd := pw'.1 t' ht'
          have hqin : q ∈ ({g'.q1, g'.q2} : Finset _) := by rcases hq with rfl | rfl <;> simp
          exact ⟨fun h => Finset.disjoint_left.mp hd hqin (by simp [h]),
                 fun h => Finset.disjoint_left.mp hd hqin (by simp [h])⟩
        have hf : ∀ (us0 : List (TwoGL2Gate (N + a))), (∀ t' ∈ us0, q ≠ t'.q1 ∧ q ≠ t'.q2) →
            us0.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1) = Pi.single q 1 := by
          intro us0; induction us0 with
          | nil => intro _; rfl
          | cons u us ihu =>
            intro hn0; simp only [List.foldl_cons]
            have hn := hn0 u (by simp)
            have hu : applyTwoGL2 u (Pi.single q 1) = Pi.single q 1 := by
              ext r; by_cases hr2 : r = u.q2
              · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hn.1.symm, hn.2.symm]
              · by_cases hr1 : r = u.q1
                · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2, hn.1.symm, hn.2.symm]
                · simp [applyTwoGL2, hr1, hr2]
            rw [hu]; exact ihu (fun x hx => hn0 x (by simp [hx]))
        exact hf rs hnot
      have hfr_ex : ∃ fr : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2),
          ∀ v, fr v = f (rs.foldl (fun s t' => applyTwoGL2 t' s) v) := by
        have hL' : ∀ ls' : List (TwoGL2Gate (N + a)),
            ∃ fl : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2),
              ∀ v, fl v = ls'.foldl (fun s t' => applyTwoGL2 t' s) v := by
          intro ls'; induction ls' with
          | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
          | cons u us ihu =>
            rcases ihu with ⟨fu, hfu⟩
            exact ⟨fu.comp (applyTwoGL2_lin u), fun v => by simp [List.foldl_cons, ← hfu]; rfl⟩
        rcases hL' rs with ⟨fl, hfl⟩; exact ⟨f.comp fl, fun v => by simp [hfl]⟩
      rcases hfr_ex with ⟨fr, hfr⟩
      have hgp : (physBitWt N (fr (applyTwoGL2 g' (Pi.single g'.q1 1))) : ℝ) ^ 2 +
          (physBitWt N (fr (applyTwoGL2 g' (Pi.single g'.q2 1))) : ℝ) ^ 2 ≤
          goldenPhi ^ 2 * ((physBitWt N (f (Pi.single g'.q1 1)) : ℝ) ^ 2 +
                           (physBitWt N (f (Pi.single g'.q2 1)) : ℝ) ^ 2) := by
        let Eg : GL2 := ⟨g'.E.1.transpose, by rw [Matrix.det_transpose]; exact g'.E.2⟩
        let u : Fin N → ZMod 2 := fun i => f (Pi.single g'.q1 1) (Fin.castAdd a i)
        let v : Fin N → ZMod 2 := fun i => f (Pi.single g'.q2 1) (Fin.castAdd a i)
        have h := gl2_col_weight_step Eg u v
        have hf1 : fr (Pi.single g'.q1 1) = f (Pi.single g'.q1 1) := by rw [hfr, hrs_fix' _ (Or.inl rfl)]
        have hf2 : fr (Pi.single g'.q2 1) = f (Pi.single g'.q2 1) := by rw [hfr, hrs_fix' _ (Or.inr rfl)]
        have hc1 : ∀ i : Fin N, fr (applyTwoGL2 g' (Pi.single g'.q1 1)) (Fin.castAdd a i) = Eg.1.mulVec ![u i, v i] 0 := by
          intro i; simp [applyTwoGL2_comp_col fr g' g'.q1, hf1, hf2, Eg, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hc2 : ∀ i : Fin N, fr (applyTwoGL2 g' (Pi.single g'.q2 1)) (Fin.castAdd a i) = Eg.1.mulVec ![u i, v i] 1 := by
          intro i; simp [applyTwoGL2_comp_col fr g' g'.q2, g'.hne.symm, hf1, hf2, Eg, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hw1 : (physBitWt N (fr (applyTwoGL2 g' (Pi.single g'.q1 1))) : ℝ) =
            ((Finset.univ.filter fun i : Fin N => Eg.1.mulVec ![u i, v i] 0 ≠ 0).card : ℝ) := by
          simp only [physBitWt]; congr 2; ext i; simp [hc1 i]
        have hw2 : (physBitWt N (fr (applyTwoGL2 g' (Pi.single g'.q2 1))) : ℝ) =
            ((Finset.univ.filter fun i : Fin N => Eg.1.mulVec ![u i, v i] 1 ≠ 0).card : ℝ) := by
          simp only [physBitWt]; congr 2; ext i; simp [hc2 i]
        rw [hw1, hw2]; exact h
      change ∑ q ∈ S, (physBitWt N (f (rs.foldl (fun s t' => applyTwoGL2 t' s) (applyTwoGL2 g' (Pi.single q 1)))) : ℝ) ^ 2 ≤ _
      simp_rw [← hfr]
      rw [hS_split (fun q => (physBitWt N (fr (applyTwoGL2 g' (Pi.single q 1))) : ℝ) ^ 2),
          hS_split (fun q => (physBitWt N (f (Pi.single q 1)) : ℝ) ^ 2)]
      have hrest' : ∑ q ∈ (S.erase g'.q1).erase g'.q2, (physBitWt N (fr (applyTwoGL2 g' (Pi.single q 1))) : ℝ) ^ 2 =
          ∑ q ∈ (S.erase g'.q1).erase g'.q2, (physBitWt N (f (rs.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1))) : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hskip' q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (Finset.mem_erase.mp hq).1, hfr]
      rw [hrest']; linarith
  exact hS_bound L.gates L.disjoint Finset.univ (fun _ _ => by simp)

/-- Total physical `ℓ₂` energy bound for any `GL₂(𝔽₂)` circuit (zero `a`-dilution). -/
lemma gl2_circuit_energy_bound {N a : ℕ} (C : GL2Circuit (N + a)) :
    ∑ q : Fin (N + a), (physBitWt N (applyGL2 C (Pi.single q 1)) : ℝ) ^ 2 ≤
      (N : ℝ) * goldenPhi ^ (2 * C.length) := by
  induction C with
  | nil =>
    have hsum : ∑ q : Fin (N + a), (physBitWt N (Pi.single q (1 : ZMod 2)) : ℝ) ^ 2 = (N : ℝ) := by
      have hterm : ∀ q : Fin (N + a),
          (physBitWt N (Pi.single q (1 : ZMod 2)) : ℝ) ^ 2 = if q.1 < N then 1 else 0 := by
        intro q; by_cases h : q.1 < N
        · have heq : (Finset.univ.filter fun i : Fin N => (Pi.single q (1 : ZMod 2) : Fin (N + a) → ZMod 2) (Fin.castAdd a i) ≠ 0) =
              {⟨q.1, h⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Fin.ext_iff, Fin.val_castAdd]
          rw [physBitWt, heq]; simp [h]
        · have heq : (Finset.univ.filter fun i : Fin N => (Pi.single q (1 : ZMod 2) : Fin (N + a) → ZMod 2) (Fin.castAdd a i) ≠ 0) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_not, Pi.single_apply]
            have : Fin.castAdd a i ≠ q := fun hi => h (by have := congrArg Fin.val hi; dsimp at this; omega)
            rw [ite_eq_right this]
          rw [physBitWt, heq]; simp [h]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun q : Fin (N + a) => q.1 < N).card = N := by
        have := Finset.card_image_of_injective (Finset.univ : Finset (Fin N)) (Fin.castAdd_injective N a)
        have himg : (Finset.univ.image (Fin.castAdd a) : Finset (Fin (N + a))) =
            Finset.univ.filter fun q : Fin (N + a) => q.1 < N := by
          ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hq => ⟨⟨q.1, hq⟩, Fin.ext rfl⟩⟩
        rw [← himg, this]; simp
      exact_mod_cast hcard
    simpa [applyGL2] using hsum.le
  | cons L rs ih =>
    rcases applyGL2_lin rs with ⟨fr, hfr⟩
    have hstep := gl2_energy_step_layer fr L
    have hrew : ∀ q : Fin (N + a),
        applyGL2 (L :: rs) (Pi.single q 1) = fr (L.gates.foldl (fun s t => applyTwoGL2 t s) (Pi.single q 1)) := by
      intro q; rw [hfr]; rfl
    simp_rw [hrew]
    have ih' : ∑ q : Fin (N + a), (physBitWt N (fr (Pi.single q 1)) : ℝ) ^ 2 ≤
        (N : ℝ) * goldenPhi ^ (2 * rs.length) := by simpa [hfr] using ih
    calc ∑ q : Fin (N + a), (physBitWt N (fr (L.gates.foldl (fun s t => applyTwoGL2 t s) (Pi.single q 1))) : ℝ) ^ 2
        ≤ goldenPhi ^ 2 * ∑ q : Fin (N + a), (physBitWt N (fr (Pi.single q 1)) : ℝ) ^ 2 := hstep
      _ ≤ goldenPhi ^ 2 * ((N : ℝ) * goldenPhi ^ (2 * rs.length)) :=
          mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
      _ = (N : ℝ) * goldenPhi ^ (2 * (L :: rs).length) := by simp; ring

private def dualCircuit {W : ℕ} (C : GL2Circuit W) : GL2Circuit W :=
  C.map fun L =>
    { gates := L.gates.map fun t => ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩
      disjoint := by rw [List.pairwise_map]; exact L.disjoint }

private lemma applyGL2_dualCircuit {W : ℕ} (C : GL2Circuit W) (v : Fin W → ZMod 2) :
    applyGL2 (dualCircuit C) v = applyGL2Dual C v := by
  induction C generalizing v with
  | nil => rfl
  | cons L rs ih =>
    have hL : ∀ s, (L.gates.map fun t => ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩).foldl (fun s' t => applyTwoGL2 t s') s =
        L.gates.foldl (fun s' t => applyTwoGL2 ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩ s') s := by
      intro s; induction L.gates generalizing s with
      | nil => rfl
      | cons g gs ihg => exact ihg _
    change applyGL2 (dualCircuit rs) ((L.gates.map fun t => ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩).foldl (fun s' t => applyTwoGL2 t s') v) =
      applyGL2Dual rs (L.gates.foldl (fun s' t => applyTwoGL2 ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩ s') v)
    rw [hL, ih]

/-- **Tier 3 (`GL₂(𝔽₂)`)**: Golden-ratio depth wall `K · max(d_X, d_Z)² ≤ N · φ^{2D}`. -/
theorem gl2_golden_depth_bound_proved {N K dX dZ a : ℕ} (C : GL2Circuit (N + a))
    (loc : Fin K ↪ Fin (N + a))
    (hX : ∀ j : Fin K, dX ≤ physBitWt N (applyGL2 C (Pi.single (loc j) 1)))
    (hZ : ∀ j : Fin K, dZ ≤ physBitWt N (applyGL2Dual C (Pi.single (loc j) 1))) :
    (K : ℝ) * ((max dX dZ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) * goldenPhi ^ (2 * C.length) := by
  have hbound : ∀ (C' : GL2Circuit (N + a)) (d : ℕ),
      (∀ j : Fin K, d ≤ physBitWt N (applyGL2 C' (Pi.single (loc j) 1))) →
      (K : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) * goldenPhi ^ (2 * C'.length) := by
    intro C' d hd
    calc (K : ℝ) * (d : ℝ) ^ 2
        = ∑ _j : Fin K, (d : ℝ) ^ 2 := by simp
      _ ≤ ∑ j : Fin K, (physBitWt N (applyGL2 C' (Pi.single (loc j) 1)) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd j) 2
      _ = ∑ q ∈ Finset.univ.image loc, (physBitWt N (applyGL2 C' (Pi.single q 1)) : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h => loc.injective h)]
      _ ≤ ∑ q : Fin (N + a), (physBitWt N (applyGL2 C' (Pi.single q 1)) : ℝ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ (N : ℝ) * goldenPhi ^ (2 * C'.length) := gl2_circuit_energy_bound C'
  have hbX := hbound C dX hX
  have hbZ := hbound (dualCircuit C) dZ (fun j => by rw [applyGL2_dualCircuit]; exact hZ j)
  have hlen : (dualCircuit C).length = C.length := by simp [dualCircuit]
  rw [hlen] at hbZ
  rcases le_total dX dZ with h | h
  · simpa [max_eq_right h] using hbZ
  · simpa [max_eq_left h] using hbX

/-! ## Exact `k`-Step `GL₂(𝔽₂)` JSR = `φ^k` and Polarity-Balanced `(5/2)`-SOS Wall -/

private lemma fib_real_sq (k : ℕ) :
    let F : ℕ → ℝ := fun n => (Nat.fib n : ℝ)
    F (2 * k - 1) * F (2 * k + 1) - F (2 * k) ^ 2 = (if k = 0 then 0 else 1) := by
  intro F
  cases k with
  | zero => simp [F]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hidx]
    -- Cassini's identity for all n: fib n * fib (n+2) - fib (n+1)^2 = (-1)^(n+1)
    have hcass : ∀ n : ℕ, (Nat.fib n : ℝ) * (Nat.fib (n + 2) : ℝ) - (Nat.fib (n + 1) : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by
      intro n; induction n with
      | zero => norm_num [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
      | succ r ih =>
        have h1 : (Nat.fib (r + 3) : ℝ) = (Nat.fib (r + 1) : ℝ) + (Nat.fib (r + 2) : ℝ) := by
          exact_mod_cast Nat.fib_add_two (n := r + 1)
        have h2 : (Nat.fib (r + 2) : ℝ) = (Nat.fib r : ℝ) + (Nat.fib (r + 1) : ℝ) := by
          exact_mod_cast Nat.fib_add_two (n := r)
        have : (-1 : ℝ) ^ (r + 2) = -((-1 : ℝ) ^ (r + 1)) := by rw [pow_succ]; ring
        rw [this]; rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega]
        nlinarith [ih, h1, h2]
    have := hcass (2 * m + 1)
    have heven : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rw [heven] at this
    simpa [F, show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using this

private lemma lucas_eq_phi_pow (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n - 1) : ℝ) + (Nat.fib (n + 1) : ℝ) = goldenPhi ^ n + (-goldenPhi⁻¹) ^ n := by
  have hrec : ∀ m : ℕ,
      (Nat.fib m : ℝ) + (Nat.fib (m + 2) : ℝ) = goldenPhi ^ (m + 1) + (-goldenPhi⁻¹) ^ (m + 1) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 =>
        have h0 := goldenPhi_inv
        rw [Nat.fib_zero, Nat.fib_two, pow_one, pow_one]; norm_num; linarith
      | 1 =>
        have h1 := goldenPhi_sq; have h2 := goldenPhi_inv
        have hsq : (-goldenPhi⁻¹) ^ 2 = (goldenPhi - 1) ^ 2 := by rw [neg_sq, h2]
        rw [Nat.fib_one, show Nat.fib 3 = 2 by decide, hsq]
        norm_num; linarith [h1]
      | r + 2 =>
        have ih1 := ih r (by omega)
        have ih2 := ih (r + 1) (by omega)
        have hf1 : (Nat.fib (r + 2) : ℝ) = (Nat.fib r : ℝ) + (Nat.fib (r + 1) : ℝ) := by
          exact_mod_cast Nat.fib_add_two (n := r)
        have hf2 : (Nat.fib (r + 4) : ℝ) = (Nat.fib (r + 2) : ℝ) + (Nat.fib (r + 3) : ℝ) := by
          exact_mod_cast Nat.fib_add_two (n := r + 2)
        have hp : goldenPhi ^ (r + 3) = goldenPhi ^ (r + 2) + goldenPhi ^ (r + 1) := by
          calc goldenPhi ^ (r + 3) = goldenPhi ^ (r + 1) * goldenPhi ^ 2 := by ring
            _ = goldenPhi ^ (r + 1) * (goldenPhi + 1) := by rw [goldenPhi_sq]
            _ = goldenPhi ^ (r + 2) + goldenPhi ^ (r + 1) := by ring
        have hq : (-goldenPhi⁻¹) ^ (r + 3) = (-goldenPhi⁻¹) ^ (r + 2) + (-goldenPhi⁻¹) ^ (r + 1) := by
          have hinv_sq : (-goldenPhi⁻¹) ^ 2 = (-goldenPhi⁻¹) + 1 := by
            have := goldenPhi_inv; have := goldenPhi_sq; nlinarith
          calc (-goldenPhi⁻¹) ^ (r + 3) = (-goldenPhi⁻¹) ^ (r + 1) * (-goldenPhi⁻¹) ^ 2 := by ring
            _ = (-goldenPhi⁻¹) ^ (r + 1) * ((-goldenPhi⁻¹) + 1) := by rw [hinv_sq]
            _ = (-goldenPhi⁻¹) ^ (r + 2) + (-goldenPhi⁻¹) ^ (r + 1) := by ring
        linarith
  cases n with
  | zero => omega
  | succ m => simpa [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] using hrec m

private lemma gl2AltProd_eq_fib (k : ℕ) (hk : 1 ≤ k) :
    (gl2AltProd k).transpose * gl2AltProd k =
      ![![(Nat.fib (2 * k - 1) : ℝ), (Nat.fib (2 * k) : ℝ)],
        ![(Nat.fib (2 * k) : ℝ), (Nat.fib (2 * k + 1) : ℝ)]] := by
  have hentries : ∀ m : ℕ, 1 ≤ m →
      (m % 2 = 0 → gl2AltProd m = Matrix.of ![![(Nat.fib (m - 1) : ℝ), (Nat.fib m : ℝ)],
                                              ![(Nat.fib m : ℝ), (Nat.fib (m + 1) : ℝ)]]) ∧
      (m % 2 = 1 → gl2AltProd m = Matrix.of ![![(Nat.fib m : ℝ), (Nat.fib (m + 1) : ℝ)],
                                              ![(Nat.fib (m - 1) : ℝ), (Nat.fib m : ℝ)]]) := by
    intro m hm; induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        refine ⟨fun h => by norm_num at h, fun _ => ?_⟩
        rw [show gl2AltProd 1 = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] * 1 from rfl, Matrix.mul_one]
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Nat.fib_zero, Nat.fib_one, Nat.fib_two]
      | succ s =>
        have ihs := ih (by omega)
        constructor
        · intro hev
          have hodd : (s + 1) % 2 = 1 := by omega
          have hr_ne : (s + 1) % 2 ≠ 0 := by omega
          have hstep : gl2AltProd (s + 2) = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] * gl2AltProd (s + 1) := by
            simp only [gl2AltProd, hr_ne, ↓reduceIte]; rfl
          rw [hstep, ihs.2 hodd]
          have hf1 : (Nat.fib (s + 3) : ℝ) = (Nat.fib (s + 1) : ℝ) + (Nat.fib (s + 2) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := s + 1)
          have hf0 : (Nat.fib (s + 2) : ℝ) = (Nat.fib s : ℝ) + (Nat.fib (s + 1) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := s)
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]; linarith [hf0, hf1])
        · intro hodd
          have hev : (s + 1) % 2 = 0 := by omega
          have hstep : gl2AltProd (s + 2) = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] * gl2AltProd (s + 1) := by
            simp only [gl2AltProd, hev, ↓reduceIte]; rfl
          rw [hstep, ihs.1 hev]
          have hf1 : (Nat.fib (s + 3) : ℝ) = (Nat.fib (s + 1) : ℝ) + (Nat.fib (s + 2) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := s + 1)
          have hf0 : (Nat.fib (s + 2) : ℝ) = (Nat.fib s : ℝ) + (Nat.fib (s + 1) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := s)
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]; linarith [hf0, hf1])
  have hdbl : ∀ m : ℕ, 1 ≤ m →
      (Nat.fib (m + 1) : ℝ) ^ 2 + (Nat.fib m : ℝ) ^ 2 = (Nat.fib (2 * m + 1) : ℝ) ∧
      (Nat.fib m : ℝ) ^ 2 + (Nat.fib (m - 1) : ℝ) ^ 2 = (Nat.fib (2 * m - 1) : ℝ) ∧
      (Nat.fib m : ℝ) * ((Nat.fib (m + 1) : ℝ) + (Nat.fib (m - 1) : ℝ)) = (Nat.fib (2 * m) : ℝ) := by
    intro m hm
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
    have hpow : ∀ n : ℕ, 1 ≤ n →
        A ^ n = Matrix.of ![![(Nat.fib (n + 1) : ℝ), (Nat.fib n : ℝ)],
                            ![(Nat.fib n : ℝ), (Nat.fib (n - 1) : ℝ)]] := by
      intro n hn; induction n with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [A, Nat.fib_zero, Nat.fib_one, Nat.fib_two]
        | succ s =>
          rw [pow_succ, ih (by omega)]
          have hf1 : (Nat.fib (s + 3) : ℝ) = (Nat.fib (s + 1) : ℝ) + (Nat.fib (s + 2) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := s + 1)
          have hf0 : (Nat.fib (s + 2) : ℝ) = (Nat.fib s : ℝ) + (Nat.fib (s + 1) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := s)
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]; linarith [hf0, hf1])
    have heq : A ^ (2 * m) = A ^ m * A ^ m := by rw [← pow_add, show m + m = 2 * m by omega]
    rw [hpow (2 * m) (by omega), hpow m hm] at heq
    have h00 := congrFun (congrFun heq 0) 0
    have h11 := congrFun (congrFun heq 1) 1
    have h01 := congrFun (congrFun heq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have ⟨hd1, hd2, hd3⟩ := hdbl k hk
  rcases Nat.mod_two_eq_zero_or_one k with hev | hodd
  · rw [(hentries k hk).1 hev]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hd1, hd2, hd3])
  · rw [(hentries k hk).2 hodd]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hd1, hd2, hd3])

/-- Exact `k`-step `GL₂(𝔽₂)` JSR `‖M_k‖₂ = φ^k` and polarity-balanced `(5/2)`-SOS wall. -/
theorem gl2_kstep_jsr_and_polarity_wall_proved :
    (∀ k : ℕ, 1 ≤ k → let G := (gl2AltProd k).transpose * gl2AltProd k
      G.det = 1 ∧ G.trace = goldenPhi ^ (2 * k) + goldenPhi⁻¹ ^ (2 * k) ∧
      (∀ v : Fin 2 → ℝ, ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 ≤ goldenPhi ^ (2 * k) * ∑ i, (v i) ^ 2) ∧
      (∃ v : Fin 2 → ℝ, (∑ i, (v i) ^ 2) ≠ 0 ∧
        ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 = goldenPhi ^ (2 * k) * ∑ i, (v i) ^ 2)) ∧
    (∀ {N K dX dZ a : ℕ} (C : GL2Circuit (N + a)) (loc : Fin K ↪ Fin (N + a)),
      IsPolarityBalanced N C →
      (∀ j : Fin K, dX ≤ physBitWt N (applyGL2 C (Pi.single (loc j) 1))) →
      (∀ j : Fin K, dZ ≤ physBitWt N (applyGL2Dual C (Pi.single (loc j) 1))) →
      (K : ℝ) * ((dX : ℝ) ^ 2 + (dZ : ℝ) ^ 2) ≤ 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ C.length) := by
  constructor
  · intro k hk
    dsimp only
    set G := (gl2AltProd k).transpose * gl2AltProd k
    have hGf : G = ![![(Nat.fib (2 * k - 1) : ℝ), (Nat.fib (2 * k) : ℝ)],
                     ![(Nat.fib (2 * k) : ℝ), (Nat.fib (2 * k + 1) : ℝ)]] := gl2AltProd_eq_fib k hk
    have hdet : G.det = 1 := by
      have hG00 : G 0 0 = (Nat.fib (2 * k - 1) : ℝ) := by rw [hGf]; rfl
      have hG01 : G 0 1 = (Nat.fib (2 * k) : ℝ) := by rw [hGf]; rfl
      have hG10 : G 1 0 = (Nat.fib (2 * k) : ℝ) := by rw [hGf]; rfl
      have hG11 : G 1 1 = (Nat.fib (2 * k + 1) : ℝ) := by rw [hGf]; rfl
      rw [Matrix.det_fin_two, hG00, hG01, hG10, hG11]
      have h := fib_real_sq k; simp [show k ≠ 0 by omega] at h; linarith
    have htr : G.trace = goldenPhi ^ (2 * k) + goldenPhi⁻¹ ^ (2 * k) := by
      have hG00 : G 0 0 = (Nat.fib (2 * k - 1) : ℝ) := by rw [hGf]; rfl
      have hG11 : G 1 1 = (Nat.fib (2 * k + 1) : ℝ) := by rw [hGf]; rfl
      rw [Matrix.trace_fin_two, hG00, hG11]
      have h := lucas_eq_phi_pow (2 * k) (by omega)
      have hev : (-goldenPhi⁻¹) ^ (2 * k) = goldenPhi⁻¹ ^ (2 * k) := by
        rw [pow_mul, pow_mul]; norm_num
      linarith
    set lam1 := goldenPhi ^ (2 * k)
    set lam2 := goldenPhi⁻¹ ^ (2 * k)
    have hlam1_ge_lam2 : lam2 ≤ lam1 := by
      apply pow_le_pow_left₀ (inv_nonneg.mpr goldenPhi_pos.le)
      have := goldenPhi_inv; have := goldenPhi_gt_one; linarith
    have hlam_mul : lam1 * lam2 = 1 := by
      rw [show lam1 = goldenPhi ^ (2 * k) from rfl, show lam2 = goldenPhi⁻¹ ^ (2 * k) from rfl,
        ← mul_pow, mul_inv_cancel₀ goldenPhi_pos.ne', one_pow]
    have hquad : ∀ v : Fin 2 → ℝ, ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 =
        G 0 0 * v 0 ^ 2 + 2 * G 0 1 * v 0 * v 1 + G 1 1 * v 1 ^ 2 := by
      intro v
      have hsym : G 1 0 = G 0 1 := by rw [hGf]; rfl
      have h1 : ∑ i : Fin 2, ((gl2AltProd k).mulVec v i) ^ 2 = dotProduct v (G.mulVec v) := by
        rw [show G = (gl2AltProd k).transpose * gl2AltProd k from rfl, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose]; simp [dotProduct, sq]
      rw [h1]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
    have hnorm_le : ∀ v : Fin 2 → ℝ, ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 ≤ lam1 * ∑ i, (v i) ^ 2 := by
      intro v; rw [hquad v]; simp only [Fin.sum_univ_two]
      have hdisc : (lam1 - G 0 0) * (lam1 - G 1 1) = G 0 1 ^ 2 := by
        have ht : G 0 0 + G 1 1 = lam1 + lam2 := by rw [← htr, Matrix.trace_fin_two]
        have hd : G 0 0 * G 1 1 - G 0 1 ^ 2 = 1 := by
          have hsym : G 1 0 = G 0 1 := by rw [hGf]; rfl
          rw [Matrix.det_fin_two, hsym] at hdet; linarith
        linear_combination -lam1 * ht + hd - hlam_mul
      have ha_nn : 0 ≤ lam1 - G 0 0 := by
        have hd : G 0 0 * G 1 1 - G 0 1 ^ 2 = 1 := by
          have hsym : G 1 0 = G 0 1 := by rw [hGf]; rfl
          rw [Matrix.det_fin_two, hsym] at hdet; linarith
        have ht : G 0 0 + G 1 1 = lam1 + lam2 := by rw [← htr, Matrix.trace_fin_two]
        nlinarith [sq_nonneg (G 0 1), hlam_mul, hlam1_ge_lam2]
      have hb_nn : 0 ≤ lam1 - G 1 1 := by
        have ht : G 0 0 + G 1 1 = lam1 + lam2 := by rw [← htr, Matrix.trace_fin_two]
        nlinarith [hdisc, sq_nonneg (G 0 1), hlam_mul, hlam1_ge_lam2]
      by_cases h0 : lam1 - G 0 0 = 0
      · have hg01 : G 0 1 = 0 := by rw [h0, zero_mul] at hdisc; nlinarith
        rw [hg01]; nlinarith [sq_nonneg (v 1)]
      · have hp : 0 < lam1 - G 0 0 := lt_of_le_of_ne ha_nn (Ne.symm h0)
        have : (lam1 - G 0 0) * ((lam1 - G 0 0) * v 0 ^ 2 - 2 * G 0 1 * v 0 * v 1 + (lam1 - G 1 1) * v 1 ^ 2) =
            ((lam1 - G 0 0) * v 0 - G 0 1 * v 1) ^ 2 := by nlinarith [hdisc]
        nlinarith [sq_nonneg ((lam1 - G 0 0) * v 0 - G 0 1 * v 1)]
    have heig : ∃ v : Fin 2 → ℝ, (∑ i, (v i) ^ 2) ≠ 0 ∧ ∑ i, ((gl2AltProd k).mulVec v i) ^ 2 = lam1 * ∑ i, (v i) ^ 2 := by
      have hdisc : (lam1 - G 0 0) * (lam1 - G 1 1) = G 0 1 ^ 2 := by
        have ht : G 0 0 + G 1 1 = lam1 + lam2 := by rw [← htr, Matrix.trace_fin_two]
        have hd : G 0 0 * G 1 1 - G 0 1 ^ 2 = 1 := by
          have hsym : G 1 0 = G 0 1 := by rw [hGf]; rfl
          rw [Matrix.det_fin_two, hsym] at hdet; linarith
        linear_combination -lam1 * ht + hd - hlam_mul
      have hG01_pos : 0 < G 0 1 := by
        have : G 0 1 = (Nat.fib (2 * k) : ℝ) := by rw [hGf]; rfl
        rw [this]; exact Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
      refine ⟨![G 0 1, lam1 - G 0 0], ?_, ?_⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        positivity
      · rw [hquad]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -(lam1 - G 0 0) * hdisc
    exact ⟨hdet, htr, hnorm_le, heig⟩
  · -- Polarity-balanced (5/2)-SOS wall!
    intro N K dX dZ a C loc hpol hX hZ
    -- Prove combined X + Z energy ≤ 2 N * (5/2)^D by induction on C from the right (suffixes)
    have hpol_step : ∀ (gs : List (TwoGL2Gate (N + a)))
        (pw : gs.Pairwise fun x y => Disjoint ({x.q1, x.q2} : Finset _) {y.q1, y.q2})
        (fX fZ : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2))
        (hpb : ∀ t ∈ gs,
          (t.E.1 1 0 = 1 ∧ t.E.1 1 1 = 1 →
            physBitWt N (fX (Pi.single t.q1 1)) ≥ physBitWt N (fZ (Pi.single t.q1 1)) ∧
            physBitWt N (fZ (Pi.single t.q2 1)) ≥ physBitWt N (fX (Pi.single t.q2 1))) ∧
          (t.E.1 0 0 = 1 ∧ t.E.1 0 1 = 1 →
            physBitWt N (fX (Pi.single t.q2 1)) ≥ physBitWt N (fZ (Pi.single t.q2 1)) ∧
            physBitWt N (fZ (Pi.single t.q1 1)) ≥ physBitWt N (fX (Pi.single t.q1 1)))),
        ∑ q : Fin (N + a), ((physBitWt N (fX (gs.foldl (fun s t => applyTwoGL2 t s) (Pi.single q 1))) : ℝ) ^ 2 +
          (physBitWt N (fZ (gs.foldl (fun s t => applyTwoGL2 ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩ s) (Pi.single q 1))) : ℝ) ^ 2) ≤
        ((5 : ℝ) / 2) * ∑ q : Fin (N + a), ((physBitWt N (fX (Pi.single q 1)) : ℝ) ^ 2 +
          (physBitWt N (fZ (Pi.single q 1)) : ℝ) ^ 2) := by
      intro gs pw fX fZ hpb
      have hS_bound : ∀ (ls : List (TwoGL2Gate (N + a)))
          (pw' : ls.Pairwise fun x y => Disjoint ({x.q1, x.q2} : Finset _) {y.q1, y.q2})
          (S : Finset (Fin (N + a))),
          (∀ t' ∈ ls, Disjoint ({t'.q1, t'.q2} : Finset _) Sᶜ) →
          (∀ t' ∈ ls,
            (t'.E.1 1 0 = 1 ∧ t'.E.1 1 1 = 1 →
              physBitWt N (fX (Pi.single t'.q1 1)) ≥ physBitWt N (fZ (Pi.single t'.q1 1)) ∧
              physBitWt N (fZ (Pi.single t'.q2 1)) ≥ physBitWt N (fX (Pi.single t'.q2 1))) ∧
            (t'.E.1 0 0 = 1 ∧ t'.E.1 0 1 = 1 →
              physBitWt N (fX (Pi.single t'.q2 1)) ≥ physBitWt N (fZ (Pi.single t'.q2 1)) ∧
              physBitWt N (fZ (Pi.single t'.q1 1)) ≥ physBitWt N (fX (Pi.single t'.q1 1)))) →
          ∑ q ∈ S, ((physBitWt N (fX (ls.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1))) : ℝ) ^ 2 +
            (physBitWt N (fZ (ls.foldl (fun s t' => applyTwoGL2 ⟨t'.q1, t'.q2, t'.hne, gl2InvT t'.E⟩ s) (Pi.single q 1))) : ℝ) ^ 2) ≤
          ((5 : ℝ) / 2) * ∑ q ∈ S, ((physBitWt N (fX (Pi.single q 1)) : ℝ) ^ 2 +
            (physBitWt N (fZ (Pi.single q 1)) : ℝ) ^ 2) := by
        intro ls; induction ls with
        | nil =>
          intro _ S _ _
          have hnn : 0 ≤ ∑ q ∈ S, ((physBitWt N (fX (Pi.single q 1)) : ℝ) ^ 2 +
              (physBitWt N (fZ (Pi.single q 1)) : ℝ) ^ 2) :=
            Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
          simp; nlinarith
        | cons u us ihu =>
            intro pw' S hsub hpb'; rw [List.pairwise_cons] at pw'
            have h1S : u.q1 ∈ S := by by_contra hn; exact Finset.disjoint_left.mp (hsub u (by simp)) (by simp : u.q1 ∈ _) (by simpa)
            have h2S : u.q2 ∈ S := by by_contra hn; exact Finset.disjoint_left.mp (hsub u (by simp)) (by simp : u.q2 ∈ _) (by simpa)
            have hsplitS : ∀ (h : Fin (N + a) → ℝ),
                ∑ q ∈ S, h q = h u.q1 + h u.q2 + ∑ q ∈ (S.erase u.q1).erase u.q2, h q := by
              intro h
              have ha := Finset.add_sum_erase S h h1S
              have hb := Finset.add_sum_erase (S.erase u.q1) h (Finset.mem_erase.mpr ⟨u.hne.symm, h2S⟩)
              linarith
            have hrest := ihu pw'.2 ((S.erase u.q1).erase u.q2)
              (fun t' ht' => Finset.disjoint_left.mpr fun x hx hxc => by
                have hxS : x ∈ S := by by_contra hn; exact Finset.disjoint_left.mp (hsub t' (by simp [ht'])) hx (by simpa)
                have hne1 : x ≠ u.q1 := fun h => Finset.disjoint_left.mp (pw'.1 t' ht') (by simp [h]) hx
                have hne2 : x ≠ u.q2 := fun h => Finset.disjoint_left.mp (pw'.1 t' ht') (by simp [h]) hx
                exact Finset.mem_compl.mp hxc (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hxS⟩⟩))
              (fun t' ht' => hpb' t' (by simp [ht']))
            have hfixu : ∀ q, (q = u.q1 ∨ q = u.q2) →
                us.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1) = Pi.single q 1 ∧
                us.foldl (fun s t' => applyTwoGL2 ⟨t'.q1, t'.q2, t'.hne, gl2InvT t'.E⟩ s) (Pi.single q 1) = Pi.single q 1 := by
              intro q hq
              have hnot : ∀ t' ∈ us, q ≠ t'.q1 ∧ q ≠ t'.q2 := fun t' ht' => by
                have hqin : q ∈ ({u.q1, u.q2} : Finset _) := by rcases hq with rfl | rfl <;> simp
                exact ⟨fun h => Finset.disjoint_left.mp (pw'.1 t' ht') hqin (by simp [h]),
                       fun h => Finset.disjoint_left.mp (pw'.1 t' ht') hqin (by simp [h])⟩
              have hf : ∀ (gfn : TwoGL2Gate (N + a) → GL2),
                  us.foldl (fun s t' => applyTwoGL2 ⟨t'.q1, t'.q2, t'.hne, gfn t'⟩ s) (Pi.single q 1) = Pi.single q 1 := by
                intro gfn; clear pw' hsub hpb' ihu h1S h2S hsplitS hrest
                induction us with
                | nil => rfl
                | cons w ws ihw =>
                  simp only [List.foldl_cons]; have hn := hnot w (by simp)
                  have hw : applyTwoGL2 ⟨w.q1, w.q2, w.hne, gfn w⟩ (Pi.single q 1) = Pi.single q 1 := by
                    ext r; by_cases hr2 : r = w.q2
                    · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hn.1.symm, hn.2.symm]
                    · by_cases hr1 : r = w.q1
                      · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2, hn.1.symm, hn.2.symm]
                      · simp [applyTwoGL2, hr1, hr2]
                  rw [hw]; exact ihw (fun x hx => hnot x (by simp [hx]))
              exact ⟨hf (·.E), hf (fun w => gl2InvT w.E)⟩
            have hlinu : ∃ (lX lZ : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2)),
                (∀ v, lX v = fX (us.foldl (fun s t' => applyTwoGL2 t' s) v)) ∧
                (∀ v, lZ v = fZ (us.foldl (fun s t' => applyTwoGL2 ⟨t'.q1, t'.q2, t'.hne, gl2InvT t'.E⟩ s) v)) := by
              have mk : ∀ (gfn : TwoGL2Gate (N + a) → GL2),
                  ∃ fl : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2),
                    ∀ v, fl v = us.foldl (fun s t' => applyTwoGL2 ⟨t'.q1, t'.q2, t'.hne, gfn t'⟩ s) v := by
                intro gfn; clear pw' hsub hpb' ihu h1S h2S hsplitS hrest hfixu
                induction us with
                | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
                | cons w ws ihw =>
                  rcases ihw with ⟨fw, hfw⟩
                  exact ⟨fw.comp (applyTwoGL2_lin ⟨w.q1, w.q2, w.hne, gfn w⟩),
                    fun v => by simp [List.foldl_cons, ← hfw]; rfl⟩
              rcases mk (·.E) with ⟨a1, ha1⟩; rcases mk (fun w => gl2InvT w.E) with ⟨a2, ha2⟩
              exact ⟨fX.comp a1, fZ.comp a2, fun v => by simp [ha1], fun v => by simp [ha2]⟩
            rcases hlinu with ⟨lX, lZ, hlX, hlZ⟩
            have hskipu : ∀ (gfn : TwoGL2Gate (N + a) → GL2) q, q ≠ u.q1 → q ≠ u.q2 →
                applyTwoGL2 ⟨u.q1, u.q2, u.hne, gfn u⟩ (Pi.single q 1) = Pi.single q 1 := by
              intro gfn q h1 h2; ext r; by_cases hr2 : r = u.q2
              · subst hr2; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1.symm, h2.symm]
              · by_cases hr1 : r = u.q1
                · subst hr1; simp [applyTwoGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr2, h1.symm, h2.symm]
                · simp [applyTwoGL2, hr1, hr2]
            have hpairu :
                (physBitWt N (lX (applyTwoGL2 u (Pi.single u.q1 1))) : ℝ) ^ 2 +
                (physBitWt N (lZ (applyTwoGL2 ⟨u.q1, u.q2, u.hne, gl2InvT u.E⟩ (Pi.single u.q1 1))) : ℝ) ^ 2 +
                ((physBitWt N (lX (applyTwoGL2 u (Pi.single u.q2 1))) : ℝ) ^ 2 +
                 (physBitWt N (lZ (applyTwoGL2 ⟨u.q1, u.q2, u.hne, gl2InvT u.E⟩ (Pi.single u.q2 1))) : ℝ) ^ 2) ≤
                ((5 : ℝ) / 2) * ((physBitWt N (fX (Pi.single u.q1 1)) : ℝ) ^ 2 +
                  (physBitWt N (fZ (Pi.single u.q1 1)) : ℝ) ^ 2 +
                  ((physBitWt N (fX (Pi.single u.q2 1)) : ℝ) ^ 2 +
                   (physBitWt N (fZ (Pi.single u.q2 1)) : ℝ) ^ 2)) := by
              have hfx1 : lX (Pi.single u.q1 1) = fX (Pi.single u.q1 1) := by rw [hlX, (hfixu _ (Or.inl rfl)).1]
              have hfx2 : lX (Pi.single u.q2 1) = fX (Pi.single u.q2 1) := by rw [hlX, (hfixu _ (Or.inr rfl)).1]
              have hfz1 : lZ (Pi.single u.q1 1) = fZ (Pi.single u.q1 1) := by rw [hlZ, (hfixu _ (Or.inl rfl)).2]
              have hfz2 : lZ (Pi.single u.q2 1) = fZ (Pi.single u.q2 1) := by rw [hlZ, (hfixu _ (Or.inr rfl)).2]
              have hadd_le : ∀ (f : (Fin (N + a) → ZMod 2) →ₗ[ZMod 2] (Fin (N + a) → ZMod 2)),
                  (physBitWt N (f (Pi.single u.q1 1) + f (Pi.single u.q2 1)) : ℝ) ≤
                    (physBitWt N (f (Pi.single u.q1 1)) : ℝ) + (physBitWt N (f (Pi.single u.q2 1)) : ℝ) := by
                intro f
                have hs : (Finset.univ.filter fun i : Fin N => (f (Pi.single u.q1 1) + f (Pi.single u.q2 1)) (Fin.castAdd a i) ≠ 0) ⊆
                    (Finset.univ.filter fun i : Fin N => f (Pi.single u.q1 1) (Fin.castAdd a i) ≠ 0) ∪
                    (Finset.univ.filter fun i : Fin N => f (Pi.single u.q2 1) (Fin.castAdd a i) ≠ 0) := by
                  intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
                  by_contra h; push Not at h; exact hi (by simp [h.1, h.2])
                exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
              have hdet : u.E.1 0 0 * u.E.1 1 1 - u.E.1 0 1 * u.E.1 1 0 ≠ 0 := by
                have := u.E.2.ne_zero; rwa [Matrix.det_fin_two] at this
              have hgl2_cases : ∀ (e0 e1 e2 e3 : ZMod 2), e0 * e3 - e1 * e2 ≠ 0 →
                  (e0 = 1 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 1) ∨
                  (e0 = 0 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 0) ∨
                  (e0 = 1 ∧ e1 = 1 ∧ e2 = 0 ∧ e3 = 1) ∨
                  (e0 = 1 ∧ e1 = 0 ∧ e2 = 1 ∧ e3 = 1) ∨
                  (e0 = 0 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 1) ∨
                  (e0 = 1 ∧ e1 = 1 ∧ e2 = 1 ∧ e3 = 0) := by decide
              have hcases := hgl2_cases (u.E.1 0 0) (u.E.1 0 1) (u.E.1 1 0) (u.E.1 1 1) hdet
              have hinvT : ∀ (a0 a1 a2 a3 : ZMod 2), u.E.1 = Matrix.of ![![a0, a1], ![a2, a3]] →
                  a0 * a3 - a1 * a2 = 1 → (gl2InvT u.E).1 = Matrix.of ![![a3, a2], ![a1, a0]] := by
                intro a0 a1 a2 a3 hE hd; unfold gl2InvT; dsimp only; rw [hE]
                have hinv : (Matrix.of ![![a0, a1], ![a2, a3]] : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ =
                    Matrix.of ![![a3, -a1], ![-a2, a0]] := by
                  rw [Matrix.inv_def, show Matrix.det (Matrix.of ![![a0, a1], ![a2, a3]]) = 1 by
                    rw [Matrix.det_fin_two]; exact hd]
                  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
                rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [CharTwo.neg_eq]
              have hcu1 := applyTwoGL2_comp_col lX u u.q1
              have hcu2 := applyTwoGL2_comp_col lX u u.q2
              let ud : TwoGL2Gate (N + a) := ⟨u.q1, u.q2, u.hne, gl2InvT u.E⟩
              have hcz1 := applyTwoGL2_comp_col lZ ud u.q1
              have hcz2 := applyTwoGL2_comp_col lZ ud u.q2
              have hp' := hpb' u (by simp)
              have hx10 : 0 ≤ (physBitWt N (fX (Pi.single u.q1 1)) : ℝ) := Nat.cast_nonneg _
              have hx20 : 0 ≤ (physBitWt N (fX (Pi.single u.q2 1)) : ℝ) := Nat.cast_nonneg _
              have hz10 : 0 ≤ (physBitWt N (fZ (Pi.single u.q1 1)) : ℝ) := Nat.cast_nonneg _
              have hz20 : 0 ≤ (physBitWt N (fZ (Pi.single u.q2 1)) : ℝ) := Nat.cast_nonneg _
              have hsum_comm_X : fX (Pi.single u.q2 1) + fX (Pi.single u.q1 1) =
                  fX (Pi.single u.q1 1) + fX (Pi.single u.q2 1) := add_comm _ _
              have hsum_comm_Z : fZ (Pi.single u.q2 1) + fZ (Pi.single u.q1 1) =
                  fZ (Pi.single u.q1 1) + fZ (Pi.single u.q2 1) := add_comm _ _
              have hx2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hadd_le fX) 2
              have hz2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hadd_le fZ) 2
              rcases hcases with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ |
                ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩ |
                ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
              · have hE : u.E.1 = Matrix.of ![![1, 0], ![0, 1]] := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
                have hI : ud.E.1 = Matrix.of ![![1, 0], ![0, 1]] := hinvT 1 0 0 1 hE (by decide)
                rw [hcu1, hcu2, hcz1, hcz2, hE, hI]
                simp only [ud, ↓reduceIte, u.hne.symm, hfx1, hfx2, hfz1, hfz2,
                  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  one_smul, zero_smul, add_zero, zero_add]
                nlinarith [sq_nonneg (physBitWt N (fX (Pi.single u.q1 1)) : ℝ),
                  sq_nonneg (physBitWt N (fX (Pi.single u.q2 1)) : ℝ),
                  sq_nonneg (physBitWt N (fZ (Pi.single u.q1 1)) : ℝ),
                  sq_nonneg (physBitWt N (fZ (Pi.single u.q2 1)) : ℝ)]
              · have hE : u.E.1 = Matrix.of ![![0, 1], ![1, 0]] := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
                have hI : ud.E.1 = Matrix.of ![![0, 1], ![1, 0]] := hinvT 0 1 1 0 hE (by decide)
                rw [hcu1, hcu2, hcz1, hcz2, hE, hI]
                simp only [ud, ↓reduceIte, u.hne.symm, hfx1, hfx2, hfz1, hfz2,
                  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  one_smul, zero_smul, add_zero, zero_add]
                nlinarith [sq_nonneg (physBitWt N (fX (Pi.single u.q1 1)) : ℝ),
                  sq_nonneg (physBitWt N (fX (Pi.single u.q2 1)) : ℝ),
                  sq_nonneg (physBitWt N (fZ (Pi.single u.q1 1)) : ℝ),
                  sq_nonneg (physBitWt N (fZ (Pi.single u.q2 1)) : ℝ)]
              · have hE : u.E.1 = Matrix.of ![![1, 1], ![0, 1]] := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
                have hI : ud.E.1 = Matrix.of ![![1, 0], ![1, 1]] := hinvT 1 1 0 1 hE (by decide)
                rw [hcu1, hcu2, hcz1, hcz2, hE, hI]
                simp only [ud, ↓reduceIte, u.hne.symm, hfx1, hfx2, hfz1, hfz2,
                  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  one_smul, zero_smul, add_zero, zero_add]
                have ⟨h1, h2⟩ := hp'.2 ⟨h00, h01⟩
                have hsos := polarity_balanced_sos hx20 hx10 hz20 hz10 (by exact_mod_cast h1) (by exact_mod_cast h2)
                linarith
              · have hE : u.E.1 = Matrix.of ![![1, 0], ![1, 1]] := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
                have hI : ud.E.1 = Matrix.of ![![1, 1], ![0, 1]] := hinvT 1 0 1 1 hE (by decide)
                rw [hcu1, hcu2, hcz1, hcz2, hE, hI]
                simp only [ud, ↓reduceIte, u.hne.symm, hfx1, hfx2, hfz1, hfz2,
                  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  one_smul, zero_smul, add_zero, zero_add]
                have ⟨h1, h2⟩ := hp'.1 ⟨h10, h11⟩
                have hsos := polarity_balanced_sos hx10 hx20 hz10 hz20 (by exact_mod_cast h1) (by exact_mod_cast h2)
                linarith
              · have hE : u.E.1 = Matrix.of ![![0, 1], ![1, 1]] := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
                have hI : ud.E.1 = Matrix.of ![![1, 1], ![1, 0]] := hinvT 0 1 1 1 hE (by decide)
                rw [hcu1, hcu2, hcz1, hcz2, hE, hI]
                simp only [ud, ↓reduceIte, u.hne.symm, hfx1, hfx2, hfz1, hfz2,
                  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  one_smul, zero_smul, add_zero, zero_add]
                have ⟨h1, h2⟩ := hp'.1 ⟨h10, h11⟩
                have hsos := polarity_balanced_sos hx10 hx20 hz10 hz20 (by exact_mod_cast h1) (by exact_mod_cast h2)
                linarith
              · have hE : u.E.1 = Matrix.of ![![1, 1], ![1, 0]] := by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
                have hI : ud.E.1 = Matrix.of ![![0, 1], ![1, 1]] := hinvT 1 1 1 0 hE (by decide)
                rw [hcu1, hcu2, hcz1, hcz2, hE, hI]
                simp only [ud, ↓reduceIte, u.hne.symm, hfx1, hfx2, hfz1, hfz2,
                  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  one_smul, zero_smul, add_zero, zero_add]
                have ⟨h1, h2⟩ := hp'.2 ⟨h00, h01⟩
                have hsos := polarity_balanced_sos hx20 hx10 hz20 hz10 (by exact_mod_cast h1) (by exact_mod_cast h2)
                linarith
            simp only [List.foldl_cons, ← hlX, ← hlZ]
            rw [hsplitS (fun q => (physBitWt N (lX (applyTwoGL2 u (Pi.single q 1))) : ℝ) ^ 2 +
                  (physBitWt N (lZ (applyTwoGL2 ⟨u.q1, u.q2, u.hne, gl2InvT u.E⟩ (Pi.single q 1))) : ℝ) ^ 2),
                hsplitS (fun q => (physBitWt N (fX (Pi.single q 1)) : ℝ) ^ 2 +
                  (physBitWt N (fZ (Pi.single q 1)) : ℝ) ^ 2)]
            have hreq : ∑ q ∈ (S.erase u.q1).erase u.q2,
                ((physBitWt N (lX (applyTwoGL2 u (Pi.single q 1))) : ℝ) ^ 2 +
                 (physBitWt N (lZ (applyTwoGL2 ⟨u.q1, u.q2, u.hne, gl2InvT u.E⟩ (Pi.single q 1))) : ℝ) ^ 2) =
                ∑ q ∈ (S.erase u.q1).erase u.q2,
                ((physBitWt N (fX (us.foldl (fun s t' => applyTwoGL2 t' s) (Pi.single q 1))) : ℝ) ^ 2 +
                 (physBitWt N (fZ (us.foldl (fun s t' => applyTwoGL2 ⟨t'.q1, t'.q2, t'.hne, gl2InvT t'.E⟩ s) (Pi.single q 1))) : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
              have h2 := (Finset.mem_erase.mp hq).1
              rw [hskipu (·.E) q h1 h2, hskipu (fun w => gl2InvT w.E) q h1 h2, hlX, hlZ]
            rw [hreq]; linarith
      exact hS_bound gs pw Finset.univ (fun _ _ => by simp) hpb
    have htot : ∑ q : Fin (N + a), ((physBitWt N (applyGL2 C (Pi.single q 1)) : ℝ) ^ 2 +
        (physBitWt N (applyGL2Dual C (Pi.single q 1)) : ℝ) ^ 2) ≤ 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ C.length := by
      have hind : ∀ (C' : GL2Circuit (N + a)), IsPolarityBalanced N C' →
          ∑ q : Fin (N + a), ((physBitWt N (applyGL2 C' (Pi.single q 1)) : ℝ) ^ 2 +
            (physBitWt N (applyGL2Dual C' (Pi.single q 1)) : ℝ) ^ 2) ≤ 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ C'.length := by
        intro C'; induction C' with
        | nil =>
          intro _
          rw [Finset.sum_add_distrib]
          have h1 := gl2_circuit_energy_bound ([] : GL2Circuit (N + a))
          simp [applyGL2, applyGL2Dual] at h1 ⊢; linarith
        | cons L rs ih =>
          intro hpb
          have hpb_rs : IsPolarityBalanced N rs := fun k hk => by
            have := hpb (k + 1) (by simp; omega); simpa using this
          rcases applyGL2_lin rs with ⟨fX, hfX⟩
          rcases applyGL2_lin (dualCircuit rs) with ⟨fZ, hfZ⟩
          have hfZ' : ∀ v, fZ v = applyGL2Dual rs v := fun v => by rw [hfZ, applyGL2_dualCircuit]
          have hstep := hpol_step L.gates L.disjoint fX fZ (fun t ht => by
            have := hpb 0 (by simp) t ht; simpa [hfX, hfZ', List.drop_one] using this)
          have hih := ih hpb_rs
          have hrew : ∀ q : Fin (N + a),
              applyGL2 (L :: rs) (Pi.single q 1) = fX (L.gates.foldl (fun s t => applyTwoGL2 t s) (Pi.single q 1)) ∧
              applyGL2Dual (L :: rs) (Pi.single q 1) = fZ (L.gates.foldl (fun s t => applyTwoGL2 ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩ s) (Pi.single q 1)) :=
            fun q => ⟨by rw [hfX]; rfl, by rw [hfZ']; rfl⟩
          simp_rw [(hrew _).1, (hrew _).2]
          calc _ ≤ ((5 : ℝ) / 2) * ∑ q, ((physBitWt N (fX (Pi.single q 1)) : ℝ) ^ 2 +
                  (physBitWt N (fZ (Pi.single q 1)) : ℝ) ^ 2) := hstep
            _ ≤ ((5 : ℝ) / 2) * (2 * (N : ℝ) * ((5 : ℝ) / 2) ^ rs.length) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num); simpa [hfX, hfZ'] using hih
            _ = 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ (L :: rs).length := by simp [pow_succ]; ring
      exact hind C hpol
    calc (K : ℝ) * ((dX : ℝ) ^ 2 + (dZ : ℝ) ^ 2)
        = ∑ _j : Fin K, ((dX : ℝ) ^ 2 + (dZ : ℝ) ^ 2) := by simp; ring
      _ ≤ ∑ j : Fin K, ((physBitWt N (applyGL2 C (Pi.single (loc j) 1)) : ℝ) ^ 2 +
            (physBitWt N (applyGL2Dual C (Pi.single (loc j) 1)) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ => add_le_add
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX j) 2)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hZ j) 2)
      _ = ∑ q ∈ Finset.univ.image loc, ((physBitWt N (applyGL2 C (Pi.single q 1)) : ℝ) ^ 2 +
            (physBitWt N (applyGL2Dual C (Pi.single q 1)) : ℝ) ^ 2) := by
          rw [Finset.sum_image (fun _ _ _ _ h => loc.injective h)]
      _ ≤ ∑ q : Fin (N + a), ((physBitWt N (applyGL2 C (Pi.single q 1)) : ℝ) ^ 2 +
            (physBitWt N (applyGL2Dual C (Pi.single q 1)) : ℝ) ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ ≤ 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ C.length := htot
end
end QLDPCDepthHierarchy
end
