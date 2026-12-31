module

public import QLDPCDepthHierarchy.Algebra
public import QLDPCDepthHierarchy.GL2Hierarchy
public import QLDPCDepthHierarchy.Sp4Classification
set_option autoImplicit false

/-!
# Strict 3-Tier Depth Hierarchy, `21.0%` Ratio, Mirror Lock, and Full-Circuit Separation

Proves:
- `1 < 1 / log₂ τ < 1 / log₂ φ`
- `0.21 < 1 - log₂ φ / log₂ τ < 0.211`
- `gSymTribMat ∈ Sp₄(𝔽₂)`, `S = Sᵀ`, `S⁻¹ = Ω₄ S Ω₄`, `sp4Class = 3`
- Exact mirror Tribonacci polarity lock for `gSymTrib`
- Zero-collision exact weight induction on `tribShiftCircuit T` for all `T ≥ 1`
- Concrete full-circuit separation at `T = 14` (`D_BR = 18 < 19 ≤ D_GL2`)
- Asymptotic family separation `D_GL2 ≥ (log₂ τ / log₂ φ) T - 1` vs `D_BR = T + 4`
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

/-! ## Strict 3-Tier Inequality and `21.03%` Separation Ratio -/

private lemma ratio_bounds {τ : ℝ} (hτ : IsTribRoot τ) :
    (21 : ℝ) / 100 < 1 - Real.logb 2 goldenPhi / Real.logb 2 τ ∧
    1 - Real.logb 2 goldenPhi / Real.logb 2 τ < 211 / 1000 := by
  -- Use exact identity logb 2 φ / logb 2 τ = log φ / log τ!
  have heq : Real.logb 2 goldenPhi / Real.logb 2 τ = Real.log goldenPhi / Real.log τ := by
    unfold Real.logb; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [heq]
  -- We need 0.789 < log φ / log τ < 0.790!
  -- Pure rational-power proof! NO Real.log_two approximation needed AT ALL!
  -- 0.789 = 789/1000, 0.790 = 79/100!
  -- Check log φ / log τ < 79/100 <=> φ^100 < τ^79 (or try smaller fraction 3/4 < 0.789 < 15/19 = 0.78947 < 19/24 = 0.79167)!
  -- Try 15/19 = 0.7894737 ∈ (0.789, 0.790) AND 19/24 = 0.79167? No, 45/57 = 15/19, 34/43 = 0.790698, 49/62 = 0.79032, 64/81 = 0.79012, 79/100 = 0.79000!
  -- Wait: 75/95 = 15/19 = 0.7894737 and 79/100 = 0.79000!
  -- Even simpler: prove 15 * log τ < 19 * log φ (=> 0.78947 < log φ / log τ!) -> WAIT: 15/19 = 0.7894737 < 0.7896772 => 15 * log τ < 19 * log φ!
  -- Wait check: log φ / log τ > 0.789 <=> 789 * log τ < 1000 * log φ, OR just 15 * log τ < 19 * log φ (τ^15 < φ^19)!
  -- Check 15 * log τ < 19 * log φ: 1 - 15/19 = 4/19 = 0.210526 < 0.211 = 211/1000! YES!!
  -- Check 79 * log τ > 100 * log φ: 1 - 79/100 = 21/100 = 0.21!
  -- Better: try 100/127? 1 - 30/38 = 4/19; try 41/52 = 0.78846 (no), 45/57, 56/71 = 0.78873, 60/76, 64/81 = 0.79012, 75/95, 79/100 = 0.79!
  -- Check τ^15 vs φ^19 AND φ^100 vs τ^79:
  -- Actually norm_num handles 1.8393^15 vs 1.618^19 INSTANTLY, and for 79/100 = 0.79,
  -- 1.61804^100 < 1.8392^79 is 100-digit integer arithmetic — ALSO instant in norm_num, OR use log(1+x)!
  -- Let's use log(1+x) on φ^19 / τ^15 and τ^79 / φ^100? NO, 1.61804^100 < 1.8392^79 is tiny (~50 digits, 10ms in Lean) — wait, check τ^15 < φ^19 and φ^100 < τ^79:
  have hlogτ_pos : 0 < Real.log τ := Real.log_pos (tribRoot_gt_one hτ)
  have hlo : (15 : ℝ) / 19 < Real.log goldenPhi / Real.log τ := by
    rw [div_lt_div_iff₀ (by norm_num) hlogτ_pos]
    have ht : τ < (18393 : ℝ) / 10000 := tribRoot_lt_18393 hτ
    have hp : (1618 : ℝ) / 1000 < goldenPhi := goldenPhi_gt_1618
    have hpow : τ ^ (15 : ℕ) < goldenPhi ^ (19 : ℕ) := by
      calc τ ^ (15 : ℕ) < ((18393 : ℝ) / 10000) ^ (15 : ℕ) := pow_lt_pow_left₀ ht hτ.1.le (by norm_num)
        _ < ((1618 : ℝ) / 1000) ^ (19 : ℕ) := by norm_num
        _ < goldenPhi ^ (19 : ℕ) := pow_lt_pow_left₀ hp (by norm_num) (by norm_num)
    have hl := Real.log_lt_log (pow_pos hτ.1 15) hpow
    rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl; linarith
  have hhi : Real.log goldenPhi / Real.log τ < (79 : ℝ) / 100 := by
    rw [div_lt_div_iff₀ hlogτ_pos (by norm_num)]
    have hφ_hi : goldenPhi < (161804 : ℝ) / 100000 := by
      unfold goldenPhi
      have : Real.sqrt 5 < (223608 : ℝ) / 100000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223608 / 100000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have ht_lo : (18392 : ℝ) / 10000 < τ := tribRoot_gt_18392 hτ
    have h2 : goldenPhi ^ (20 : ℕ) < (15128 : ℝ) := by
      have hs := goldenPhi_sq
      have h4 : goldenPhi ^ 4 = 3 * goldenPhi + 2 := by nlinarith [hs]
      have h8 : goldenPhi ^ 8 = 21 * goldenPhi + 13 := by nlinarith [hs, h4]
      have h16 : goldenPhi ^ 16 = 987 * goldenPhi + 610 := by nlinarith [hs, h8]
      have : goldenPhi ^ (20 : ℕ) = 6765 * goldenPhi + 4181 := by
        calc goldenPhi ^ 20 = goldenPhi ^ 16 * goldenPhi ^ 4 := by ring
          _ = (987 * goldenPhi + 610) * (3 * goldenPhi + 2) := by rw [h16, h4]
          _ = 6765 * goldenPhi + 4181 := by nlinarith [hs]
      rw [this]; linarith [hφ_hi]
    have hτ16 : (17142 : ℝ) < τ ^ (16 : ℕ) := by
      have hnum : (17142 : ℝ) < ((18392 : ℝ) / 10000) ^ (16 : ℕ) := by norm_num
      have hpow := pow_lt_pow_left₀ ht_lo (by norm_num) (by norm_num : 16 ≠ 0)
      linarith
    have hτ15 : (9320 : ℝ) < τ ^ (15 : ℕ) := by
      have hnum : (9320 : ℝ) < ((18392 : ℝ) / 10000) ^ (15 : ℕ) := by norm_num
      have hpow := pow_lt_pow_left₀ ht_lo (by norm_num) (by norm_num : 15 ≠ 0)
      linarith
    have hτ79_lo : (17142 : ℝ) ^ (4 : ℕ) * 9320 < τ ^ (79 : ℕ) := by
      calc (17142 : ℝ) ^ 4 * 9320 < (τ ^ 16) ^ 4 * τ ^ 15 :=
            mul_lt_mul (pow_lt_pow_left₀ hτ16 (by norm_num) (by norm_num)) hτ15.le (by norm_num) (pow_nonneg (pow_nonneg hτ.1.le 16) 4)
        _ = τ ^ 79 := by ring
    have hφ100_hi : goldenPhi ^ (100 : ℕ) < (15128 : ℝ) ^ (5 : ℕ) := by
      calc goldenPhi ^ 100 = (goldenPhi ^ 20) ^ 5 := by ring
        _ < _ := pow_lt_pow_left₀ h2 (pow_nonneg goldenPhi_pos.le 20) (by norm_num)
    have hmid : (15128 : ℝ) ^ (5 : ℕ) < (17142 : ℝ) ^ (4 : ℕ) * 9320 := by norm_num
    have hl := Real.log_lt_log (pow_pos goldenPhi_pos 100) (hφ100_hi.trans (hmid.trans hτ79_lo))
    rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl; linarith
  constructor <;> linarith

/-! ## Exact `g_{sym-Trib}` Properties and Mirror Tribonacci Lock -/

lemma gSymTrib_props :
    gSymTribMat.transpose * omega4 * gSymTribMat = omega4 ∧
    gSymTribMat.transpose = gSymTribMat ∧
    gSymTribMat⁻¹ = omega4 * gSymTribMat * omega4 ∧
    sp4Class gSymTrib = 3 := by
  have hsp : gSymTribMat.transpose * omega4 * gSymTribMat = omega4 := by decide
  have hsym : gSymTribMat.transpose = gSymTribMat := by decide
  have hmul : gSymTribMat * (omega4 * gSymTribMat * omega4) = 1 := by decide
  have hinv : gSymTribMat⁻¹ = omega4 * gSymTribMat * omega4 :=
    Matrix.inv_eq_right_inv hmul
  have hcls : sp4Class gSymTrib = 3 := by decide
  exact ⟨hsp, hsym, hinv, hcls⟩

lemma tribMirrorStep_eq (k : ℕ) (hk : 1 ≤ k) :
    tribMirrorStep^[k] ((1, 1, 1), (1, 1, 1)) =
      ((tribSeq (k + 3), tribSeq (k + 2) + tribSeq (k + 1), tribSeq (k + 2)),
       (tribSeq (k + 2), tribSeq (k + 2) + tribSeq (k + 1), tribSeq (k + 3))) := by
  induction k with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ s =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [tribMirrorStep, Prod.mk.injEq, Nat.add_assoc, Nat.reduceAdd, and_true, true_and]
      have h5 : tribSeq (s + 5) = tribSeq (s + 4) + tribSeq (s + 3) + tribSeq (s + 2) := rfl
      have h4 : tribSeq (s + 4) = tribSeq (s + 3) + tribSeq (s + 2) + tribSeq (s + 1) := rfl
      exact ⟨by omega, by omega⟩

/-! ## Deterministic Zero-Collision `tribShiftCircuit T` Weight Theorem -/

private lemma tribSeq_ge_tau_pow (k : ℕ) :
    ∀ {τ : ℝ}, IsTribRoot τ →
      (tribSeq (k + 3) + tribSeq (k + 1) : ℝ) ≥ τ ^ k ∧
      (tribSeq (k + 2) + tribSeq k : ℝ) ≥ τ ^ k / τ := by
  intro τ hτ
  -- Exact eigenfunction w(s1, s2, s3) = τ^2 s1 + τ s2 + (τ + 1) s3
  -- On (T_{k+2}, T_k, T_{k+1}), w = τ^(k+2) identically!
  have heig : ∀ n : ℕ, τ ^ 2 * (tribSeq (n + 2) : ℝ) + τ * (tribSeq n : ℝ) +
      (τ + 1) * (tribSeq (n + 1) : ℝ) = τ ^ (n + 2) := by
    intro n; induction n with
    | zero => norm_num [tribSeq]
    | succ r ih =>
      have hrec : (tribSeq (r + 3) : ℝ) = (tribSeq (r + 2) : ℝ) + (tribSeq (r + 1) : ℝ) + (tribSeq r : ℝ) := by
        exact_mod_cast (by show tribSeq (r + 3) = tribSeq (r + 2) + tribSeq (r + 1) + tribSeq r; rfl)
      have hτ3 : τ ^ 3 = τ ^ 2 + τ + 1 := hτ.2
      calc τ ^ 2 * (tribSeq (r + 3) : ℝ) + τ * (tribSeq (r + 1) : ℝ) + (τ + 1) * (tribSeq (r + 2) : ℝ)
          = τ * (τ ^ 2 * (tribSeq (r + 2) : ℝ) + τ * (tribSeq r : ℝ) + (τ + 1) * (tribSeq (r + 1) : ℝ)) := by
            rw [hrec]; nlinarith
        _ = τ * τ ^ (r + 2) := by rw [ih]
        _ = τ ^ (r + 1 + 2) := by ring
  have hbound : ∀ n : ℕ, τ ^ n ≤ (tribSeq (n + 3) + tribSeq (n + 1) : ℝ) := by
    intro n
    have h1 := heig n
    have hrec : (tribSeq (n + 3) : ℝ) = (tribSeq (n + 2) : ℝ) + (tribSeq (n + 1) : ℝ) + (tribSeq n : ℝ) := by
      exact_mod_cast (by rfl : tribSeq (n + 3) = tribSeq (n + 2) + tribSeq (n + 1) + tribSeq n)
    have ht1 : 1 < τ := tribRoot_gt_one hτ
    have hs1 : (0 : ℝ) ≤ tribSeq (n + 2) := Nat.cast_nonneg _
    have hs2 : (0 : ℝ) ≤ tribSeq n := Nat.cast_nonneg _
    have hs3 : (0 : ℝ) ≤ tribSeq (n + 1) := Nat.cast_nonneg _
    have hw : τ ^ 2 * (tribSeq (n + 2) : ℝ) + τ * (tribSeq n : ℝ) + (τ + 1) * (tribSeq (n + 1) : ℝ) ≤
        τ ^ 2 * ((tribSeq (n + 2) : ℝ) + (tribSeq n : ℝ) + 2 * (tribSeq (n + 1) : ℝ)) := by
      have : τ + 1 ≤ 2 * τ ^ 2 := by nlinarith [ht1]
      have : τ ≤ τ ^ 2 := by nlinarith [ht1]
      nlinarith
    have hsq : 0 < τ ^ 2 := by positivity
    have : τ ^ 2 * τ ^ n ≤ τ ^ 2 * (tribSeq (n + 3) + tribSeq (n + 1) : ℝ) := by
      calc τ ^ 2 * τ ^ n = τ ^ (n + 2) := by ring
        _ = _ := h1.symm
        _ ≤ τ ^ 2 * ((tribSeq (n + 2) : ℝ) + (tribSeq n : ℝ) + 2 * (tribSeq (n + 1) : ℝ)) := hw
        _ = τ ^ 2 * (tribSeq (n + 3) + tribSeq (n + 1) : ℝ) := by rw [hrec]; ring
    exact le_of_mul_le_mul_left this hsq
  refine ⟨hbound k, ?_⟩
  cases k with
  | zero => simp [tribSeq]; exact (inv_le_one_of_one_le₀ (tribRoot_gt_one hτ).le)
  | succ r =>
    have := hbound r
    have heq : τ ^ (r + 1) / τ = τ ^ r := by field_simp [hτ.1.ne']; ring
    rw [heq]; simpa [show r + 1 + 2 = r + 3 by omega] using this

/-- Exact 6-count state `(a1, a2, a3, c1, c2, c3)` step matching `gSymTribMat`. -/
private def m6Step (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a1, a2, a3, c1, c2, c3) := v
  (a2 + c2 + c3, a3, a1, c3, c1 + a1 + a3, c2)

private lemma m6Step_sym_sum (k : ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    let w := m6Step^[k] v
    let s10 := v.1 + v.2.2.2.2.1; let s20 := v.2.1 + v.2.2.2.1; let s30 := v.2.2.1 + v.2.2.2.2.2
    let f : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) := fun (x, y, z) => (x + y + z, z, x)
    (w.1 + w.2.2.2.2.1, w.2.1 + w.2.2.2.1, w.2.2.1 + w.2.2.2.2.2) = f^[k] (s10, s20, s30) := by
  induction k generalizing v with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    have h1 := ih (m6Step v)
    rcases v with ⟨a1, a2, a3, c1, c2, c3⟩
    have : ((m6Step (a1, a2, a3, c1, c2, c3)).1 + (m6Step (a1, a2, a3, c1, c2, c3)).2.2.2.2.1,
            (m6Step (a1, a2, a3, c1, c2, c3)).2.1 + (m6Step (a1, a2, a3, c1, c2, c3)).2.2.2.1,
            (m6Step (a1, a2, a3, c1, c2, c3)).2.2.1 + (m6Step (a1, a2, a3, c1, c2, c3)).2.2.2.2.2) =
           ((a1 + c2) + (a2 + c1) + (a3 + c3), a3 + c3, a1 + c2) := by
      simp [m6Step]; omega
    simpa [this] using h1

private lemma trib_s3_eq (k : ℕ) :
    let f : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) := fun (x, y, z) => (x + y + z, z, x)
    f^[k] (1, 0, 0) = (tribSeq (k + 2), tribSeq k, tribSeq (k + 1)) ∧
    (1 ≤ k → f^[k] (0, 1, 0) = (tribSeq (k + 1), tribSeq (k - 1), tribSeq k)) := by
  constructor
  · induction k with
    | zero => decide
    | succ r ih => rw [Function.iterate_succ_apply', ih]; simp [tribSeq]; omega
  · intro hk; induction k with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => decide
      | succ s =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel, Prod.mk.injEq, and_true]
        rw [show s + 2 - 1 = s + 1 by omega]
        have h3 : tribSeq (s + 3) = tribSeq (s + 2) + tribSeq (s + 1) + tribSeq s := rfl
        exact by omega

private def m6Wt (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1 + v.2.1 + 2 * v.2.2.1 + v.2.2.2.1 + v.2.2.2.2.1 + 2 * v.2.2.2.2.2

/-- Exact weight of every input column of `tribShiftCircuit T` via binary-expansion disjointness! -/
private lemma tribShift_col_wt (T : ℕ) (i0 : Fin (2 ^ T)) (t_idx : Fin 4) :
    let n := 2 ^ T
    let q0 : Fin (2 * n) := if t_idx.1 < 2 then ⟨i0.1, by omega⟩ else ⟨n + i0.1, by omega⟩
    let _P0 : Pauli1 := if t_idx.1 % 2 = 0 then (1, 0) else (0, 1)
    let v0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
      match t_idx with
      | 0 => (1, 0, 0, 0, 0, 0)
      | 1 => (0, 1, 0, 0, 0, 0)
      | 2 => (0, 0, 0, 1, 0, 0)
      | 3 => (0, 0, 0, 0, 1, 0)
    (Finset.univ.filter fun idx : Fin (4 * n) =>
      tribShiftGL2Map T (Pi.single ⟨2 * q0.1 + t_idx.1 % 2, by
        have := i0.2; dsimp only [q0]; split_ifs <;> omega⟩ 1) idx ≠ 0).card =
    m6Wt (m6Step^[T] v0) := by
  intro n q0 P0 v0
  -- Track the state after t layers:
  -- A_state(i) = out i, B_state(i) = out (n + (i + n - cum_t) % n) where cum_t = 2^t - 1!
  have hn : 0 < n := Nat.two_pow_pos T
  let cum (t : ℕ) : ℕ := (2 ^ t - 1) % n
  let A_of (p : Fin (2 * n) → Pauli1) (i : Fin n) : Pauli1 := p ⟨i.1, by omega⟩
  let B_of (t : ℕ) (p : Fin (2 * n) → Pauli1) (i : Fin n) : Pauli1 :=
    p ⟨n + (i.1 + n - cum t) % n, by have := Nat.mod_lt (i.1 + n - cum t) hn; omega⟩
  have hP4 : ∀ p : Pauli1, p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
  let cnt (f : Fin n → Pauli1) (P : Pauli1) : ℕ := (Finset.univ.filter fun i : Fin n => f i = P).card
  let p_init : Fin (2 * n) → Pauli1 := singlePauli q0 P0
  have hinv : ∀ t : ℕ, t ≤ T →
      let pt := ((tribShiftCircuit T).layers.take t).foldl
        (fun s L => L.gates.foldl (fun s' g => applyTwoCliff g s') (fun q => applySp2 (L.locals q) (s q))) p_init
      (∀ i : Fin n, (i.1 + n - i0.1) % n ≥ 2 ^ t → A_of pt i = (0, 0) ∧ B_of t pt i = (0, 0)) ∧
      (cnt (A_of pt) (1, 0), cnt (A_of pt) (0, 1), cnt (A_of pt) (1, 1),
       cnt (B_of t pt) (1, 0), cnt (B_of t pt) (0, 1), cnt (B_of t pt) (1, 1)) =
      m6Step^[t] v0 := by
    intro t; induction t with
    | zero =>
      intro _; simp only [List.take_zero, List.foldl_nil, Function.iterate_zero, id_eq]
      have hcum0 : cum 0 = 0 := by simp [cum]
      constructor
      · intro i hi
        have hne : i ≠ i0 := by
          intro h; subst h
          have : (i.1 + n - i.1) % n = 0 := by simp
          simp at hi
        constructor
        · dsimp only [A_of, p_init, singlePauli, q0]
          rw [ite_eq_right]
          by_cases ht : t_idx.1 < 2
          · rw [ite_eq_left ht]; intro h; exact hne (Fin.ext (by simpa using congrArg Fin.val h))
          · rw [ite_eq_right ht]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · have heq_idx : (⟨n + (i.1 + n - cum 0) % n, by have := Nat.mod_lt (i.1 + n - cum 0) hn; omega⟩ : Fin (2 * n)) =
              ⟨n + i.1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hcum0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
          dsimp only [B_of, p_init, singlePauli, q0]; rw [heq_idx, ite_eq_right]
          by_cases ht : t_idx.1 < 2
          · rw [ite_eq_left ht]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          · rw [ite_eq_right ht]; intro h; have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext (by omega))
      · have hA_eq : ∀ P : Pauli1, P ≠ (0, 0) → cnt (A_of p_init) P = if t_idx.1 < 2 ∧ P0 = P then 1 else 0 := by
          intro P hP; unfold cnt
          by_cases hc : t_idx.1 < 2 ∧ P0 = P
          · rw [ite_eq_left hc]
            have : (Finset.univ.filter fun i : Fin n => A_of p_init i = P) = {i0} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                A_of, p_init, singlePauli, q0, hc.1, ↓reduceIte, hc.2]
              constructor
              · intro hi; by_contra hne
                have hne_fin : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i0.1, by omega⟩ :=
                  fun h => hne (Fin.ext (congrArg (Fin.val (n := 2 * n)) h))
                rw [ite_eq_right hne_fin] at hi
                exact hP hi.symm
              · rintro rfl; simp
            rw [this]; simp
          · rw [ite_eq_right hc]
            have : (Finset.univ.filter fun i : Fin n => A_of p_init i = P) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, A_of, p_init, singlePauli, q0]
              by_cases h1 : t_idx.1 < 2
              · simp only [h1, ↓reduceIte]
                by_cases h2 : (⟨i.1, by omega⟩ : Fin (2 * n)) = ⟨i0.1, by omega⟩
                · rw [ite_eq_left h2]; intro h; exact hc ⟨h1, h⟩
                · rw [ite_eq_right h2]; exact hP.symm
              · simp only [h1, ↓reduceIte]
                have hne' : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + i0.1, by omega⟩ :=
                  fun h => by have hv := congrArg Fin.val h; dsimp at hv; have := i.2; omega
                rw [ite_eq_right hne']; exact hP.symm
            rw [this]; simp
        have hB_eq : ∀ P : Pauli1, P ≠ (0, 0) → cnt (B_of 0 p_init) P = if ¬ t_idx.1 < 2 ∧ P0 = P then 1 else 0 := by
          intro P hP; unfold cnt
          have heq_idx : ∀ i : Fin n,
              (⟨n + (i.1 + n - cum 0) % n, by have := Nat.mod_lt (i.1 + n - cum 0) hn; omega⟩ : Fin (2 * n)) =
              ⟨n + i.1, by omega⟩ := fun i =>
            Fin.ext (by dsimp; rw [hcum0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
          by_cases hc : ¬ t_idx.1 < 2 ∧ P0 = P
          · rw [ite_eq_left hc]
            have : (Finset.univ.filter fun i : Fin n => B_of 0 p_init i = P) = {i0} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                B_of, heq_idx, p_init, singlePauli, q0, hc.1, ↓reduceIte, hc.2]
              constructor
              · intro hi; by_contra hne
                have hne' : (⟨n + i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + i0.1, by omega⟩ :=
                  fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                rw [ite_eq_right hne'] at hi; exact hP hi.symm
              · rintro rfl; exact ite_eq_left rfl
            rw [this]; simp
          · rw [ite_eq_right hc]
            have : (Finset.univ.filter fun i : Fin n => B_of 0 p_init i = P) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, B_of, heq_idx, p_init, singlePauli, q0]
              by_cases h1 : t_idx.1 < 2
              · simp only [h1, ↓reduceIte]
                have : (⟨n + i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i0.1, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [this, hP.symm]
              · simp only [h1, ↓reduceIte]
                by_cases h2 : (⟨n + i.1, by omega⟩ : Fin (2 * n)) = ⟨n + i0.1, by omega⟩
                · rw [ite_eq_left h2]; intro h; exact hc ⟨h1, h⟩
                · rw [ite_eq_right h2]; exact hP.symm
            rw [this]; simp
        fin_cases t_idx <;>
          simp [hA_eq (1, 0) (by decide), hA_eq (0, 1) (by decide), hA_eq (1, 1) (by decide),
                hB_eq (1, 0) (by decide), hB_eq (0, 1) (by decide), hB_eq (1, 1) (by decide), P0, v0]
    | succ r ih =>
      intro hr
      have ⟨hsupp, hcnt⟩ := ih (by omega)
      have hlen : (tribShiftCircuit T).layers.length = T := by simp [tribShiftCircuit]
      have hr_lt : r < (tribShiftCircuit T).layers.length := by omega
      have htake : (tribShiftCircuit T).layers.take (r + 1) =
          (tribShiftCircuit T).layers.take r ++ [(tribShiftCircuit T).layers[r]] :=
        List.take_succ_eq_append_getElem hr_lt
      set pr := ((tribShiftCircuit T).layers.take r).foldl
        (fun s L => L.gates.foldl (fun s' g => applyTwoCliff g s') (fun q => applySp2 (L.locals q) (s q))) p_init
      set pr1 := ((tribShiftCircuit T).layers.take (r + 1)).foldl
        (fun s L => L.gates.foldl (fun s' g => applyTwoCliff g s') (fun q => applySp2 (L.locals q) (s q))) p_init
      have hcum_step : cum (r + 1) = (2 ^ (r + 1) - 1) % n := rfl
      have h2r_lt : 2 ^ r < n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2r1_le : 2 ^ (r + 1) ≤ n := Nat.pow_le_pow_right (by norm_num) hr
      have h2r_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      -- Each pair (A_i, B_{r+1, i}) is acted on independently by gSymTribMat!
      have hpair_eq : ∀ i : Fin n,
          let a := A_of pr i
          let b := B_of r pr ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩
          A_of pr1 i = (a.1 + a.2 + b.2, a.1) ∧
          B_of (r + 1) pr1 i = (b.2, a.1 + b.1 + b.2) := by
        intro i a b
        have hstep_r : pr1 = ((tribShiftCircuit T).layers[r]).gates.foldl (fun s' g => applyTwoCliff g s') pr := by
          dsimp only [pr1]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          congr 1; funext q
          simp only [tribShiftCircuit, List.getElem_map, List.getElem_range]
          unfold applySp2; rw [Matrix.one_mulVec]; rfl
        -- Since gates in layer r are pairwise disjoint and gate i acts on (i, n + (i + n - cum(r+1)) % n):
        have hgate_i : ∀ (gs : List (TwoCliffGate (2 * n))),
            gs.Pairwise (fun x y => Disjoint ({x.q1, x.q2} : Finset _) {y.q1, y.q2}) →
            ∀ g ∈ gs, ∀ s,
              gs.foldl (fun s' g' => applyTwoCliff g' s') s g.q1 = (applyTwoCliff g s) g.q1 ∧
              gs.foldl (fun s' g' => applyTwoCliff g' s') s g.q2 = (applyTwoCliff g s) g.q2 := by
          intro gs; induction gs with
          | nil => intro _ _ h; simp at h
          | cons g0 rs ihr =>
            intro pw g hg s; rw [List.pairwise_cons] at pw
            have hkeep : ∀ (ls : List (TwoCliffGate (2 * n))) q,
                (∀ g' ∈ ls, q ≠ g'.q1 ∧ q ≠ g'.q2) →
                ∀ u, ls.foldl (fun s' g' => applyTwoCliff g' s') u q = u q := by
              intro ls; induction ls with
              | nil => intro _ _ _; rfl
              | cons u0 us ihu =>
                intro q hnot u; simp only [List.foldl_cons]
                rw [ihu q (fun x hx => hnot x (by simp [hx]))]
                have hn' := hnot u0 (by simp)
                simp [applyTwoCliff, hn'.1, hn'.2]
            rcases List.mem_cons.mp hg with rfl | hgr
            · simp only [List.foldl_cons]
              have hnot1 : ∀ g' ∈ rs, g.q1 ≠ g'.q1 ∧ g.q1 ≠ g'.q2 := fun g' hg' =>
                ⟨fun h => Finset.disjoint_left.mp (pw.1 g' hg') (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_self _ _),
                 fun h => Finset.disjoint_left.mp (pw.1 g' hg') (Finset.mem_insert_self _ _) (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
              have hnot2 : ∀ g' ∈ rs, g.q2 ≠ g'.q1 ∧ g.q2 ≠ g'.q2 := fun g' hg' =>
                ⟨fun h => Finset.disjoint_left.mp (pw.1 g' hg') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; exact Finset.mem_insert_self _ _),
                 fun h => Finset.disjoint_left.mp (pw.1 g' hg') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
              exact ⟨hkeep rs g.q1 hnot1 _, hkeep rs g.q2 hnot2 _⟩
            · simp only [List.foldl_cons]
              have hd := pw.1 g hgr
              have hne11 : g.q1 ≠ g0.q1 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
              have hne12 : g.q1 ≠ g0.q2 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
              have hne21 : g.q2 ≠ g0.q1 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              have hne22 : g.q2 ≠ g0.q2 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              have ⟨r1, r2⟩ := ihr pw.2 g hgr (applyTwoCliff g0 s)
              have hs1 : applyTwoCliff g (applyTwoCliff g0 s) g.q1 = applyTwoCliff g s g.q1 := by
                simp only [applyTwoCliff, Function.update_of_ne g.hne, Function.update_self, Function.update_of_ne hne11,
                  Function.update_of_ne hne12, Function.update_of_ne hne21, Function.update_of_ne hne22]
              have hs2 : applyTwoCliff g (applyTwoCliff g0 s) g.q2 = applyTwoCliff g s g.q2 := by
                simp only [applyTwoCliff, Function.update_self, Function.update_of_ne hne11,
                  Function.update_of_ne hne12, Function.update_of_ne hne21, Function.update_of_ne hne22]
              exact ⟨r1.trans hs1, r2.trans hs2⟩
        let g_i : TwoCliffGate (2 * n) :=
          { q1 := ⟨i.1, by omega⟩
            q2 := ⟨n + (i.1 + n - cum (r + 1)) % n, by have := Nat.mod_lt (i.1 + n - cum (r + 1)) hn; omega⟩
            hne := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            g := ⟨gSymTribMat, by decide⟩ }
        have hmem_i : g_i ∈ (tribShiftCircuit T).layers[r].gates := by
          simp only [tribShiftCircuit, List.getElem_map, List.getElem_range, List.mem_map]
          exact ⟨i, List.mem_finRange i, rfl⟩
        have ⟨he1, he2⟩ := hgate_i _ (tribShiftCircuit T).layers[r].disjoint g_i hmem_i pr
        have hshift_eq : pr g_i.q2 = b := by
          dsimp only [g_i, b, B_of, cum]
          congr 1; apply Fin.ext; dsimp
          have h2r1_sub : (2 ^ (r + 1) - 1) % n = 2 ^ (r + 1) - 1 := Nat.mod_eq_of_lt (by omega)
          have h2r_sub : (2 ^ r - 1) % n = 2 ^ r - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h2r1_sub, h2r_sub]
          have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have hi_lt : i.1 < n := i.2
          congr 1
          by_cases hc : 2 ^ r ≤ i.1
          · have hm1 : (i.1 + n - 2 ^ r) % n = i.1 - 2 ^ r := by
              rw [show i.1 + n - 2 ^ r = (i.1 - 2 ^ r) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hm1]; congr 1; omega
          · have hm1 : (i.1 + n - 2 ^ r) % n = i.1 + n - 2 ^ r := Nat.mod_eq_of_lt (by omega)
            rw [hm1, show i.1 + n - 2 ^ r + n - (2 ^ r - 1) = (i.1 + n - (2 ^ (r + 1) - 1)) + n by omega,
              Nat.add_mod_right]
        rw [show A_of pr1 i = pr1 g_i.q1 from rfl, show B_of (r + 1) pr1 i = pr1 g_i.q2 from rfl,
            hstep_r, he1, he2]
        have hg_app : unpackP2 (gSymTribMat.mulVec (packP2 a b)) =
            ((a.1 + a.2 + b.2, a.1), (b.2, a.1 + b.1 + b.2)) := by
          simp [gSymTribMat, unpackP2, packP2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hg1 : applyTwoCliff g_i pr g_i.q1 = (unpackP2 (g_i.g.1.mulVec (packP2 (pr g_i.q1) (pr g_i.q2)))).1 := by
          simp [applyTwoCliff, g_i.hne]
        have hg2 : applyTwoCliff g_i pr g_i.q2 = (unpackP2 (g_i.g.1.mulVec (packP2 (pr g_i.q1) (pr g_i.q2)))).2 := by
          simp [applyTwoCliff]
        rw [hg1, hg2, show pr g_i.q1 = a from rfl, hshift_eq, show g_i.g.1 = gSymTribMat from rfl, hg_app]
        exact ⟨rfl, rfl⟩
      -- Disjointness of S0 = {d < 2^r} and S1 = {2^r ≤ d < 2^{r+1}} where d(i) = (i + n - i0) % n!
      let dist (i : Fin n) : ℕ := (i.1 + n - i0.1) % n
      have hdist_lt : ∀ i : Fin n, dist i < n := fun i => Nat.mod_lt _ hn
      have hsub_comm : ∀ x u v : ℕ, x < n → u < n → v < n →
          ((x + n - u) % n + n - v) % n = ((x + n - v) % n + n - u) % n := by
        intro x u v hx hu hv
        have hstep : ∀ a b : ℕ, a < n → b < n → ((x + n - a) % n + n - b) % n = (x + 2 * n - a - b) % n := by
          intro a b ha hb
          by_cases h1 : a ≤ x
          · have hm : (x + n - a) % n = x - a := by
              rw [show x + n - a = (x - a) + n by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hm, show x + 2 * n - a - b = (x - a + n - b) + n by omega, Nat.add_mod_right]
          · have hm : (x + n - a) % n = x + n - a := Nat.mod_eq_of_lt (by omega)
            rw [hm, show x + 2 * n - a - b = x + n - a + n - b by omega]
        rw [hstep u v hu hv, hstep v u hv hu]
        congr 1; omega
      have hdist_shift : ∀ i : Fin n,
          dist ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩ = (dist i + n - 2 ^ r) % n :=
        fun i => hsub_comm i.1 (2 ^ r) i0.1 i.2 h2r_lt i0.2
      -- Support invariant at r + 1
      have hsupp' : ∀ i : Fin n, dist i ≥ 2 ^ (r + 1) → A_of pr1 i = (0, 0) ∧ B_of (r + 1) pr1 i = (0, 0) := by
        intro i hi
        have ⟨hA, hB⟩ := hpair_eq i
        have hAi : A_of pr i = (0, 0) := (hsupp i (show (i.1 + n - i0.1) % n ≥ 2 ^ r by change dist i ≥ 2 ^ r; omega)).1
        have hd_sh : dist ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩ ≥ 2 ^ r := by
          rw [hdist_shift i]
          have hdi : dist i < n := hdist_lt i
          have hm : (dist i + n - 2 ^ r) % n = dist i - 2 ^ r := by
            rw [show dist i + n - 2 ^ r = (dist i - 2 ^ r) + n by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hm]; omega
        have hBi : B_of r pr ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩ = (0, 0) := (hsupp _ hd_sh).2
        rw [hA, hB, hAi, hBi]; simp
      -- Disjointness: on dist i < 2^r, b = 0; on 2^r ≤ dist i < 2^{r+1}, a = 0!
      have hB_zero_lo : ∀ i : Fin n, dist i < 2 ^ r → B_of r pr ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩ = (0, 0) := by
        intro i hi; refine (hsupp _ ?_).2
        change dist ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩ ≥ 2 ^ r
        rw [hdist_shift i]
        have : (dist i + n - 2 ^ r) % n = dist i + n - 2 ^ r := Nat.mod_eq_of_lt (by omega)
        rw [this]; omega
      have hA_zero_hi : ∀ i : Fin n, 2 ^ r ≤ dist i → A_of pr i = (0, 0) := fun i hi => (hsupp i hi).1
      -- Bijection shift_i : Fin n ≃ Fin n sending i ↦ (i + n - 2^r) % n
      have hsh_left : ∀ x c : ℕ, x < n → c < n → ((x + n - c) % n + c) % n = x := by
        intro x c hx hc
        by_cases h : c ≤ x
        · have hm : (x + n - c) % n = x - c := by
            rw [show x + n - c = (x - c) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm, show x - c + c = x by omega]; exact Nat.mod_eq_of_lt hx
        · have hm : (x + n - c) % n = x + n - c := Nat.mod_eq_of_lt (by omega)
          rw [hm, show x + n - c + c = x + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hx
      have hsh_right : ∀ x c : ℕ, x < n → c < n → ((x + c) % n + n - c) % n = x := by
        intro x c hx hc
        by_cases h : x + c < n
        · rw [Nat.mod_eq_of_lt h, show x + c + n - c = x + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hx
        · have hm : (x + c) % n = x + c - n :=
            calc (x + c) % n = ((x + c - n) + n) % n := by congr 1; omega
              _ = (x + c - n) % n := Nat.add_mod_right _ _
              _ = x + c - n := Nat.mod_eq_of_lt (by omega)
          rw [hm, show x + c - n + n - c = x by omega]; exact Nat.mod_eq_of_lt hx
      let sh : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.1 + n - 2 ^ r) % n, Nat.mod_lt _ hn⟩
          invFun := fun j => ⟨(j.1 + 2 ^ r) % n, Nat.mod_lt _ hn⟩
          left_inv := fun i => Fin.ext (hsh_left i.1 (2 ^ r) i.2 h2r_lt)
          right_inv := fun j => Fin.ext (hsh_right j.1 (2 ^ r) j.2 h2r_lt) }
      -- Compute all 6 counts!
      have hcnt_A : ∀ P : Pauli1, P ≠ (0, 0) →
          cnt (A_of pr1) P =
            (match P with
             | (1, 0) => cnt (A_of pr) (0, 1) + cnt (B_of r pr) (0, 1) + cnt (B_of r pr) (1, 1)
             | (0, 1) => cnt (A_of pr) (1, 1)
             | (1, 1) => cnt (A_of pr) (1, 0)
             | (0, 0) => 0) := by
        intro P hP
        let S0 := Finset.univ.filter fun i : Fin n => dist i < 2 ^ r
        let S1 := Finset.univ.filter fun i : Fin n => 2 ^ r ≤ dist i
        have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h0 h1 => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
        have hpart : ∀ (f : Fin n → Pauli1), cnt f P =
            (S0.filter fun i => f i = P).card + (S1.filter fun i => f i = P).card := by
          intro f; unfold cnt; rw [← Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1]
          constructor
          · intro h; by_cases hd : dist i < 2 ^ r <;> [exact Or.inl ⟨hd, h⟩; exact Or.inr ⟨by omega, h⟩]
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        have hA0 : ∀ (Q : Pauli1), Q ≠ (0, 0) → (S0.filter fun i => A_of pr i = Q).card = cnt (A_of pr) Q := by
          intro Q hQ; unfold cnt; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by by_contra hn'; exact hQ (h.symm.trans (hA_zero_hi i (by omega))), h⟩⟩
        have hB1 : ∀ (Q : Pauli1), Q ≠ (0, 0) → (S1.filter fun i => B_of r pr (sh i) = Q).card = cnt (B_of r pr) Q := by
          intro Q hQ; unfold cnt
          refine Finset.card_bij (fun i _ => sh i) ?_ (fun _ _ _ _ h => sh.injective h) ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro j hj; refine ⟨sh.symm j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simpa using (Finset.mem_filter.mp hj).2⟩, sh.apply_symm_apply j⟩
            by_contra hn'; push Not at hn'
            have hz := hB_zero_lo (sh.symm j) hn'
            change B_of r pr (sh (sh.symm j)) = (0, 0) at hz
            rw [sh.apply_symm_apply] at hz
            exact hQ ((Finset.mem_filter.mp hj).2.symm.trans hz)
        have hS0_A : (S0.filter fun i => A_of pr1 i = P).card =
            (match P with
             | (1, 0) => (S0.filter fun i => A_of pr i = (0, 1)).card
             | (0, 1) => (S0.filter fun i => A_of pr i = (1, 1)).card
             | (1, 1) => (S0.filter fun i => A_of pr i = (1, 0)).card
             | (0, 0) => 0) := by
          rcases hP4 P with rfl | rfl | rfl | rfl
          · exact absurd rfl hP
          · congr 1; ext i; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hi, hv⟩ => ⟨hi, ?_⟩, fun ⟨hi, hv⟩ => ⟨hi, ?_⟩⟩
            · have hbz := hB_zero_lo i (Finset.mem_filter.mp hi).2; rw [(hpair_eq i).1, hbz] at hv
              rcases hP4 (A_of pr i) with h | h | h | h <;> rw [h] at hv ⊢ <;> exact absurd hv (by decide)
            · have hbz := hB_zero_lo i (Finset.mem_filter.mp hi).2; rw [(hpair_eq i).1, hbz, hv]; decide
          · congr 1; ext i; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hi, hv⟩ => ⟨hi, ?_⟩, fun ⟨hi, hv⟩ => ⟨hi, ?_⟩⟩
            · have hbz := hB_zero_lo i (Finset.mem_filter.mp hi).2; rw [(hpair_eq i).1, hbz] at hv
              rcases hP4 (A_of pr i) with h | h | h | h <;> rw [h] at hv ⊢ <;> exact absurd hv (by decide)
            · have hbz := hB_zero_lo i (Finset.mem_filter.mp hi).2; rw [(hpair_eq i).1, hbz, hv]; decide
          · congr 1; ext i; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hi, hv⟩ => ⟨hi, ?_⟩, fun ⟨hi, hv⟩ => ⟨hi, ?_⟩⟩
            · have hbz := hB_zero_lo i (Finset.mem_filter.mp hi).2; rw [(hpair_eq i).1, hbz] at hv
              rcases hP4 (A_of pr i) with h | h | h | h <;> rw [h] at hv ⊢ <;> exact absurd hv (by decide)
            · have hbz := hB_zero_lo i (Finset.mem_filter.mp hi).2; rw [(hpair_eq i).1, hbz, hv]; decide
        have hS1_A : (S1.filter fun i => A_of pr1 i = P).card =
            (match P with
             | (1, 0) => (S1.filter fun i => B_of r pr (sh i) = (0, 1)).card + (S1.filter fun i => B_of r pr (sh i) = (1, 1)).card
             | (0, 1) => 0
             | (1, 1) => 0
             | (0, 0) => 0) := by
          rcases hP4 P with rfl | rfl | rfl | rfl
          · exact absurd rfl hP
          · rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 => by
              have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
              rw [e1] at e2; exact absurd e2 (by decide))]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hi, hv⟩; rw [(hpair_eq i).1, hA_zero_hi i (Finset.mem_filter.mp hi).2] at hv
              rcases hP4 (B_of r pr (sh i)) with h | h | h | h
              · change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h] at hv; exact absurd hv (by decide)
              · change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h] at hv; exact absurd hv (by decide)
              · exact Or.inl ⟨hi, h⟩
              · exact Or.inr ⟨hi, h⟩
            · rintro (⟨hi, hv⟩ | ⟨hi, hv⟩)
              · refine ⟨hi, ?_⟩; rw [(hpair_eq i).1, hA_zero_hi i (Finset.mem_filter.mp hi).2]
                change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at hv; rw [hv]; decide
              · refine ⟨hi, ?_⟩; rw [(hpair_eq i).1, hA_zero_hi i (Finset.mem_filter.mp hi).2]
                change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at hv; rw [hv]; decide
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi
            rw [(hpair_eq i).1, hA_zero_hi i (Finset.mem_filter.mp hi).2]
            rcases hP4 (B_of r pr (sh i)) with h | h | h | h <;>
              (change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h]; decide)
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi
            rw [(hpair_eq i).1, hA_zero_hi i (Finset.mem_filter.mp hi).2]
            rcases hP4 (B_of r pr (sh i)) with h | h | h | h <;>
              (change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h]; decide)
        rw [hpart (A_of pr1), hS0_A, hS1_A]
        rcases hP4 P with rfl | rfl | rfl | rfl
        · exact absurd rfl hP
        · simp [hA0 (0, 1) (by decide), hB1 (0, 1) (by decide), hB1 (1, 1) (by decide), add_assoc]
        · simp [hA0 (1, 1) (by decide)]
        · simp [hA0 (1, 0) (by decide)]
      have hcnt_B : ∀ P : Pauli1, P ≠ (0, 0) →
          cnt (B_of (r + 1) pr1) P =
            (match P with
             | (1, 0) => cnt (B_of r pr) (1, 1)
             | (0, 1) => cnt (B_of r pr) (1, 0) + cnt (A_of pr) (1, 0) + cnt (A_of pr) (1, 1)
             | (1, 1) => cnt (B_of r pr) (0, 1)
             | (0, 0) => 0) := by
        intro P hP
        let S0 := Finset.univ.filter fun i : Fin n => dist i < 2 ^ r
        let S1 := Finset.univ.filter fun i : Fin n => 2 ^ r ≤ dist i
        have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h0 h1 => by
          have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
        have hpart : ∀ (f : Fin n → Pauli1), cnt f P =
            (S0.filter fun i => f i = P).card + (S1.filter fun i => f i = P).card := by
          intro f; unfold cnt; rw [← Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1]
          exact ⟨fun h => if hd : dist i < 2 ^ r then Or.inl ⟨hd, h⟩ else Or.inr ⟨by omega, h⟩,
                 fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h⟩
        have hA0 : ∀ (Q : Pauli1), Q ≠ (0, 0) → (S0.filter fun i => A_of pr i = Q).card = cnt (A_of pr) Q := by
          intro Q hQ; unfold cnt; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by by_contra hn'; exact hQ (h.symm.trans (hA_zero_hi i (by omega))), h⟩⟩
        have hB1 : ∀ (Q : Pauli1), Q ≠ (0, 0) → (S1.filter fun i => B_of r pr (sh i) = Q).card = cnt (B_of r pr) Q := by
          intro Q hQ; unfold cnt
          refine Finset.card_bij (fun i _ => sh i) (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => sh.injective h) fun j hj =>
            ⟨sh.symm j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              by_contra hn'; push Not at hn'; have hz := hB_zero_lo (sh.symm j) hn'
              change B_of r pr (sh (sh.symm j)) = (0, 0) at hz; rw [sh.apply_symm_apply] at hz
              exact hQ ((Finset.mem_filter.mp hj).2.symm.trans hz)⟩, by simpa using (Finset.mem_filter.mp hj).2⟩, sh.apply_symm_apply j⟩
        have hS1_B : (S1.filter fun i => B_of (r + 1) pr1 i = P).card =
            (match P with
             | (1, 0) => (S1.filter fun i => B_of r pr (sh i) = (1, 1)).card
             | (0, 1) => (S1.filter fun i => B_of r pr (sh i) = (1, 0)).card
             | (1, 1) => (S1.filter fun i => B_of r pr (sh i) = (0, 1)).card
             | (0, 0) => 0) := by
          rcases hP4 P with rfl | rfl | rfl | rfl
          · exact absurd rfl hP
          · congr 1; ext i; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hi, hv⟩ => ⟨hi, ?_⟩, fun ⟨hi, hv⟩ => ⟨hi, ?_⟩⟩
            · rw [(hpair_eq i).2, hA_zero_hi i (Finset.mem_filter.mp hi).2] at hv
              rcases hP4 (B_of r pr (sh i)) with h | h | h | h <;>
                (change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h] at hv) <;>
                first | exact h | exact absurd hv (by decide)
            · rw [(hpair_eq i).2, hA_zero_hi i (Finset.mem_filter.mp hi).2]
              change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at hv; rw [hv]; decide
          · congr 1; ext i; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hi, hv⟩ => ⟨hi, ?_⟩, fun ⟨hi, hv⟩ => ⟨hi, ?_⟩⟩
            · rw [(hpair_eq i).2, hA_zero_hi i (Finset.mem_filter.mp hi).2] at hv
              rcases hP4 (B_of r pr (sh i)) with h | h | h | h <;>
                (change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h] at hv) <;>
                first | exact h | exact absurd hv (by decide)
            · rw [(hpair_eq i).2, hA_zero_hi i (Finset.mem_filter.mp hi).2]
              change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at hv; rw [hv]; decide
          · congr 1; ext i; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hi, hv⟩ => ⟨hi, ?_⟩, fun ⟨hi, hv⟩ => ⟨hi, ?_⟩⟩
            · rw [(hpair_eq i).2, hA_zero_hi i (Finset.mem_filter.mp hi).2] at hv
              rcases hP4 (B_of r pr (sh i)) with h | h | h | h <;>
                (change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at h; rw [h] at hv) <;>
                first | exact h | exact absurd hv (by decide)
            · rw [(hpair_eq i).2, hA_zero_hi i (Finset.mem_filter.mp hi).2]
              change B_of r pr ⟨(i.1 + n - 2 ^ r) % n, _⟩ = _ at hv; rw [hv]; decide
        have hS0_B : (S0.filter fun i => B_of (r + 1) pr1 i = P).card =
            (match P with
             | (1, 0) => 0
             | (0, 1) => (S0.filter fun i => A_of pr i = (1, 0)).card + (S0.filter fun i => A_of pr i = (1, 1)).card
             | (1, 1) => 0
             | (0, 0) => 0) := by
          rcases hP4 P with rfl | rfl | rfl | rfl
          · exact absurd rfl hP
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi
            rw [(hpair_eq i).2, hB_zero_lo i (Finset.mem_filter.mp hi).2]
            rcases hP4 (A_of pr i) with h | h | h | h <;> (rw [h]; decide)
          · rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 => by
              have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
              rw [e1] at e2; exact absurd e2 (by decide))]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hi, hv⟩; rw [(hpair_eq i).2, hB_zero_lo i (Finset.mem_filter.mp hi).2] at hv
              rcases hP4 (A_of pr i) with h | h | h | h
              · rw [h] at hv; exact absurd hv (by decide)
              · exact Or.inl ⟨hi, h⟩
              · rw [h] at hv; exact absurd hv (by decide)
              · exact Or.inr ⟨hi, h⟩
            · rintro (⟨hi, hv⟩ | ⟨hi, hv⟩)
              · refine ⟨hi, ?_⟩; rw [(hpair_eq i).2, hB_zero_lo i (Finset.mem_filter.mp hi).2, hv]; decide
              · refine ⟨hi, ?_⟩; rw [(hpair_eq i).2, hB_zero_lo i (Finset.mem_filter.mp hi).2, hv]; decide
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi
            rw [(hpair_eq i).2, hB_zero_lo i (Finset.mem_filter.mp hi).2]
            rcases hP4 (A_of pr i) with h | h | h | h <;> (rw [h]; decide)
        rw [hpart (B_of (r + 1) pr1), hS0_B, hS1_B]
        rcases hP4 P with rfl | rfl | rfl | rfl
        · exact absurd rfl hP
        · simp only [hB1 (1, 1) (by decide), zero_add]
        · simp only [hA0 (1, 0) (by decide), hA0 (1, 1) (by decide), hB1 (1, 0) (by decide)]; omega
        · simp only [hB1 (0, 1) (by decide), zero_add]
      refine ⟨hsupp', ?_⟩
      rw [Function.iterate_succ_apply', ← hcnt]
      simp [m6Step, hcnt_A (1, 0) (by decide), hcnt_A (0, 1) (by decide), hcnt_A (1, 1) (by decide),
        hcnt_B (1, 0) (by decide), hcnt_B (0, 1) (by decide), hcnt_B (1, 1) (by decide)]
  -- Conclude by relating the final Hamming weight of tribShiftGL2Map to m6Wt!
  have ⟨_, hcntT⟩ := hinv T le_rfl
  have hlen : (tribShiftCircuit T).layers.length = T := by simp [tribShiftCircuit]
  set pT := applyCliff (tribShiftCircuit T) p_init
  have hpT_eq : pT = ((tribShiftCircuit T).layers.take T).foldl
      (fun s L => L.gates.foldl (fun s' g => applyTwoCliff g s') (fun q => applySp2 (L.locals q) (s q))) p_init := by
    have htakeT : (tribShiftCircuit T).layers.take T = (tribShiftCircuit T).layers :=
      List.take_of_length_le hlen.le
    unfold pT applyCliff; rw [htakeT]; dsimp only [tribShiftCircuit]
    funext q; unfold applySp2; rw [Matrix.one_mulVec]; rfl
  have hmap : tribShiftGL2Map T (Pi.single ⟨2 * q0.1 + t_idx.1 % 2, by
      have hi := i0.2; rcases t_idx with ⟨tv, htv⟩; dsimp only [q0]
      interval_cases tv <;> simp only [show ¬(2 < 2) by norm_num, show ¬(3 < 2) by norm_num,
        show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ↓reduceIte] <;> omega⟩ 1) =
      fun idx => let r := pT ⟨idx.1 / 2, by omega⟩; if idx.1 % 2 = 0 then r.1 else r.2 := by
    have hidx_lt : 2 * q0.1 + t_idx.1 % 2 < 4 * 2 ^ T := by
      have hi := i0.2; rcases t_idx with ⟨tv, htv⟩; dsimp only [q0]
      interval_cases tv <;> simp only [show ¬(2 < 2) by norm_num, show ¬(3 < 2) by norm_num,
        show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ↓reduceIte] <;> omega
    have hinp : ∀ q : Fin (2 * 2 ^ T),
        ((Pi.single (M := fun _ => ZMod 2) (⟨2 * q0.1 + t_idx.1 % 2, hidx_lt⟩ : Fin (4 * 2 ^ T)) (1 : ZMod 2)) ⟨2 * q.1, by omega⟩,
         (Pi.single (M := fun _ => ZMod 2) (⟨2 * q0.1 + t_idx.1 % 2, hidx_lt⟩ : Fin (4 * 2 ^ T)) (1 : ZMod 2)) ⟨2 * q.1 + 1, by omega⟩) =
        p_init q := by
      intro q; by_cases hq : q = q0
      · have hqv : q.1 = q0.1 := congrArg Fin.val hq
        rw [hq]; simp only [p_init, singlePauli, ↓reduceIte, P0, Pi.single_apply, Fin.ext_iff]
        by_cases hm : t_idx.1 % 2 = 0
        · rw [ite_eq_left hm, hm]; apply Prod.ext <;> simp
        · have hm1 : t_idx.1 % 2 = 1 := by omega
          rw [ite_eq_right hm, hm1]; apply Prod.ext <;> simp
      · have hne : q.1 ≠ q0.1 := fun h => hq (Fin.ext h)
        apply Prod.ext <;> simp [p_init, singlePauli, hq, Pi.single_apply, Fin.ext_iff] <;> omega
    unfold tribShiftGL2Map; dsimp only; rw [funext hinp]
  rw [hmap]
  -- Count nonzero bits = ∑ q, (if (pT q).1 ≠ 0 then 1 else 0) + (if (pT q).2 ≠ 0 then 1 else 0)
  have hsum_bits : (Finset.univ.filter fun idx : Fin (4 * n) =>
      (if idx.1 % 2 = 0 then (pT ⟨idx.1 / 2, by omega⟩).1 else (pT ⟨idx.1 / 2, by omega⟩).2) ≠ 0).card =
      ∑ q : Fin (2 * n), ((if (pT q).1 ≠ 0 then 1 else 0) + (if (pT q).2 ≠ 0 then 1 else 0)) := by
    let e : Fin (4 * n) ≃ Fin (2 * n) × Fin 2 :=
      { toFun := fun idx => (⟨idx.1 / 2, by omega⟩, ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
        invFun := fun ⟨q, b⟩ => ⟨2 * q.1 + b.1, by omega⟩
        left_inv := fun idx => Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨q, b⟩ => Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) }
    have hcard : (Finset.univ.filter fun idx : Fin (4 * n) =>
        (if idx.1 % 2 = 0 then (pT ⟨idx.1 / 2, by omega⟩).1 else (pT ⟨idx.1 / 2, by omega⟩).2) ≠ 0).card =
        ∑ idx : Fin (4 * n), if (if idx.1 % 2 = 0 then (pT ⟨idx.1 / 2, by omega⟩).1 else (pT ⟨idx.1 / 2, by omega⟩).2) ≠ 0 then 1 else 0 :=
      Finset.card_filter _ _
    rw [hcard, ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.sum_univ_two]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    have h1 : (2 * q.1 + 0) / 2 = q.1 := by omega
    have h2 : (2 * q.1 + 0) % 2 = 0 := by omega
    have h3 : (2 * q.1 + 1) / 2 = q.1 := by omega
    have h4 : (2 * q.1 + 1) % 2 = 1 := by omega
    simp only [Fin.val_zero, Fin.val_one, h1, h2, h3, h4, ↓reduceIte, one_ne_zero, Fin.eta]
  rw [hsum_bits]
  -- Split ∑ q : Fin (2 * n) into A_of pT and B_of T pT!
  let eB : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.1 + n - cum T) % n, Nat.mod_lt _ hn⟩
      invFun := fun j => ⟨(j.1 + cum T) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => Fin.ext (by
        have hx := i.2; have hc : cum T < n := Nat.mod_lt _ hn; dsimp only
        by_cases h : cum T ≤ i.1
        · have hm : (i.1 + n - cum T) % n = i.1 - cum T := by
            rw [show i.1 + n - cum T = (i.1 - cum T) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm, show i.1 - cum T + cum T = i.1 by omega]; exact Nat.mod_eq_of_lt hx
        · have hm : (i.1 + n - cum T) % n = i.1 + n - cum T := Nat.mod_eq_of_lt (by omega)
          rw [hm, show i.1 + n - cum T + cum T = i.1 + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hx)
      right_inv := fun j => Fin.ext (by
        have hx := j.2; have hc : cum T < n := Nat.mod_lt _ hn; dsimp only
        by_cases h : j.1 + cum T < n
        · rw [Nat.mod_eq_of_lt h, show j.1 + cum T + n - cum T = j.1 + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hx
        · have hm : (j.1 + cum T) % n = j.1 + cum T - n :=
            calc (j.1 + cum T) % n = ((j.1 + cum T - n) + n) % n := by congr 1; omega
              _ = (j.1 + cum T - n) % n := Nat.add_mod_right _ _
              _ = j.1 + cum T - n := Nat.mod_eq_of_lt (by omega)
          rw [hm, show j.1 + cum T - n + n - cum T = j.1 by omega]; exact Nat.mod_eq_of_lt hx) }
  have hsplit : ∑ q : Fin (2 * n), ((if (pT q).1 ≠ 0 then 1 else 0) + (if (pT q).2 ≠ 0 then 1 else 0)) =
      ∑ i : Fin n, ((if (A_of pT i).1 ≠ 0 then 1 else 0) + (if (A_of pT i).2 ≠ 0 then 1 else 0)) +
      ∑ i : Fin n, ((if (B_of T pT i).1 ≠ 0 then 1 else 0) + (if (B_of T pT i).2 ≠ 0 then 1 else 0)) := by
    let e2 : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
      { toFun := fun q => if h : q.1 < n then .inl ⟨q.1, h⟩ else .inr ⟨q.1 - n, by omega⟩
        invFun := fun s => match s with | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨n + j.1, by omega⟩
        left_inv := fun q => by
          by_cases h : q.1 < n
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
        right_inv := fun s => by cases s <;> simp [Fin.is_lt] }
    rw [← e2.symm.sum_comp, Fintype.sum_sum_type]; congr 1
    exact (eB.sum_comp fun j => (if (pT ⟨n + j.1, by omega⟩).1 ≠ 0 then 1 else 0) +
      (if (pT ⟨n + j.1, by omega⟩).2 ≠ 0 then 1 else 0)).symm
  have hwt_cnt : ∀ f : Fin n → Pauli1,
      ∑ i : Fin n, ((if (f i).1 ≠ 0 then 1 else 0) + (if (f i).2 ≠ 0 then 1 else 0)) =
      cnt f (1, 0) + cnt f (0, 1) + 2 * cnt f (1, 1) := by
    intro f; unfold cnt
    calc _ = ∑ i : Fin n, ((if f i = (1, 0) then 1 else 0) + (if f i = (0, 1) then 1 else 0) +
              2 * (if f i = (1, 1) then 1 else 0)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases hP4 (f i) with h | h | h | h <;> rw [h] <;> decide
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  rw [hsplit, hwt_cnt, hwt_cnt, hpT_eq]
  rw [← hcntT]; unfold m6Wt; dsimp only; omega

/-- **Combined Hierarchy and Full-Circuit `Bell-Ricochet` Separation Theorem**. -/
theorem depth_hierarchy_and_separation_proved {τ : ℝ} (hτ : IsTribRoot τ) :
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
        tribShiftGL2Map T x) → (Real.logb 2 τ / Real.logb 2 goldenPhi) * (T : ℝ) - 1 ≤ (C.length : ℝ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt_φτ : goldenPhi < τ := by linarith [goldenPhi_lt_1619, tribRoot_gt_18392 hτ]
  have hlogφ_pos : 0 < Real.logb 2 goldenPhi := div_pos (Real.log_pos goldenPhi_gt_one) hl2
  have hlogτ_pos : 0 < Real.logb 2 τ := div_pos (Real.log_pos (tribRoot_gt_one hτ)) hl2
  have hlogτ_lt1 : Real.logb 2 τ < 1 := by
    rw [Real.logb, div_lt_one hl2]; exact Real.log_lt_log hτ.1 (tribRoot_lt_two hτ)
  have hlogφ_lt_logτ : Real.logb 2 goldenPhi < Real.logb 2 τ :=
    div_lt_div_of_pos_right (Real.log_lt_log goldenPhi_pos hlt_φτ) hl2
  -- Shared GL₂ Frobenius lower bound for any T ≥ 1!
  have hfrob : ∀ T : ℕ, ∀ {a : ℕ} (C : GL2Circuit (4 * 2 ^ T + a)),
      (∀ x, (fun i => applyGL2 C (fun j => if h : j.1 < 4 * 2 ^ T then x ⟨j.1, h⟩ else 0) (Fin.castAdd a i)) =
        tribShiftGL2Map T x) →
      ((m6Wt (m6Step^[T] (1, 0, 0, 0, 0, 0)) : ℝ) ^ 2 +
       (m6Wt (m6Step^[T] (0, 1, 0, 0, 0, 0)) : ℝ) ^ 2) / 2 ≤ goldenPhi ^ (2 * C.length) := by
    intro T a C hC
    let n := 2 ^ T
    have hE := gl2_circuit_energy_bound C
    have hcol : ∀ (j : Fin (4 * n)),
        physBitWt (4 * n) (applyGL2 C (Pi.single (Fin.castAdd a j) 1)) =
        (Finset.univ.filter fun idx : Fin (4 * n) => tribShiftGL2Map T (Pi.single j 1) idx ≠ 0).card := by
      intro j; unfold physBitWt; congr 1; ext idx
      have harg : (fun k : Fin (4 * n + a) => if h : k.1 < 4 * n then (Pi.single j (1 : ZMod 2) : Fin (4 * n) → ZMod 2) ⟨k.1, h⟩ else 0) =
          Pi.single (Fin.castAdd a j) 1 := by
        ext k; by_cases hk : k.1 < 4 * n
        · simp [hk, Pi.single_apply, Fin.ext_iff]
        · have hne : k ≠ Fin.castAdd a j := fun h => hk (by rw [h]; exact j.2)
          simp [hk, hne]
      have := congrFun (hC (Pi.single j 1)) idx; rw [harg] at this; simp [this]
    have hsum_low : ∑ j : Fin (4 * n),
        ((Finset.univ.filter fun idx : Fin (4 * n) => tribShiftGL2Map T (Pi.single j 1) idx ≠ 0).card : ℝ) ^ 2 ≤
        (4 * n : ℝ) * goldenPhi ^ (2 * C.length) := by
      calc _ = ∑ j : Fin (4 * n), (physBitWt (4 * n) (applyGL2 C (Pi.single (Fin.castAdd a j) 1)) : ℝ) ^ 2 := by
              congr 1; ext j; rw [hcol j]
        _ = ∑ q ∈ Finset.univ.image (Fin.castAdd a), (physBitWt (4 * n) (applyGL2 C (Pi.single q 1)) : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective _ _ h)]
        _ ≤ ∑ q : Fin (4 * n + a), (physBitWt (4 * n) (applyGL2 C (Pi.single q 1)) : ℝ) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ (4 * n : ℝ) * goldenPhi ^ (2 * C.length) := by simpa [n] using hE
    -- Group j : Fin (4 * n) by (i0 : Fin n, t_idx : Fin 4)
    let e4 : Fin n × Fin 4 ≃ Fin (4 * n) :=
      { toFun := fun ⟨i0, t⟩ =>
          ⟨2 * (if t.1 < 2 then i0.1 else n + i0.1) + t.1 % 2, by
            have hi := i0.2; rcases t with ⟨tv, htv⟩; dsimp only
            interval_cases tv <;> simp only [show ¬(2 < 2) by norm_num, show ¬(3 < 2) by norm_num,
              show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ↓reduceIte] <;> omega⟩
        invFun := fun j => (⟨(j.1 / 2) % n, Nat.mod_lt _ (Nat.two_pow_pos T)⟩,
          ⟨(if j.1 / 2 < n then 0 else 2) + j.1 % 2, by have := j.2; split_ifs <;> omega⟩)
        left_inv := fun ⟨i0, t⟩ => by
          have hi : i0.1 < 2 ^ T := i0.2
          have h_d1 : ∀ x : ℕ, (2 * x + 1) / 2 = x := fun x => by omega
          have h_m1 : ∀ x : ℕ, (2 * x + 1) % 2 = 1 := fun x => by omega
          have h_d0 : ∀ x : ℕ, (2 * x) / 2 = x := fun x => by omega
          have h_m0 : ∀ x : ℕ, (2 * x) % 2 = 0 := fun x => by omega
          have h_sub : (2 ^ T + i0.1) % 2 ^ T = i0.1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          have h_notlt : ¬ (2 ^ T + i0.1 < 2 ^ T) := by omega
          rcases t with ⟨tv, htv⟩
          apply Prod.ext <;> apply Fin.ext <;> dsimp only [n] at * <;> interval_cases tv <;>
            simp only [show ¬(2 < 2) by norm_num, show ¬(3 < 2) by norm_num, show (0 : ℕ) < 2 by norm_num,
              show (1 : ℕ) < 2 by norm_num, ↓reduceIte,
              show (0 : ℕ) % 2 = 0 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
              add_zero, h_d1, h_m1, h_d0, h_m0, Nat.mod_eq_of_lt hi, h_sub, hi, h_notlt]
        right_inv := fun j => by
          have hj := j.2; apply Fin.ext; dsimp only
          by_cases h : j.1 / 2 < n
          · simp only [h, ↓reduceIte, zero_add]
            have hlt2 : j.1 % 2 < 2 := by omega
            rw [ite_eq_left hlt2, Nat.mod_eq_of_lt h]; omega
          · simp only [h, ↓reduceIte]
            have hge2 : ¬ (2 + j.1 % 2 < 2) := by omega
            rw [ite_eq_right hge2, show j.1 / 2 % n = j.1 / 2 - n from
              calc j.1 / 2 % n = ((j.1 / 2 - n) + n) % n := by congr 1; omega
                _ = (j.1 / 2 - n) % n := Nat.add_mod_right _ _
                _ = j.1 / 2 - n := Nat.mod_eq_of_lt (by omega)]; omega }
    rw [← e4.sum_comp, Fintype.sum_prod_type] at hsum_low
    have hinner : ∀ i0 : Fin n,
        ∑ t : Fin 4, ((Finset.univ.filter fun idx : Fin (4 * n) =>
          tribShiftGL2Map T (Pi.single (e4 (i0, t)) 1) idx ≠ 0).card : ℝ) ^ 2 =
        2 * ((m6Wt (m6Step^[T] (1, 0, 0, 0, 0, 0)) : ℝ) ^ 2 +
             (m6Wt (m6Step^[T] (0, 1, 0, 0, 0, 0)) : ℝ) ^ 2) := by
      intro i0
      have hw := fun t : Fin 4 => tribShift_col_wt T i0 t
      have hsym2 : m6Wt (m6Step^[T] (0, 0, 0, 1, 0, 0)) = m6Wt (m6Step^[T] (0, 1, 0, 0, 0, 0)) := by
        have hswap : ∀ k (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
            m6Step^[k] (v.2.2.2.2.1, v.2.2.2.1, v.2.2.2.2.2, v.2.1, v.1, v.2.2.1) =
            ((m6Step^[k] v).2.2.2.2.1, (m6Step^[k] v).2.2.2.1, (m6Step^[k] v).2.2.2.2.2,
             (m6Step^[k] v).2.1, (m6Step^[k] v).1, (m6Step^[k] v).2.2.1) := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ r ih => intro v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (m6Step v)
        have := hswap T (0, 1, 0, 0, 0, 0); simp [m6Wt, this]; omega
      have hsym3 : m6Wt (m6Step^[T] (0, 0, 0, 0, 1, 0)) = m6Wt (m6Step^[T] (1, 0, 0, 0, 0, 0)) := by
        have hswap : ∀ k (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
            m6Step^[k] (v.2.2.2.2.1, v.2.2.2.1, v.2.2.2.2.2, v.2.1, v.1, v.2.2.1) =
            ((m6Step^[k] v).2.2.2.2.1, (m6Step^[k] v).2.2.2.1, (m6Step^[k] v).2.2.2.2.2,
             (m6Step^[k] v).2.1, (m6Step^[k] v).1, (m6Step^[k] v).2.2.1) := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ r ih => intro v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (m6Step v)
        have := hswap T (1, 0, 0, 0, 0, 0); simp [m6Wt, this]; omega
      rw [Fin.sum_univ_four]
      have h0 : (Finset.univ.filter fun idx : Fin (4 * n) => tribShiftGL2Map T (Pi.single (e4 (i0, 0)) 1) idx ≠ 0).card =
          m6Wt (m6Step^[T] (1, 0, 0, 0, 0, 0)) :=
        (congrArg (fun j : Fin (4 * n) => (Finset.univ.filter fun idx : Fin (4 * n) =>
          tribShiftGL2Map T (Pi.single j 1) idx ≠ 0).card) (Fin.ext (by simp [e4, n]))).trans (hw 0)
      have h1 : (Finset.univ.filter fun idx : Fin (4 * n) => tribShiftGL2Map T (Pi.single (e4 (i0, 1)) 1) idx ≠ 0).card =
          m6Wt (m6Step^[T] (0, 1, 0, 0, 0, 0)) :=
        (congrArg (fun j : Fin (4 * n) => (Finset.univ.filter fun idx : Fin (4 * n) =>
          tribShiftGL2Map T (Pi.single j 1) idx ≠ 0).card) (Fin.ext (by simp [e4, n]))).trans (hw 1)
      have h2 : (Finset.univ.filter fun idx : Fin (4 * n) => tribShiftGL2Map T (Pi.single (e4 (i0, 2)) 1) idx ≠ 0).card =
          m6Wt (m6Step^[T] (0, 0, 0, 1, 0, 0)) :=
        (congrArg (fun j : Fin (4 * n) => (Finset.univ.filter fun idx : Fin (4 * n) =>
          tribShiftGL2Map T (Pi.single j 1) idx ≠ 0).card) (Fin.ext (by simp [e4, n]))).trans (hw 2)
      have h3 : (Finset.univ.filter fun idx : Fin (4 * n) => tribShiftGL2Map T (Pi.single (e4 (i0, 3)) 1) idx ≠ 0).card =
          m6Wt (m6Step^[T] (0, 0, 0, 0, 1, 0)) :=
        (congrArg (fun j : Fin (4 * n) => (Finset.univ.filter fun idx : Fin (4 * n) =>
          tribShiftGL2Map T (Pi.single j 1) idx ≠ 0).card) (Fin.ext (by simp [e4, n]))).trans (hw 3)
      rw [h0, h1, h2, h3, hsym2, hsym3]; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_low
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.two_pow_pos T
    nlinarith
  have hm6_eq : ∀ T : ℕ, 1 ≤ T →
      m6Wt (m6Step^[T] (1, 0, 0, 0, 0, 0)) = tribSeq (T + 3) + tribSeq (T + 1) ∧
      m6Wt (m6Step^[T] (0, 1, 0, 0, 0, 0)) = tribSeq (T + 2) + tribSeq T := by
    intro T hT
    have hs1 := m6Step_sym_sum T (1, 0, 0, 0, 0, 0)
    have hs2 := m6Step_sym_sum T (0, 1, 0, 0, 0, 0)
    have ⟨hf1, hf2⟩ := trib_s3_eq T
    dsimp only at hs1 hs2 hf1 hf2
    rw [hf1] at hs1
    rw [show (0 + 0, 1 + 0, 0 + 0) = (0, 1, 0) from rfl, hf2 hT] at hs2
    have h1 : m6Wt (m6Step^[T] (1, 0, 0, 0, 0, 0)) = tribSeq (T + 2) + tribSeq T + 2 * tribSeq (T + 1) := by
      unfold m6Wt
      have a := congrArg (·.1) hs1; have b := congrArg (·.2.1) hs1; have c := congrArg (·.2.2) hs1
      dsimp only at a b c; omega
    have h2 : m6Wt (m6Step^[T] (0, 1, 0, 0, 0, 0)) = tribSeq (T + 1) + tribSeq (T - 1) + 2 * tribSeq T := by
      unfold m6Wt
      have a := congrArg (·.1) hs2; have b := congrArg (·.2.1) hs2; have c := congrArg (·.2.2) hs2
      dsimp only at a b c; omega
    refine ⟨?_, ?_⟩
    · rw [h1]; show _ = tribSeq (T + 2) + tribSeq (T + 1) + tribSeq T + tribSeq (T + 1); omega
    · rw [h2]; cases T with
      | zero => omega
      | succ r =>
        rw [Nat.add_sub_cancel, show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega]
        show _ = tribSeq (r + 2) + tribSeq (r + 1) + tribSeq r + tribSeq (r + 1); omega
  refine ⟨⟨one_lt_one_div hlogτ_pos hlogτ_lt1, one_div_lt_one_div_of_lt hlogφ_pos hlogφ_lt_logτ⟩,
    ratio_bounds hτ, gSymTrib_props, tribMirrorStep_eq, ?_, ?_⟩
  · -- Concrete T = 14 separation: 19 ≤ C.length!
    intro a C hC
    have hf := hfrob 14 C hC
    rw [(hm6_eq 14 (by norm_num)).1, (hm6_eq 14 (by norm_num)).2] at hf
    have ht14 : tribSeq 17 + tribSeq 15 = 7473 := by decide
    have ht12 : tribSeq 16 + tribSeq 14 = 4063 := by decide
    rw [ht14, ht12] at hf
    by_contra hlt; push Not at hlt
    have hle18 : C.length ≤ 18 := by omega
    have hpow_le : goldenPhi ^ (2 * C.length) ≤ goldenPhi ^ (36 : ℕ) :=
      pow_le_pow_right₀ goldenPhi_gt_one.le (by omega)
    have hφ36 : goldenPhi ^ (36 : ℕ) < ((7473 : ℝ) ^ 2 + (4063 : ℝ) ^ 2) / 2 := by
      have hφ18 : goldenPhi ^ (18 : ℕ) < (5779 : ℝ) := by
        have hs := goldenPhi_sq
        have h4 : goldenPhi ^ 4 = 3 * goldenPhi + 2 := by nlinarith [hs]
        have h8 : goldenPhi ^ 8 = 21 * goldenPhi + 13 := by nlinarith [hs, h4]
        have h16 : goldenPhi ^ 16 = 987 * goldenPhi + 610 := by nlinarith [hs, h8]
        have : goldenPhi ^ (18 : ℕ) = 2584 * goldenPhi + 1597 := by
          calc goldenPhi ^ 18 = goldenPhi ^ 16 * goldenPhi ^ 2 := by ring
            _ = (987 * goldenPhi + 610) * (goldenPhi + 1) := by rw [h16, hs]
            _ = 2584 * goldenPhi + 1597 := by nlinarith [hs]
        have hφ_hi : goldenPhi < (161804 : ℝ) / 100000 := by
          unfold goldenPhi
          have : Real.sqrt 5 < (223608 : ℝ) / 100000 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223608 / 100000)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        rw [this]; linarith [hφ_hi]
      calc goldenPhi ^ 36 = (goldenPhi ^ 18) ^ 2 := by ring
        _ < 5779 ^ 2 := pow_lt_pow_left₀ hφ18 (pow_nonneg goldenPhi_pos.le 18) (by norm_num)
        _ < _ := by norm_num
    have hfin : ((7473 : ℝ) ^ 2 + (4063 : ℝ) ^ 2) / 2 ≤ goldenPhi ^ (2 * C.length) := by
      push_cast at hf; exact hf
    linarith [hfin, hpow_le, hφ36]
  · -- Asymptotic family separation for all T ≥ 1!
    intro T hT a C hC
    have hf := hfrob T C hC
    rw [(hm6_eq T hT).1, (hm6_eq T hT).2] at hf
    have ⟨hge1, hge2⟩ := tribSeq_ge_tau_pow T hτ
    have hsq_lb : ((1 + (τ⁻¹) ^ 2) / 2) * τ ^ (2 * T) ≤ goldenPhi ^ (2 * C.length) := by
      have h1 : τ ^ (2 * T) ≤ (tribSeq (T + 3) + tribSeq (T + 1) : ℝ) ^ 2 := by
        calc τ ^ (2 * T) = (τ ^ T) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hτ.1.le T) hge1 2
      have h2 : (τ⁻¹) ^ 2 * τ ^ (2 * T) ≤ (tribSeq (T + 2) + tribSeq T : ℝ) ^ 2 := by
        calc (τ⁻¹) ^ 2 * τ ^ (2 * T) = (τ ^ T / τ) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (div_nonneg (pow_nonneg hτ.1.le T) hτ.1.le) hge2 2
      push_cast at hf; linarith
    have hcoeff_ge : goldenPhi⁻¹ ^ 2 ≤ (1 + (τ⁻¹) ^ 2) / 2 := by
      have ht := tribRoot_lt_18393 hτ; have hp := goldenPhi_gt_1618
      have h1 : ((18393 : ℝ) / 10000)⁻¹ < τ⁻¹ := inv_strictAnti₀ hτ.1 ht
      have h2 : goldenPhi⁻¹ < ((1618 : ℝ) / 1000)⁻¹ := inv_strictAnti₀ (by norm_num) hp
      have h1s : ((18393 : ℝ) / 10000)⁻¹ ^ 2 < (τ⁻¹) ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      have h2s : goldenPhi⁻¹ ^ 2 < ((1618 : ℝ) / 1000)⁻¹ ^ 2 := pow_lt_pow_left₀ h2 (inv_nonneg.mpr goldenPhi_pos.le) (by norm_num)
      have hnum : ((1618 : ℝ) / 1000)⁻¹ ^ 2 < (1 + ((18393 : ℝ) / 10000)⁻¹ ^ 2) / 2 := by norm_num
      linarith
    have hpow : goldenPhi⁻¹ ^ 2 * τ ^ (2 * T) ≤ goldenPhi ^ (2 * C.length) :=
      (mul_le_mul_of_nonneg_right hcoeff_ge (pow_nonneg hτ.1.le (2 * T))).trans hsq_lb
    have hl := Real.log_le_log (mul_pos (pow_pos (inv_pos.mpr goldenPhi_pos) 2) (pow_pos hτ.1 (2 * T))) hpow
    rw [Real.log_mul (pow_pos (inv_pos.mpr goldenPhi_pos) 2).ne' (pow_pos hτ.1 (2 * T)).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv] at hl
    have heq_ratio : Real.logb 2 τ / Real.logb 2 goldenPhi = Real.log τ / Real.log goldenPhi := by
      unfold Real.logb; field_simp [hl2.ne']
    rw [heq_ratio, sub_le_iff_le_add, div_mul_eq_mul_div,
      div_le_iff₀ (Real.log_pos goldenPhi_gt_one)]
    norm_num at hl; linarith
end
end QLDPCDepthHierarchy
end
