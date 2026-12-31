module

public import QLDPCDepthHierarchy.Algebra
public import QLDPCDepthHierarchy.Sp4Classification
set_option autoImplicit false

/-!
# Tier 2 (`Sp₄(𝔽₂)`): Tribonacci Depth Wall and Axis-Balanced Walls

Proves across all `720` elements of `Sp₄(𝔽₂)` (arbitrary ancillas `a : ℕ`,
unlimited free 1-qubit Cliffords, zero `a`-dilution):
- Universal Tribonacci wall: `K · d^{α*} ≤ N · τ^{α* D}`
- Full 3-axis-balanced wall: `K · d ≤ N · (5/3)^D`
- Class-III (and Class 0) `X/Z`-balanced wall: `K · d² ≤ N · (2 + √(3/2))^D`
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

/-- Exact 3-square Class-III `X/Z`-balanced `ℓ₂` SOS identity (`ρ = 2 + √(3/2)`). -/
lemma class3_xz_l2_sos (x0 y0 x1 y1 : ℝ) :
    x0 ^ 2 + x1 ^ 2 + 2 * (x0 + x1) ^ 2 + (y0 + x1) ^ 2 + (x0 + y1) ^ 2 ≤
      (2 + Real.sqrt ((3 : ℝ) / 2)) * (2 * x0 ^ 2 + y0 ^ 2 + 2 * x1 ^ 2 + y1 ^ 2) := by
  set r : ℝ := Real.sqrt ((3 : ℝ) / 2)
  have hr_sq : r ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hr_gt1 : 1 < r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set sx := x0 + x1; set dx := x0 - x1; set sy := y0 + y1; set dy := y0 - y1
  set c1 := Real.sqrt (r - 1)
  have hc1_sq : c1 ^ 2 = r - 1 := Real.sq_sqrt (by linarith)
  have hc1_pos : 0 < c1 := Real.sqrt_pos.mpr (by linarith)
  set c2 := 1 + r
  have hc2_pos : 0 < c2 := by linarith
  set c3 := (2 * c2 ^ 2 - 1) / (4 * c2)
  have hc3_pos : 0 < c3 := by
    apply div_pos _ (by linarith); nlinarith [hr_gt1]
  have hid : (2 + r) * (2 * x0 ^ 2 + y0 ^ 2 + 2 * x1 ^ 2 + y1 ^ 2) -
      (x0 ^ 2 + x1 ^ 2 + 2 * (x0 + x1) ^ 2 + (y0 + x1) ^ 2 + (x0 + y1) ^ 2) =
      (c1 * sx - sy / (2 * c1)) ^ 2 + c2 * (dx + dy / (2 * c2)) ^ 2 + c3 * dy ^ 2 := by
    have h1 : (c1 * sx - sy / (2 * c1)) ^ 2 =
        (r - 1) * sx ^ 2 - sx * sy + (r + 1) / 2 * sy ^ 2 := by
      have hne : c1 ≠ 0 := hc1_pos.ne'
      field_simp [hne]; rw [hc1_sq]
      have : (r - 1) * (r + 1) = 1 / 2 := by nlinarith [hr_sq]
      nlinarith
    have h2 : c2 * (dx + dy / (2 * c2)) ^ 2 + c3 * dy ^ 2 =
        c2 * dx ^ 2 + dx * dy + c2 / 2 * dy ^ 2 := by
      have hne : c2 ≠ 0 := hc2_pos.ne'
      dsimp only [c3]; field_simp [hne]; ring
    rw [show (c1 * sx - sy / (2 * c1)) ^ 2 + c2 * (dx + dy / (2 * c2)) ^ 2 + c3 * dy ^ 2 =
        (c1 * sx - sy / (2 * c1)) ^ 2 + (c2 * (dx + dy / (2 * c2)) ^ 2 + c3 * dy ^ 2) by ring, h1, h2]
    dsimp only [sx, dx, sy, dy, c2]; ring
  nlinarith [sq_nonneg (c1 * sx - sy / (2 * c1)), sq_nonneg (dx + dy / (2 * c2)), sq_nonneg dy]

/-- Helper: `Sp₂` acts as a permutation on the three nonzero Paulis `{X, Z, Y}`. -/
lemma sp2_perm_nonzero (h : Sp2) :
    (∀ p : Pauli1, p ≠ (0, 0) → applySp2 h p ≠ (0, 0)) ∧
    Function.Injective (applySp2 h) := by
  have hinj : Function.Injective (applySp2 h) := by
    intro p q hpq
    by_contra hne
    have hdiff : ![p.1 - q.1, p.2 - q.2] ≠ 0 := by
      intro hz; apply hne; ext
      · exact sub_eq_zero.mp (congrFun hz 0)
      · exact sub_eq_zero.mp (congrFun hz 1)
    have hfst := congrArg Prod.fst hpq
    have hsnd := congrArg Prod.snd hpq
    have hmv : h.1.mulVec ![p.1 - q.1, p.2 - q.2] = 0 := by
      ext i; fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply, Fin.zero_eta]
        simp only [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hfst
        linear_combination hfst
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply, Fin.mk_one]
        simp only [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsnd
        linear_combination hsnd
    have hsym : ∀ w : Fin 2 → ZMod 2, dotProduct ![p.1 - q.1, p.2 - q.2] (omega2.mulVec w) = 0 := by
      intro w
      have hs := congrArg (fun M => dotProduct ![p.1 - q.1, p.2 - q.2] (M.mulVec w)) h.2
      rw [← hs]
      calc dotProduct ![p.1 - q.1, p.2 - q.2] ((h.1.transpose * omega2 * h.1).mulVec w)
          = dotProduct ![p.1 - q.1, p.2 - q.2] (h.1.transpose.mulVec (omega2.mulVec (h.1.mulVec w))) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct (vecMul ![p.1 - q.1, p.2 - q.2] h.1.transpose) (omega2.mulVec (h.1.mulVec w)) := by
            rw [dotProduct_mulVec]
        _ = dotProduct (h.1.mulVec ![p.1 - q.1, p.2 - q.2]) (omega2.mulVec (h.1.mulVec w)) := by
            rw [vecMul_transpose]
        _ = 0 := by rw [hmv, zero_dotProduct]
    have h0 := hsym ![0, 1]; have h1 := hsym ![1, 0]
    simp only [dotProduct, Matrix.mulVec, omega2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, add_zero, zero_add] at h0 h1
    exact hne (Prod.ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1))
  refine ⟨fun p hp h0 => hp (hinj (h0.trans (by
    apply Prod.ext <;> simp [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))), hinj⟩

/-- Physical Pauli weight subadditivity under `Pauli1` multiplication (`+` in `𝔽₂²`). -/
lemma physPauliWt_add_le {N a : ℕ} (p q : Fin (N + a) → Pauli1) :
    physPauliWt N (p + q) ≤ physPauliWt N p + physPauliWt N q := by
  have hsub : (Finset.univ.filter fun i : Fin N => (p + q) (Fin.castAdd a i) ≠ (0, 0)) ⊆
      (Finset.univ.filter fun i : Fin N => p (Fin.castAdd a i) ≠ (0, 0)) ∪
      (Finset.univ.filter fun i : Fin N => q (Fin.castAdd a i) ≠ (0, 0)) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra h; push Not at h; exact hi (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Linearity of `applyCliff` on global Paulis. -/
lemma applyTwoCliff_add {W : ℕ} (t : TwoCliffGate W) (p q : Fin W → Pauli1) :
    applyTwoCliff t (p + q) = applyTwoCliff t p + applyTwoCliff t q := by
  funext r
  have hp : packP2 ((p + q) t.q1) ((p + q) t.q2) = packP2 (p t.q1) (p t.q2) + packP2 (q t.q1) (q t.q2) := by
    ext i; fin_cases i <;> rfl
  by_cases h2 : r = t.q2
  · subst h2; simp only [applyTwoCliff, Function.update_self, Pi.add_apply]
    change (unpackP2 (t.g.1.mulVec (packP2 ((p + q) t.q1) ((p + q) t.q2)))).2 = _
    rw [hp, Matrix.mulVec_add, unpackP2_add]
  · by_cases h1 : r = t.q1
    · subst h1; simp only [applyTwoCliff, Function.update_of_ne h2, Function.update_self, Pi.add_apply]
      change (unpackP2 (t.g.1.mulVec (packP2 ((p + q) t.q1) ((p + q) t.q2)))).1 = _
      rw [hp, Matrix.mulVec_add, unpackP2_add]
    · simp only [applyTwoCliff, Function.update_of_ne h2, Function.update_of_ne h1, Pi.add_apply]

lemma applyCliff_add {W : ℕ} (C : CliffCircuit W) (p q : Fin W → Pauli1) :
    applyCliff C (p + q) = applyCliff C p + applyCliff C q := by
  have hsp2 : ∀ (h : Sp2) (u v : Pauli1), applySp2 h (u + v) = applySp2 h u + applySp2 h v := by
    intro h u v; apply Prod.ext <;> simp [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hfold : ∀ (ls : List (CliffLayer W)) (u v : Fin W → Pauli1),
      ls.foldl (fun s L => L.gates.foldl (fun s' t => applyTwoCliff t s') (fun q => applySp2 (L.locals q) (s q))) (u + v) =
      ls.foldl (fun s L => L.gates.foldl (fun s' t => applyTwoCliff t s') (fun q => applySp2 (L.locals q) (s q))) u +
      ls.foldl (fun s L => L.gates.foldl (fun s' t => applyTwoCliff t s') (fun q => applySp2 (L.locals q) (s q))) v := by
    intro ls; induction ls with
    | nil => intro _ _; rfl
    | cons L rs ih =>
      intro u v; simp only [List.foldl_cons]
      have hloc : (fun q => applySp2 (L.locals q) ((u + v) q)) =
          (fun q => applySp2 (L.locals q) (u q)) + (fun q => applySp2 (L.locals q) (v q)) := by
        funext q; exact hsp2 (L.locals q) (u q) (v q)
      have hgs : ∀ (gs : List (TwoCliffGate W)) (a b : Fin W → Pauli1),
          gs.foldl (fun s' t => applyTwoCliff t s') (a + b) =
          gs.foldl (fun s' t => applyTwoCliff t s') a + gs.foldl (fun s' t => applyTwoCliff t s') b := by
        intro gs; induction gs with
        | nil => intro _ _; rfl
        | cons t ts iht =>
          intro a b; simp only [List.foldl_cons]
          rw [applyTwoCliff_add]; exact iht _ _
      rw [hloc, hgs]; exact ih _ _
  funext r
  unfold applyCliff; dsimp only
  rw [hfold, Pi.add_apply]
  exact hsp2 (C.finalLocals r) _ _

lemma applyCliff_zero {W : ℕ} (C : CliffCircuit W) : applyCliff C 0 = 0 := by
  have h := applyCliff_add C 0 0
  have h0 : (0 : Fin W → Pauli1) + 0 = 0 := by simp
  rw [h0] at h
  funext r; have hr := congrFun h r
  apply Prod.ext
  · have := congrArg Prod.fst hr; simp at this; exact this
  · have := congrArg Prod.snd hr; simp at this; exact this

/-- A two-qubit Clifford leaves any single-qubit Pauli on a disjoint wire fixed. -/
private lemma applyTwoCliff_single_of_ne {W : ℕ} (t : TwoCliffGate W) {q : Fin W}
    (h1 : q ≠ t.q1) (h2 : q ≠ t.q2) (P : Pauli1) :
    applyTwoCliff t (singlePauli q P) = singlePauli q P := by
  funext r
  have hp0 : packP2 (0, 0) (0, 0) = 0 := by ext i; fin_cases i <;> rfl
  by_cases hr2 : r = t.q2
  · subst hr2; simp [applyTwoCliff, singlePauli, Ne.symm h1, Ne.symm h2, hp0, Matrix.mulVec_zero, unpackP2]
  · by_cases hr1 : r = t.q1
    · subst hr1; simp [applyTwoCliff, singlePauli, Ne.symm h1, Ne.symm h2, hp0, Matrix.mulVec_zero, unpackP2, t.hne]
    · simp [applyTwoCliff, singlePauli, hr1, hr2]

/-- Decompose a Pauli supported on `{q1, q2}` as `singlePauli q1 p.1 + singlePauli q2 p.2`. -/
lemma applyTwoCliff_single_eq {W : ℕ} (f : (Fin W → Pauli1) → (Fin W → Pauli1))
    (hf : ∀ u v, f (u + v) = f u + f v) (_hf0 : f 0 = 0)
    (t : TwoCliffGate W) (q : Fin W) (P : Pauli1) :
    let o := unpackP2 (t.g.1.mulVec (if q = t.q1 then packP2 P (0, 0) else packP2 (0, 0) P))
    f (applyTwoCliff t (singlePauli q P)) =
      if q = t.q1 ∨ q = t.q2 then f (singlePauli t.q1 o.1) + f (singlePauli t.q2 o.2)
      else f (singlePauli q P) := by
  intro o
  by_cases h1 : q = t.q1
  · subst h1; simp only [true_or, ↓reduceIte]
    have heq : applyTwoCliff t (singlePauli t.q1 P) =
        singlePauli t.q1 o.1 + singlePauli t.q2 o.2 := by
      funext r; by_cases hr2 : r = t.q2
      · subst hr2; simp [applyTwoCliff, singlePauli, o, t.hne.symm, Function.update_self, Pi.add_apply]
      · by_cases hr1 : r = t.q1
        · subst hr1; simp [applyTwoCliff, singlePauli, o, hr2, t.hne.symm, Function.update_self, Function.update_of_ne, Pi.add_apply]
        · simp [applyTwoCliff, singlePauli, o, hr1, hr2, Function.update_of_ne, Pi.add_apply]
    rw [heq, hf]
  · by_cases h2 : q = t.q2
    · subst h2; simp only [or_true, ↓reduceIte, h1]
      have heq : applyTwoCliff t (singlePauli t.q2 P) =
          singlePauli t.q1 o.1 + singlePauli t.q2 o.2 := by
        funext r; by_cases hr2 : r = t.q2
        · subst hr2; simp [applyTwoCliff, singlePauli, o, t.hne, t.hne.symm, Function.update_self, Pi.add_apply]
        · by_cases hr1 : r = t.q1
          · subst hr1; simp [applyTwoCliff, singlePauli, o, hr2, t.hne.symm, Function.update_self, Function.update_of_ne, Pi.add_apply]
          · simp [applyTwoCliff, singlePauli, o, hr1, hr2, Function.update_of_ne, Pi.add_apply]
      rw [heq, hf]
    · simp only [h1, h2, or_self, ↓reduceIte, applyTwoCliff_single_of_ne t h1 h2 P]

/-- Helper: evaluate a symmetric 3-arg function `F` over any permutation of `{X, Z, Y}`. -/
private lemma sym3_perm (F : ℝ → ℝ → ℝ → ℝ)
    (h12 : ∀ x y z, F y x z = F x y z) (h23 : ∀ x y z, F x z y = F x y z)
    (a b c : Pauli1) (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : Pauli1 → ℝ) :
    F (w a) (w b) (w c) = F (w (1, 0)) (w (0, 1)) (w (1, 1)) := by
  have h13 : ∀ x y z, F z y x = F x y z := fun x y z => by rw [h23, h12, h23]
  have hcases : ∀ p : Pauli1, p ≠ (0, 0) → p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
  rcases hcases a ha with rfl | rfl | rfl <;>
  rcases hcases b hb with rfl | rfl | rfl <;>
  rcases hcases c hc with rfl | rfl | rfl
  all_goals first
    | (exfalso; exact hab rfl)
    | (exfalso; exact hac rfl)
    | (exfalso; exact hbc rfl)
    | rfl
    | exact h12 _ _ _
    | exact h23 _ _ _
    | exact h13 _ _ _
    | (rw [h12, h23]; done)
    | (rw [h23, h12])

/-- Helper: weight triple of a wire under a suffix `f` is invariant under `Sp₂` permutation. -/
private lemma sp2_perm_triple (F : ℝ → ℝ → ℝ → ℝ)
    (h12 : ∀ x y z, F y x z = F x y z) (h23 : ∀ x y z, F x z y = F x y z)
    (h : Sp2) (w : Pauli1 → ℝ) :
    F (w (applySp2 h (1, 0))) (w (applySp2 h (0, 1))) (w (applySp2 h (1, 1))) =
    F (w (1, 0)) (w (0, 1)) (w (1, 1)) := by
  have ⟨hnz, hinj⟩ := sp2_perm_nonzero h
  exact sym3_perm F h12 h23 _ _ _
    (hnz (1, 0) (by decide)) (hnz (0, 1) (by decide)) (hnz (1, 1) (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) w

/-- Single-gate `F_Trib` bound across ALL `720` elements of `Sp₄(𝔽₂)`. -/
private lemma sp4_gate_Ftrib_bound {τ : ℝ} (hτ : IsTribRoot τ) {N a : ℕ}
    (f : (Fin (N + a) → Pauli1) → (Fin (N + a) → Pauli1))
    (hf : ∀ u v, f (u + v) = f u + f v) (hf0 : f 0 = 0)
    (t : TwoCliffGate (N + a)) :
    let Fq (w : Fin (N + a) → Pauli1 → ℝ) (q : Fin (N + a)) :=
      F_trib τ (w q (1, 0)) (w q (0, 1)) (w q (1, 1))
    let wAfter q P := (physPauliWt N (f (applyTwoCliff t (singlePauli q P))) : ℝ)
    let wBefore q P := (physPauliWt N (f (singlePauli q P)) : ℝ)
    Fq wAfter t.q1 + Fq wAfter t.q2 ≤ τ ^ tribAlpha τ * (Fq wBefore t.q1 + Fq wBefore t.q2) := by
  intro Fq wAfter wBefore
  have h12 := F_trib_perm12 τ
  have h23 := F_trib_perm23 τ
  have hwt_le : ∀ (q : Fin (N + a)), (q = t.q1 ∨ q = t.q2) → ∀ (k : Fin 3),
      let o := unpackP2 (t.g.1.mulVec (basisP2 (if q = t.q1 then 0 else 1) k))
      wAfter q (pauliOfFin3 k) ≤ wBefore t.q1 o.1 + wBefore t.q2 o.2 := by
    intro q hq_or k o
    rcases hq_or with rfl | rfl
    · have heq := applyTwoCliff_single_eq f hf hf0 t t.q1 (pauliOfFin3 k)
      have hb : packP2 (pauliOfFin3 k) (0, 0) = basisP2 0 k := by fin_cases k <;> ext i <;> fin_cases i <;> rfl
      simp only [true_or, ↓reduceIte, hb] at heq
      dsimp only [wAfter, wBefore, o]; rw [ite_eq_left rfl, heq]
      exact_mod_cast physPauliWt_add_le _ _
    · have heq := applyTwoCliff_single_eq f hf hf0 t t.q2 (pauliOfFin3 k)
      have hb : packP2 (0, 0) (pauliOfFin3 k) = basisP2 1 k := by fin_cases k <;> ext i <;> fin_cases i <;> rfl
      simp only [or_true, ↓reduceIte, t.hne.symm, hb] at heq
      dsimp only [wAfter, wBefore, o]; rw [ite_eq_right t.hne.symm, heq]
      exact_mod_cast physPauliWt_add_le _ _
  have hw0 : ∀ q, wBefore q (0, 0) = 0 := by
    intro q; dsimp only [wBefore]
    have h0 : singlePauli q (0, 0) = 0 := by funext r; simp [singlePauli]
    rw [h0, hf0]
    have hz : physPauliWt N (0 : Fin (N + a) → Pauli1) = 0 := by
      unfold physPauliWt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _; exact not_not.mpr rfl
    rw [hz]; norm_num
  have hFq_perm : ∀ (w : Fin (N + a) → Pauli1 → ℝ) (q : Fin (N + a)) (p0 q0 r0 : Fin 3),
      p0 ≠ q0 → p0 ≠ r0 → q0 ≠ r0 →
      Fq w q = F_trib τ (w q (pauliOfFin3 p0)) (w q (pauliOfFin3 q0)) (w q (pauliOfFin3 r0)) := by
    intro w q p0 q0 r0 h1 h2 h3
    exact (sym3_perm (F_trib τ) h12 h23 _ _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)
      (pauliOfFin3_ne_zero _) (pauliOfFin3_inj.ne h1) (pauliOfFin3_inj.ne h2)
      (pauliOfFin3_inj.ne h3) (w q)).symm
  have hτ_gt1 : 1 ≤ τ ^ tribAlpha τ := by
    exact (Real.one_lt_rpow (tribRoot_gt_one hτ) (by linarith [trib_alpha_gt_one hτ])).le
  have hF_nn : ∀ q, 0 ≤ Fq wBefore q := fun q => by
    unfold Fq F_trib; dsimp only
    have hη := (trib_eta_pos hτ).le
    have hα : 0 ≤ tribAlpha τ := by linarith [trib_alpha_gt_one hτ]
    have h1 : 0 ≤ (physPauliWt N (f (singlePauli q (1, 0))) : ℝ) ^ tribAlpha τ :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : 0 ≤ (physPauliWt N (f (singlePauli q (0, 1))) : ℝ) ^ tribAlpha τ :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h3 : 0 ≤ (physPauliWt N (f (singlePauli q (1, 1))) : ℝ) ^ tribAlpha τ :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm : 0 ≤ (max (max (physPauliWt N (f (singlePauli q (1, 0))) : ℝ)
        (physPauliWt N (f (singlePauli q (0, 1))) : ℝ))
        (physPauliWt N (f (singlePauli q (1, 1))) : ℝ)) ^ tribAlpha τ :=
      Real.rpow_nonneg (le_trans (Nat.cast_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))) _
    linarith [mul_nonneg hη hm]
  have hle1 : ∀ k : Fin 3, wAfter t.q1 (pauliOfFin3 k) ≤
      wBefore t.q1 (unpackP2 (t.g.1.mulVec (basisP2 0 k))).1 +
      wBefore t.q2 (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2 := fun k => by
    simpa [ite_eq_left rfl] using hwt_le t.q1 (Or.inl rfl) k
  have hle2 : ∀ k : Fin 3, wAfter t.q2 (pauliOfFin3 k) ≤
      wBefore t.q1 (unpackP2 (t.g.1.mulVec (basisP2 1 k))).1 +
      wBefore t.q2 (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2 := fun k => by
    simpa [ite_eq_right t.hne.symm] using hwt_le t.q2 (Or.inr rfl) k
  rcases sp4_normal_form t.g with ⟨sw, e0, e1, h0, h1⟩ |
    ⟨sw, p0, q0, r0, p1, q1, r1, a0, b0, c0, a1, b1, c1, h0d, h1d, ha0d, ha1d, hp0, hq0, hr0, hp1, hq1, hr1⟩
  · -- Class 0: exact preservation (ratio 1 ≤ τ^{α*})
    have h0b : ∀ k, wAfter t.q1 (pauliOfFin3 k) ≤
        if sw then wBefore t.q2 (pauliOfFin3 (e0 k)) else wBefore t.q1 (pauliOfFin3 (e0 k)) := by
      intro k; have := hle1 k; rw [h0 k] at this; cases sw <;> simpa [hw0] using this
    have h1b : ∀ k, wAfter t.q2 (pauliOfFin3 k) ≤
        if sw then wBefore t.q1 (pauliOfFin3 (e1 k)) else wBefore t.q2 (pauliOfFin3 (e1 k)) := by
      intro k; have := hle2 k; rw [h1 k] at this; cases sw <;> simpa [hw0] using this
    have hF0 : Fq wAfter t.q1 ≤ if sw then Fq wBefore t.q2 else Fq wBefore t.q1 := by
      rw [hFq_perm wAfter t.q1 0 1 2 (by decide) (by decide) (by decide)]
      calc _ ≤ F_trib τ (if sw then wBefore t.q2 (pauliOfFin3 (e0 0)) else wBefore t.q1 (pauliOfFin3 (e0 0)))
                        (if sw then wBefore t.q2 (pauliOfFin3 (e0 1)) else wBefore t.q1 (pauliOfFin3 (e0 1)))
                        (if sw then wBefore t.q2 (pauliOfFin3 (e0 2)) else wBefore t.q1 (pauliOfFin3 (e0 2))) :=
            F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h0b 0) (h0b 1) (h0b 2)
        _ = if sw then Fq wBefore t.q2 else Fq wBefore t.q1 := by
            cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact (hFq_perm wBefore _ (e0 0) (e0 1) (e0 2)
              (e0.injective.ne (by decide)) (e0.injective.ne (by decide)) (e0.injective.ne (by decide))).symm
    have hF1 : Fq wAfter t.q2 ≤ if sw then Fq wBefore t.q1 else Fq wBefore t.q2 := by
      rw [hFq_perm wAfter t.q2 0 1 2 (by decide) (by decide) (by decide)]
      calc _ ≤ F_trib τ (if sw then wBefore t.q1 (pauliOfFin3 (e1 0)) else wBefore t.q2 (pauliOfFin3 (e1 0)))
                        (if sw then wBefore t.q1 (pauliOfFin3 (e1 1)) else wBefore t.q2 (pauliOfFin3 (e1 1)))
                        (if sw then wBefore t.q1 (pauliOfFin3 (e1 2)) else wBefore t.q2 (pauliOfFin3 (e1 2))) :=
            F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (h1b 0) (h1b 1) (h1b 2)
        _ = if sw then Fq wBefore t.q1 else Fq wBefore t.q2 := by
            cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact (hFq_perm wBefore _ (e1 0) (e1 1) (e1 2)
              (e1.injective.ne (by decide)) (e1.injective.ne (by decide)) (e1.injective.ne (by decide))).symm
    cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hF0 hF1 <;> nlinarith [hF_nn t.q1, hF_nn t.q2]
  · -- Entangling: ALL 648 gates reduce identically to `F_trib_gate_bound`!
    rw [hFq_perm wAfter t.q1 q0 r0 p0 h0d.2.2 h0d.1.symm h0d.2.1.symm,
        hFq_perm wAfter t.q2 q1 r1 p1 h1d.2.2 h1d.1.symm h1d.2.1.symm]
    have hb0 := hle1 p0; have hb1 := hle1 q0; have hb2 := hle1 r0
    have hb3 := hle2 p1; have hb4 := hle2 q1; have hb5 := hle2 r1
    rw [hp0] at hb0; rw [hq0] at hb1; rw [hr0] at hb2
    rw [hp1] at hb3; rw [hq1] at hb4; rw [hr1] at hb5
    cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hw0, add_zero, zero_add] at hb0 hb1 hb2 hb3 hb4 hb5
    · set z1 := wBefore t.q1 a0; set r1v := wBefore t.q1 b0; set r1v' := wBefore t.q1 c0
      set x2 := wBefore t.q2 a1; set r2v := wBefore t.q2 b1; set r2v' := wBefore t.q2 c1
      have hm1 := F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb1 hb2 hb0
      have hm2 := F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by linarith : wAfter t.q2 (pauliOfFin3 q1) ≤ r2v + z1)
        (by linarith : wAfter t.q2 (pauliOfFin3 r1) ≤ r2v' + z1) hb3
      have hgb := F_trib_gate_bound hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (z1 := z1) (r1 := r1v) (r1' := r1v') (x2 := x2) (r2 := r2v) (r2' := r2v')
      have hs1 := sym3_perm (F_trib τ) h12 h23 a0 b0 c0 ha0d.1 ha0d.2.1 ha0d.2.2.1 ha0d.2.2.2.1 ha0d.2.2.2.2.1 ha0d.2.2.2.2.2 (wBefore t.q1)
      have hs2 := sym3_perm (F_trib τ) h12 h23 a1 b1 c1 ha1d.1 ha1d.2.1 ha1d.2.2.1 ha1d.2.2.2.1 ha1d.2.2.2.2.1 ha1d.2.2.2.2.2 (wBefore t.q2)
      calc F_trib τ (wAfter t.q1 (pauliOfFin3 q0)) (wAfter t.q1 (pauliOfFin3 r0)) (wAfter t.q1 (pauliOfFin3 p0)) +
             F_trib τ (wAfter t.q2 (pauliOfFin3 q1)) (wAfter t.q2 (pauliOfFin3 r1)) (wAfter t.q2 (pauliOfFin3 p1))
          ≤ F_trib τ (r1v + x2) (r1v' + x2) z1 + F_trib τ (r2v + z1) (r2v' + z1) x2 := add_le_add hm1 hm2
        _ ≤ τ ^ tribAlpha τ * (F_trib τ z1 r1v r1v' + F_trib τ x2 r2v r2v') := hgb
        _ = τ ^ tribAlpha τ * (Fq wBefore t.q1 + Fq wBefore t.q2) := by rw [hs1, hs2]
    · set z1 := wBefore t.q2 a0; set r1v := wBefore t.q2 b0; set r1v' := wBefore t.q2 c0
      set x2 := wBefore t.q1 a1; set r2v := wBefore t.q1 b1; set r2v' := wBefore t.q1 c1
      have hm1 := F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by linarith : wAfter t.q1 (pauliOfFin3 q0) ≤ r1v + x2)
        (by linarith : wAfter t.q1 (pauliOfFin3 r0) ≤ r1v' + x2) hb0
      have hm2 := F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb4 hb5 hb3
      have hgb := F_trib_gate_bound hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (z1 := z1) (r1 := r1v) (r1' := r1v') (x2 := x2) (r2 := r2v) (r2' := r2v')
      have hs1 := sym3_perm (F_trib τ) h12 h23 a0 b0 c0 ha0d.1 ha0d.2.1 ha0d.2.2.1 ha0d.2.2.2.1 ha0d.2.2.2.2.1 ha0d.2.2.2.2.2 (wBefore t.q2)
      have hs2 := sym3_perm (F_trib τ) h12 h23 a1 b1 c1 ha1d.1 ha1d.2.1 ha1d.2.2.1 ha1d.2.2.2.1 ha1d.2.2.2.2.1 ha1d.2.2.2.2.2 (wBefore t.q1)
      calc F_trib τ (wAfter t.q1 (pauliOfFin3 q0)) (wAfter t.q1 (pauliOfFin3 r0)) (wAfter t.q1 (pauliOfFin3 p0)) +
             F_trib τ (wAfter t.q2 (pauliOfFin3 q1)) (wAfter t.q2 (pauliOfFin3 r1)) (wAfter t.q2 (pauliOfFin3 p1))
          ≤ F_trib τ (r1v + x2) (r1v' + x2) z1 + F_trib τ (r2v + z1) (r2v' + z1) x2 := add_le_add hm1 hm2
        _ ≤ τ ^ tribAlpha τ * (F_trib τ z1 r1v r1v' + F_trib τ x2 r2v r2v') := hgb
        _ = τ ^ tribAlpha τ * (Fq wBefore t.q1 + Fq wBefore t.q2) := by rw [hs1, hs2, add_comm]

/-- Generic parallel-layer potential contraction lemma for any symmetric additive potential `Φ`. -/
private lemma cliff_layer_potential_step {N a : ℕ} (L : CliffLayer (N + a))
    (f : (Fin (N + a) → Pauli1) → (Fin (N + a) → Pauli1))
    (hf : ∀ u v, f (u + v) = f u + f v) (hf0 : f 0 = 0)
    (F : ℝ → ℝ → ℝ → ℝ) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (h12 : ∀ x y z, F y x z = F x y z) (h23 : ∀ x y z, F x z y = F x y z)
    (hnn : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ F x y z)
    (hgate : ∀ (f' : (Fin (N + a) → Pauli1) → (Fin (N + a) → Pauli1)),
      (∀ u v, f' (u + v) = f' u + f' v) → f' 0 = 0 →
      ∀ (t : TwoCliffGate (N + a)), t ∈ L.gates →
      (∀ q, (q = t.q1 ∨ q = t.q2) → ∀ P, f' (singlePauli q P) = f (singlePauli q P)) →
        F (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (1, 0)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (0, 1)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (1, 1))))) +
        F (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (1, 0)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (0, 1)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (1, 1))))) ≤
        Λ * (F (physPauliWt N (f (singlePauli t.q1 (1, 0))))
               (physPauliWt N (f (singlePauli t.q1 (0, 1))))
               (physPauliWt N (f (singlePauli t.q1 (1, 1)))) +
             F (physPauliWt N (f (singlePauli t.q2 (1, 0))))
               (physPauliWt N (f (singlePauli t.q2 (0, 1))))
               (physPauliWt N (f (singlePauli t.q2 (1, 1)))))) :
    ∑ q : Fin (N + a),
      F (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (fun r => applySp2 (L.locals r) (singlePauli q (1, 0) r)))))
        (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (fun r => applySp2 (L.locals r) (singlePauli q (0, 1) r)))))
        (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (fun r => applySp2 (L.locals r) (singlePauli q (1, 1) r))))) ≤
    Λ * ∑ q : Fin (N + a),
      F (physPauliWt N (f (singlePauli q (1, 0))))
        (physPauliWt N (f (singlePauli q (0, 1))))
        (physPauliWt N (f (singlePauli q (1, 1)))) := by
  -- Step 1: Remove `L.locals` by S₃ invariance of `F`!
  set gmap := fun p => L.gates.foldl (fun s t => applyTwoCliff t s) p
  have hloc_eq : ∀ q P, (fun r => applySp2 (L.locals r) (singlePauli q P r)) =
      singlePauli q (applySp2 (L.locals q) P) := by
    intro q P; funext r; by_cases hr : r = q
    · subst hr; simp [singlePauli]
    · simp [singlePauli, hr]; apply Prod.ext <;> simp [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp_rw [hloc_eq]
  have hstrip : ∀ q : Fin (N + a),
      F (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q (applySp2 (L.locals q) (1, 0))))))
        (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q (applySp2 (L.locals q) (0, 1))))))
        (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q (applySp2 (L.locals q) (1, 1)))))) =
      F (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q (1, 0)))))
        (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q (0, 1)))))
        (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q (1, 1))))) :=
    fun q => sp2_perm_triple F h12 h23 (L.locals q) (fun P => (physPauliWt N (f (L.gates.foldl (fun s t => applyTwoCliff t s) (singlePauli q P))) : ℝ))
  simp_rw [hstrip]
  -- Step 2: Induct over the disjoint gate list `L.gates` on any superset `S` of its wires!
  have hlist : ∀ (gs : List (TwoCliffGate (N + a)))
      (pw : gs.Pairwise fun x y => Disjoint ({x.q1, x.q2} : Finset _) {y.q1, y.q2})
      (S : Finset (Fin (N + a))),
      (∀ t ∈ gs, t.q1 ∈ S ∧ t.q2 ∈ S) →
      (∀ t ∈ gs, ∀ (f' : (Fin (N + a) → Pauli1) → (Fin (N + a) → Pauli1)),
        (∀ u v, f' (u + v) = f' u + f' v) → f' 0 = 0 →
        (∀ q, (q = t.q1 ∨ q = t.q2) → ∀ P, f' (singlePauli q P) = f (singlePauli q P)) →
        F (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (1, 0)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (0, 1)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (1, 1))))) +
        F (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (1, 0)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (0, 1)))))
          (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (1, 1))))) ≤
        Λ * (F (physPauliWt N (f (singlePauli t.q1 (1, 0))))
               (physPauliWt N (f (singlePauli t.q1 (0, 1))))
               (physPauliWt N (f (singlePauli t.q1 (1, 1)))) +
             F (physPauliWt N (f (singlePauli t.q2 (1, 0))))
               (physPauliWt N (f (singlePauli t.q2 (0, 1))))
               (physPauliWt N (f (singlePauli t.q2 (1, 1)))))) →
      ∑ q ∈ S,
        F (physPauliWt N (f (gs.foldl (fun s t => applyTwoCliff t s) (singlePauli q (1, 0)))))
          (physPauliWt N (f (gs.foldl (fun s t => applyTwoCliff t s) (singlePauli q (0, 1)))))
          (physPauliWt N (f (gs.foldl (fun s t => applyTwoCliff t s) (singlePauli q (1, 1))))) ≤
      Λ * ∑ q ∈ S,
        F (physPauliWt N (f (singlePauli q (1, 0))))
          (physPauliWt N (f (singlePauli q (0, 1))))
          (physPauliWt N (f (singlePauli q (1, 1)))) := by
    intro gs; induction gs with
    | nil =>
      intro _ S _ _
      have hs : 0 ≤ ∑ q ∈ S, F (physPauliWt N (f (singlePauli q (1, 0))))
          (physPauliWt N (f (singlePauli q (0, 1)))) (physPauliWt N (f (singlePauli q (1, 1)))) :=
        Finset.sum_nonneg fun _ _ => hnn _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      simp; nlinarith
    | cons t ts ih =>
      intro pw S hmem hgt; rw [List.pairwise_cons] at pw
      have ⟨hq1S, hq2S⟩ := hmem t (by simp)
      have hts_add : ∀ u v, ts.foldl (fun s t' => applyTwoCliff t' s) (u + v) =
          ts.foldl (fun s t' => applyTwoCliff t' s) u + ts.foldl (fun s t' => applyTwoCliff t' s) v := by
        clear pw hmem hgt ih; induction ts with
        | nil => intro _ _; rfl
        | cons u us ihu => intro a b; simp only [List.foldl_cons, applyTwoCliff_add]; exact ihu _ _
      have hts_0 : ts.foldl (fun s t' => applyTwoCliff t' s) 0 = 0 := by
        clear pw hmem hgt ih hts_add; induction ts with
        | nil => rfl
        | cons u us ihu =>
          simp only [List.foldl_cons]
          have : applyTwoCliff u 0 = 0 := by
            have hz0 : packP2 ((0 : Fin (N + a) → Pauli1) u.q1) ((0 : Fin (N + a) → Pauli1) u.q2) = 0 := by
              ext i; fin_cases i <;> rfl
            funext r; by_cases h2 : r = u.q2
            · subst h2; simp only [applyTwoCliff, hz0, Matrix.mulVec_zero, Function.update_self]; rfl
            · by_cases h1 : r = u.q1
              · subst h1; simp only [applyTwoCliff, hz0, Matrix.mulVec_zero, Function.update_of_ne h2, Function.update_self]; rfl
              · simp only [applyTwoCliff, Function.update_of_ne h2, Function.update_of_ne h1]
          rw [this]; exact ihu
      let f' := fun p => f (ts.foldl (fun s t' => applyTwoCliff t' s) p)
      have hf'_add : ∀ u v, f' (u + v) = f' u + f' v := fun u v => by dsimp [f']; rw [hts_add, hf]
      have hf'_0 : f' 0 = 0 := by dsimp [f']; rw [hts_0, hf0]
      have hfix : ∀ q, (q = t.q1 ∨ q = t.q2) → ∀ P, f' (singlePauli q P) = f (singlePauli q P) := by
        intro q hq P; dsimp [f']; congr 1
        have hnot : ∀ t' ∈ ts, q ≠ t'.q1 ∧ q ≠ t'.q2 := fun t' ht' => by
          have hqin : q ∈ ({t.q1, t.q2} : Finset _) := by rcases hq with rfl | rfl <;> simp
          exact ⟨fun h => Finset.disjoint_left.mp (pw.1 t' ht') hqin (by rw [h]; exact Finset.mem_insert_self _ _),
                 fun h => Finset.disjoint_left.mp (pw.1 t' ht') hqin (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        have hskip : ∀ (ls : List (TwoCliffGate (N + a))),
            (∀ t' ∈ ls, q ≠ t'.q1 ∧ q ≠ t'.q2) →
            ls.foldl (fun s t' => applyTwoCliff t' s) (singlePauli q P) = singlePauli q P := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons u us ihu =>
            intro hn_all; simp only [List.foldl_cons]; have hn := hn_all u (by simp)
            have hu : applyTwoCliff u (singlePauli q P) = singlePauli q P :=
              applyTwoCliff_single_of_ne u hn.1 hn.2 P
            rw [hu]; exact ihu (fun x hx => hn_all x (List.mem_cons_of_mem u hx))
        exact hskip ts hnot
      have hpair := hgt t (by simp) f' hf'_add hf'_0 hfix
      have hrest := ih pw.2 ((S.erase t.q1).erase t.q2)
        (fun t' ht' => by
          have ⟨h1, h2⟩ := hmem t' (List.mem_cons_of_mem t ht')
          have hd := pw.1 t' ht'
          have ht11 : t'.q1 ≠ t.q1 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          have ht12 : t'.q1 ≠ t.q2 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
          have ht21 : t'.q2 ≠ t.q1 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have ht22 : t'.q2 ≠ t.q2 := fun h => Finset.disjoint_left.mp hd (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact ⟨Finset.mem_erase.mpr ⟨ht12, Finset.mem_erase.mpr ⟨ht11, h1⟩⟩,
                 Finset.mem_erase.mpr ⟨ht22, Finset.mem_erase.mpr ⟨ht21, h2⟩⟩⟩)
        (fun t' ht' => hgt t' (List.mem_cons_of_mem t ht'))
      have hsplit : ∀ (h : Fin (N + a) → ℝ),
          ∑ q ∈ S, h q = h t.q1 + h t.q2 + ∑ q ∈ (S.erase t.q1).erase t.q2, h q := by
        intro h
        have ha := Finset.add_sum_erase S h hq1S
        have hb := Finset.add_sum_erase (S.erase t.q1) h (Finset.mem_erase.mpr ⟨t.hne.symm, hq2S⟩)
        linarith
      simp only [List.foldl_cons]
      rw [hsplit (fun q => F (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 0)))))
                            (physPauliWt N (f' (applyTwoCliff t (singlePauli q (0, 1)))))
                            (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 1)))))),
          hsplit (fun q => F (physPauliWt N (f (singlePauli q (1, 0))))
                            (physPauliWt N (f (singlePauli q (0, 1))))
                            (physPauliWt N (f (singlePauli q (1, 1)))))]
      have hreq : ∑ q ∈ (S.erase t.q1).erase t.q2,
          F (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 0)))))
            (physPauliWt N (f' (applyTwoCliff t (singlePauli q (0, 1)))))
            (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 1))))) =
          ∑ q ∈ (S.erase t.q1).erase t.q2,
          F (physPauliWt N (f (ts.foldl (fun s t' => applyTwoCliff t' s) (singlePauli q (1, 0)))))
            (physPauliWt N (f (ts.foldl (fun s t' => applyTwoCliff t' s) (singlePauli q (0, 1)))))
            (physPauliWt N (f (ts.foldl (fun s t' => applyTwoCliff t' s) (singlePauli q (1, 1))))) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        have h2 := (Finset.mem_erase.mp hq).1
        have hsk : ∀ P, applyTwoCliff t (singlePauli q P) = singlePauli q P :=
          fun P => applyTwoCliff_single_of_ne t h1 h2 P
        simp only [hsk, f']
      rw [hreq]; linarith
  exact hlist L.gates L.disjoint Finset.univ (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun t ht f' hf' hf0' hfix => hgate f' hf' hf0' t ht hfix)

/-- Base slice (`D = 0`) physical Pauli weight sum: `F(1,1,1) · N` (zero `a`-dilution!). -/
private lemma cliff_base_potential {N a : ℕ} (finalLocals : Fin (N + a) → Sp2)
    (F : ℝ → ℝ → ℝ → ℝ)
    (_h12 : ∀ x y z, F y x z = F x y z) (_h23 : ∀ x y z, F x z y = F x y z)
    (h0 : F 0 0 0 = 0) :
    ∑ q : Fin (N + a),
      F (physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q (1, 0))))
        (physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q (0, 1))))
        (physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q (1, 1)))) =
    (N : ℝ) * F 1 1 1 := by
  have hterm : ∀ q : Fin (N + a),
      F (physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q (1, 0))))
        (physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q (0, 1))))
        (physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q (1, 1)))) =
      if q.1 < N then F 1 1 1 else 0 := by
    intro q
    have hw : ∀ P : Pauli1, P ≠ (0, 0) →
        physPauliWt N (applyCliff ⟨[], finalLocals⟩ (singlePauli q P)) = if q.1 < N then 1 else 0 := by
      intro P hP
      have hnz := (sp2_perm_nonzero (finalLocals q)).1 P hP
      by_cases h : q.1 < N
      · have heq : (Finset.univ.filter fun i : Fin N =>
            applyCliff ⟨[], finalLocals⟩ (singlePauli q P) (Fin.castAdd a i) ≠ (0, 0)) = {⟨q.1, h⟩} := by
          apply Finset.ext; intro i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hi; by_contra hne
            have hne' : Fin.castAdd a i ≠ q := fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp at this; exact this))
            apply hi; change applySp2 (finalLocals (Fin.castAdd a i)) (if Fin.castAdd a i = q then P else (0, 0)) = (0, 0)
            rw [ite_eq_right hne']
            apply Prod.ext <;> simp [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · rintro rfl
            change applySp2 (finalLocals (Fin.castAdd a ⟨q.1, h⟩)) (if Fin.castAdd a ⟨q.1, h⟩ = q then P else (0, 0)) ≠ (0, 0)
            have heqq : Fin.castAdd a ⟨q.1, h⟩ = q := Fin.ext rfl
            rw [ite_eq_left heqq]; exact hnz
        unfold physPauliWt; rw [heq]; simp [h]
      · have heq : (Finset.univ.filter fun i : Fin N =>
            applyCliff ⟨[], finalLocals⟩ (singlePauli q P) (Fin.castAdd a i) ≠ (0, 0)) = ∅ := by
          apply Finset.ext; intro i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
          have hne' : Fin.castAdd a i ≠ q := fun he => h (by have := congrArg Fin.val he; dsimp at this; omega)
          change applySp2 (finalLocals (Fin.castAdd a i)) (if Fin.castAdd a i = q then P else (0, 0)) = (0, 0)
          rw [ite_eq_right hne']
          apply Prod.ext <;> simp [applySp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        unfold physPauliWt; rw [heq]; simp [h]
    rw [hw (1, 0) (by decide), hw (0, 1) (by decide), hw (1, 1) (by decide)]
    split_ifs <;> simp [h0]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun q : Fin (N + a) => q.1 < N).card = N := by
    have := Finset.card_image_of_injective (Finset.univ : Finset (Fin N)) (Fin.castAdd_injective N a)
    have himg : (Finset.univ.image (Fin.castAdd a) : Finset (Fin (N + a))) =
        Finset.univ.filter fun q : Fin (N + a) => q.1 < N := by
      ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hq => ⟨⟨q.1, hq⟩, Fin.ext rfl⟩⟩
    rw [← himg, this]; simp
  rw [hcard]

/-- **Tier 2 (`Sp₄(𝔽₂)`)**: Tribonacci depth wall `K · d^{α*} ≤ N · τ^{α* D}` across all `720` gates. -/
theorem sp4_tribonacci_depth_bound_proved {N K d a : ℕ} {τ : ℝ} (hτ : IsTribRoot τ)
    (C : CliffCircuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hdist : ∀ (j : Fin K) (P : Pauli1), P ≠ (0, 0) →
      d ≤ physPauliWt N (applyCliff C (singlePauli (loc j) P))) :
    (K : ℝ) * (d : ℝ) ^ tribAlpha τ ≤ (N : ℝ) * (τ ^ tribAlpha τ) ^ C.layers.length := by
  have hF0 : F_trib τ 0 0 0 = 0 := by
    unfold F_trib; dsimp only; rw [max_self, max_self, Real.zero_rpow (by linarith [trib_alpha_gt_one hτ])]; ring
  have hF1 : 0 < F_trib τ 1 1 1 := by
    unfold F_trib; dsimp only; rw [max_self, max_self, Real.one_rpow]
    linarith [trib_eta_pos hτ]
  have hF_nn : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ F_trib τ x y z := fun x y z hx hy hz => by
    unfold F_trib; dsimp only
    have := trib_eta_pos hτ
    have := Real.rpow_nonneg hx (tribAlpha τ); have := Real.rpow_nonneg hy (tribAlpha τ)
    have := Real.rpow_nonneg hz (tribAlpha τ)
    have := Real.rpow_nonneg (le_trans hx (le_trans (le_max_left x y) (le_max_left (max x y) z))) (tribAlpha τ)
    nlinarith
  have hpot : ∀ (ls : List (CliffLayer (N + a))),
      ∑ q : Fin (N + a),
        F_trib τ (physPauliWt N (applyCliff ⟨ls, C.finalLocals⟩ (singlePauli q (1, 0))))
                 (physPauliWt N (applyCliff ⟨ls, C.finalLocals⟩ (singlePauli q (0, 1))))
                 (physPauliWt N (applyCliff ⟨ls, C.finalLocals⟩ (singlePauli q (1, 1)))) ≤
      (N : ℝ) * F_trib τ 1 1 1 * (τ ^ tribAlpha τ) ^ ls.length := by
    intro ls; induction ls with
    | nil =>
      rw [cliff_base_potential C.finalLocals (F_trib τ) (F_trib_perm12 τ) (F_trib_perm23 τ) hF0]
      simp
    | cons L rs ih =>
      have hΛ : 1 ≤ τ ^ tribAlpha τ :=
        (Real.one_lt_rpow (tribRoot_gt_one hτ) (by linarith [trib_alpha_gt_one hτ])).le
      have hstep := cliff_layer_potential_step L (applyCliff ⟨rs, C.finalLocals⟩)
        (applyCliff_add ⟨rs, C.finalLocals⟩) (applyCliff_zero ⟨rs, C.finalLocals⟩)
        (F_trib τ) (τ ^ tribAlpha τ) hΛ (F_trib_perm12 τ) (F_trib_perm23 τ) hF_nn
        (fun f' hf' hf0' t _ hfix => by
          have := sp4_gate_Ftrib_bound hτ f' hf' hf0' t
          have h1 : ∀ P, f' (singlePauli t.q1 P) = applyCliff ⟨rs, C.finalLocals⟩ (singlePauli t.q1 P) := hfix t.q1 (Or.inl rfl)
          have h2 : ∀ P, f' (singlePauli t.q2 P) = applyCliff ⟨rs, C.finalLocals⟩ (singlePauli t.q2 P) := hfix t.q2 (Or.inr rfl)
          simpa [h1, h2] using this)
      have hrew : ∀ q P, applyCliff ⟨L :: rs, C.finalLocals⟩ (singlePauli q P) =
          applyCliff ⟨rs, C.finalLocals⟩
            (L.gates.foldl (fun s t => applyTwoCliff t s) (fun r => applySp2 (L.locals r) (singlePauli q P r))) :=
        fun _ _ => rfl
      simp_rw [hrew]
      calc _ ≤ τ ^ tribAlpha τ * ∑ q, F_trib τ
              (physPauliWt N (applyCliff ⟨rs, C.finalLocals⟩ (singlePauli q (1, 0))))
              (physPauliWt N (applyCliff ⟨rs, C.finalLocals⟩ (singlePauli q (0, 1))))
              (physPauliWt N (applyCliff ⟨rs, C.finalLocals⟩ (singlePauli q (1, 1)))) := hstep
        _ ≤ τ ^ tribAlpha τ * ((N : ℝ) * F_trib τ 1 1 1 * (τ ^ tribAlpha τ) ^ rs.length) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (N : ℝ) * F_trib τ 1 1 1 * (τ ^ tribAlpha τ) ^ (L :: rs).length := by
            simp [pow_succ]; ring
  have hFd : ∀ (x : ℝ), 0 ≤ x → F_trib τ x x x = x ^ tribAlpha τ * F_trib τ 1 1 1 := fun x hx => by
    unfold F_trib; dsimp only; rw [max_self, max_self, max_self, max_self, Real.one_rpow]; ring
  have hlow : (K : ℝ) * (d : ℝ) ^ tribAlpha τ * F_trib τ 1 1 1 ≤
      ∑ q : Fin (N + a),
        F_trib τ (physPauliWt N (applyCliff C (singlePauli q (1, 0))))
                 (physPauliWt N (applyCliff C (singlePauli q (0, 1))))
                 (physPauliWt N (applyCliff C (singlePauli q (1, 1)))) := by
    calc (K : ℝ) * (d : ℝ) ^ tribAlpha τ * F_trib τ 1 1 1
        = ∑ _j : Fin K, F_trib τ (d : ℝ) (d : ℝ) (d : ℝ) := by rw [hFd _ (Nat.cast_nonneg _)]; simp; ring
      _ ≤ ∑ j : Fin K, F_trib τ
            (physPauliWt N (applyCliff C (singlePauli (loc j) (1, 0))))
            (physPauliWt N (applyCliff C (singlePauli (loc j) (0, 1))))
            (physPauliWt N (applyCliff C (singlePauli (loc j) (1, 1)))) :=
          Finset.sum_le_sum fun j _ => F_trib_mono hτ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (by exact_mod_cast hdist j (1, 0) (by decide))
            (by exact_mod_cast hdist j (0, 1) (by decide))
            (by exact_mod_cast hdist j (1, 1) (by decide))
      _ = ∑ q ∈ Finset.univ.image loc, F_trib τ
            (physPauliWt N (applyCliff C (singlePauli q (1, 0))))
            (physPauliWt N (applyCliff C (singlePauli q (0, 1))))
            (physPauliWt N (applyCliff C (singlePauli q (1, 1)))) := by
          rw [Finset.sum_image (fun _ _ _ _ h => loc.injective h)]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => hF_nn _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcomb := hlow.trans (hpot C.layers)
  have hcancel : (K : ℝ) * (d : ℝ) ^ tribAlpha τ * F_trib τ 1 1 1 ≤
      (N : ℝ) * (τ ^ tribAlpha τ) ^ C.layers.length * F_trib τ 1 1 1 := by linarith
  exact le_of_mul_le_mul_right hcancel hF1

/-- **Axis-Balanced `Sp₄(𝔽₂)` Walls**: `3`-axis `(5/3)` (all `720` gates) and Class-III `X/Z`-balanced `(2 + √(3/2))`. -/
theorem sp4_axis_balanced_walls_proved {N K d a : ℕ} (C : CliffCircuit (N + a))
    (loc : Fin K ↪ Fin (N + a))
    (hdist : ∀ (j : Fin K) (P : Pauli1), P ≠ (0, 0) →
      d ≤ physPauliWt N (applyCliff C (singlePauli (loc j) P))) :
    (IsThreeAxisBalanced N C → (K : ℝ) * (d : ℝ) ≤ (N : ℝ) * ((5 : ℝ) / 3) ^ C.layers.length) ∧
    ((∀ L ∈ C.layers, ∀ t ∈ L.gates, sp4Class t.g = 0 ∨ sp4Class t.g = 3) → IsXZBalanced N C →
      (K : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) * (2 + Real.sqrt ((3 : ℝ) / 2)) ^ C.layers.length) := by
  constructor
  · -- Part 1: 3-axis-balanced ℓ₁ bound (5/3) across ALL 720 gates!
    intro hbal
    let F1 (x y z : ℝ) := x + y + z
    have hpot : ∀ (k : ℕ) (hk : k ≤ C.layers.length),
        let suf : CliffCircuit (N + a) := ⟨C.layers.drop k, C.finalLocals⟩
        ∑ q : Fin (N + a), F1 (physPauliWt N (applyCliff suf (singlePauli q (1, 0))))
                              (physPauliWt N (applyCliff suf (singlePauli q (0, 1))))
                              (physPauliWt N (applyCliff suf (singlePauli q (1, 1)))) ≤
        (N : ℝ) * 3 * ((5 : ℝ) / 3) ^ (C.layers.length - k) := by
      intro k hk
      suffices ∀ (m : ℕ) (hm : m ≤ C.layers.length),
          let suf : CliffCircuit (N + a) := ⟨C.layers.drop (C.layers.length - m), C.finalLocals⟩
          ∑ q : Fin (N + a), F1 (physPauliWt N (applyCliff suf (singlePauli q (1, 0))))
                                (physPauliWt N (applyCliff suf (singlePauli q (0, 1))))
                                (physPauliWt N (applyCliff suf (singlePauli q (1, 1)))) ≤
          (N : ℝ) * 3 * ((5 : ℝ) / 3) ^ m by
        have := this (C.layers.length - k) (Nat.sub_le _ _)
        simpa [Nat.sub_sub_self hk] using this
      intro m; induction m with
      | zero =>
        intro _; dsimp only; rw [Nat.sub_zero, List.drop_length]
        have := cliff_base_potential C.finalLocals F1 (fun _ _ _ => by dsimp [F1]; ring)
          (fun _ _ _ => by dsimp [F1]; ring) (by simp [F1])
        norm_num [F1] at this ⊢; linarith
      | succ r ih =>
        intro hr
        have hlt : C.layers.length - (r + 1) < C.layers.length := by omega
        set idx := C.layers.length - (r + 1)
        have hdrop : C.layers.drop idx = C.layers[idx] :: C.layers.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        have hidx1 : idx + 1 = C.layers.length - r := by omega
        set sufR : CliffCircuit (N + a) := ⟨C.layers.drop (idx + 1), C.finalLocals⟩
        have hbR := hbal (idx + 1) (by omega) (by omega)
        have hstep := cliff_layer_potential_step C.layers[idx] (applyCliff sufR)
          (applyCliff_add sufR) (applyCliff_zero sufR) F1 ((5 : ℝ) / 3) (by norm_num)
          (fun _ _ _ => by dsimp [F1]; ring) (fun _ _ _ => by dsimp [F1]; ring)
          (fun _ _ _ hx hy hz => by dsimp [F1]; linarith)
          (fun f' hf' hf0' t _ hfix => by
            set w1 := (physPauliWt N (applyCliff sufR (singlePauli t.q1 (1, 0))) : ℝ)
            set w2 := (physPauliWt N (applyCliff sufR (singlePauli t.q2 (1, 0))) : ℝ)
            have hw_eq : ∀ q, (q = t.q1 ∨ q = t.q2) → ∀ P : Pauli1, P ≠ (0, 0) →
                (physPauliWt N (f' (singlePauli q P)) : ℝ) =
                  if q = t.q1 then w1 else w2 := by
              intro q hq P hP
              rw [hfix q hq P]
              have hbq := hbR q
              have hP4 : ∀ p : Pauli1, p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
              rcases hq with rfl | rfl
              · simp only [↓reduceIte]
                rcases hP4 P with rfl | rfl | rfl | rfl
                · exact absurd rfl hP
                · rfl
                · exact congrArg (Nat.cast (R := ℝ)) hbq.1.symm
                · exact congrArg (Nat.cast (R := ℝ)) hbq.2.symm
              · simp only [t.hne.symm, ↓reduceIte]
                rcases hP4 P with rfl | rfl | rfl | rfl
                · exact absurd rfl hP
                · rfl
                · exact congrArg (Nat.cast (R := ℝ)) hbq.1.symm
                · exact congrArg (Nat.cast (R := ℝ)) hbq.2.symm
            have hw0 : ∀ q, (physPauliWt N (f' (singlePauli q (0, 0))) : ℝ) = 0 := fun q => by
              have h0 : singlePauli q (0, 0) = 0 := by funext r; simp [singlePauli]
              rw [h0, hf0']
              have hz : physPauliWt N (0 : Fin (N + a) → Pauli1) = 0 := by
                unfold physPauliWt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _; exact not_not.mpr rfl
              rw [hz]; norm_num
            have hle_img : ∀ (q : Fin (N + a)), (q = t.q1 ∨ q = t.q2) → ∀ k : Fin 3,
                let o := unpackP2 (t.g.1.mulVec (basisP2 (if q = t.q1 then 0 else 1) k))
                (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 k)))) : ℝ) ≤
                  (physPauliWt N (f' (singlePauli t.q1 o.1)) : ℝ) + (physPauliWt N (f' (singlePauli t.q2 o.2)) : ℝ) := by
              intro q hq k o
              have heq := applyTwoCliff_single_eq f' hf' hf0' t q (pauliOfFin3 k)
              rcases hq with rfl | rfl
              · have hb : packP2 (pauliOfFin3 k) (0, 0) = basisP2 0 k := by fin_cases k <;> rfl
                simp only [true_or, ↓reduceIte, hb] at heq
                dsimp only [o]; rw [ite_eq_left rfl, heq]; exact_mod_cast physPauliWt_add_le _ _
              · have hb : packP2 (0, 0) (pauliOfFin3 k) = basisP2 1 k := by fin_cases k <;> rfl
                simp only [or_true, ↓reduceIte, t.hne.symm, hb] at heq
                dsimp only [o]; rw [ite_eq_right t.hne.symm, heq]; exact_mod_cast physPauliWt_add_le _ _
            have hF1_perm : ∀ (q : Fin (N + a)) (p q' r : Fin 3), p ≠ q' → p ≠ r → q' ≠ r →
                F1 (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 p)))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 q')))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 r))))) =
                F1 (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 0)))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (0, 1)))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 1))))) :=
              fun q p q' r h1 h2 h3 => sym3_perm F1 (fun _ _ _ => by dsimp [F1]; ring)
                (fun _ _ _ => by dsimp [F1]; ring) _ _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)
                (pauliOfFin3_ne_zero _) (pauliOfFin3_inj.ne h1) (pauliOfFin3_inj.ne h2)
                (pauliOfFin3_inj.ne h3) (fun P => (physPauliWt N (f' (applyTwoCliff t (singlePauli q P))) : ℝ))
            have h1_nn : 0 ≤ w1 := Nat.cast_nonneg _
            have h2_nn : 0 ≤ w2 := Nat.cast_nonneg _
            have hrh1 : (physPauliWt N (applyCliff sufR (singlePauli t.q1 (0, 1))) : ℝ) = w1 := congrArg (Nat.cast (R := ℝ)) (hbR t.q1).1.symm
            have hrh2 : (physPauliWt N (applyCliff sufR (singlePauli t.q1 (1, 1))) : ℝ) = w1 := congrArg (Nat.cast (R := ℝ)) (hbR t.q1).2.symm
            have hrh3 : (physPauliWt N (applyCliff sufR (singlePauli t.q2 (0, 1))) : ℝ) = w2 := congrArg (Nat.cast (R := ℝ)) (hbR t.q2).1.symm
            have hrh4 : (physPauliWt N (applyCliff sufR (singlePauli t.q2 (1, 1))) : ℝ) = w2 := congrArg (Nat.cast (R := ℝ)) (hbR t.q2).2.symm
            rcases sp4_normal_form t.g with ⟨sw, e0, e1, h0, h1⟩ |
              ⟨sw, p0, q0, r0, p1, q1, r1, a0, b0, c0, a1, b1, c1, h0d, h1d, ha0d, ha1d, hp0, hq0, hr0, hp1, hq1, hr1⟩
            · have hb0 := fun k => hle_img t.q1 (Or.inl rfl) k
              have hb1 := fun k => hle_img t.q2 (Or.inr rfl) k
              rw [← hF1_perm t.q1 0 1 2 (by decide) (by decide) (by decide),
                  ← hF1_perm t.q2 0 1 2 (by decide) (by decide) (by decide)]
              have ha0k : ∀ k, (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 k)))) : ℝ) ≤
                  if sw then w2 else w1 := fun k => by
                have := hb0 k; dsimp only at this; rw [ite_eq_left rfl, h0 k] at this
                cases sw <;> simpa [hw0, hw_eq _ (Or.inl rfl) _ (pauliOfFin3_ne_zero _),
                  hw_eq _ (Or.inr rfl) _ (pauliOfFin3_ne_zero _), t.hne.symm] using this
              have ha1k : ∀ k, (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 k)))) : ℝ) ≤
                  if sw then w1 else w2 := fun k => by
                have := hb1 k; dsimp only at this; rw [ite_eq_right t.hne.symm, h1 k] at this
                cases sw <;> simpa [hw0, hw_eq _ (Or.inl rfl) _ (pauliOfFin3_ne_zero _),
                  hw_eq _ (Or.inr rfl) _ (pauliOfFin3_ne_zero _), t.hne.symm] using this
              dsimp only [F1]; rw [hrh1, hrh2, hrh3, hrh4]
              cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha0k ha1k
              · have := ha0k 0; have := ha0k 1; have := ha0k 2; have := ha1k 0; have := ha1k 1; have := ha1k 2
                dsimp only [pauliOfFin3] at *; linarith [h1_nn, h2_nn]
              · have := ha0k 0; have := ha0k 1; have := ha0k 2; have := ha1k 0; have := ha1k 1; have := ha1k 2
                dsimp only [pauliOfFin3] at *; linarith [h1_nn, h2_nn]
            · rw [← hF1_perm t.q1 p0 q0 r0 h0d.1 h0d.2.1 h0d.2.2,
                  ← hF1_perm t.q2 p1 q1 r1 h1d.1 h1d.2.1 h1d.2.2]
              have s0 := hle_img t.q1 (Or.inl rfl) p0; have s1 := hle_img t.q1 (Or.inl rfl) q0
              have s2 := hle_img t.q1 (Or.inl rfl) r0; have s3 := hle_img t.q2 (Or.inr rfl) p1
              have s4 := hle_img t.q2 (Or.inr rfl) q1; have s5 := hle_img t.q2 (Or.inr rfl) r1
              dsimp only at s0 s1 s2 s3 s4 s5
              rw [ite_eq_left rfl, hp0] at s0; rw [ite_eq_left rfl, hq0] at s1; rw [ite_eq_left rfl, hr0] at s2
              rw [ite_eq_right t.hne.symm, hp1] at s3; rw [ite_eq_right t.hne.symm, hq1] at s4; rw [ite_eq_right t.hne.symm, hr1] at s5
              cases sw
              · simp only [Bool.false_eq_true, ↓reduceIte, hw0, add_zero, zero_add] at s0 s1 s2 s3 s4 s5
                rw [hw_eq t.q1 (Or.inl rfl) a0 ha0d.1, ite_eq_left rfl] at s0 s4 s5
                rw [hw_eq t.q1 (Or.inl rfl) b0 ha0d.2.1, ite_eq_left rfl] at s1
                rw [hw_eq t.q1 (Or.inl rfl) c0 ha0d.2.2.1, ite_eq_left rfl] at s2
                rw [hw_eq t.q2 (Or.inr rfl) a1 ha1d.1, ite_eq_right t.hne.symm] at s1 s2 s3
                rw [hw_eq t.q2 (Or.inr rfl) b1 ha1d.2.1, ite_eq_right t.hne.symm] at s4
                rw [hw_eq t.q2 (Or.inr rfl) c1 ha1d.2.2.1, ite_eq_right t.hne.symm] at s5
                dsimp only [F1]; rw [hrh1, hrh2, hrh3, hrh4]; linarith
              · simp only [↓reduceIte, hw0, add_zero, zero_add] at s0 s1 s2 s3 s4 s5
                rw [hw_eq t.q2 (Or.inr rfl) a0 ha0d.1, ite_eq_right t.hne.symm] at s0 s4 s5
                rw [hw_eq t.q2 (Or.inr rfl) b0 ha0d.2.1, ite_eq_right t.hne.symm] at s1
                rw [hw_eq t.q2 (Or.inr rfl) c0 ha0d.2.2.1, ite_eq_right t.hne.symm] at s2
                rw [hw_eq t.q1 (Or.inl rfl) a1 ha1d.1, ite_eq_left rfl] at s1 s2 s3
                rw [hw_eq t.q1 (Or.inl rfl) b1 ha1d.2.1, ite_eq_left rfl] at s4
                rw [hw_eq t.q1 (Or.inl rfl) c1 ha1d.2.2.1, ite_eq_left rfl] at s5
                dsimp only [F1]; rw [hrh1, hrh2, hrh3, hrh4]; linarith)
        have hih := ih (by omega)
        have hrew : ∀ q P, applyCliff ⟨C.layers.drop idx, C.finalLocals⟩ (singlePauli q P) =
            applyCliff sufR (C.layers[idx].gates.foldl (fun s t => applyTwoCliff t s)
              (fun r => applySp2 (C.layers[idx].locals r) (singlePauli q P r))) := fun q P => by
          unfold applyCliff sufR; rw [hdrop]; rfl
        simp_rw [hrew]
        calc _ ≤ ((5 : ℝ) / 3) * ∑ q, F1 (physPauliWt N (applyCliff sufR (singlePauli q (1, 0))))
                (physPauliWt N (applyCliff sufR (singlePauli q (0, 1))))
                (physPauliWt N (applyCliff sufR (singlePauli q (1, 1)))) := hstep
          _ ≤ ((5 : ℝ) / 3) * ((N : ℝ) * 3 * ((5 : ℝ) / 3) ^ r) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num); simpa [sufR, hidx1] using hih
          _ = (N : ℝ) * 3 * ((5 : ℝ) / 3) ^ (r + 1) := by rw [pow_succ]; ring
    have h0 := hpot 0 (Nat.zero_le _)
    have hlow : (K : ℝ) * (d : ℝ) * 3 ≤ ∑ q : Fin (N + a),
        F1 (physPauliWt N (applyCliff C (singlePauli q (1, 0))))
           (physPauliWt N (applyCliff C (singlePauli q (0, 1))))
           (physPauliWt N (applyCliff C (singlePauli q (1, 1)))) := by
      calc (K : ℝ) * (d : ℝ) * 3 = ∑ _j : Fin K, F1 (d : ℝ) (d : ℝ) (d : ℝ) := by simp [F1]; ring
        _ ≤ ∑ j : Fin K, F1 (physPauliWt N (applyCliff C (singlePauli (loc j) (1, 0))))
              (physPauliWt N (applyCliff C (singlePauli (loc j) (0, 1))))
              (physPauliWt N (applyCliff C (singlePauli (loc j) (1, 1)))) :=
            Finset.sum_le_sum fun j _ => by
              dsimp [F1]
              have h1 : (d : ℝ) ≤ physPauliWt N (applyCliff C (singlePauli (loc j) (1, 0))) := by exact_mod_cast hdist j (1, 0) (by decide)
              have h2 : (d : ℝ) ≤ physPauliWt N (applyCliff C (singlePauli (loc j) (0, 1))) := by exact_mod_cast hdist j (0, 1) (by decide)
              have h3 : (d : ℝ) ≤ physPauliWt N (applyCliff C (singlePauli (loc j) (1, 1))) := by exact_mod_cast hdist j (1, 1) (by decide)
              linarith
        _ = ∑ q ∈ Finset.univ.image loc, F1 _ _ _ := by rw [Finset.sum_image (fun _ _ _ _ h => loc.injective h)]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by dsimp [F1]; positivity
    have hsimp : (⟨C.layers.drop 0, C.finalLocals⟩ : CliffCircuit (N + a)) = C := by cases C; rfl
    rw [hsimp, Nat.sub_zero] at h0; linarith
  · -- Part 2: Class-III (+ Class 0) X/Z-balanced ℓ₂ bound (2 + √(3/2))!
    intro hcls hxz
    set ρ : ℝ := 2 + Real.sqrt ((3 : ℝ) / 2)
    have hρ_ge1 : 1 ≤ ρ := by dsimp [ρ]; linarith [Real.sqrt_nonneg ((3 : ℝ) / 2)]
    let F2 (x y z : ℝ) := x ^ 2 + y ^ 2 + z ^ 2
    have hpot : ∀ (m : ℕ) (hm : m ≤ C.layers.length),
        let suf : CliffCircuit (N + a) := ⟨C.layers.drop (C.layers.length - m), C.finalLocals⟩
        ∑ q : Fin (N + a), F2 (physPauliWt N (applyCliff suf (singlePauli q (1, 0))))
                              (physPauliWt N (applyCliff suf (singlePauli q (0, 1))))
                              (physPauliWt N (applyCliff suf (singlePauli q (1, 1)))) ≤
        (N : ℝ) * 3 * ρ ^ m := by
      intro m; induction m with
      | zero =>
        intro _; dsimp only; rw [Nat.sub_zero, List.drop_length]
        have := cliff_base_potential C.finalLocals F2 (fun _ _ _ => by dsimp [F2]; ring)
          (fun _ _ _ => by dsimp [F2]; ring) (by simp [F2])
        norm_num [F2] at this ⊢; linarith
      | succ r ih =>
        intro hr
        have hlt : C.layers.length - (r + 1) < C.layers.length := by omega
        set idx := C.layers.length - (r + 1)
        have hdrop : C.layers.drop idx = C.layers[idx] :: C.layers.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        have hidx1 : idx + 1 = C.layers.length - r := by omega
        set sufR : CliffCircuit (N + a) := ⟨C.layers.drop (idx + 1), C.finalLocals⟩
        have hxzR := hxz (idx + 1) (by omega) (by omega)
        have hstep := cliff_layer_potential_step C.layers[idx] (applyCliff sufR)
          (applyCliff_add sufR) (applyCliff_zero sufR) F2 ρ hρ_ge1
          (fun _ _ _ => by dsimp [F2]; ring) (fun _ _ _ => by dsimp [F2]; ring)
          (fun _ _ _ _ _ _ => by dsimp [F2]; positivity)
          (fun f' hf' hf0' t ht hfix => by
            set x1 := (physPauliWt N (applyCliff sufR (singlePauli t.q1 (1, 0))) : ℝ)
            set y1 := (physPauliWt N (applyCliff sufR (singlePauli t.q1 (1, 1))) : ℝ)
            set x2 := (physPauliWt N (applyCliff sufR (singlePauli t.q2 (1, 0))) : ℝ)
            set y2 := (physPauliWt N (applyCliff sufR (singlePauli t.q2 (1, 1))) : ℝ)
            have hx1_eq : (physPauliWt N (applyCliff sufR (singlePauli t.q1 (0, 1))) : ℝ) = x1 := congrArg (Nat.cast (R := ℝ)) (hxzR t.q1).symm
            have hx2_eq : (physPauliWt N (applyCliff sufR (singlePauli t.q2 (0, 1))) : ℝ) = x2 := congrArg (Nat.cast (R := ℝ)) (hxzR t.q2).symm
            have hw0 : ∀ q, (physPauliWt N (f' (singlePauli q (0, 0))) : ℝ) = 0 := fun q => by
              have h0 : singlePauli q (0, 0) = 0 := by funext r; simp [singlePauli]
              rw [h0, hf0']
              have hz : physPauliWt N (0 : Fin (N + a) → Pauli1) = 0 := by
                unfold physPauliWt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _; exact not_not.mpr rfl
              rw [hz]; norm_num
            have hwt_val : ∀ q, (q = t.q1 ∨ q = t.q2) → ∀ P : Pauli1, P ≠ (0, 0) →
                (physPauliWt N (f' (singlePauli q P)) : ℝ) =
                if q = t.q1 then (if P = (1, 1) then y1 else x1)
                else (if P = (1, 1) then y2 else x2) := by
              intro q hq P hP; rw [hfix q hq P]
              have hP4 : ∀ p : Pauli1, p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
              rcases hq with rfl | rfl
              · simp only [↓reduceIte]
                rcases hP4 P with rfl | rfl | rfl | rfl
                · exact absurd rfl hP
                · simp [x1, show ((1, 0) : Pauli1) ≠ (1, 1) by decide]
                · simpa [show ((0, 1) : Pauli1) ≠ (1, 1) by decide] using hx1_eq
                · simp [y1]
              · simp only [t.hne.symm, ↓reduceIte]
                rcases hP4 P with rfl | rfl | rfl | rfl
                · exact absurd rfl hP
                · simp [x2, show ((1, 0) : Pauli1) ≠ (1, 1) by decide]
                · simpa [show ((0, 1) : Pauli1) ≠ (1, 1) by decide] using hx2_eq
                · simp [y2]
            have hle_img : ∀ (q : Fin (N + a)), (q = t.q1 ∨ q = t.q2) → ∀ k : Fin 3,
                let o := unpackP2 (t.g.1.mulVec (basisP2 (if q = t.q1 then 0 else 1) k))
                (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 k)))) : ℝ) ≤
                  (physPauliWt N (f' (singlePauli t.q1 o.1)) : ℝ) + (physPauliWt N (f' (singlePauli t.q2 o.2)) : ℝ) := by
              intro q hq k o
              have heq := applyTwoCliff_single_eq f' hf' hf0' t q (pauliOfFin3 k)
              rcases hq with rfl | rfl
              · have hb : packP2 (pauliOfFin3 k) (0, 0) = basisP2 0 k := by fin_cases k <;> rfl
                simp only [true_or, ↓reduceIte, hb] at heq
                dsimp only [o]; rw [ite_eq_left rfl, heq]; exact_mod_cast physPauliWt_add_le _ _
              · have hb : packP2 (0, 0) (pauliOfFin3 k) = basisP2 1 k := by fin_cases k <;> rfl
                simp only [or_true, ↓reduceIte, t.hne.symm, hb] at heq
                dsimp only [o]; rw [ite_eq_right t.hne.symm, heq]; exact_mod_cast physPauliWt_add_le _ _
            have hF2_perm : ∀ (q : Fin (N + a)) (p q' r : Fin 3), p ≠ q' → p ≠ r → q' ≠ r →
                F2 (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 p)))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 q')))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (pauliOfFin3 r))))) =
                F2 (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 0)))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (0, 1)))))
                   (physPauliWt N (f' (applyTwoCliff t (singlePauli q (1, 1))))) :=
              fun q p q' r h1 h2 h3 => sym3_perm F2 (fun _ _ _ => by dsimp [F2]; ring)
                (fun _ _ _ => by dsimp [F2]; ring) _ _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)
                (pauliOfFin3_ne_zero _) (pauliOfFin3_inj.ne h1) (pauliOfFin3_inj.ne h2)
                (pauliOfFin3_inj.ne h3) (fun P => (physPauliWt N (f' (applyTwoCliff t (singlePauli q P))) : ℝ))
            have hct := hcls C.layers[idx] (List.getElem_mem hlt) t ht
            rcases sp4_normal_form t.g with ⟨sw, e0, e1, h0, h1⟩ |
              ⟨sw, p0, q0, r0, p1, q1, r1, a0, b0, c0, a1, b1, c1, h0d, h1d, ha0d, ha1d, hp0, hq0, hr0, hp1, hq1, hr1⟩
            · -- Class 0: F2 preserved identically (1 ≤ ρ)
              rw [← hF2_perm t.q1 0 1 2 (by decide) (by decide) (by decide),
                  ← hF2_perm t.q2 0 1 2 (by decide) (by decide) (by decide)]
              have ha0k : ∀ k, (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 k)))) : ℝ) ≤
                  if sw then (if pauliOfFin3 (e0 k) = (1, 1) then y2 else x2)
                  else (if pauliOfFin3 (e0 k) = (1, 1) then y1 else x1) := fun k => by
                have := hle_img t.q1 (Or.inl rfl) k; dsimp only at this; rw [ite_eq_left rfl, h0 k] at this
                cases sw <;> simpa [hw0, hwt_val _ (Or.inl rfl) _ (pauliOfFin3_ne_zero _),
                  hwt_val _ (Or.inr rfl) _ (pauliOfFin3_ne_zero _), t.hne.symm] using this
              have ha1k : ∀ k, (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 k)))) : ℝ) ≤
                  if sw then (if pauliOfFin3 (e1 k) = (1, 1) then y1 else x1)
                  else (if pauliOfFin3 (e1 k) = (1, 1) then y2 else x2) := fun k => by
                have := hle_img t.q2 (Or.inr rfl) k; dsimp only at this; rw [ite_eq_right t.hne.symm, h1 k] at this
                cases sw <;> simpa [hw0, hwt_val _ (Or.inl rfl) _ (pauliOfFin3_ne_zero _),
                  hwt_val _ (Or.inr rfl) _ (pauliOfFin3_ne_zero _), t.hne.symm] using this
              have hsq : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := fun u v hu huv => pow_le_pow_left₀ hu huv 2
              have hs0 := fun k => hsq _ _ (Nat.cast_nonneg _) (ha0k k)
              have hs1 := fun k => hsq _ _ (Nat.cast_nonneg _) (ha1k k)
              have hperm_sq : ∀ (e : Equiv.Perm (Fin 3)) (x y : ℝ),
                  (if pauliOfFin3 (e 0) = (1, 1) then y else x) ^ 2 +
                  (if pauliOfFin3 (e 1) = (1, 1) then y else x) ^ 2 +
                  (if pauliOfFin3 (e 2) = (1, 1) then y else x) ^ 2 = x ^ 2 + x ^ 2 + y ^ 2 := by
                intro e x y
                have hpa : ∀ i : Fin 3, pauliOfFin3 i = (1, 1) ↔ i = 2 := by intro i; fin_cases i <;> decide
                simp_rw [hpa]
                obtain ⟨k, hk⟩ : ∃ k : Fin 3, e k = 2 := ⟨e.symm 2, e.apply_symm_apply 2⟩
                have hne : ∀ j : Fin 3, j ≠ k → e j ≠ 2 := fun j hj h => hj (e.injective (by rw [h, hk]))
                rcases k with ⟨kv, hkv⟩; interval_cases kv
                · rw [show e 0 = 2 from hk, ite_eq_left rfl,
                      ite_eq_right (hne 1 (by simp)), ite_eq_right (hne 2 (by simp))]; ring
                · rw [show e 1 = 2 from hk, ite_eq_left rfl,
                      ite_eq_right (hne 0 (by simp)), ite_eq_right (hne 2 (by simp))]; ring
                · rw [show e 2 = 2 from hk, ite_eq_left rfl,
                      ite_eq_right (hne 0 (by simp)), ite_eq_right (hne 1 (by simp))]
              dsimp only [F2]; rw [hx1_eq, hx2_eq]
              cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs0 hs1
              · have := hperm_sq e0 x1 y1; have := hperm_sq e1 x2 y2
                nlinarith [hs0 0, hs0 1, hs0 2, hs1 0, hs1 1, hs1 2, hρ_ge1,
                  sq_nonneg x1, sq_nonneg y1, sq_nonneg x2, sq_nonneg y2]
              · have := hperm_sq e0 x2 y2; have := hperm_sq e1 x1 y1
                nlinarith [hs0 0, hs0 1, hs0 2, hs1 0, hs1 1, hs1 2, hρ_ge1,
                  sq_nonneg x1, sq_nonneg y1, sq_nonneg x2, sq_nonneg y2]
            · -- Entangling with sp4Class = 3 => both passive output axes a0, a1 ≠ (1, 1)!
              have hne_cls0 : sp4Class t.g ≠ 0 := by
                unfold sp4Class; dsimp only
                have hw_q0 : pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 q0))) = 2 := by
                  rw [hq0]; cases sw <;> exact (wt_eq_two_iff _).mpr (by simp [ha0d.2.1, ha1d.1])
                have hlt3 : (Finset.univ.filter fun k : Fin 3 =>
                    pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1).card < 3 := by
                  have hsub : (Finset.univ.filter fun k : Fin 3 =>
                      pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1) ⊂ Finset.univ := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
                    have : q0 ∈ Finset.univ.filter fun k : Fin 3 =>
                        pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1 := by rw [heq]; exact Finset.mem_univ _
                    have := (Finset.mem_filter.mp this).2; omega
                  simpa using Finset.card_lt_card hsub
                rw [ite_eq_right (by omega)]; split_ifs <;> decide
              have hcls3 : sp4Class t.g = 3 := hct.resolve_left hne_cls0
              have ha_ne_Y : a0 ≠ (1, 1) ∧ a1 ≠ (1, 1) := by
                unfold sp4Class at hcls3; dsimp only at hcls3
                have hw_q0 : pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 q0))) = 2 := by
                  rw [hq0]; cases sw <;> exact (wt_eq_two_iff _).mpr (by simp [ha0d.2.1, ha1d.1])
                have hlt3 : (Finset.univ.filter fun k : Fin 3 =>
                    pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1).card ≠ 3 := by
                  intro heq; have hle : (Finset.univ : Finset (Fin 3)).card ≤
                      (Finset.univ.filter fun k : Fin 3 => pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1).card := by
                    rw [heq]; simp
                  have := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle
                  have : q0 ∈ Finset.univ.filter fun k : Fin 3 =>
                      pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1 := by rw [this]; exact Finset.mem_univ _
                  have := (Finset.mem_filter.mp this).2; omega
                rw [ite_eq_right hlt3] at hcls3
                have hc0_le : (Finset.univ.filter fun k : Fin 3 =>
                    pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1 ∧
                    (if (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2 = (0, 0) then (unpackP2 (t.g.1.mulVec (basisP2 0 k))).1
                     else (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2) = (1, 1)).card ≤ 1 := by
                  refine (Finset.card_le_card (t := {p0}) ?_).trans (by simp)
                  intro k hk; simp only [Finset.mem_singleton]
                  have hwk := (Finset.mem_filter.mp hk).2.1
                  by_contra hne
                  have hfin3 : ∀ (a b c d : Fin 3), a ≠ b → a ≠ c → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
                  have hkr : k = q0 ∨ k = r0 := hfin3 p0 q0 r0 k h0d.1 h0d.2.1 h0d.2.2 hne
                  rcases hkr with rfl | rfl
                  · rw [hq0] at hwk; cases sw <;> simp [pauli2Wt, ha0d.2.1, ha1d.1] at hwk
                  · rw [hr0] at hwk; cases sw <;> simp [pauli2Wt, ha0d.2.2.1, ha1d.1] at hwk
                have hc1_le : (Finset.univ.filter fun k : Fin 3 =>
                    pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 1 k))) = 1 ∧
                    (if (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2 = (0, 0) then (unpackP2 (t.g.1.mulVec (basisP2 1 k))).1
                     else (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2) = (1, 1)).card ≤ 1 := by
                  refine (Finset.card_le_card (t := {p1}) ?_).trans (by simp)
                  intro k hk; simp only [Finset.mem_singleton]
                  have hwk := (Finset.mem_filter.mp hk).2.1
                  by_contra hne
                  have hfin3 : ∀ (a b c d : Fin 3), a ≠ b → a ≠ c → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
                  have hkr : k = q1 ∨ k = r1 := hfin3 p1 q1 r1 k h1d.1 h1d.2.1 h1d.2.2 hne
                  rcases hkr with rfl | rfl
                  · rw [hq1] at hwk; cases sw <;> simp [pauli2Wt, ha0d.1, ha1d.2.1] at hwk
                  · rw [hr1] at hwk; cases sw <;> simp [pauli2Wt, ha0d.1, ha1d.2.2.1] at hwk
                have hy0 : ((Finset.univ.filter fun k : Fin 3 =>
                    pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1 ∧
                    (if (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2 = (0, 0) then (unpackP2 (t.g.1.mulVec (basisP2 0 k))).1
                     else (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2) = (1, 1)).card) +
                  ((Finset.univ.filter fun k : Fin 3 =>
                    pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 1 k))) = 1 ∧
                    (if (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2 = (0, 0) then (unpackP2 (t.g.1.mulVec (basisP2 1 k))).1
                     else (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2) = (1, 1)).card) = 0 := by
                  split_ifs at hcls3 <;> omega
                constructor <;> intro hY
                · have hmem : p0 ∈ Finset.univ.filter fun k : Fin 3 =>
                      pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 0 k))) = 1 ∧
                      (if (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2 = (0, 0) then (unpackP2 (t.g.1.mulVec (basisP2 0 k))).1
                       else (unpackP2 (t.g.1.mulVec (basisP2 0 k))).2) = (1, 1) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                    · rw [hp0]; cases sw <;> simp [pauli2Wt, ha0d.1]
                    · rw [hp0]; cases sw <;> simp [hY]
                  have := Finset.card_pos.mpr ⟨p0, hmem⟩; omega
                · have hmem : p1 ∈ Finset.univ.filter fun k : Fin 3 =>
                      pauli2Wt (unpackP2 (t.g.1.mulVec (basisP2 1 k))) = 1 ∧
                      (if (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2 = (0, 0) then (unpackP2 (t.g.1.mulVec (basisP2 1 k))).1
                       else (unpackP2 (t.g.1.mulVec (basisP2 1 k))).2) = (1, 1) := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                    · rw [hp1]; cases sw <;> simp [pauli2Wt, ha1d.1]
                    · rw [hp1]; cases sw <;> simp [hY]
                  have := Finset.card_pos.mpr ⟨p1, hmem⟩; omega
              -- Exactly one of {b0, c0} is (1,1) and exactly one of {b1, c1} is (1,1)!
              have hbc_xor : ∀ a b c : Pauli1,
                  a ≠ (0, 0) → b ≠ (0, 0) → c ≠ (0, 0) → a ≠ b → a ≠ c → b ≠ c → a ≠ (1, 1) →
                  (b = (1, 1) ∧ c ≠ (1, 1)) ∨ (b ≠ (1, 1) ∧ c = (1, 1)) := by
                intro a b c ha hb hc hab hac hbc haY
                have h3 : ∀ p : Pauli1, p ≠ (0, 0) → p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
                rcases h3 a ha with rfl | rfl | rfl
                · rcases h3 b hb with rfl | rfl | rfl <;> rcases h3 c hc with rfl | rfl | rfl <;>
                    first | (exact absurd rfl hab) | (exact absurd rfl hac) | (exact absurd rfl hbc) |
                    (exact Or.inl ⟨rfl, by decide⟩) | (exact Or.inr ⟨by decide, rfl⟩)
                · rcases h3 b hb with rfl | rfl | rfl <;> rcases h3 c hc with rfl | rfl | rfl <;>
                    first | (exact absurd rfl hab) | (exact absurd rfl hac) | (exact absurd rfl hbc) |
                    (exact Or.inl ⟨rfl, by decide⟩) | (exact Or.inr ⟨by decide, rfl⟩)
                · exact absurd rfl haY
              have hbc0_Y := hbc_xor a0 b0 c0 ha0d.1 ha0d.2.1 ha0d.2.2.1 ha0d.2.2.2.1 ha0d.2.2.2.2.1 ha0d.2.2.2.2.2 ha_ne_Y.1
              have hbc1_Y := hbc_xor a1 b1 c1 ha1d.1 ha1d.2.1 ha1d.2.2.1 ha1d.2.2.2.1 ha1d.2.2.2.2.1 ha1d.2.2.2.2.2 ha_ne_Y.2
              rw [← hF2_perm t.q1 p0 q0 r0 h0d.1 h0d.2.1 h0d.2.2,
                  ← hF2_perm t.q2 p1 q1 r1 h1d.1 h1d.2.1 h1d.2.2]
              have s0 := hle_img t.q1 (Or.inl rfl) p0; have s1 := hle_img t.q1 (Or.inl rfl) q0
              have s2 := hle_img t.q1 (Or.inl rfl) r0; have s3 := hle_img t.q2 (Or.inr rfl) p1
              have s4 := hle_img t.q2 (Or.inr rfl) q1; have s5 := hle_img t.q2 (Or.inr rfl) r1
              dsimp only at s0 s1 s2 s3 s4 s5
              rw [ite_eq_left rfl, hp0] at s0; rw [ite_eq_left rfl, hq0] at s1; rw [ite_eq_left rfl, hr0] at s2
              rw [ite_eq_right t.hne.symm, hp1] at s3; rw [ite_eq_right t.hne.symm, hq1] at s4; rw [ite_eq_right t.hne.symm, hr1] at s5
              have hsq : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := fun u v hu huv => pow_le_pow_left₀ hu huv 2
              have hbc0_w : ∀ q, (q = t.q1 ∨ q = t.q2) →
                  ((physPauliWt N (f' (singlePauli q b0)) : ℝ) ^ 2 + (physPauliWt N (f' (singlePauli q c0)) : ℝ) ^ 2) =
                  if q = t.q1 then x1 ^ 2 + y1 ^ 2 else x2 ^ 2 + y2 ^ 2 := by
                intro q hq; rw [hwt_val q hq b0 ha0d.2.1, hwt_val q hq c0 ha0d.2.2.1]
                rcases hbc0_Y with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> by_cases hq1 : q = t.q1 <;>
                  simp only [hq1, hb, hc, ↓reduceIte] <;> ring
              have hbc1_w : ∀ q, (q = t.q1 ∨ q = t.q2) →
                  ((physPauliWt N (f' (singlePauli q b1)) : ℝ) ^ 2 + (physPauliWt N (f' (singlePauli q c1)) : ℝ) ^ 2) =
                  if q = t.q1 then x1 ^ 2 + y1 ^ 2 else x2 ^ 2 + y2 ^ 2 := by
                intro q hq; rw [hwt_val q hq b1 ha1d.2.1, hwt_val q hq c1 ha1d.2.2.1]
                rcases hbc1_Y with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> by_cases hq1 : q = t.q1 <;>
                  simp only [hq1, hb, hc, ↓reduceIte] <;> ring
              cases sw
              · simp only [Bool.false_eq_true, ↓reduceIte, hw0, add_zero, zero_add] at s0 s1 s2 s3 s4 s5
                rw [hwt_val t.q1 (Or.inl rfl) a0 ha0d.1, ite_eq_left rfl, ite_eq_right ha_ne_Y.1] at s0
                rw [hwt_val t.q2 (Or.inr rfl) a1 ha1d.1, ite_eq_right t.hne.symm, ite_eq_right ha_ne_Y.2] at s1 s2 s3
                rw [hwt_val t.q1 (Or.inl rfl) a0 ha0d.1, ite_eq_left rfl, ite_eq_right ha_ne_Y.1] at s4 s5
                have h0sq := hsq _ _ (Nat.cast_nonneg _) s0
                have h3sq := hsq _ _ (Nat.cast_nonneg _) s3
                have h1sq := hsq _ _ (Nat.cast_nonneg _) s1
                have h2sq := hsq _ _ (Nat.cast_nonneg _) s2
                have h4sq := hsq _ _ (Nat.cast_nonneg _) s4
                have h5sq := hsq _ _ (Nat.cast_nonneg _) s5
                have hbc0 := hbc0_w t.q1 (Or.inl rfl); rw [ite_eq_left rfl] at hbc0
                have hbc1 := hbc1_w t.q2 (Or.inr rfl); rw [ite_eq_right t.hne.symm] at hbc1
                have hsos := class3_xz_l2_sos x1 y1 x2 y2
                have hlin1 : (physPauliWt N (f' (singlePauli t.q1 b0)) : ℝ) + (physPauliWt N (f' (singlePauli t.q1 c0)) : ℝ) = x1 + y1 := by
                  rw [hwt_val t.q1 (Or.inl rfl) b0 ha0d.2.1, hwt_val t.q1 (Or.inl rfl) c0 ha0d.2.2.1]
                  rcases hbc0_Y with ⟨hb, hc⟩ | ⟨hb, hc⟩
                  · simp only [hb, hc, ↓reduceIte]; ring
                  · simp only [hb, hc, ↓reduceIte]
                have hlin2 : (physPauliWt N (f' (singlePauli t.q2 b1)) : ℝ) + (physPauliWt N (f' (singlePauli t.q2 c1)) : ℝ) = x2 + y2 := by
                  rw [hwt_val t.q2 (Or.inr rfl) b1 ha1d.2.1, hwt_val t.q2 (Or.inr rfl) c1 ha1d.2.2.1]
                  rcases hbc1_Y with ⟨hb, hc⟩ | ⟨hb, hc⟩
                  · simp only [t.hne.symm, hb, hc, ↓reduceIte]; ring
                  · simp only [t.hne.symm, hb, hc, ↓reduceIte]
                dsimp only [F2]; rw [hx1_eq, hx2_eq]
                have hsum_le :
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 p0)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 q0)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 r0)))) : ℝ) ^ 2 +
                    ((physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 p1)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 q1)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 r1)))) : ℝ) ^ 2) ≤
                    x1 ^ 2 + x2 ^ 2 + 2 * (x1 + x2) ^ 2 + (y1 + x2) ^ 2 + (x1 + y2) ^ 2 := by
                  have h12sum : ((physPauliWt N (f' (singlePauli t.q1 b0)) : ℝ) + x2) ^ 2 +
                      ((physPauliWt N (f' (singlePauli t.q1 c0)) : ℝ) + x2) ^ 2 =
                      (x1 + x2) ^ 2 + (y1 + x2) ^ 2 := by
                    linear_combination hbc0 + 2 * x2 * hlin1
                  have h45sum : ((physPauliWt N (f' (singlePauli t.q2 b1)) : ℝ) + x1) ^ 2 +
                      ((physPauliWt N (f' (singlePauli t.q2 c1)) : ℝ) + x1) ^ 2 =
                      (x1 + x2) ^ 2 + (x1 + y2) ^ 2 := by
                    linear_combination hbc1 + 2 * x1 * hlin2
                  linarith [h0sq, h1sq, h2sq, h3sq, h4sq, h5sq, h12sum, h45sum]
                linarith [hsum_le, hsos]
              · simp only [↓reduceIte, hw0, add_zero, zero_add] at s0 s1 s2 s3 s4 s5
                rw [hwt_val t.q2 (Or.inr rfl) a0 ha0d.1, ite_eq_right t.hne.symm, ite_eq_right ha_ne_Y.1] at s0 s4 s5
                rw [hwt_val t.q1 (Or.inl rfl) a1 ha1d.1, ite_eq_left rfl, ite_eq_right ha_ne_Y.2] at s1 s2 s3
                have h0sq := hsq _ _ (Nat.cast_nonneg _) s0
                have h3sq := hsq _ _ (Nat.cast_nonneg _) s3
                have h1sq := hsq _ _ (Nat.cast_nonneg _) s1
                have h2sq := hsq _ _ (Nat.cast_nonneg _) s2
                have h4sq := hsq _ _ (Nat.cast_nonneg _) s4
                have h5sq := hsq _ _ (Nat.cast_nonneg _) s5
                have hbc0 := hbc0_w t.q2 (Or.inr rfl); rw [ite_eq_right t.hne.symm] at hbc0
                have hbc1 := hbc1_w t.q1 (Or.inl rfl); rw [ite_eq_left rfl] at hbc1
                have hsos := class3_xz_l2_sos x2 y2 x1 y1
                have hlin1 : (physPauliWt N (f' (singlePauli t.q2 b0)) : ℝ) + (physPauliWt N (f' (singlePauli t.q2 c0)) : ℝ) = x2 + y2 := by
                  rw [hwt_val t.q2 (Or.inr rfl) b0 ha0d.2.1, hwt_val t.q2 (Or.inr rfl) c0 ha0d.2.2.1]
                  rcases hbc0_Y with ⟨hb, hc⟩ | ⟨hb, hc⟩
                  · simp only [t.hne.symm, hb, hc, ↓reduceIte]; ring
                  · simp only [t.hne.symm, hb, hc, ↓reduceIte]
                have hlin2 : (physPauliWt N (f' (singlePauli t.q1 b1)) : ℝ) + (physPauliWt N (f' (singlePauli t.q1 c1)) : ℝ) = x1 + y1 := by
                  rw [hwt_val t.q1 (Or.inl rfl) b1 ha1d.2.1, hwt_val t.q1 (Or.inl rfl) c1 ha1d.2.2.1]
                  rcases hbc1_Y with ⟨hb, hc⟩ | ⟨hb, hc⟩
                  · simp only [hb, hc, ↓reduceIte]; ring
                  · simp only [hb, hc, ↓reduceIte]
                dsimp only [F2]; rw [hx1_eq, hx2_eq]
                have hsum_le :
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 p0)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 q0)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q1 (pauliOfFin3 r0)))) : ℝ) ^ 2 +
                    ((physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 p1)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 q1)))) : ℝ) ^ 2 +
                    (physPauliWt N (f' (applyTwoCliff t (singlePauli t.q2 (pauliOfFin3 r1)))) : ℝ) ^ 2) ≤
                    x2 ^ 2 + x1 ^ 2 + 2 * (x2 + x1) ^ 2 + (y2 + x1) ^ 2 + (x2 + y1) ^ 2 := by
                  have h12sum : ((physPauliWt N (f' (singlePauli t.q2 b0)) : ℝ) + x1) ^ 2 +
                      ((physPauliWt N (f' (singlePauli t.q2 c0)) : ℝ) + x1) ^ 2 =
                      (x2 + x1) ^ 2 + (y2 + x1) ^ 2 := by
                    linear_combination hbc0 + 2 * x1 * hlin1
                  have h45sum : ((physPauliWt N (f' (singlePauli t.q1 b1)) : ℝ) + x2) ^ 2 +
                      ((physPauliWt N (f' (singlePauli t.q1 c1)) : ℝ) + x2) ^ 2 =
                      (x2 + x1) ^ 2 + (x2 + y1) ^ 2 := by
                    linear_combination hbc1 + 2 * x2 * hlin2
                  linarith [h0sq, h1sq, h2sq, h3sq, h4sq, h5sq, h12sum, h45sum]
                linarith [hsum_le, hsos])
        have hih := ih (by omega)
        have hrew : ∀ q P, applyCliff ⟨C.layers.drop idx, C.finalLocals⟩ (singlePauli q P) =
            applyCliff sufR (C.layers[idx].gates.foldl (fun s t => applyTwoCliff t s)
              (fun r => applySp2 (C.layers[idx].locals r) (singlePauli q P r))) := fun q P => by
          unfold applyCliff sufR; rw [hdrop]; rfl
        simp_rw [hrew]
        calc _ ≤ ρ * ∑ q, F2 (physPauliWt N (applyCliff sufR (singlePauli q (1, 0))))
                (physPauliWt N (applyCliff sufR (singlePauli q (0, 1))))
                (physPauliWt N (applyCliff sufR (singlePauli q (1, 1)))) := hstep
          _ ≤ ρ * ((N : ℝ) * 3 * ρ ^ r) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith); simpa [sufR, hidx1] using hih
          _ = (N : ℝ) * 3 * ρ ^ (r + 1) := by rw [pow_succ]; ring
    have h0 := hpot C.layers.length le_rfl
    have hlow : (K : ℝ) * (d : ℝ) ^ 2 * 3 ≤ ∑ q : Fin (N + a),
        F2 (physPauliWt N (applyCliff C (singlePauli q (1, 0))))
           (physPauliWt N (applyCliff C (singlePauli q (0, 1))))
           (physPauliWt N (applyCliff C (singlePauli q (1, 1)))) := by
      calc (K : ℝ) * (d : ℝ) ^ 2 * 3 = ∑ _j : Fin K, F2 (d : ℝ) (d : ℝ) (d : ℝ) := by simp [F2]; ring
        _ ≤ ∑ j : Fin K, F2 (physPauliWt N (applyCliff C (singlePauli (loc j) (1, 0))))
              (physPauliWt N (applyCliff C (singlePauli (loc j) (0, 1))))
              (physPauliWt N (applyCliff C (singlePauli (loc j) (1, 1)))) :=
            Finset.sum_le_sum fun j _ => by
              dsimp [F2]
              have h1 := pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le (α := ℝ).mpr (hdist j (1, 0) (by decide))) 2
              have h2 := pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le (α := ℝ).mpr (hdist j (0, 1) (by decide))) 2
              have h3 := pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le (α := ℝ).mpr (hdist j (1, 1) (by decide))) 2
              linarith
        _ = ∑ q ∈ Finset.univ.image loc, F2 _ _ _ := by rw [Finset.sum_image (fun _ _ _ _ h => loc.injective h)]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by dsimp [F2]; positivity
    have hsimp : (⟨C.layers.drop (C.layers.length - C.layers.length), C.finalLocals⟩ : CliffCircuit (N + a)) = C := by
      cases C; simp
    rw [hsimp] at h0; linarith
end
end QLDPCDepthHierarchy
end
