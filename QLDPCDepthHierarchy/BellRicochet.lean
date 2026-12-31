module

public import QLDPCDepthHierarchy.Spec
set_option autoImplicit false

/-!
# Exact Phase-Free `Bell-Ricochet` Conjugation Identity

Proves that for any `m`-qubit Clifford unitary `V ∈ U(2^m)` implementing
symplectic linear equivalence `S`, the `4m`-qubit circuit
`Ũ_V = CNOT_{1→2} (U_V ⊗ U_V*) CNOT_{1→2}` with `U_V = B†^{⊗ m} (V* ⊗ V) B^{⊗ m}`
is unitary and satisfies `Ũ_V |x, 0^{2m}⟩ = |S x, 0^{2m}⟩` with exact `+1` phase
and zero ancilla leakage, while `U_S` conjugates `X^x ↦ X^{S x}` and `Z^z ↦ Z^{S⁻ᵀ z}`.
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by revert a; decide
private lemma zmod2_prod_add_self {m : ℕ} (p : (Fin m → ZMod 2) × (Fin m → ZMod 2)) : p + p = 0 :=
  Prod.ext (funext fun i => zmod2_add_self (p.1 i)) (funext fun i => zmod2_add_self (p.2 i))
private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_char_flip (b : ZMod 2) :
    (if b + 1 = 0 then (1 : ℂ) else -1) = -(if b = 0 then (1 : ℂ) else -1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases b with rfl | rfl
  · rw [zero_add, ite_eq_right h10, ite_eq_left rfl]
  · rw [h11, ite_eq_left rfl, ite_eq_right h10, neg_neg]
private lemma zmod2_char_mul (x y : ZMod 2) :
    star (if x = 0 then (1 : ℂ) else -1) * (if y = 0 then (1 : ℂ) else -1) =
      if x + y = 0 then (1 : ℂ) else -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · rw [zero_add, ite_eq_left rfl, star_one, one_mul]
  · rw [zero_add, ite_eq_left rfl, ite_eq_right h10, star_one, one_mul]
  · rw [add_zero, ite_eq_right h10, ite_eq_left rfl, star_neg, star_one, mul_one]
  · rw [h11, ite_eq_right h10, ite_eq_left rfl, star_neg, star_one, neg_mul_neg, one_mul]
private lemma zmod2_char_sq (p : ZMod 2) :
    star (if p = 0 then (1 : ℂ) else -1) * (if p = 0 then (1 : ℂ) else -1) = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases p with rfl | rfl
  · rw [ite_eq_left rfl, star_one, one_mul]
  · rw [ite_eq_right h10, star_neg, star_one, neg_mul_neg, one_mul]

private lemma sum_zmod2_char {m : ℕ} (v : Fin m → ZMod 2) :
    ∑ r : Fin m → ZMod 2, (if dotProduct v r = 0 then (1 : ℂ) else -1) =
      if v = 0 then (2 : ℂ) ^ m else 0 := by
  by_cases hv : v = 0
  · subst hv; simp [Fintype.card_pi, ZMod.card]
  · simp only [hv, ↓reduceIte]
    have hi : ∃ i : Fin m, v i = 1 := by
      by_contra h; push Not at h; apply hv; ext j
      have hj := h j; generalize v j = b at hj ⊢; fin_cases b
      · rfl
      · exact absurd rfl hj
    rcases hi with ⟨i, hvi⟩
    let flip : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
      { toFun := fun r => Function.update r i (r i + 1)
        invFun := fun r => Function.update r i (r i + 1)
        left_inv := fun r => by
          ext j; by_cases hj : j = i
          · subst hj; simp [zmod2_add_one_add_one]
          · simp [hj]
        right_inv := fun r => by
          ext j; by_cases hj : j = i
          · subst hj; simp [zmod2_add_one_add_one]
          · simp [hj] }
    have hneg : ∀ r : Fin m → ZMod 2,
        (if dotProduct v (flip r) = 0 then (1 : ℂ) else -1) =
        -(if dotProduct v r = 0 then (1 : ℂ) else -1) := by
      intro r
      have hd : dotProduct v (flip r) = dotProduct v r + 1 := by
        simp only [dotProduct, flip, Equiv.coe_fn_mk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => v j * r j) (Finset.mem_univ i)]
        have hrest : ∑ x ∈ Finset.univ.erase i, v x * Function.update r i (r i + 1) x =
            ∑ x ∈ Finset.univ.erase i, v x * r x :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hrest, Function.update_self, hvi]; ring
      rw [hd]; exact zmod2_char_flip (dotProduct v r)
    have hs : ∑ r, (if dotProduct v r = 0 then (1 : ℂ) else -1) =
        ∑ r, (if dotProduct v (flip r) = 0 then (1 : ℂ) else -1) := (flip.sum_comp _).symm
    simp_rw [hneg, Finset.sum_neg_distrib] at hs
    linear_combination hs / 2

private lemma star_inv_sqrt2 : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _

private lemma bellLayer_unitary (m : ℕ) :
    bellLayerMat m ∈ Matrix.unitaryGroup _ ℂ := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, this]
  have hpow2 : (((Real.sqrt 2 : ℂ)⁻¹) ^ m) * (((Real.sqrt 2 : ℂ)⁻¹) ^ m) = ((2 : ℂ) ^ m)⁻¹ := by
    rw [← mul_pow, hs2, inv_pow]
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rw [Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellLayerMat, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  have hsum : ∀ (r : Fin m → ZMod 2),
      ∑ s : Fin m → ZMod 2,
        star (if s = r + b1 then ((Real.sqrt 2 : ℂ)⁻¹) ^ m * (if dotProduct a1 r = 0 then 1 else -1) else 0) *
        (if s = r + b2 then ((Real.sqrt 2 : ℂ)⁻¹) ^ m * (if dotProduct a2 r = 0 then 1 else -1) else 0) =
      if b1 = b2 then ((2 : ℂ) ^ m)⁻¹ * (if dotProduct (a1 + a2) r = 0 then 1 else -1) else 0 := by
    intro r; rw [Finset.sum_eq_single (r + b2)]
    · by_cases hb : b1 = b2
      · subst hb; simp only [↓reduceIte, star_mul', star_pow, star_inv_sqrt2]
        have hch := zmod2_char_mul (dotProduct a1 r) (dotProduct a2 r)
        rw [← add_dotProduct] at hch
        calc (((Real.sqrt 2 : ℂ)⁻¹) ^ m * star (if dotProduct a1 r = 0 then (1 : ℂ) else -1)) *
              (((Real.sqrt 2 : ℂ)⁻¹) ^ m * (if dotProduct a2 r = 0 then (1 : ℂ) else -1))
            = ((((Real.sqrt 2 : ℂ)⁻¹) ^ m) * (((Real.sqrt 2 : ℂ)⁻¹) ^ m)) *
              (star (if dotProduct a1 r = 0 then (1 : ℂ) else -1) * (if dotProduct a2 r = 0 then (1 : ℂ) else -1)) := by ring
          _ = ((2 : ℂ) ^ m)⁻¹ * (if dotProduct (a1 + a2) r = 0 then (1 : ℂ) else -1) := by rw [hpow2, hch]
      · have hne : r + b2 ≠ r + b1 := fun h => hb (add_left_cancel h).symm
        simp [hb, hne]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum]
  by_cases hb : b1 = b2
  · subst hb; simp only [↓reduceIte, and_true, ← Finset.mul_sum, sum_zmod2_char]
    by_cases ha : a1 = a2
    · subst ha
      have h0 : a1 + a1 = 0 := funext fun i => zmod2_add_self (a1 i)
      simp [h0]
    · have hnz : a1 + a2 ≠ 0 := fun h => ha (funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i))
      simp [ha, hnz]
  · simp [hb]

private lemma xzPauli_unitary (m : ℕ) (a b : Fin m → ZMod 2) :
    xzPauliMat m a b ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, xzPauliMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x + b)]
  · by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; exact zmod2_char_sq (dotProduct a x)
    · have hne : x + b ≠ y + b := fun h => hxy (add_right_cancel h)
      simp [hxy, hne]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma ricochetU_mul_basis {m : ℕ} (V : Matrix.unitaryGroup (Fin m → ZMod 2) ℂ)
    (S : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
    (α : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) → ℂ)
    (hCl : ∀ a b, V.1 * xzPauliMat m a b * V.1ᴴ = α (a, b) • xzPauliMat m (S (a, b)).1 (S (a, b)).2)
    (a b : Fin m → ZMod 2) :
    ricochetU m V.1 *ᵥ (fun q => if q = (a, b) then 1 else 0) =
      α (a, b) • (fun q => if q = S (a, b) then 1 else 0) := by
  let MV : Matrix ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ℂ :=
    Matrix.of fun p q => conjMat V.1 p.1 q.1 * V.1 p.2 q.2
  have hMV_B : ∀ r s : Fin m → ZMod 2,
      (MV * bellLayerMat m) (r, s) (a, b) = α (a, b) * bellLayerMat m (r, s) (S (a, b)) := by
    intro r s
    simp only [MV, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, bellLayerMat, conjMat,
      Matrix.map_apply]
    have hinner : ∀ u : Fin m → ZMod 2,
        ∑ v : Fin m → ZMod 2,
          star (V.1 r u) * V.1 s v *
            (if v = u + b then ((Real.sqrt 2 : ℂ)⁻¹) ^ m * (if dotProduct a u = 0 then 1 else -1) else 0) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ m * ((V.1 * xzPauliMat m a b) s u * V.1ᴴ u r) := by
      intro u; rw [Finset.sum_eq_single (u + b)]
      · simp only [↓reduceIte, Matrix.mul_apply, xzPauliMat, Matrix.of_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single (u + b)]
        · simp only [↓reduceIte]; ring
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    change ((Real.sqrt 2 : ℂ)⁻¹) ^ m * ((V.1 * xzPauliMat m a b * V.1ᴴ) s r) = _
    rw [hCl a b, Matrix.smul_apply, smul_eq_mul, xzPauliMat, Matrix.of_apply]
    by_cases hs : s = r + (S (a, b)).2
    · simp only [hs, ↓reduceIte]; ring
    · simp [hs]
  have hBunit : (bellLayerMat m)ᴴ * bellLayerMat m = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (bellLayer_unitary m)
    rwa [Matrix.star_eq_conjTranspose] at this
  have hric_eq : ricochetU m V.1 = (bellLayerMat m)ᴴ * (MV * bellLayerMat m) := by
    unfold ricochetU; rw [Matrix.mul_assoc]
  ext p
  rw [hric_eq]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (a, b)]
  · simp only [↓reduceIte, mul_one]
    have hmul_p : ((bellLayerMat m)ᴴ * (MV * bellLayerMat m)) p (a, b) =
        ∑ x : (Fin m → ZMod 2) × (Fin m → ZMod 2), (bellLayerMat m)ᴴ p x * (MV * bellLayerMat m) x (a, b) :=
      Matrix.mul_apply
    rw [hmul_p]
    have hrow : ∑ x : (Fin m → ZMod 2) × (Fin m → ZMod 2), (bellLayerMat m)ᴴ p x * (MV * bellLayerMat m) x (a, b) =
        α (a, b) * ((bellLayerMat m)ᴴ * bellLayerMat m) p (S (a, b)) := by
      rw [Matrix.mul_apply, Finset.mul_sum]; congr 1; ext x
      rcases x with ⟨r, s⟩; rw [hMV_B r s]; ring
    rw [hrow, hBunit, Matrix.one_apply]
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma conj_matrix_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j; simp [conjMat, Matrix.mul_apply]

private lemma tensor_unitary {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ)
    (hA : A ∈ Matrix.unitaryGroup ι₁ ℂ) (hB : B ∈ Matrix.unitaryGroup ι₂ ℂ) :
    Matrix.of (fun (p q : ι₁ × ι₂) => A p.1 q.1 * B p.2 q.2) ∈ Matrix.unitaryGroup (ι₁ × ι₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA hB ⊢
  rw [Matrix.star_eq_conjTranspose] at hA hB ⊢
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    star_mul', Matrix.one_apply, Prod.mk.injEq]
  calc ∑ x : ι₁, ∑ y : ι₂, (star (A x a1) * star (B y b1)) * (A x a2 * B y b2)
      = (∑ x : ι₁, star (A x a1) * A x a2) * (∑ y : ι₂, star (B y b1) * B y b2) := by
        rw [Finset.sum_mul]; congr 1; ext x; rw [Finset.mul_sum]; congr 1; ext y; ring
    _ = (Aᴴ * A) a1 a2 * (Bᴴ * B) b1 b2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = if a1 = a2 ∧ b1 = b2 then 1 else 0 := by
        rw [hA, hB]; by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb, Matrix.one_apply]

private lemma conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) : conjMat A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  rw [Matrix.star_eq_conjTranspose] at hA ⊢
  have hcm : (conjMat A)ᴴ * conjMat A = conjMat (Aᴴ * A) := by
    rw [conj_matrix_mul]
    congr 1
  rw [hcm, hA]; ext i j; simp [conjMat, Matrix.one_apply]

private lemma cnot12_unitary (m : ℕ) : cnot12Mat m ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨x1, y1⟩ ⟨x2, y2⟩
  rw [Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnot12Mat, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (x1, x1 + y1)]
  · have hid1 : x1 + (x1 + y1) = y1 := by rw [← add_assoc, zmod2_prod_add_self, zero_add]
    by_cases h1 : x1 = x2
    · subst h1
      by_cases h2 : y1 = y2
      · subst h2; rw [hid1]; simp
      · rw [hid1]; simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  · intro q _ hq
    have hnot : ¬ (x1 = q.1 ∧ y1 = q.1 + q.2) := by
      rintro ⟨hx, hy⟩; apply hq; refine Prod.ext hx.symm ?_
      have : q.1 + (q.1 + q.2) = q.2 := by rw [← add_assoc, zmod2_prod_add_self, zero_add]
      rw [hx, hy, this]
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Phase-Free `Bell-Ricochet` Conjugation Identity and Symplectic CSS Action**. -/
theorem bell_ricochet_phase_free_proved {m : ℕ} (V : Matrix.unitaryGroup (Fin m → ZMod 2) ℂ)
    (S : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
    (α : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) → ℂ)
    (hCl : ∀ a b, V.1 * xzPauliMat m a b * V.1ᴴ = α (a, b) • xzPauliMat m (S (a, b)).1 (S (a, b)).2) :
    bellRicochetMat m V.1 ∈ Matrix.unitaryGroup _ ℂ ∧
    (∀ x, bellRicochetMat m V.1 *ᵥ (fun q => if q = (x, 0) then 1 else 0) =
      fun q => if q = (S x, 0) then 1 else 0) ∧
    (∀ {n : ℕ} (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (x z z' : Fin n → ZMod 2),
      let U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := Matrix.of fun u v => if u = L v then 1 else 0
      U * pauliXVec n x * Uᴴ = pauliXVec n (L x) ∧
      ((∀ v, dotProduct z' (L v) = dotProduct z v) → U * pauliZVec n z * Uᴴ = pauliZVec n z')) := by
  have hB := bellLayer_unitary m
  have hBd : (bellLayerMat m)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have := Matrix.mem_unitaryGroup_iff'.mp hB
    rwa [Matrix.star_eq_conjTranspose] at this
  have hMV := tensor_unitary (conjMat V.1) V.1 (conj_unitary V.1 V.2) V.2
  have hR : ricochetU m V.1 ∈ Matrix.unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hBd hMV) hB
  have hT := tensor_unitary (ricochetU m V.1) (conjMat (ricochetU m V.1)) hR (conj_unitary _ hR)
  have hCN := cnot12_unitary m
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hCN hT) hCN, ?_, ?_⟩
  · intro x
    have hα_unit : α x * star (α x) = 1 := by
      have hu : α x • xzPauliMat m (S x).1 (S x).2 ∈ Matrix.unitaryGroup _ ℂ := by
        rw [← hCl x.1 x.2]
        have hVd : V.1ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          have := Matrix.mem_unitaryGroup_iff'.mp V.2
          rwa [Matrix.star_eq_conjTranspose] at this
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ V.2 (xzPauli_unitary m x.1 x.2)) hVd
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hu) 0) 0
      have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (xzPauli_unitary m (S x).1 (S x).2)) 0) 0
      rw [Matrix.star_eq_conjTranspose] at h1 h2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul', Matrix.one_apply, ↓reduceIte] at h1 h2
      have hfact : ∑ y, (star (α x) * star (xzPauliMat m (S x).1 (S x).2 y 0)) *
            (α x * xzPauliMat m (S x).1 (S x).2 y 0) =
          (α x * star (α x)) * ∑ y, star (xzPauliMat m (S x).1 (S x).2 y 0) *
            xzPauliMat m (S x).1 (S x).2 y 0 := by
        rw [Finset.mul_sum]; congr 1; ext y; ring
      rw [hfact, h2, mul_one] at h1; exact h1
    have hc1 : cnot12Mat m *ᵥ (fun q => if q = (x, 0) then (1 : ℂ) else 0) =
        fun q => if q = (x, x) then 1 else 0 := by
      ext ⟨u, v⟩; simp only [Matrix.mulVec, dotProduct, cnot12Mat, Matrix.of_apply]
      rw [Finset.sum_eq_single (x, 0)]
      · simp only [↓reduceIte, mul_one, Prod.mk.injEq]
        by_cases h : u = x
        · subst h; by_cases hv : v = u
          · subst hv; simp [zmod2_prod_add_self]
          · have hne : u + v ≠ 0 := fun h0 => hv (by
              have := congrArg (u + ·) h0
              rw [← add_assoc, zmod2_prod_add_self, zero_add, add_zero] at this
              exact this)
            simp [hv, Ne.symm hne]
        · simp [h, Ne.symm h]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU := ricochetU_mul_basis V S α hCl x.1 x.2
    have hUc : conjMat (ricochetU m V.1) *ᵥ (fun q => if q = x then (1 : ℂ) else 0) =
        star (α x) • (fun q => if q = S x then (1 : ℂ) else 0) := by
      ext q; have h := congrArg star (congrFun hU q)
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply, smul_eq_mul,
        conjMat, Matrix.map_apply] at h ⊢
      have heq : ∀ r, star (if r = x then (1 : ℂ) else 0) = if r = x then 1 else 0 := by
        intro r; split_ifs <;> simp
      have heq2 : star (if q = S x then (1 : ℂ) else 0) = if q = S x then 1 else 0 := by
        split_ifs <;> simp
      simp_rw [heq, heq2] at h
      simpa only [mul_comm] using h
    have ht_step : Matrix.of (fun p q => ricochetU m V.1 p.1 q.1 * conjMat (ricochetU m V.1) p.2 q.2) *ᵥ
        (fun q => if q = (x, x) then (1 : ℂ) else 0) =
        fun q => if q = (S x, S x) then 1 else 0 := by
      ext ⟨u, v⟩; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single (x, x)]
      · simp only [↓reduceIte, mul_one]
        have hu := congrFun hU u; have hv := congrFun hUc v
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu hv
        rw [Finset.sum_eq_single x (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ _) h)] at hu
        rw [Finset.sum_eq_single x (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ _) h)] at hv
        simp only [↓reduceIte, mul_one] at hu hv
        rw [hu, hv]
        by_cases h1 : u = S x <;> by_cases h2 : v = S x
        · simp only [h1, h2, ↓reduceIte, mul_one]; simpa [Complex.star_def] using hα_unit
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc2 : cnot12Mat m *ᵥ (fun q => if q = (S x, S x) then (1 : ℂ) else 0) =
        fun q => if q = (S x, 0) then 1 else 0 := by
      ext ⟨u, v⟩; simp only [Matrix.mulVec, dotProduct, cnot12Mat, Matrix.of_apply]
      rw [Finset.sum_eq_single (S x, S x)]
      · simp only [↓reduceIte, mul_one, Prod.mk.injEq]
        by_cases h : u = S x
        · subst h
          by_cases hv0 : v = 0
          · subst hv0; simp
          · have hne : S x + v ≠ S x := fun he => hv0 (by
              have := congrArg (S x + ·) he
              rw [← add_assoc, zmod2_prod_add_self, zero_add] at this
              exact this)
            simp [hv0, Ne.symm hne]
        · simp [h, Ne.symm h]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold bellRicochetMat
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc1, ht_step, hc2]
  · intro n L x z z' U
    constructor
    · ext u v
      have hmul1 : (U * pauliXVec n x * Uᴴ) u v =
          ∑ b, (∑ a, (if u = L a then (1 : ℂ) else 0) * (if a = b + x then 1 else 0)) *
            star (if v = L b then (1 : ℂ) else 0) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      rw [hmul1]
      change _ = if u = v + L x then 1 else 0
      rw [Finset.sum_eq_single (L.symm v)]
      · rw [Finset.sum_eq_single (L.symm v + x)]
        · have h1 : L (L.symm v) = v := L.apply_symm_apply v
          have h2 : u = L (L.symm v + x) ↔ u = v + L x := by rw [map_add, h1]
          rw [h1, ite_eq_left rfl, ite_eq_left rfl, star_one, mul_one, mul_one, if_congr h2 rfl rfl]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        have : v ≠ L b := fun h => hb (by rw [h, L.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro hdual
      ext u v
      have hmul2 : (U * pauliZVec n z * Uᴴ) u v =
          ∑ b, (∑ a, (if u = L a then (1 : ℂ) else 0) *
              (if a = b then (if dotProduct z a = 0 then (1 : ℂ) else -1) else 0)) *
            star (if v = L b then (1 : ℂ) else 0) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      rw [hmul2]
      change _ = if u = v then (if dotProduct z' u = 0 then 1 else -1) else 0
      rw [Finset.sum_eq_single (L.symm v)]
      · rw [Finset.sum_eq_single (L.symm v)]
        · have h1 : L (L.symm v) = v := L.apply_symm_apply v
          have h2 : dotProduct z (L.symm v) = dotProduct z' v := by
            rw [← hdual (L.symm v), h1]
          rw [h1, ite_eq_left rfl, ite_eq_left rfl, star_one, mul_one, h2]
          by_cases huv : u = v
          · subst huv; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          · rw [ite_eq_right huv, ite_eq_right huv, zero_mul]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        have : v ≠ L b := fun h => hb (by rw [h, L.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
end
end QLDPCDepthHierarchy
end
