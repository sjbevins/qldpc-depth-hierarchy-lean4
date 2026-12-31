module

public import QLDPCDepthHierarchy.Spec
set_option autoImplicit false

/-!
# Symplectic `Sp₄(𝔽₂)` Weight-1 Forcing and Exact `72 + 72 + 288 + 288 = 720` Partition

Proves the 4-line Weight-1 Forcing Lemma, the exact triple-pair normal form for
every `g ∈ Sp₄(𝔽₂)` (zero BFS, zero 720-element `decide`), and the exact
bijection `Sp₄(𝔽₂) ≃ Class0Param ⊕ EntParam` yielding `72 + 72 + 288 + 288 = 720`.
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

/-- Single-qubit symplectic inner product on `Pauli1`. -/
def symp1 (p q : Pauli1) : ZMod 2 := p.1 * q.2 + p.2 * q.1

private lemma symp1_zero_left (a : Pauli1) : symp1 (0, 0) a = 0 := by simp [symp1]
private lemma symp1_zero_right (a : Pauli1) : symp1 a (0, 0) = 0 := by simp [symp1]

/-- Two-qubit symplectic inner product on `Pauli1 × Pauli1`. -/
def symp2 (u v : Pauli1 × Pauli1) : ZMod 2 := symp1 u.1 v.1 + symp1 u.2 v.2

lemma symp2_eq_omega4 (u v : Fin 4 → ZMod 2) :
    dotProduct u (omega4.mulVec v) = symp2 (unpackP2 u) (unpackP2 v) := by
  simp [dotProduct, Matrix.mulVec, omega4, Fin.sum_univ_four, symp2, symp1, unpackP2]
  ring

lemma sp4_preserves_symp2 (g : Sp4) (u v : Fin 4 → ZMod 2) :
    symp2 (unpackP2 (g.1.mulVec u)) (unpackP2 (g.1.mulVec v)) = symp2 (unpackP2 u) (unpackP2 v) := by
  rw [← symp2_eq_omega4, ← symp2_eq_omega4]
  calc dotProduct (g.1.mulVec u) (omega4.mulVec (g.1.mulVec v))
      = dotProduct (vecMul u g.1.transpose) (omega4.mulVec (g.1.mulVec v)) := by
        rw [vecMul_transpose]
    _ = dotProduct u ((g.1.transpose * omega4 * g.1).mulVec v) := by
        rw [← dotProduct_mulVec]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u (omega4.mulVec v) := by rw [g.2]

lemma sp4_injective (g : Sp4) : Function.Injective (fun v => g.1.mulVec v) := by
  intro u v huv
  by_contra hne
  have hnz : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ w : Fin 4 → ZMod 2, symp2 (unpackP2 (u - v)) (unpackP2 w) ≠ 0 := by
    have hi : ∃ i : Fin 4, (u - v) i ≠ 0 := by
      by_contra h; push Not at h; exact hnz (funext h)
    rcases hi with ⟨i, hi⟩
    fin_cases i
    · exact ⟨![0, 1, 0, 0], by simpa [symp2, symp1, unpackP2] using hi⟩
    · exact ⟨![1, 0, 0, 0], by simpa [symp2, symp1, unpackP2] using hi⟩
    · exact ⟨![0, 0, 0, 1], by simpa [symp2, symp1, unpackP2] using hi⟩
    · exact ⟨![0, 0, 1, 0], by simpa [symp2, symp1, unpackP2] using hi⟩
  rcases hex with ⟨w, hw⟩
  apply hw
  rw [← sp4_preserves_symp2 g, Matrix.mulVec_sub, show g.1.mulVec u = g.1.mulVec v from huv, sub_self]
  simp [symp2, symp1, unpackP2]

lemma sp4_map_ne_zero (g : Sp4) {v : Fin 4 → ZMod 2} (hv : v ≠ 0) : g.1.mulVec v ≠ 0 := by
  intro h; exact hv (sp4_injective g (by simpa [Matrix.mulVec_zero] using h))

/-- **Weight-1 Forcing**: two anticommuting weight-2 Paulis share one component,
    so their sum has Pauli weight 1. -/
lemma wt1_forcing (u v : Pauli1 × Pauli1)
    (hu : pauli2Wt u = 2) (hv : pauli2Wt v = 2) (hanti : symp2 u v = 1) :
    pauli2Wt (u.1 + v.1, u.2 + v.2) = 1 := by
  rcases u with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩; rcases v with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
  have h : ∀ (a1 a2 b1 b2 c1 c2 d1 d2 : ZMod 2),
      pauli2Wt ((a1, a2), (b1, b2)) = 2 → pauli2Wt ((c1, c2), (d1, d2)) = 2 →
      symp2 ((a1, a2), (b1, b2)) ((c1, c2), (d1, d2)) = 1 →
      pauli2Wt ((a1, a2) + (c1, c2), (b1, b2) + (d1, d2)) = 1 := by decide
  exact h a1 a2 b1 b2 c1 c2 d1 d2 hu hv hanti

/-- Nonzero single-qubit Paulis `{X, Z, Y}`. -/
def pauliOfFin3 : Fin 3 → Pauli1
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1)

lemma pauliOfFin3_ne_zero (k : Fin 3) : pauliOfFin3 k ≠ (0, 0) := by
  fin_cases k <;> decide

lemma pauliOfFin3_inj : Function.Injective pauliOfFin3 := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

lemma pauliOfFin3_surj {p : Pauli1} (hp : p ≠ (0, 0)) : ∃ k : Fin 3, pauliOfFin3 k = p := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b
  · exact absurd rfl hp
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

lemma basisP2_symp_same (i : Fin 2) {k l : Fin 3} (hne : k ≠ l) :
    symp2 (unpackP2 (basisP2 i k)) (unpackP2 (basisP2 i l)) = 1 := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp_all [basisP2, packP2, unpackP2, symp2, symp1]

lemma basisP2_symp_diff (k l : Fin 3) :
    symp2 (unpackP2 (basisP2 0 k)) (unpackP2 (basisP2 1 l)) = 0 := by
  fin_cases k <;> fin_cases l <;> decide

lemma basisP2_sum (i : Fin 2) {k l m : Fin 3} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    basisP2 i k + basisP2 i l = basisP2 i m := by
  ext j; fin_cases i <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases j <;>
    simp_all [basisP2, packP2] <;> decide

lemma unpackP2_add (u v : Fin 4 → ZMod 2) :
    unpackP2 (u + v) = ((unpackP2 u).1 + (unpackP2 v).1, (unpackP2 u).2 + (unpackP2 v).2) := rfl

lemma wt_eq_one_iff (p : Pauli1 × Pauli1) :
    pauli2Wt p = 1 ↔ (p.1 ≠ (0, 0) ∧ p.2 = (0, 0)) ∨ (p.1 = (0, 0) ∧ p.2 ≠ (0, 0)) := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

lemma wt_eq_two_iff (p : Pauli1 × Pauli1) :
    pauli2Wt p = 2 ↔ p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

lemma wt_ne_zero_of_ne_zero {v : Fin 4 → ZMod 2} (hv : v ≠ 0) : pauli2Wt (unpackP2 v) ≠ 0 := by
  intro h; apply hv; ext i
  have : unpackP2 v = ((0, 0), (0, 0)) := by
    rcases hp : unpackP2 v with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rw [hp] at h; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [pauli2Wt]
  fin_cases i
  · exact congrArg (·.1.1) this
  · exact congrArg (·.1.2) this
  · exact congrArg (·.2.1) this
  · exact congrArg (·.2.2) this

lemma wt_le_two (p : Pauli1 × Pauli1) : pauli2Wt p ≤ 2 := by
  unfold pauli2Wt; split_ifs <;> omega

lemma basisP2_ne_zero (i : Fin 2) (k : Fin 3) : basisP2 i k ≠ 0 := by
  intro h; have := congrFun h (if i = 0 then 0 else 2)
  fin_cases i <;> fin_cases k <;> simp_all [basisP2, packP2]

/-- Normal form for every `g ∈ Sp₄(𝔽₂)` (`Class 0` local/SWAP vs `Entangling`). -/
inductive Sp4NormalForm (g : Sp4) : Prop where
  | class0 (sw : Bool) (e0 e1 : Equiv.Perm (Fin 3))
      (h0 : ∀ k : Fin 3, unpackP2 (g.1.mulVec (basisP2 0 k)) =
        if sw then ((0, 0), pauliOfFin3 (e0 k)) else (pauliOfFin3 (e0 k), (0, 0)))
      (h1 : ∀ k : Fin 3, unpackP2 (g.1.mulVec (basisP2 1 k)) =
        if sw then (pauliOfFin3 (e1 k), (0, 0)) else ((0, 0), pauliOfFin3 (e1 k)))
  | entangling (sw : Bool) (p0 q0 r0 p1 q1 r1 : Fin 3)
      (a0 b0 c0 a1 b1 c1 : Pauli1)
      (h0d : p0 ≠ q0 ∧ p0 ≠ r0 ∧ q0 ≠ r0)
      (h1d : p1 ≠ q1 ∧ p1 ≠ r1 ∧ q1 ≠ r1)
      (ha0d : a0 ≠ (0, 0) ∧ b0 ≠ (0, 0) ∧ c0 ≠ (0, 0) ∧ a0 ≠ b0 ∧ a0 ≠ c0 ∧ b0 ≠ c0)
      (ha1d : a1 ≠ (0, 0) ∧ b1 ≠ (0, 0) ∧ c1 ≠ (0, 0) ∧ a1 ≠ b1 ∧ a1 ≠ c1 ∧ b1 ≠ c1)
      (hp0 : unpackP2 (g.1.mulVec (basisP2 0 p0)) = if sw then ((0, 0), a0) else (a0, (0, 0)))
      (hq0 : unpackP2 (g.1.mulVec (basisP2 0 q0)) = if sw then (a1, b0) else (b0, a1))
      (hr0 : unpackP2 (g.1.mulVec (basisP2 0 r0)) = if sw then (a1, c0) else (c0, a1))
      (hp1 : unpackP2 (g.1.mulVec (basisP2 1 p1)) = if sw then (a1, (0, 0)) else ((0, 0), a1))
      (hq1 : unpackP2 (g.1.mulVec (basisP2 1 q1)) = if sw then (b1, a0) else (a0, b1))
      (hr1 : unpackP2 (g.1.mulVec (basisP2 1 r1)) = if sw then (c1, a0) else (a0, c1))

private def otherTwo (p : Fin 3) : Fin 3 × Fin 3 :=
  match p with | 0 => (1, 2) | 1 => (0, 2) | 2 => (0, 1)

private lemma otherTwo_distinct (p : Fin 3) :
    p ≠ (otherTwo p).1 ∧ p ≠ (otherTwo p).2 ∧ (otherTwo p).1 ≠ (otherTwo p).2 := by
  fin_cases p <;> decide

private lemma pauli_other_two (a : Pauli1) (ha : a ≠ (0, 0)) :
    ∃ b c : Pauli1, b ≠ (0, 0) ∧ c ≠ (0, 0) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ x : Pauli1, symp1 a x = 1 → x = b ∨ x = c) ∧
      (∀ x : Pauli1, symp1 a x = 0 → x = (0, 0) ∨ x = a) := by
  rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2
  · exact absurd rfl ha
  · exact ⟨(1, 0), (1, 1), by decide, by decide, by decide, by decide, by decide,
      fun ⟨x, y⟩ => by fin_cases x <;> fin_cases y <;> decide,
      fun ⟨x, y⟩ => by fin_cases x <;> fin_cases y <;> decide⟩
  · exact ⟨(0, 1), (1, 1), by decide, by decide, by decide, by decide, by decide,
      fun ⟨x, y⟩ => by fin_cases x <;> fin_cases y <;> decide,
      fun ⟨x, y⟩ => by fin_cases x <;> fin_cases y <;> decide⟩
  · exact ⟨(1, 0), (0, 1), by decide, by decide, by decide, by decide, by decide,
      fun ⟨x, y⟩ => by fin_cases x <;> fin_cases y <;> decide,
      fun ⟨x, y⟩ => by fin_cases x <;> fin_cases y <;> decide⟩

lemma sp4_normal_form (g : Sp4) : Sp4NormalForm g := by
  let img i k := unpackP2 (g.1.mulVec (basisP2 i k))
  have hwt_pos : ∀ i k, pauli2Wt (img i k) = 1 ∨ pauli2Wt (img i k) = 2 := by
    intro i k
    have h0 : pauli2Wt (img i k) ≠ 0 := wt_ne_zero_of_ne_zero (sp4_map_ne_zero g (basisP2_ne_zero i k))
    have h2 : pauli2Wt (img i k) ≤ 2 := wt_le_two (img i k)
    omega
  have hex_wt1 : ∀ i : Fin 2, ∃ k : Fin 3, pauli2Wt (img i k) = 1 := by
    intro i
    by_cases h0 : pauli2Wt (img i 0) = 1
    · exact ⟨0, h0⟩
    · by_cases h1 : pauli2Wt (img i 1) = 1
      · exact ⟨1, h1⟩
      · have hw0 : pauli2Wt (img i 0) = 2 := (hwt_pos i 0).resolve_left h0
        have hw1 : pauli2Wt (img i 1) = 2 := (hwt_pos i 1).resolve_left h1
        have hanti : symp2 (img i 0) (img i 1) = 1 := by
          rw [sp4_preserves_symp2 g]; exact basisP2_symp_same i (k := 0) (l := 1) (by decide)
        have hsum : img i 2 = ((img i 0).1 + (img i 1).1, (img i 0).2 + (img i 1).2) := by
          dsimp only [img]
          rw [← unpackP2_add, ← Matrix.mulVec_add, basisP2_sum i (k := 0) (l := 1) (m := 2) (by decide) (by decide) (by decide)]
        exact ⟨2, hsum ▸ wt1_forcing _ _ hw0 hw1 hanti⟩
  rcases hex_wt1 0 with ⟨p0, hp0w⟩
  rcases hex_wt1 1 with ⟨p1, hp1w⟩
  have hdiff_slot : ∀ p q : Pauli1 × Pauli1, pauli2Wt p = 1 → pauli2Wt q = 1 →
      symp2 p q = 0 → p ≠ q →
      (p.1 ≠ (0, 0) ∧ p.2 = (0, 0) ∧ q.1 = (0, 0) ∧ q.2 ≠ (0, 0)) ∨
      (p.1 = (0, 0) ∧ p.2 ≠ (0, 0) ∧ q.1 ≠ (0, 0) ∧ q.2 = (0, 0)) := by
    intro p q hp hq hc hne
    have hsym1_eq : ∀ u v : Pauli1, u ≠ (0, 0) → v ≠ (0, 0) → symp1 u v = 0 → u = v := by decide
    rcases (wt_eq_one_iff p).mp hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
    rcases (wt_eq_one_iff q).mp hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exfalso; rw [show p = (p.1, (0, 0)) from Prod.ext rfl hp2,
                   show q = (q.1, (0, 0)) from Prod.ext rfl hq2] at hc hne
      have hs : symp1 p.1 q.1 = 0 := by simpa [symp2, symp1] using hc
      exact hne (Prod.ext (hsym1_eq p.1 q.1 hp1 hq1 hs) rfl)
    · exact Or.inl ⟨hp1, hp2, hq1, hq2⟩
    · exact Or.inr ⟨hp1, hp2, hq1, hq2⟩
    · exfalso; rw [show p = ((0, 0), p.2) from Prod.ext hp1 rfl,
                   show q = ((0, 0), q.2) from Prod.ext hq1 rfl] at hc hne
      have hs : symp1 p.2 q.2 = 0 := by simpa [symp2, symp1] using hc
      exact hne (Prod.ext rfl (hsym1_eq p.2 q.2 hp2 hq2 hs))
  have hne_01 : img 0 p0 ≠ img 1 p1 := by
    intro h
    have hv : g.1.mulVec (basisP2 0 p0) = g.1.mulVec (basisP2 1 p1) := by
      ext j; fin_cases j
      · exact congrArg (·.1.1) h
      · exact congrArg (·.1.2) h
      · exact congrArg (·.2.1) h
      · exact congrArg (·.2.2) h
    have hb := sp4_injective g hv
    have h0 := congrFun hb 0; have h1 := congrFun hb 1
    fin_cases p0 <;> simp_all [basisP2, packP2]
  have hcomm_01 : symp2 (img 0 p0) (img 1 p1) = 0 := by
    rw [sp4_preserves_symp2 g]; exact basisP2_symp_diff p0 p1
  have hq_pair := hdiff_slot (img 0 p0) (img 1 p1) hp0w hp1w hcomm_01 hne_01
  set q0 := (otherTwo p0).1; set r0 := (otherTwo p0).2
  set q1 := (otherTwo p1).1; set r1 := (otherTwo p1).2
  have h0d := otherTwo_distinct p0; have h1d := otherTwo_distinct p1
  have h_helper : ∀ (sw : Bool) (a0 a1 : Pauli1), a0 ≠ (0, 0) → a1 ≠ (0, 0) →
      img 0 p0 = (if sw then ((0, 0), a0) else (a0, (0, 0))) →
      img 1 p1 = (if sw then (a1, (0, 0)) else ((0, 0), a1)) →
      Sp4NormalForm g := by
    intro sw a0 a1 ha0 ha1 hp0eq hp1eq
    have hanti_0 : ∀ k, k ≠ p0 → symp2 (img 0 p0) (img 0 k) = 1 := fun k hk => by
      rw [sp4_preserves_symp2 g]; exact basisP2_symp_same 0 hk.symm
    have hanti_1 : ∀ k, k ≠ p1 → symp2 (img 1 p1) (img 1 k) = 1 := fun k hk => by
      rw [sp4_preserves_symp2 g]; exact basisP2_symp_same 1 hk.symm
    have hcomm_0k : ∀ k, symp2 (img 1 p1) (img 0 k) = 0 := fun k => by
      rw [sp4_preserves_symp2 g]
      have h : symp2 (unpackP2 (basisP2 0 k)) (unpackP2 (basisP2 1 p1)) = 0 := basisP2_symp_diff k p1
      generalize unpackP2 (basisP2 0 k) = u, unpackP2 (basisP2 1 p1) = v at h ⊢
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      simp only [symp2, symp1] at h ⊢
      calc v1.1 * u1.2 + v1.2 * u1.1 + (v2.1 * u2.2 + v2.2 * u2.1)
          = u1.1 * v1.2 + u1.2 * v1.1 + (u2.1 * v2.2 + u2.2 * v2.1) := by ring
        _ = 0 := h
    have hcomm_1k : ∀ k, symp2 (img 0 p0) (img 1 k) = 0 := fun k => by
      rw [sp4_preserves_symp2 g]; exact basisP2_symp_diff p0 k
    rcases pauli_other_two a0 ha0 with ⟨b0, c0, hb0, hc0, hab0, hac0, hbc0, ha0_anti, ha0_comm⟩
    rcases pauli_other_two a1 ha1 with ⟨b1, c1, hb1, hc1, hab1, hac1, hbc1, ha1_anti, ha1_comm⟩
    have hq0_slot : ∀ (k : Fin 3), k ≠ p0 →
        (if sw then (img 0 k).1 else (img 0 k).2) ∈ ({(0, 0), a1} : Set Pauli1) ∧
        (if sw then (img 0 k).2 else (img 0 k).1) ∈ ({b0, c0} : Set Pauli1) := by
      intro k hk
      have hc := hcomm_0k k; have ha := hanti_0 k hk
      rw [hp1eq] at hc; rw [hp0eq] at ha
      cases sw
      · simp only [Bool.false_eq_true, ↓reduceIte, symp2, symp1] at hc ha ⊢
        simp only [zero_mul, add_zero, zero_add] at hc ha
        exact ⟨ha1_comm _ hc, ha0_anti _ ha⟩
      · simp only [↓reduceIte, symp2, symp1] at hc ha ⊢
        simp only [zero_mul, add_zero, zero_add] at hc ha
        exact ⟨ha1_comm _ hc, ha0_anti _ ha⟩
    have hq1_slot : ∀ (k : Fin 3), k ≠ p1 →
        (if sw then (img 1 k).2 else (img 1 k).1) ∈ ({(0, 0), a0} : Set Pauli1) ∧
        (if sw then (img 1 k).1 else (img 1 k).2) ∈ ({b1, c1} : Set Pauli1) := by
      intro k hk
      have hc := hcomm_1k k; have ha := hanti_1 k hk
      rw [hp0eq] at hc; rw [hp1eq] at ha
      cases sw
      · simp only [Bool.false_eq_true, ↓reduceIte, symp2, symp1] at hc ha ⊢
        simp only [zero_mul, add_zero, zero_add] at hc ha
        exact ⟨ha0_comm _ hc, ha1_anti _ ha⟩
      · simp only [↓reduceIte, symp2, symp1] at hc ha ⊢
        simp only [zero_mul, add_zero, zero_add] at hc ha
        exact ⟨ha0_comm _ hc, ha1_anti _ ha⟩
    -- Check whether img 0 q0 has weight 1 (Class 0) or weight 2 (Entangling)
    have h0_sum : img 0 r0 = ((img 0 p0).1 + (img 0 q0).1, (img 0 p0).2 + (img 0 q0).2) := by
      dsimp only [img]; rw [← unpackP2_add, ← Matrix.mulVec_add, basisP2_sum 0 h0d.1 h0d.2.1 h0d.2.2]
    have h1_sum : img 1 r1 = ((img 1 p1).1 + (img 1 q1).1, (img 1 p1).2 + (img 1 q1).2) := by
      dsimp only [img]; rw [← unpackP2_add, ← Matrix.mulVec_add, basisP2_sum 1 h1d.1 h1d.2.1 h1d.2.2]
    rcases (hq0_slot q0 h0d.1.symm).1 with h0z | h0a
    · -- Qubit 0 images are all weight 1 -> by commutativity, qubit 1 images are all weight 1 -> Class 0!
      have h0_all : ∀ k : Fin 3, (if sw then (img 0 k).1 else (img 0 k).2) = (0, 0) ∧
          (if sw then (img 0 k).2 else (img 0 k).1) ≠ (0, 0) := by
        have hsum_z : (if sw then (img 0 r0).1 else (img 0 r0).2) = (0, 0) := by
          cases sw
          · simp only [Bool.false_eq_true, ↓reduceIte] at h0z hp0eq ⊢
            rw [h0_sum, hp0eq, h0z]; simp
          · simp only [↓reduceIte] at h0z hp0eq ⊢
            rw [h0_sum, hp0eq, h0z]; simp
        intro k
        have htri : k = p0 ∨ k = q0 ∨ k = r0 := by
          have : ∀ (x y : Fin 3), y = x ∨ y = (otherTwo x).1 ∨ y = (otherTwo x).2 := by decide
          exact this p0 k
        rcases htri with rfl | rfl | rfl
        · rw [hp0eq]; cases sw <;> simp [ha0]
        · refine ⟨h0z, ?_⟩
          rcases (hq0_slot q0 h0d.1.symm).2 with h | h
          · exact h ▸ hb0
          · exact h ▸ hc0
        · refine ⟨hsum_z, ?_⟩
          rcases (hq0_slot r0 h0d.2.1.symm).2 with h | h
          · exact h ▸ hb0
          · exact h ▸ hc0
      have h1_all : ∀ k : Fin 3, (if sw then (img 1 k).2 else (img 1 k).1) = (0, 0) ∧
          (if sw then (img 1 k).1 else (img 1 k).2) ≠ (0, 0) := by
        intro k
        by_cases hk : k = p1
        · rw [hk, hp1eq]; cases sw <;> simp [ha1]
        · have hslot := hq1_slot k hk
          rcases hslot.1 with h | h
          · exact ⟨h, by rcases hslot.2 with hh | hh; exact hh ▸ hb1; exact hh ▸ hc1⟩
          · -- Contradiction: img 1 k must commute with img 0 q0 (which has b0 or c0 on output qubit)!
            exfalso
            have hcomm0 : symp2 (img 0 q0) (img 1 k) = 0 := by
              rw [sp4_preserves_symp2 g]; exact basisP2_symp_diff q0 k
            have hq0_nz := (hq0_slot q0 h0d.1.symm).2
            have hsym_ne : ∀ u v : Pauli1, u ≠ (0, 0) → v ≠ (0, 0) → u ≠ v → symp1 u v = 1 := by decide
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            have h_ab : symp1 b0 a0 = 1 := hsym_ne b0 a0 hb0 ha0 hab0.symm
            have h_ac : symp1 c0 a0 = 1 := hsym_ne c0 a0 hc0 ha0 hac0.symm
            cases sw
            · simp only [Bool.false_eq_true, ↓reduceIte] at hq0_nz h0z h
              rw [symp2, h0z, h, symp1_zero_left, add_zero] at hcomm0
              rcases hq0_nz with hq | hq <;> rw [hq] at hcomm0
              · exact h10 (h_ab.symm.trans hcomm0)
              · exact h10 (h_ac.symm.trans hcomm0)
            · simp only [↓reduceIte] at hq0_nz h0z h
              rw [symp2, h0z, h, symp1_zero_left, zero_add] at hcomm0
              rcases hq0_nz with hq | hq <;> rw [hq] at hcomm0
              · exact h10 (h_ab.symm.trans hcomm0)
              · exact h10 (h_ac.symm.trans hcomm0)
      -- Construct the two Equiv.Perm (Fin 3)
      let f0 : Fin 3 → Fin 3 := fun k => (pauliOfFin3_surj (h0_all k).2).choose
      have hf0 : ∀ k, pauliOfFin3 (f0 k) = if sw then (img 0 k).2 else (img 0 k).1 :=
        fun k => (pauliOfFin3_surj (h0_all k).2).choose_spec
      let f1 : Fin 3 → Fin 3 := fun k => (pauliOfFin3_surj (h1_all k).2).choose
      have hf1 : ∀ k, pauliOfFin3 (f1 k) = if sw then (img 1 k).1 else (img 1 k).2 :=
        fun k => (pauliOfFin3_surj (h1_all k).2).choose_spec
      have hf0_inj : Function.Injective f0 := fun x y hxy => by
        have h1 : img 0 x = img 0 y := by
          have ha := hf0 x; have hb := hf0 y; rw [hxy] at ha
          have hc := (h0_all x).1; have hd := (h0_all y).1
          cases sw
          · exact Prod.ext (ha.symm.trans hb) (hc.trans hd.symm)
          · exact Prod.ext (hc.trans hd.symm) (ha.symm.trans hb)
        have hv : g.1.mulVec (basisP2 0 x) = g.1.mulVec (basisP2 0 y) := by
          ext j; fin_cases j
          · exact congrArg (·.1.1) h1
          · exact congrArg (·.1.2) h1
          · exact congrArg (·.2.1) h1
          · exact congrArg (·.2.2) h1
        have hbx := sp4_injective g hv
        have hneq : ∀ a b : Fin 3, basisP2 0 a = basisP2 0 b → a = b := by decide
        exact hneq x y hbx
      have hf1_inj : Function.Injective f1 := fun x y hxy => by
        have h1 : img 1 x = img 1 y := by
          have ha := hf1 x; have hb := hf1 y; rw [hxy] at ha
          have hc := (h1_all x).1; have hd := (h1_all y).1
          cases sw
          · exact Prod.ext (hc.trans hd.symm) (ha.symm.trans hb)
          · exact Prod.ext (ha.symm.trans hb) (hc.trans hd.symm)
        have hv : g.1.mulVec (basisP2 1 x) = g.1.mulVec (basisP2 1 y) := by
          ext j; fin_cases j
          · exact congrArg (·.1.1) h1
          · exact congrArg (·.1.2) h1
          · exact congrArg (·.2.1) h1
          · exact congrArg (·.2.2) h1
        have hbx := sp4_injective g hv
        have hneq : ∀ a b : Fin 3, basisP2 1 a = basisP2 1 b → a = b := by decide
        exact hneq x y hbx
      refine Sp4NormalForm.class0 sw (Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp hf0_inj))
        (Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)) ?_ ?_
      · intro k; change img 0 k = _; have ha := hf0 k; have hc := (h0_all k).1
        cases sw
        · exact Prod.ext ha.symm hc
        · exact Prod.ext hc ha.symm
      · intro k; change img 1 k = _; have ha := hf1 k; have hc := (h1_all k).1
        cases sw
        · exact Prod.ext hc ha.symm
        · exact Prod.ext ha.symm hc
    · -- Entangling: img 0 q0 has a1 on the other qubit!
      have h0r_a1 : (if sw then (img 0 r0).1 else (img 0 r0).2) = a1 := by
        cases sw
        · simp only [Bool.false_eq_true, ↓reduceIte] at h0a hp0eq ⊢
          rw [h0_sum, hp0eq, h0a]; simp
        · simp only [↓reduceIte] at h0a hp0eq ⊢
          rw [h0_sum, hp0eq, h0a]; simp
      have h0_pair_ne : (if sw then (img 0 q0).2 else (img 0 q0).1) ≠ (if sw then (img 0 r0).2 else (img 0 r0).1) := by
        intro h
        have h1 : img 0 q0 = img 0 r0 := by
          cases sw
          · exact Prod.ext h (h0a.trans h0r_a1.symm)
          · exact Prod.ext (h0a.trans h0r_a1.symm) h
        have hv : g.1.mulVec (basisP2 0 q0) = g.1.mulVec (basisP2 0 r0) := by
          ext j; fin_cases j
          · exact congrArg (·.1.1) h1
          · exact congrArg (·.1.2) h1
          · exact congrArg (·.2.1) h1
          · exact congrArg (·.2.2) h1
        have hbx := sp4_injective g hv
        have hneq : ∀ x y : Fin 3, basisP2 0 x = basisP2 0 y → x = y := by decide
        exact h0d.2.2 (hneq q0 r0 hbx)
      have h1q_a0 : (if sw then (img 1 q1).2 else (img 1 q1).1) = a0 := by
        rcases (hq1_slot q1 h1d.1.symm).1 with hz | ha
        · exfalso
          have hcomm0 : symp2 (img 0 q0) (img 1 q1) = 0 := by
            rw [sp4_preserves_symp2 g]; exact basisP2_symp_diff q0 q1
          have h1nz := (hq1_slot q1 h1d.1.symm).2
          have hsym_ne : ∀ u v : Pauli1, u ≠ (0, 0) → v ≠ (0, 0) → u ≠ v → symp1 u v = 1 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          have h_ab : symp1 a1 b1 = 1 := hsym_ne a1 b1 ha1 hb1 hab1
          have h_ac : symp1 a1 c1 = 1 := hsym_ne a1 c1 ha1 hc1 hac1
          cases sw
          · simp only [Bool.false_eq_true, ↓reduceIte] at h0a hz h1nz
            rw [symp2, h0a, hz, symp1_zero_right, zero_add] at hcomm0
            rcases h1nz with h1' | h1' <;> rw [h1'] at hcomm0
            · exact h10 (h_ab.symm.trans hcomm0)
            · exact h10 (h_ac.symm.trans hcomm0)
          · simp only [↓reduceIte] at h0a hz h1nz
            rw [symp2, h0a, hz, symp1_zero_right, add_zero] at hcomm0
            rcases h1nz with h1' | h1' <;> rw [h1'] at hcomm0
            · exact h10 (h_ab.symm.trans hcomm0)
            · exact h10 (h_ac.symm.trans hcomm0)
        · exact ha
      have h1r_a0 : (if sw then (img 1 r1).2 else (img 1 r1).1) = a0 := by
        cases sw
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1q_a0 hp1eq ⊢
          rw [h1_sum, hp1eq, h1q_a0]; simp
        · simp only [↓reduceIte] at h1q_a0 hp1eq ⊢
          rw [h1_sum, hp1eq, h1q_a0]; simp
      have h1_pair_ne : (if sw then (img 1 q1).1 else (img 1 q1).2) ≠ (if sw then (img 1 r1).1 else (img 1 r1).2) := by
        intro h
        have h1 : img 1 q1 = img 1 r1 := by
          cases sw
          · exact Prod.ext (h1q_a0.trans h1r_a0.symm) h
          · exact Prod.ext h (h1q_a0.trans h1r_a0.symm)
        have hv : g.1.mulVec (basisP2 1 q1) = g.1.mulVec (basisP2 1 r1) := by
          ext j; fin_cases j
          · exact congrArg (·.1.1) h1
          · exact congrArg (·.1.2) h1
          · exact congrArg (·.2.1) h1
          · exact congrArg (·.2.2) h1
        have hbx := sp4_injective g hv
        have hneq : ∀ x y : Fin 3, basisP2 1 x = basisP2 1 y → x = y := by decide
        exact h1d.2.2 (hneq q1 r1 hbx)
      let b0' := if sw then (img 0 q0).2 else (img 0 q0).1
      let c0' := if sw then (img 0 r0).2 else (img 0 r0).1
      let b1' := if sw then (img 1 q1).1 else (img 1 q1).2
      let c1' := if sw then (img 1 r1).1 else (img 1 r1).2
      refine Sp4NormalForm.entangling sw p0 q0 r0 p1 q1 r1 a0 b0' c0' a1 b1' c1' h0d h1d ?_ ?_
        hp0eq ?_ ?_ hp1eq ?_ ?_
      · rcases (hq0_slot q0 h0d.1.symm).2 with h | h <;> rcases (hq0_slot r0 h0d.2.1.symm).2 with h' | h'
        · exact absurd (h.trans h'.symm) h0_pair_ne
        · exact ⟨ha0, by dsimp [b0']; rw [h]; exact hb0, by dsimp [c0']; rw [h']; exact hc0,
            by dsimp [b0']; rw [h]; exact hab0, by dsimp [c0']; rw [h']; exact hac0,
            by dsimp [b0', c0']; rw [h, h']; exact hbc0⟩
        · exact ⟨ha0, by dsimp [b0']; rw [h]; exact hc0, by dsimp [c0']; rw [h']; exact hb0,
            by dsimp [b0']; rw [h]; exact hac0, by dsimp [c0']; rw [h']; exact hab0,
            by dsimp [b0', c0']; rw [h, h']; exact hbc0.symm⟩
        · exact absurd (h.trans h'.symm) h0_pair_ne
      · rcases (hq1_slot q1 h1d.1.symm).2 with h | h <;> rcases (hq1_slot r1 h1d.2.1.symm).2 with h' | h'
        · exact absurd (h.trans h'.symm) h1_pair_ne
        · exact ⟨ha1, by dsimp [b1']; rw [h]; exact hb1, by dsimp [c1']; rw [h']; exact hc1,
            by dsimp [b1']; rw [h]; exact hab1, by dsimp [c1']; rw [h']; exact hac1,
            by dsimp [b1', c1']; rw [h, h']; exact hbc1⟩
        · exact ⟨ha1, by dsimp [b1']; rw [h]; exact hc1, by dsimp [c1']; rw [h']; exact hb1,
            by dsimp [b1']; rw [h]; exact hac1, by dsimp [c1']; rw [h']; exact hab1,
            by dsimp [b1', c1']; rw [h, h']; exact hbc1.symm⟩
        · exact absurd (h.trans h'.symm) h1_pair_ne
      · change img 0 q0 = _; cases sw
        · exact Prod.ext rfl h0a
        · exact Prod.ext h0a rfl
      · change img 0 r0 = _; cases sw
        · exact Prod.ext rfl h0r_a1
        · exact Prod.ext h0r_a1 rfl
      · change img 1 q1 = _; cases sw
        · exact Prod.ext h1q_a0 rfl
        · exact Prod.ext rfl h1q_a0
      · change img 1 r1 = _; cases sw
        · exact Prod.ext h1r_a0 rfl
        · exact Prod.ext rfl h1r_a0
  rcases hq_pair with ⟨h01, h02, h11, h12⟩ | ⟨h01, h02, h11, h12⟩
  · exact h_helper false (img 0 p0).1 (img 1 p1).2 h01 h12
      (Prod.ext rfl h02) (Prod.ext h11 rfl)
  · exact h_helper true (img 0 p0).2 (img 1 p1).1 h02 h11
      (Prod.ext h01 rfl) (Prod.ext rfl h12)

/-! ## Exact Bijection `Sp₄(𝔽₂) ≃ Class0Param ⊕ EntParam` (`72 + 72 + 288 + 288 = 720`) -/

private def otherPauli (_a bsw : Bool) (p : Fin 3) : Fin 3 :=
  match p, bsw with
  | 0, false => 1 | 0, true => 2
  | 1, false => 0 | 1, true => 2
  | 2, false => 0 | 2, true => 1

private def sp4OfCols (c0 c1 c2 c3 : Pauli1 × Pauli1) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun r c => match c with
    | 0 => packP2 c0.1 c0.2 r
    | 1 => packP2 c1.1 c1.2 r
    | 2 => packP2 c2.1 c2.2 r
    | 3 => packP2 c3.1 c3.2 r

private lemma sp4OfCols_mul_basis (c0 c1 c2 c3 : Pauli1 × Pauli1) :
    unpackP2 ((sp4OfCols c0 c1 c2 c3).mulVec (basisP2 0 0)) = c0 ∧
    unpackP2 ((sp4OfCols c0 c1 c2 c3).mulVec (basisP2 0 1)) = c1 ∧
    unpackP2 ((sp4OfCols c0 c1 c2 c3).mulVec (basisP2 1 0)) = c2 ∧
    unpackP2 ((sp4OfCols c0 c1 c2 c3).mulVec (basisP2 1 1)) = c3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact Prod.ext (Prod.ext (by simp [sp4OfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2, unpackP2])
                             (by simp [sp4OfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2, unpackP2]))
                   (Prod.ext (by simp [sp4OfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2, unpackP2])
                             (by simp [sp4OfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2, unpackP2]))

private lemma sp4OfCols_isSp4 (c0 c1 c2 c3 : Pauli1 × Pauli1)
    (h01 : symp2 c0 c1 = 1) (h23 : symp2 c2 c3 = 1)
    (h02 : symp2 c0 c2 = 0) (h03 : symp2 c0 c3 = 0)
    (h12 : symp2 c1 c2 = 0) (h13 : symp2 c1 c3 = 0) :
    (sp4OfCols c0 c1 c2 c3).transpose * omega4 * sp4OfCols c0 c1 c2 c3 = omega4 := by
  have hentry : ∀ i j : Fin 4, ((sp4OfCols c0 c1 c2 c3).transpose * omega4 * sp4OfCols c0 c1 c2 c3) i j =
      symp2 (match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3)
            (match j with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3) := by
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [sp4OfCols, omega4, symp2, symp1, packP2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, add_zero, zero_add]; ring)
  have hs : ∀ u v : Pauli1 × Pauli1, symp2 u v = symp2 v u := fun ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩ => by
    simp [symp2, symp1]; ring
  have hz : ∀ u : Pauli1 × Pauli1, symp2 u u = 0 := fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => by
    have h2z : (2 : ZMod 2) = 0 := by decide
    simp [symp2, symp1]; ring_nf; simp [h2z]
  ext i j; rw [hentry]; fin_cases i <;> fin_cases j <;>
    simp [omega4, hz, h01, h23, h02, h03, h12, h13, hs]

private abbrev Class0Param := Bool × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)
private abbrev EntParam := Bool × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Bool × Bool

private lemma symp1_self (a : Pauli1) : symp1 a a = 0 := by revert a; decide
private lemma symp1_pauliOfFin3_ne {i j : Fin 3} (h : i ≠ j) :
    symp1 (pauliOfFin3 i) (pauliOfFin3 j) = 1 := by revert i j h; decide
private lemma symp1_pauliOfFin3_self (i : Fin 3) :
    symp1 (pauliOfFin3 i) (pauliOfFin3 i) = 0 := by revert i; decide
private lemma otherPauli_ne (bsw : Bool) (p : Fin 3) : otherPauli true bsw p ≠ p := by
  revert bsw p; decide
private lemma otherPauli_flip_ne (bsw : Bool) (p : Fin 3) :
    otherPauli true bsw p ≠ otherPauli true (!bsw) p := by revert bsw p; decide

private def mkClass0 (p : Class0Param) : Sp4 :=
  let (sw, e0, e1) := p
  let put (u v : Pauli1) := if sw then (v, u) else (u, v)
  let c0 := put (pauliOfFin3 (e0 0)) (0, 0)
  let c1 := put (pauliOfFin3 (e0 1)) (0, 0)
  let c2 := put (0, 0) (pauliOfFin3 (e1 0))
  let c3 := put (0, 0) (pauliOfFin3 (e1 1))
  ⟨sp4OfCols c0 c1 c2 c3, sp4OfCols_isSp4 c0 c1 c2 c3
    (by cases sw <;> simp [c0, c1, put, symp2, symp1_zero_left, symp1_pauliOfFin3_ne (e0.injective.ne (by decide : (0 : Fin 3) ≠ 1))])
    (by cases sw <;> simp [c2, c3, put, symp2, symp1_zero_left, symp1_pauliOfFin3_ne (e1.injective.ne (by decide : (0 : Fin 3) ≠ 1))])
    (by cases sw <;> simp [c0, c2, put, symp2, symp1_zero_left, symp1_zero_right])
    (by cases sw <;> simp [c0, c3, put, symp2, symp1_zero_left, symp1_zero_right])
    (by cases sw <;> simp [c1, c2, put, symp2, symp1_zero_left, symp1_zero_right])
    (by cases sw <;> simp [c1, c3, put, symp2, symp1_zero_left, symp1_zero_right])⟩

private lemma symp2_put (sw : Bool) (u1 v1 u2 v2 : Pauli1) :
    symp2 (if sw then (v1, u1) else (u1, v1)) (if sw then (v2, u2) else (u2, v2)) =
      symp1 u1 u2 + symp1 v1 v2 := by
  cases sw <;> simp [symp2]
  exact add_comm _ _

private lemma mkEnt_pair_symp (p0 a0i a1i : Fin 3) (b0sw : Bool) :
    let a0 := pauliOfFin3 a0i; let a1 := pauliOfFin3 a1i
    let b0 := pauliOfFin3 (otherPauli true b0sw a0i)
    let c0 := pauliOfFin3 (otherPauli true (!b0sw) a0i)
    let g0 (k : Fin 3) : Pauli1 × Pauli1 :=
      if k = p0 then (a0, (0, 0)) else if k = (otherTwo p0).1 then (b0, a1) else (c0, a1)
    symp1 (g0 0).1 (g0 1).1 + symp1 (g0 0).2 (g0 1).2 = 1 := by
  revert p0 a0i a1i b0sw; decide

private lemma mkEnt_cross_symp (p0 p1 a0i a1i : Fin 3) (b0sw b1sw : Bool) (k l : Fin 3) :
    let a0 := pauliOfFin3 a0i; let a1 := pauliOfFin3 a1i
    let b0 := pauliOfFin3 (otherPauli true b0sw a0i)
    let c0 := pauliOfFin3 (otherPauli true (!b0sw) a0i)
    let b1 := pauliOfFin3 (otherPauli true b1sw a1i)
    let c1 := pauliOfFin3 (otherPauli true (!b1sw) a1i)
    let g0 (i : Fin 3) : Pauli1 × Pauli1 :=
      if i = p0 then (a0, (0, 0)) else if i = (otherTwo p0).1 then (b0, a1) else (c0, a1)
    let g1 (j : Fin 3) : Pauli1 × Pauli1 :=
      if j = p1 then ((0, 0), a1) else if j = (otherTwo p1).1 then (a0, b1) else (a0, c1)
    symp1 (g0 k).1 (g1 l).1 + symp1 (g0 k).2 (g1 l).2 = 0 := by
  intro a0 a1 b0 c0 b1 c1 g0 g1
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hba0 : symp1 b0 a0 = 1 := symp1_pauliOfFin3_ne (otherPauli_ne b0sw a0i)
  have hca0 : symp1 c0 a0 = 1 := symp1_pauliOfFin3_ne (otherPauli_ne (!b0sw) a0i)
  have hab1 : symp1 a1 b1 = 1 := symp1_pauliOfFin3_ne (otherPauli_ne b1sw a1i).symm
  have hac1 : symp1 a1 c1 = 1 := symp1_pauliOfFin3_ne (otherPauli_ne (!b1sw) a1i).symm
  dsimp only [g0, g1]
  split_ifs <;> simp [symp1_zero_left, symp1_zero_right, symp1_self, hba0, hca0, hab1, hac1, h11]

private def mkEnt (p : EntParam) : Sp4 :=
  let (sw, p0, p1, a0i, a1i, b0sw, b1sw) := p
  let put (u v : Pauli1) := if sw then (v, u) else (u, v)
  let a0 := pauliOfFin3 a0i; let a1 := pauliOfFin3 a1i
  let b0 := pauliOfFin3 (otherPauli true b0sw a0i)
  let c0 := pauliOfFin3 (otherPauli true (!b0sw) a0i)
  let b1 := pauliOfFin3 (otherPauli true b1sw a1i)
  let c1 := pauliOfFin3 (otherPauli true (!b1sw) a1i)
  let g0 (k : Fin 3) : Pauli1 × Pauli1 :=
    if k = p0 then (a0, (0, 0)) else if k = (otherTwo p0).1 then (b0, a1) else (c0, a1)
  let g1 (k : Fin 3) : Pauli1 × Pauli1 :=
    if k = p1 then ((0, 0), a1) else if k = (otherTwo p1).1 then (a0, b1) else (a0, c1)
  let f0 (k : Fin 3) := put (g0 k).1 (g0 k).2
  let f1 (k : Fin 3) := put (g1 k).1 (g1 k).2
  ⟨sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1), sp4OfCols_isSp4 _ _ _ _
    (by dsimp only [f0, put]; rw [symp2_put]; exact mkEnt_pair_symp p0 a0i a1i b0sw)
    (by dsimp only [f1, put]; rw [symp2_put, add_comm]
        have h := mkEnt_pair_symp p1 a1i a0i b1sw
        have h1eq : (g1 0).2 = (if (0 : Fin 3) = p1 then (a1, (0, 0))
            else if (0 : Fin 3) = (otherTwo p1).1 then (b1, a0) else (c1, a0)).1 := by
          dsimp only [g1]; split_ifs <;> rfl
        have h1eq' : (g1 1).2 = (if (1 : Fin 3) = p1 then (a1, (0, 0))
            else if (1 : Fin 3) = (otherTwo p1).1 then (b1, a0) else (c1, a0)).1 := by
          dsimp only [g1]; split_ifs <;> rfl
        have h2eq : (g1 0).1 = (if (0 : Fin 3) = p1 then (a1, (0, 0))
            else if (0 : Fin 3) = (otherTwo p1).1 then (b1, a0) else (c1, a0)).2 := by
          dsimp only [g1]; split_ifs <;> rfl
        have h2eq' : (g1 1).1 = (if (1 : Fin 3) = p1 then (a1, (0, 0))
            else if (1 : Fin 3) = (otherTwo p1).1 then (b1, a0) else (c1, a0)).2 := by
          dsimp only [g1]; split_ifs <;> rfl
        rw [h1eq, h1eq', h2eq, h2eq']; exact h)
    (by dsimp only [f0, f1, put]; rw [symp2_put]; exact mkEnt_cross_symp p0 p1 a0i a1i b0sw b1sw 0 0)
    (by dsimp only [f0, f1, put]; rw [symp2_put]; exact mkEnt_cross_symp p0 p1 a0i a1i b0sw b1sw 0 1)
    (by dsimp only [f0, f1, put]; rw [symp2_put]; exact mkEnt_cross_symp p0 p1 a0i a1i b0sw b1sw 1 0)
    (by dsimp only [f0, f1, put]; rw [symp2_put]; exact mkEnt_cross_symp p0 p1 a0i a1i b0sw b1sw 1 1)⟩

private lemma otherPauli_sum (a0i : Fin 3) (b0sw : Bool) :
    pauliOfFin3 (otherPauli true b0sw a0i) + pauliOfFin3 (otherPauli true (!b0sw) a0i) = pauliOfFin3 a0i := by
  revert a0i b0sw; decide

private lemma pauliOfFin3_add_self (i : Fin 3) : pauliOfFin3 i + pauliOfFin3 i = (0, 0) := by
  revert i; decide

private lemma mkEnt_img (sw : Bool) (p0 p1 a0i a1i : Fin 3) (b0sw b1sw : Bool) :
    (∀ k : Fin 3, unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k)) =
      let put u v := if sw then (v, u) else (u, v)
      if k = p0 then put (pauliOfFin3 a0i) (0, 0)
      else if k = (otherTwo p0).1 then put (pauliOfFin3 (otherPauli true b0sw a0i)) (pauliOfFin3 a1i)
      else put (pauliOfFin3 (otherPauli true (!b0sw) a0i)) (pauliOfFin3 a1i)) ∧
    (∀ k : Fin 3, unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k)) =
      let put u v := if sw then (v, u) else (u, v)
      if k = p1 then put (0, 0) (pauliOfFin3 a1i)
      else if k = (otherTwo p1).1 then put (pauliOfFin3 a0i) (pauliOfFin3 (otherPauli true b1sw a1i))
      else put (pauliOfFin3 a0i) (pauliOfFin3 (otherPauli true (!b1sw) a1i))) := by
  let put (u v : Pauli1) := if sw then (v, u) else (u, v)
  let a0 := pauliOfFin3 a0i; let a1 := pauliOfFin3 a1i
  let b0 := pauliOfFin3 (otherPauli true b0sw a0i)
  let c0 := pauliOfFin3 (otherPauli true (!b0sw) a0i)
  let b1 := pauliOfFin3 (otherPauli true b1sw a1i)
  let c1 := pauliOfFin3 (otherPauli true (!b1sw) a1i)
  let g0 (k : Fin 3) : Pauli1 × Pauli1 :=
    if k = p0 then (a0, (0, 0)) else if k = (otherTwo p0).1 then (b0, a1) else (c0, a1)
  let g1 (k : Fin 3) : Pauli1 × Pauli1 :=
    if k = p1 then ((0, 0), a1) else if k = (otherTwo p1).1 then (a0, b1) else (a0, c1)
  let f0 (k : Fin 3) := put (g0 k).1 (g0 k).2
  let f1 (k : Fin 3) := put (g1 k).1 (g1 k).2
  have hmb := sp4OfCols_mul_basis (f0 0) (f0 1) (f1 0) (f1 1)
  have hsub_gen : ∀ (ai : Fin 3) (bs : Bool),
      pauliOfFin3 ai + pauliOfFin3 (otherPauli true bs ai) = pauliOfFin3 (otherPauli true (!bs) ai) := by decide
  have hsub_gen2 : ∀ (ai : Fin 3) (bs : Bool),
      pauliOfFin3 ai + pauliOfFin3 (otherPauli true (!bs) ai) = pauliOfFin3 (otherPauli true bs ai) := by decide
  constructor
  · intro k
    fin_cases k
    · change unpackP2 ((sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1)).mulVec (basisP2 0 0)) = _
      rw [hmb.1]; cases sw <;> fin_cases p0 <;> rfl
    · change unpackP2 ((sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1)).mulVec (basisP2 0 1)) = _
      rw [hmb.2.1]; cases sw <;> fin_cases p0 <;> rfl
    · have hb : basisP2 0 2 = basisP2 0 0 + basisP2 0 1 := by
        rw [basisP2_sum 0 (k := 0) (l := 1) (m := 2) (by decide) (by decide) (by decide)]
      change unpackP2 ((sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1)).mulVec (basisP2 0 2)) = _
      rw [hb, Matrix.mulVec_add, unpackP2_add, hmb.1, hmb.2.1]
      have hadd : b0 + c0 = a0 := otherPauli_sum a0i b0sw
      have hadd2 : a1 + a1 = (0, 0) := pauliOfFin3_add_self a1i
      have hsub1 : a0 + b0 = c0 := hsub_gen a0i b0sw
      cases sw <;> fin_cases p0 <;>
        (dsimp only [f0, g0, put, otherTwo]; simp [hadd, hadd2, hsub1, add_comm, a0, a1, b0, c0])
  · intro k
    fin_cases k
    · change unpackP2 ((sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1)).mulVec (basisP2 1 0)) = _
      rw [hmb.2.2.1]; cases sw <;> fin_cases p1 <;> rfl
    · change unpackP2 ((sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1)).mulVec (basisP2 1 1)) = _
      rw [hmb.2.2.2]; cases sw <;> fin_cases p1 <;> rfl
    · have hb : basisP2 1 2 = basisP2 1 0 + basisP2 1 1 := by
        rw [basisP2_sum 1 (k := 0) (l := 1) (m := 2) (by decide) (by decide) (by decide)]
      change unpackP2 ((sp4OfCols (f0 0) (f0 1) (f1 0) (f1 1)).mulVec (basisP2 1 2)) = _
      rw [hb, Matrix.mulVec_add, unpackP2_add, hmb.2.2.1, hmb.2.2.2]
      have hadd : b1 + c1 = a1 := otherPauli_sum a1i b1sw
      have hadd2 : a0 + a0 = (0, 0) := pauliOfFin3_add_self a0i
      have hsub1 : a1 + b1 = c1 := hsub_gen a1i b1sw
      cases sw <;> fin_cases p1 <;>
        (dsimp only [f1, g1, put, otherTwo]; simp [hadd, hadd2, hsub1, add_comm, a0, a1, b1, c1])

private lemma mkEnt_class (p : EntParam) :
    sp4Class (mkEnt p) = if p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2 then 1
                         else if p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2 then 2 else 3 := by
  rcases p with ⟨sw, p0, p1, a0i, a1i, b0sw, b1sw⟩
  have ⟨himg0, himg1⟩ := mkEnt_img sw p0 p1 a0i a1i b0sw b1sw
  have hwt1 : ∀ (u : Pauli1), u ≠ (0, 0) → pauli2Wt (if sw then ((0, 0), u) else (u, (0, 0))) = 1 := by
    intro u hu; cases sw <;> simp [pauli2Wt, hu]
  have hwt1' : ∀ (u : Pauli1), u ≠ (0, 0) → pauli2Wt (if sw then (u, (0, 0)) else ((0, 0), u)) = 1 := by
    intro u hu; cases sw <;> simp [pauli2Wt, hu]
  have hwt2 : ∀ (u v : Pauli1), u ≠ (0, 0) → v ≠ (0, 0) → pauli2Wt (if sw then (v, u) else (u, v)) = 2 := by
    intro u v hu hv; cases sw <;> simp [pauli2Wt, hu, hv]
  have hf0_wt : ∀ k : Fin 3, pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))) = 1 ↔ k = p0 := by
    intro k; rw [himg0 k]; by_cases hk : k = p0
    · simp [hk, hwt1 _ (pauliOfFin3_ne_zero _)]
    · by_cases hk' : k = (otherTwo p0).1
      · simp [hk', (otherTwo_distinct p0).1.symm, hwt2 _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)]
      · simp [hk, hk', hwt2 _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)]
  have hf1_wt : ∀ k : Fin 3, pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))) = 1 ↔ k = p1 := by
    intro k; rw [himg1 k]; by_cases hk : k = p1
    · simp [hk, hwt1' _ (pauliOfFin3_ne_zero _)]
    · by_cases hk' : k = (otherTwo p1).1
      · simp [hk', (otherTwo_distinct p1).1.symm, hwt2 _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)]
      · simp [hk, hk', hwt2 _ _ (pauliOfFin3_ne_zero _) (pauliOfFin3_ne_zero _)]
  have hw0_card : (Finset.univ.filter fun k : Fin 3 =>
      pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))) = 1) = {p0} := by
    ext k; simp [hf0_wt k]
  have hw1_card : (Finset.univ.filter fun k : Fin 3 =>
      pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))) = 1) = {p1} := by
    ext k; simp [hf1_wt k]
  have hax0 : (if (if sw then ((0, 0), pauliOfFin3 a0i) else (pauliOfFin3 a0i, (0, 0))).2 = (0, 0)
      then (if sw then ((0, 0), pauliOfFin3 a0i) else (pauliOfFin3 a0i, (0, 0))).1
      else (if sw then ((0, 0), pauliOfFin3 a0i) else (pauliOfFin3 a0i, (0, 0))).2) = (1, 1) ↔ a0i = 2 := by
    cases sw <;> simp [pauliOfFin3_ne_zero]; all_goals (fin_cases a0i <;> decide)
  have hax1 : (if (if sw then (pauliOfFin3 a1i, (0, 0)) else ((0, 0), pauliOfFin3 a1i)).2 = (0, 0)
      then (if sw then (pauliOfFin3 a1i, (0, 0)) else ((0, 0), pauliOfFin3 a1i)).1
      else (if sw then (pauliOfFin3 a1i, (0, 0)) else ((0, 0), pauliOfFin3 a1i)).2) = (1, 1) ↔ a1i = 2 := by
    cases sw <;> simp [pauliOfFin3_ne_zero]; all_goals (fin_cases a1i <;> decide)
  have hy0 : (Finset.univ.filter fun k : Fin 3 =>
      pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))) = 1 ∧
      (if (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))).2 = (0, 0)
       then (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))).1
       else (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))).2) = (1, 1)).card =
      if a0i = 2 then 1 else 0 := by
    have : (Finset.univ.filter fun k : Fin 3 =>
        pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))) = 1 ∧
        (if (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))).2 = (0, 0)
         then (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))).1
         else (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k))).2) = (1, 1)) =
        if a0i = 2 then {p0} else ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf0_wt k]
      by_cases hk : k = p0
      · rw [hk, himg0 p0]; by_cases ha : a0i = 2
        · subst ha; simp only [↓reduceIte, true_and, Finset.mem_singleton]
          exact ⟨fun _ => trivial, fun _ => hax0.mpr rfl⟩
        · simp [ha, mt hax0.mp ha]
      · by_cases ha : a0i = 2 <;> simp [ha, hk]
    rw [this]; split_ifs <;> simp
  have hy1 : (Finset.univ.filter fun k : Fin 3 =>
      pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))) = 1 ∧
      (if (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))).2 = (0, 0)
       then (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))).1
       else (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))).2) = (1, 1)).card =
      if a1i = 2 then 1 else 0 := by
    have : (Finset.univ.filter fun k : Fin 3 =>
        pauli2Wt (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))) = 1 ∧
        (if (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))).2 = (0, 0)
         then (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))).1
         else (unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k))).2) = (1, 1)) =
        if a1i = 2 then {p1} else ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf1_wt k]
      by_cases hk : k = p1
      · rw [hk, himg1 p1]; by_cases ha : a1i = 2
        · subst ha; simp only [↓reduceIte, true_and, Finset.mem_singleton]
          exact ⟨fun _ => trivial, fun _ => hax1.mpr rfl⟩
        · simp [ha, mt hax1.mp ha]
      · by_cases ha : a1i = 2 <;> simp [ha, hk]
    rw [this]; split_ifs <;> simp
  unfold sp4Class; dsimp only
  simp only [hw0_card, Finset.card_singleton, (by decide : (1 : ℕ) ≠ 3), ↓reduceIte, hy0, hy1]
  by_cases ha : a0i = 2 <;> by_cases hb : a1i = 2 <;> simp [ha, hb]

private lemma mkClass0_class (p : Class0Param) : sp4Class (mkClass0 p) = 0 := by
  rcases p with ⟨sw, e0, e1⟩
  let put (u v : Pauli1) := if sw then (v, u) else (u, v)
  have hmb := sp4OfCols_mul_basis
    (put (pauliOfFin3 (e0 0)) (0, 0))
    (put (pauliOfFin3 (e0 1)) (0, 0))
    (put (0, 0) (pauliOfFin3 (e1 0)))
    (put (0, 0) (pauliOfFin3 (e1 1)))
  have hw : ∀ k : Fin 3, pauli2Wt (unpackP2 ((mkClass0 (sw, e0, e1)).1.mulVec (basisP2 0 k))) = 1 := by
    intro k; fin_cases k
    · change pauli2Wt (unpackP2 ((sp4OfCols _ _ _ _).mulVec (basisP2 0 0))) = 1
      rw [hmb.1]; cases sw <;> simp [put, pauli2Wt, pauliOfFin3_ne_zero]
    · change pauli2Wt (unpackP2 ((sp4OfCols _ _ _ _).mulVec (basisP2 0 1))) = 1
      rw [hmb.2.1]; cases sw <;> simp [put, pauli2Wt, pauliOfFin3_ne_zero]
    · have hb : basisP2 0 2 = basisP2 0 0 + basisP2 0 1 := by rw [basisP2_sum 0 (k := 0) (l := 1) (m := 2) (by decide) (by decide) (by decide)]
      change pauli2Wt (unpackP2 ((sp4OfCols _ _ _ _).mulVec (basisP2 0 2))) = 1
      rw [hb, Matrix.mulVec_add, unpackP2_add, hmb.1, hmb.2.1]
      have hne := e0.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
      cases sw <;> generalize e0 0 = a, e0 1 = b at hne ⊢ <;>
        fin_cases a <;> fin_cases b <;> simp_all [put, pauli2Wt, pauliOfFin3]
  unfold sp4Class; dsimp only; simp [hw]

private def sp4FromParam : Class0Param ⊕ EntParam → Sp4
  | .inl p => mkClass0 p
  | .inr p => mkEnt p

private lemma sp4FromParam_bij : Function.Bijective sp4FromParam := by
  constructor
  · -- Injectivity: read off class and all parameters from the 6 Pauli images!
    rintro (p | p) (q | q) heq
    · congr 1
      rcases p with ⟨sw1, e01, e11⟩; rcases q with ⟨sw2, e02, e12⟩
      have hmul : ∀ i k, unpackP2 ((mkClass0 (sw1, e01, e11)).1.mulVec (basisP2 i k)) =
          unpackP2 ((mkClass0 (sw2, e02, e12)).1.mulVec (basisP2 i k)) := by
        intro i k; simp only [sp4FromParam] at heq; rw [heq]
      have h0 := hmul 0 0; have h1 := hmul 0 1; have h2 := hmul 1 0; have h3 := hmul 1 1
      simp only [mkClass0] at h0 h1 h2 h3
      have hmb1 := sp4OfCols_mul_basis
        (if sw1 then ((0, 0), pauliOfFin3 (e01 0)) else (pauliOfFin3 (e01 0), (0, 0)))
        (if sw1 then ((0, 0), pauliOfFin3 (e01 1)) else (pauliOfFin3 (e01 1), (0, 0)))
        (if sw1 then (pauliOfFin3 (e11 0), (0, 0)) else ((0, 0), pauliOfFin3 (e11 0)))
        (if sw1 then (pauliOfFin3 (e11 1), (0, 0)) else ((0, 0), pauliOfFin3 (e11 1)))
      have hmb2 := sp4OfCols_mul_basis
        (if sw2 then ((0, 0), pauliOfFin3 (e02 0)) else (pauliOfFin3 (e02 0), (0, 0)))
        (if sw2 then ((0, 0), pauliOfFin3 (e02 1)) else (pauliOfFin3 (e02 1), (0, 0)))
        (if sw2 then (pauliOfFin3 (e12 0), (0, 0)) else ((0, 0), pauliOfFin3 (e12 0)))
        (if sw2 then (pauliOfFin3 (e12 1), (0, 0)) else ((0, 0), pauliOfFin3 (e12 1)))
      rw [hmb1.1, hmb2.1] at h0; rw [hmb1.2.1, hmb2.2.1] at h1
      rw [hmb1.2.2.1, hmb2.2.2.1] at h2; rw [hmb1.2.2.2, hmb2.2.2.2] at h3
      have hsw : sw1 = sw2 := by
        cases sw1 <;> cases sw2 <;> try rfl
        · exfalso; have := congrArg (·.1) h0; simp at this; exact pauliOfFin3_ne_zero _ this
        · exfalso; have := congrArg (·.2) h0; simp at this; exact pauliOfFin3_ne_zero _ this
      subst hsw
      have he0_0 : e01 0 = e02 0 := pauliOfFin3_inj (by cases sw1; exact congrArg (·.1) h0; exact congrArg (·.2) h0)
      have he0_1 : e01 1 = e02 1 := pauliOfFin3_inj (by cases sw1; exact congrArg (·.1) h1; exact congrArg (·.2) h1)
      have he1_0 : e11 0 = e12 0 := pauliOfFin3_inj (by cases sw1; exact congrArg (·.2) h2; exact congrArg (·.1) h2)
      have he1_1 : e11 1 = e12 1 := pauliOfFin3_inj (by cases sw1; exact congrArg (·.2) h3; exact congrArg (·.1) h3)
      have hperm_eq : ∀ (f g : Equiv.Perm (Fin 3)), f 0 = g 0 → f 1 = g 1 → f = g := by
        intro f g h0' h1'; apply Equiv.ext; intro x; fin_cases x
        · exact h0'
        · exact h1'
        · have hf0 : f 2 ≠ g 0 := h0' ▸ f.injective.ne (by decide)
          have hf1 : f 2 ≠ g 1 := h1' ▸ f.injective.ne (by decide)
          have hg0 : g 2 ≠ g 0 := g.injective.ne (by decide)
          have hg1 : g 2 ≠ g 1 := g.injective.ne (by decide)
          have h01 : g 0 ≠ g 1 := g.injective.ne (by decide)
          have h3u : ∀ a b c d : Fin 3, c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → a = b := by decide
          exact h3u (f 2) (g 2) (g 0) (g 1) h01 hf0 hf1 hg0 hg1
      exact Prod.ext rfl (Prod.ext (hperm_eq e01 e02 he0_0 he0_1) (hperm_eq e11 e12 he1_0 he1_1))
    · exfalso
      have h1 : sp4Class (sp4FromParam (.inl p)) = sp4Class (sp4FromParam (.inr q)) := congrArg sp4Class heq
      rw [sp4FromParam, mkClass0_class, sp4FromParam, mkEnt_class] at h1
      split_ifs at h1 <;> simp at h1
    · exfalso
      have h1 : sp4Class (sp4FromParam (.inl q)) = sp4Class (sp4FromParam (.inr p)) := congrArg sp4Class heq.symm
      rw [sp4FromParam, mkClass0_class, sp4FromParam, mkEnt_class] at h1
      split_ifs at h1 <;> simp at h1
    · congr 1
      rcases p with ⟨sw1, p01, p11, a01, a11, b01, b11⟩
      rcases q with ⟨sw2, p02, p12, a02, a12, b02, b12⟩
      have hmul : ∀ i k, unpackP2 ((mkEnt (sw1, p01, p11, a01, a11, b01, b11)).1.mulVec (basisP2 i k)) =
          unpackP2 ((mkEnt (sw2, p02, p12, a02, a12, b02, b12)).1.mulVec (basisP2 i k)) := by
        intro i k; simp only [sp4FromParam] at heq; rw [heq]
      -- Verify by reading out all 7 parameters using the explicit image formulas!
      have h0e : ∀ sw p0 p1 a0i a1i b0sw b1sw k,
          unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 0 k)) =
          if k = p0 then (if sw then ((0, 0), pauliOfFin3 a0i) else (pauliOfFin3 a0i, (0, 0)))
          else if k = (otherTwo p0).1 then (if sw then (pauliOfFin3 a1i, pauliOfFin3 (otherPauli true b0sw a0i))
            else (pauliOfFin3 (otherPauli true b0sw a0i), pauliOfFin3 a1i))
          else (if sw then (pauliOfFin3 a1i, pauliOfFin3 (otherPauli true (!b0sw) a0i))
            else (pauliOfFin3 (otherPauli true (!b0sw) a0i), pauliOfFin3 a1i)) := by
        intro sw p0 p1 a0i a1i b0sw b1sw k
        exact (mkEnt_img sw p0 p1 a0i a1i b0sw b1sw).1 k
      have h1e : ∀ sw p0 p1 a0i a1i b0sw b1sw k,
          unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0sw, b1sw)).1.mulVec (basisP2 1 k)) =
          if k = p1 then (if sw then (pauliOfFin3 a1i, (0, 0)) else ((0, 0), pauliOfFin3 a1i))
          else if k = (otherTwo p1).1 then (if sw then (pauliOfFin3 (otherPauli true b1sw a1i), pauliOfFin3 a0i)
            else (pauliOfFin3 a0i, pauliOfFin3 (otherPauli true b1sw a1i)))
          else (if sw then (pauliOfFin3 (otherPauli true (!b1sw) a1i), pauliOfFin3 a0i)
            else (pauliOfFin3 a0i, pauliOfFin3 (otherPauli true (!b1sw) a1i))) := by
        intro sw p0 p1 a0i a1i b0sw b1sw k
        exact (mkEnt_img sw p0 p1 a0i a1i b0sw b1sw).2 k
      have hp0_eq : p01 = p02 := by
        have h := hmul 0 p01; rw [h0e, h0e, ite_eq_left rfl] at h
        by_contra hne; rw [ite_eq_right hne] at h
        have hw : pauli2Wt (if sw1 then ((0, 0), pauliOfFin3 a01) else (pauliOfFin3 a01, (0, 0))) = 1 := by
          cases sw1 <;> simp [pauli2Wt, pauliOfFin3_ne_zero]
        have hw' := congrArg pauli2Wt h
        rw [hw] at hw'
        split_ifs at hw' <;> cases sw2 <;> simp [pauli2Wt, pauliOfFin3_ne_zero] at hw'
      subst hp0_eq
      have hp1_eq : p11 = p12 := by
        have h := hmul 1 p11; rw [h1e, h1e, ite_eq_left rfl] at h
        by_contra hne; rw [ite_eq_right hne] at h
        have hw : pauli2Wt (if sw1 then (pauliOfFin3 a11, (0, 0)) else ((0, 0), pauliOfFin3 a11)) = 1 := by
          cases sw1 <;> simp [pauli2Wt, pauliOfFin3_ne_zero]
        have hw' := congrArg pauli2Wt h
        rw [hw] at hw'
        split_ifs at hw' <;> cases sw2 <;> simp [pauli2Wt, pauliOfFin3_ne_zero] at hw'
      subst hp1_eq
      have hsw_eq : sw1 = sw2 := by
        have h := hmul 0 p01; rw [h0e, h0e, ite_eq_left rfl, ite_eq_left rfl] at h
        cases sw1 <;> cases sw2 <;> try rfl
        · exfalso; exact pauliOfFin3_ne_zero _ (by simpa using congrArg (·.1) h)
        · exfalso; exact pauliOfFin3_ne_zero _ (by simpa using congrArg (·.2) h)
      subst hsw_eq
      have ha0_eq : a01 = a02 := by
        have h := hmul 0 p01; rw [h0e, h0e, ite_eq_left rfl, ite_eq_left rfl] at h
        exact pauliOfFin3_inj (by cases sw1 <;> simpa using h)
      subst ha0_eq
      have ha1_eq : a11 = a12 := by
        have h := hmul 1 p11; rw [h1e, h1e, ite_eq_left rfl, ite_eq_left rfl] at h
        exact pauliOfFin3_inj (by cases sw1 <;> simpa using h)
      subst ha1_eq
      have hoth_inj : ∀ (u v : Bool) (a : Fin 3), otherPauli true u a = otherPauli true v a → u = v := by decide
      have hb0_eq : b01 = b02 := by
        have h := hmul 0 (otherTwo p01).1
        rw [h0e, h0e, ite_eq_right (otherTwo_distinct p01).1.symm, ite_eq_left rfl,
          ite_eq_right (otherTwo_distinct p01).1.symm, ite_eq_left rfl] at h
        have hi : otherPauli true b01 a01 = otherPauli true b02 a01 := by
          cases sw1
          · exact pauliOfFin3_inj (congrArg (·.1) h)
          · exact pauliOfFin3_inj (congrArg (·.2) h)
        exact hoth_inj b01 b02 a01 hi
      subst hb0_eq
      have hb1_eq : b11 = b12 := by
        have h := hmul 1 (otherTwo p11).1
        rw [h1e, h1e, ite_eq_right (otherTwo_distinct p11).1.symm, ite_eq_left rfl,
          ite_eq_right (otherTwo_distinct p11).1.symm, ite_eq_left rfl] at h
        have hi : otherPauli true b11 a11 = otherPauli true b12 a11 := by
          cases sw1
          · exact pauliOfFin3_inj (congrArg (·.2) h)
          · exact pauliOfFin3_inj (congrArg (·.1) h)
        exact hoth_inj b11 b12 a11 hi
      subst hb1_eq; rfl
  · -- Surjectivity: from Sp4NormalForm!
    intro g
    have hmat_eq : ∀ (g1 g2 : Sp4),
        (∀ i : Fin 2, ∀ k : Fin 2, unpackP2 (g1.1.mulVec (basisP2 i ⟨k.1, by omega⟩)) =
          unpackP2 (g2.1.mulVec (basisP2 i ⟨k.1, by omega⟩))) →
        g1 = g2 := by
      intro g1 g2 hall; apply Subtype.ext; ext r c
      have hcol : ∀ (i : Fin 2) (k : Fin 2), g1.1.mulVec (basisP2 i ⟨k.1, by omega⟩) =
          g2.1.mulVec (basisP2 i ⟨k.1, by omega⟩) := by
        intro i k; have h := hall i k; ext j; fin_cases j
        · exact congrArg (·.1.1) h
        · exact congrArg (·.1.2) h
        · exact congrArg (·.2.1) h
        · exact congrArg (·.2.2) h
      fin_cases c
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2] using congrFun (hcol 0 0) r
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2] using congrFun (hcol 0 1) r
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2] using congrFun (hcol 1 0) r
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, basisP2, packP2] using congrFun (hcol 1 1) r
    rcases sp4_normal_form g with ⟨sw, e0, e1, h0, h1⟩ |
      ⟨sw, p0, q0, r0, p1, q1, r1, a0, b0, c0, a1, b1, c1, h0d, h1d, ha0d, ha1d, hp0, hq0, hr0, hp1, hq1, hr1⟩
    · refine ⟨.inl (sw, e0, e1), hmat_eq _ _ fun i k => ?_⟩
      let put (u v : Pauli1) := if sw then (v, u) else (u, v)
      have ⟨m0, m1, m2, m3⟩ := sp4OfCols_mul_basis
        (put (pauliOfFin3 (e0 0)) (0, 0)) (put (pauliOfFin3 (e0 1)) (0, 0))
        (put (0, 0) (pauliOfFin3 (e1 0))) (put (0, 0) (pauliOfFin3 (e1 1)))
      fin_cases i <;> fin_cases k
      · exact m0.trans (by simpa [put] using (h0 0).symm)
      · exact m1.trans (by simpa [put] using (h0 1).symm)
      · exact m2.trans (by simpa [put] using (h1 0).symm)
      · exact m3.trans (by simpa [put] using (h1 1).symm)
    · rcases pauliOfFin3_surj ha0d.1 with ⟨a0i, ha0i⟩
      rcases pauliOfFin3_surj ha1d.1 with ⟨a1i, ha1i⟩
      rcases pauliOfFin3_surj ha0d.2.1 with ⟨b0i, hb0i⟩
      rcases pauliOfFin3_surj ha1d.2.1 with ⟨b1i, hb1i⟩
      have hoth_eq : ∀ (ai bi : Fin 3), ai ≠ bi →
          ∃ swb : Bool, otherPauli true swb ai = bi := by
        intro ai bi hne; fin_cases ai <;> fin_cases bi <;> simp_all [otherPauli]
      rcases hoth_eq a0i b0i (fun h => ha0d.2.2.2.1 (by rw [← ha0i, ← hb0i, h])) with ⟨b0sw, hb0sw⟩
      rcases hoth_eq a1i b1i (fun h => ha1d.2.2.2.1 (by rw [← ha1i, ← hb1i, h])) with ⟨b1sw, hb1sw⟩
      -- Note (q0, r0) matches otherTwo p0 up to possibly swapping q0 <-> r0 (which flips b0sw!)
      have hswap_q0 : ∀ (swb : Bool) (ai : Fin 3) (u v : Pauli1), u = pauliOfFin3 (otherPauli true swb ai) →
          v ≠ (0, 0) → v ≠ pauliOfFin3 ai → v ≠ u → v = pauliOfFin3 (otherPauli true (!swb) ai) := by
        intro swb ai u v hu h1 h2 h3; subst hu; rcases pauliOfFin3_surj h1 with ⟨vi, rfl⟩
        have hne1 : vi ≠ ai := fun h => h2 (by rw [h])
        have hne2 : vi ≠ otherPauli true swb ai := fun h => h3 (by rw [h])
        have haux : ∀ (sb : Bool) (a b : Fin 3), b ≠ a → b ≠ otherPauli true sb a → b = otherPauli true (!sb) a := by decide
        exact congrArg pauliOfFin3 (haux swb ai vi hne1 hne2)
      have hpair_aux : ∀ p q r : Fin 3, (p ≠ q ∧ p ≠ r ∧ q ≠ r) →
          (q = (otherTwo p).1 ∧ r = (otherTwo p).2) ∨ (q = (otherTwo p).2 ∧ r = (otherTwo p).1) := by decide
      have hpair_eq := hpair_aux p0 q0 r0 h0d
      have hpair1_eq := hpair_aux p1 q1 r1 h1d
      have hc0_eq : c0 = pauliOfFin3 (otherPauli true (!b0sw) a0i) :=
        hswap_q0 b0sw a0i b0 c0 (by rw [← hb0i, hb0sw]) ha0d.2.2.1 (by rw [ha0i]; exact ha0d.2.2.2.2.1.symm) ha0d.2.2.2.2.2.symm
      have hc1_eq : c1 = pauliOfFin3 (otherPauli true (!b1sw) a1i) :=
        hswap_q0 b1sw a1i b1 c1 (by rw [← hb1i, hb1sw]) ha1d.2.2.1 (by rw [ha1i]; exact ha1d.2.2.2.2.1.symm) ha1d.2.2.2.2.2.symm
      let b0f := if q0 = (otherTwo p0).1 then b0sw else !b0sw
      let b1f := if q1 = (otherTwo p1).1 then b1sw else !b1sw
      refine ⟨.inr (sw, p0, p1, a0i, a1i, b0f, b1f), hmat_eq _ _ fun i k => ?_⟩
      have h0e : ∀ j : Fin 2, unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0f, b1f)).1.mulVec (basisP2 0 ⟨j.1, by omega⟩)) = _ :=
        fun j => (mkEnt_img sw p0 p1 a0i a1i b0f b1f).1 ⟨j.1, by omega⟩
      have h1e : ∀ j : Fin 2, unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0f, b1f)).1.mulVec (basisP2 1 ⟨j.1, by omega⟩)) = _ :=
        fun j => (mkEnt_img sw p0 p1 a0i a1i b0f b1f).2 ⟨j.1, by omega⟩
      fin_cases i
      · change unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0f, b1f)).1.mulVec (basisP2 0 ⟨k.1, by omega⟩)) = _
        rw [h0e k]
        have htri : (⟨k.1, by omega⟩ : Fin 3) = p0 ∨ (⟨k.1, by omega⟩ : Fin 3) = q0 ∨ (⟨k.1, by omega⟩ : Fin 3) = r0 := by
          have : ∀ (p q r x : Fin 3), (p ≠ q ∧ p ≠ r ∧ q ≠ r) → x = p ∨ x = q ∨ x = r := by decide
          exact this p0 q0 r0 ⟨k.1, by omega⟩ h0d
        rcases htri with hk | hk | hk
        · rw [hk, ite_eq_left rfl]; change (if sw then ((0, 0), pauliOfFin3 a0i) else (pauliOfFin3 a0i, (0, 0))) =
            unpackP2 (g.1.mulVec (basisP2 0 p0)); rw [hp0, ha0i]
        · rw [hk, ite_eq_right h0d.1.symm]; change _ = unpackP2 (g.1.mulVec (basisP2 0 q0)); rw [hq0, ha1i]
          rcases hpair_eq with ⟨hq, hr⟩ | ⟨hq, hr⟩
          · simp [b0f, hq, hb0sw, hb0i]
          · simp [b0f, hq, (otherTwo_distinct p0).2.2.symm, hb0sw, hb0i]
        · rw [hk, ite_eq_right h0d.2.1.symm]; change _ = unpackP2 (g.1.mulVec (basisP2 0 r0)); rw [hr0, ha1i]
          rcases hpair_eq with ⟨hq, hr⟩ | ⟨hq, hr⟩
          · simp [b0f, hq, hr, (otherTwo_distinct p0).2.2.symm, hc0_eq]
          · simp [b0f, hq, hr, (otherTwo_distinct p0).2.2.symm, hc0_eq]
      · change unpackP2 ((mkEnt (sw, p0, p1, a0i, a1i, b0f, b1f)).1.mulVec (basisP2 1 ⟨k.1, by omega⟩)) = _
        rw [h1e k]
        have htri : (⟨k.1, by omega⟩ : Fin 3) = p1 ∨ (⟨k.1, by omega⟩ : Fin 3) = q1 ∨ (⟨k.1, by omega⟩ : Fin 3) = r1 := by
          have : ∀ (p q r x : Fin 3), (p ≠ q ∧ p ≠ r ∧ q ≠ r) → x = p ∨ x = q ∨ x = r := by decide
          exact this p1 q1 r1 ⟨k.1, by omega⟩ h1d
        rcases htri with hk | hk | hk
        · rw [hk, ite_eq_left rfl]; change (if sw then (pauliOfFin3 a1i, (0, 0)) else ((0, 0), pauliOfFin3 a1i)) =
            unpackP2 (g.1.mulVec (basisP2 1 p1)); rw [hp1, ha1i]
        · rw [hk, ite_eq_right h1d.1.symm]; change _ = unpackP2 (g.1.mulVec (basisP2 1 q1)); rw [hq1, ha0i]
          rcases hpair1_eq with ⟨hq, hr⟩ | ⟨hq, hr⟩
          · simp [b1f, hq, hb1sw, hb1i]
          · simp [b1f, hq, (otherTwo_distinct p1).2.2.symm, hb1sw, hb1i]
        · rw [hk, ite_eq_right h1d.2.1.symm]; change _ = unpackP2 (g.1.mulVec (basisP2 1 r1)); rw [hr1, ha0i]
          rcases hpair1_eq with ⟨hq, hr⟩ | ⟨hq, hr⟩
          · simp [b1f, hq, hr, (otherTwo_distinct p1).2.2.symm, hc1_eq]
          · simp [b1f, hq, hr, (otherTwo_distinct p1).2.2.symm, hc1_eq]

/-- **Exact `Sp₄(𝔽₂)` cardinality and passive-axis partition**: `72 + 72 + 288 + 288 = 720`. -/
theorem sp4_card_and_partition_proved :
    Fintype.card Sp4 = 720 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 0).card = 72 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 1).card = 72 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 2).card = 288 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 3).card = 288 := by
  let e : (Class0Param ⊕ EntParam) ≃ Sp4 := Equiv.ofBijective sp4FromParam sp4FromParam_bij
  have hcard : Fintype.card Sp4 = 720 := by
    rw [← Fintype.card_congr e]
    simp [Class0Param, EntParam, Fintype.card_perm, Nat.factorial]
  have hfilt : ∀ c : Fin 4,
      (Finset.univ.filter fun g : Sp4 => sp4Class g = c).card =
      (Finset.univ.filter fun p : Class0Param ⊕ EntParam => sp4Class (sp4FromParam p) = c).card := by
    intro c
    refine Finset.card_bij (fun g _ => e.symm g) ?_ ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      change sp4Class (e (e.symm g)) = c; rwa [Equiv.apply_symm_apply]
    · intro g1 _ g2 _ h; exact e.symm.injective h
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨e p, by simpa [e] using hp, e.symm_apply_apply p⟩
  have hsum_cls : ∀ c : Fin 4,
      (Finset.univ.filter fun p : Class0Param ⊕ EntParam => sp4Class (sp4FromParam p) = c).card =
      (Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = c).card +
      (Finset.univ.filter fun p : EntParam => sp4Class (mkEnt p) = c).card := by
    intro c
    classical
    have hL := Finset.card_map (⟨Sum.inl, Sum.inl_injective⟩ : Class0Param ↪ Class0Param ⊕ EntParam)
      (s := Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = c)
    have hR := Finset.card_map (⟨Sum.inr, Sum.inr_injective⟩ : EntParam ↪ Class0Param ⊕ EntParam)
      (s := Finset.univ.filter fun p : EntParam => sp4Class (mkEnt p) = c)
    have hunion : (Finset.univ.filter fun p : Class0Param ⊕ EntParam => sp4Class (sp4FromParam p) = c) =
        ((Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = c).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun p : EntParam => sp4Class (mkEnt p) = c).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext x; cases x with
      | inl p =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, sp4FromParam, Sum.inl.injEq, reduceCtorEq, and_false,
          exists_eq_right, exists_false, or_false]
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      | inr p =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, sp4FromParam, Sum.inr.injEq, reduceCtorEq, and_false,
          exists_eq_right, exists_false, false_or]
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hunion, Finset.card_union_of_disjoint, hL, hR]
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
    cases h
  have hc0 : (Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = 0).card = 72 := by
    calc (Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = 0).card
        = (Finset.univ : Finset Class0Param).card := by
          rw [Finset.filter_eq_self.mpr fun p _ => mkClass0_class p]
      _ = Fintype.card Class0Param := Finset.card_univ
      _ = 72 := by simp [Class0Param, Fintype.card_perm, Nat.factorial]
  have hc0_ne : ∀ c : Fin 4, c ≠ 0 →
      (Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = c).card = 0 := by
    intro c hc
    have h0 : (Finset.univ.filter fun p : Class0Param => sp4Class (mkClass0 p) = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ => by rw [mkClass0_class]; exact hc.symm
    rw [h0, Finset.card_empty]
  have hent_cnt : ∀ c : Fin 4,
      (Finset.univ.filter fun p : EntParam => sp4Class (mkEnt p) = c).card =
      (Finset.univ.filter fun p : EntParam =>
        (if p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2 then (1 : Fin 4)
         else if p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2 then 2 else 3) = c).card := by
    intro c; exact congrArg Finset.card (Finset.filter_congr fun p _ => by rw [mkEnt_class p])
  have hent_factor : ∀ (pred : Fin 3 × Fin 3 → Bool),
      (Finset.univ.filter fun p : EntParam => pred (p.2.2.2.1, p.2.2.2.2.1) = true).card =
      72 * (Finset.univ.filter fun q : Fin 3 × Fin 3 => pred q = true).card := by
    intro pred
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have h1 : Fintype.card {p : EntParam // pred (p.2.2.2.1, p.2.2.2.2.1) = true} =
        Fintype.card ((Bool × Fin 3 × Fin 3 × Bool × Bool) × {q : Fin 3 × Fin 3 // pred q = true}) :=
      Fintype.card_congr
        { toFun := fun ⟨⟨sw, p0, p1, a0i, a1i, b0sw, b1sw⟩, hp⟩ => ((sw, p0, p1, b0sw, b1sw), ⟨(a0i, a1i), hp⟩)
          invFun := fun ⟨⟨sw, p0, p1, b0sw, b1sw⟩, ⟨⟨a0i, a1i⟩, hq⟩⟩ => ⟨(sw, p0, p1, a0i, a1i, b0sw, b1sw), hq⟩
          left_inv := fun ⟨⟨_, _, _, _, _, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    rw [h1, Fintype.card_prod]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  refine ⟨hcard, ?_, ?_, ?_, ?_⟩
  · rw [hfilt 0, hsum_cls 0, hc0, hent_cnt 0]
    have : (Finset.univ.filter fun p : EntParam =>
        (if p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2 then (1 : Fin 4)
         else if p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2 then 2 else 3) = 0) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      split_ifs <;> decide
    simp [this]
  · rw [hfilt 1, hsum_cls 1, hc0_ne 1 (by decide), hent_cnt 1]
    have h1 := hent_factor (fun q => decide (q.1 = 2 ∧ q.2 = 2))
    have hc : (Finset.univ.filter fun q : Fin 3 × Fin 3 => decide (q.1 = 2 ∧ q.2 = 2) = true).card = 1 := by decide
    have heq : (Finset.univ.filter fun p : EntParam =>
        (if p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2 then (1 : Fin 4)
         else if p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2 then 2 else 3) = 1) =
        (Finset.univ.filter fun p : EntParam => decide (p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2) = true) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; split_ifs <;> simp_all
    rw [heq, h1, hc]
  · rw [hfilt 2, hsum_cls 2, hc0_ne 2 (by decide), hent_cnt 2]
    have h2 := hent_factor (fun q => decide (¬ (q.1 = 2 ∧ q.2 = 2) ∧ (q.1 = 2 ∨ q.2 = 2)))
    have hc : (Finset.univ.filter fun q : Fin 3 × Fin 3 => decide (¬ (q.1 = 2 ∧ q.2 = 2) ∧ (q.1 = 2 ∨ q.2 = 2)) = true).card = 4 := by decide
    have heq : (Finset.univ.filter fun p : EntParam =>
        (if p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2 then (1 : Fin 4)
         else if p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2 then 2 else 3) = 2) =
        (Finset.univ.filter fun p : EntParam => decide (¬ (p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2) ∧ (p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2)) = true) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; split_ifs <;> simp_all
    rw [heq, h2, hc]
  · rw [hfilt 3, hsum_cls 3, hc0_ne 3 (by decide), hent_cnt 3]
    have h3 := hent_factor (fun q => decide (¬ (q.1 = 2 ∨ q.2 = 2)))
    have hc : (Finset.univ.filter fun q : Fin 3 × Fin 3 => decide (¬ (q.1 = 2 ∨ q.2 = 2)) = true).card = 4 := by decide
    have heq : (Finset.univ.filter fun p : EntParam =>
        (if p.2.2.2.1 = 2 ∧ p.2.2.2.2.1 = 2 then (1 : Fin 4)
         else if p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2 then 2 else 3) = 3) =
        (Finset.univ.filter fun p : EntParam => decide (¬ (p.2.2.2.1 = 2 ∨ p.2.2.2.2.1 = 2)) = true) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; split_ifs <;> simp_all
    rw [heq, h3, hc]
end
end QLDPCDepthHierarchy
end
