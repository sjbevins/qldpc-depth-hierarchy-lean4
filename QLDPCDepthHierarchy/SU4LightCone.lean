module

public import QLDPCDepthHierarchy.Spec
set_option autoImplicit false

/-!
# Tier 1 (`SU(4)`): Causal Lightcone and Single-Codeword Depth Bound

Proves that any depth-`D` circuit of `U(2)` / `U(4)` gates preparing a single
codeword `|ψ̄⟩ ⊗ |χ⟩` of a code subspace `Q` with `dim Q ≥ 2` and Knill–Laflamme
distance `d` (for arbitrary unreset ancillas `a : ℕ`) satisfies `d ≤ 2^D`.
-/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

private def pauliZOp {N : ℕ} (w : Fin N) (ψ : QState N) : QState N :=
  WithLp.toLp 2 fun x => (if x w = 0 then (1 : ℂ) else -1) * ψ x

private lemma applyLocalGate_unitary {N : ℕ} (g : LocalGate N) (ψ φ : QState N) :
    @inner ℂ _ _ (applyLocalGate g ψ) (applyLocalGate g φ) = @inner ℂ _ _ ψ φ := by
  cases g with
  | single q U =>
    have hU : U.1ᴴ * U.1 = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp U.2; rwa [Matrix.star_eq_conjTranspose] at this
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, applyLocalGate,
      Pi.star_apply, star_sum, star_mul']
    -- Group sum by x with q-coordinate removed
    let e : (Fin N → ZMod 2) ≃ ({i : Fin N // i ≠ q} → ZMod 2) × ZMod 2 :=
      { toFun := fun x => (fun i => x i.1, x q)
        invFun := fun p i => if h : i = q then p.2 else p.1 ⟨i, h⟩
        left_inv := fun x => by ext i; by_cases h : i = q <;> simp [h]
        right_inv := fun ⟨f, b⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ f : {i : Fin N // i ≠ q} → ZMod 2,
        ∑ c : ZMod 2, (∑ b : ZMod 2, star (ψ (Function.update (e.symm (f, c)) q b)) * star (U.1 c b)) *
          (∑ b' : ZMod 2, U.1 c b' * φ (Function.update (e.symm (f, c)) q b')) =
        ∑ b : ZMod 2, star (ψ (e.symm (f, b))) * φ (e.symm (f, b)) := by
      intro f
      have hupd : ∀ c b : ZMod 2, Function.update (e.symm (f, c)) q b = e.symm (f, b) := by
        intro c b; ext i; by_cases h : i = q <;> simp [e, h]
      simp_rw [hupd, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ b : ZMod 2, ∑ c : ZMod 2, ∑ b' : ZMod 2,
            star (ψ (e.symm (f, b))) * star (U.1 c b) * (U.1 c b' * φ (e.symm (f, b')))
          = ∑ b : ZMod 2, ∑ b' : ZMod 2,
              (star (ψ (e.symm (f, b))) * φ (e.symm (f, b'))) * ((U.1ᴴ * U.1) b b') := by
            congr 1; ext b; rw [Finset.sum_comm]; congr 1; ext b'
            rw [Matrix.mul_apply, Finset.mul_sum]
            congr 1; ext c; rw [Matrix.conjTranspose_apply]; ring
        _ = ∑ b : ZMod 2, star (ψ (e.symm (f, b))) * φ (e.symm (f, b)) := by
            congr 1; ext b
            rw [hU]; simp [Matrix.one_apply]
    have hcoord : ∀ f c, e.symm (f, c) q = c := fun f c => by simp [e]
    have hterm' : ∀ f : {i : Fin N // i ≠ q} → ZMod 2,
        ∑ c : ZMod 2,
          (∑ b' : ZMod 2, U.1 (e.symm (f, c) q) b' * φ (Function.update (e.symm (f, c)) q b')) *
          (∑ b : ZMod 2, star (U.1 (e.symm (f, c) q) b) * star (ψ (Function.update (e.symm (f, c)) q b))) =
        ∑ b : ZMod 2, φ (e.symm (f, b)) * star (ψ (e.symm (f, b))) := by
      intro f; simp_rw [hcoord]
      refine (Finset.sum_congr rfl fun c _ => ?_).trans ((hterm f).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
      rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    refine (Finset.sum_congr rfl fun f _ => hterm' f).trans ?_
    exact (Fintype.sum_prod_type (fun p => φ.ofLp (e.symm p) * star (ψ.ofLp (e.symm p)))).symm.trans
      (e.symm.sum_comp (fun x => φ.ofLp x * star (ψ.ofLp x)))
  | two q1 q2 hne U =>
    have hU : U.1ᴴ * U.1 = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp U.2; rwa [Matrix.star_eq_conjTranspose] at this
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, applyLocalGate,
      Pi.star_apply, star_sum, star_mul']
    let e : (Fin N → ZMod 2) ≃ ({i : Fin N // i ≠ q1 ∧ i ≠ q2} → ZMod 2) × (ZMod 2 × ZMod 2) :=
      { toFun := fun x => (fun i => x i.1, (x q1, x q2))
        invFun := fun p i => if h1 : i = q1 then p.2.1 else if h2 : i = q2 then p.2.2 else p.1 ⟨i, h1, h2⟩
        left_inv := fun x => by
          ext i
          by_cases h1 : i = q1
          · subst h1; simp
          · by_cases h2 : i = q2
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨f, b1, b2⟩ => by
          refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
          · simp [i.2.1, i.2.2]
          · simp
          · simp [hne.symm] }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ f : {i : Fin N // i ≠ q1 ∧ i ≠ q2} → ZMod 2,
        ∑ c : ZMod 2 × ZMod 2,
          (∑ p : ZMod 2 × ZMod 2,
            star (ψ (Function.update (Function.update (e.symm (f, c)) q1 p.1) q2 p.2)) * star (U.1 c p)) *
          (∑ p' : ZMod 2 × ZMod 2,
            U.1 c p' * φ (Function.update (Function.update (e.symm (f, c)) q1 p'.1) q2 p'.2)) =
        ∑ p : ZMod 2 × ZMod 2, star (ψ (e.symm (f, p))) * φ (e.symm (f, p)) := by
      intro f
      have hupd : ∀ c p : ZMod 2 × ZMod 2,
          Function.update (Function.update (e.symm (f, c)) q1 p.1) q2 p.2 = e.symm (f, p) := by
        intro c p; ext i
        by_cases h2 : i = q2
        · subst h2; simp [e, hne.symm]
        · by_cases h1 : i = q1
          · subst h1; simp [e, h2]
          · simp [e, h1, h2]
      simp_rw [hupd, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ p : ZMod 2 × ZMod 2, ∑ c : ZMod 2 × ZMod 2, ∑ p' : ZMod 2 × ZMod 2,
            star (ψ (e.symm (f, p))) * star (U.1 c p) * (U.1 c p' * φ (e.symm (f, p')))
          = ∑ p : ZMod 2 × ZMod 2, ∑ p' : ZMod 2 × ZMod 2,
              (star (ψ (e.symm (f, p))) * φ (e.symm (f, p'))) * ((U.1ᴴ * U.1) p p') := by
            congr 1; ext p; rw [Finset.sum_comm]; congr 1; ext p'
            rw [Matrix.mul_apply, Finset.mul_sum]
            congr 1; ext c; rw [Matrix.conjTranspose_apply]; ring
        _ = ∑ p : ZMod 2 × ZMod 2, star (ψ (e.symm (f, p))) * φ (e.symm (f, p)) := by
            congr 1; ext p; rw [hU]; simp [Matrix.one_apply]
    have hcoord_all : ∀ f c, (e.symm (f, c) q1, e.symm (f, c) q2) = c := fun f c =>
      Prod.ext (by simp [e]) (by simp [e, hne.symm])
    have heq : ∀ f : {i : Fin N // i ≠ q1 ∧ i ≠ q2} → ZMod 2,
        ∑ c : ZMod 2 × ZMod 2,
          (∑ p' : ZMod 2 × ZMod 2,
            U.1 (e.symm (f, c) q1, e.symm (f, c) q2) p' *
            φ (Function.update (Function.update (e.symm (f, c)) q1 p'.1) q2 p'.2)) *
          (∑ p : ZMod 2 × ZMod 2,
            star (U.1 (e.symm (f, c) q1, e.symm (f, c) q2) p) *
            star (ψ (Function.update (Function.update (e.symm (f, c)) q1 p.1) q2 p.2))) =
        ∑ p : ZMod 2 × ZMod 2, φ (e.symm (f, p)) * star (ψ (e.symm (f, p))) := by
      intro f; simp_rw [hcoord_all]
      refine (Finset.sum_congr rfl fun c _ => ?_).trans ((hterm f).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
      rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    refine (Finset.sum_congr rfl fun f _ => heq f).trans ?_
    exact (Fintype.sum_prod_type (fun p => φ.ofLp (e.symm p) * star (ψ.ofLp (e.symm p)))).symm.trans
      (e.symm.sum_comp (fun x => φ.ofLp x * star (ψ.ofLp x)))

private def invLocalGate {N : ℕ} : LocalGate N → LocalGate N
  | .single q U => .single q ⟨U.1ᴴ, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have := Matrix.mem_unitaryGroup_iff'.mp U.2; rwa [Matrix.star_eq_conjTranspose] at this⟩
  | .two q1 q2 hne U => .two q1 q2 hne ⟨U.1ᴴ, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have := Matrix.mem_unitaryGroup_iff'.mp U.2; rwa [Matrix.star_eq_conjTranspose] at this⟩

private lemma applyLocalGate_inv_right {N : ℕ} (g : LocalGate N) (ψ : QState N) :
    applyLocalGate g (applyLocalGate (invLocalGate g) ψ) = ψ := by
  cases g with
  | single q U =>
    have hU : U.1 * U.1ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp U.2; rwa [Matrix.star_eq_conjTranspose] at this
    ext x; simp only [applyLocalGate, invLocalGate, WithLp.ofLp_toLp]
    have hq : ∀ b : ZMod 2, Function.update x q b q = b := fun b => Function.update_self q b x
    simp_rw [hq]
    calc ∑ b : ZMod 2, U.1 (x q) b * ∑ c : ZMod 2, U.1ᴴ b c * ψ (Function.update (Function.update x q b) q c)
        = ∑ c : ZMod 2, ((U.1 * U.1ᴴ) (x q) c) * ψ (Function.update x q c) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; ext c
          rw [Matrix.mul_apply, Finset.sum_mul]
          congr 1; ext b; rw [Function.update_idem]; ring
      _ = ψ x := by rw [hU]; simp [Matrix.one_apply]
  | two q1 q2 hne U =>
    have hU : U.1 * U.1ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp U.2; rwa [Matrix.star_eq_conjTranspose] at this
    ext x; simp only [applyLocalGate, invLocalGate, WithLp.ofLp_toLp]
    have hcoord : ∀ b : ZMod 2 × ZMod 2,
        (Function.update (Function.update x q1 b.1) q2 b.2 q1,
         Function.update (Function.update x q1 b.1) q2 b.2 q2) = b := by
      intro b; exact Prod.ext (by simp [hne]) (by simp)
    have hupd : ∀ b c : ZMod 2 × ZMod 2,
        Function.update (Function.update (Function.update (Function.update x q1 b.1) q2 b.2) q1 c.1) q2 c.2 =
        Function.update (Function.update x q1 c.1) q2 c.2 := by
      intro b c; ext i
      by_cases h2 : i = q2
      · subst h2; simp
      · by_cases h1 : i = q1
        · subst h1; simp [h2]
        · simp [h1, h2]
    calc ∑ b : ZMod 2 × ZMod 2, U.1 (x q1, x q2) b *
            ∑ c : ZMod 2 × ZMod 2, U.1ᴴ (Function.update (Function.update x q1 b.1) q2 b.2 q1,
              Function.update (Function.update x q1 b.1) q2 b.2 q2) c *
              ψ (Function.update (Function.update (Function.update (Function.update x q1 b.1) q2 b.2) q1 c.1) q2 c.2)
        = ∑ c : ZMod 2 × ZMod 2, ((U.1 * U.1ᴴ) (x q1, x q2) c) *
            ψ (Function.update (Function.update x q1 c.1) q2 c.2) := by
          simp_rw [hcoord, hupd, Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; ext c
          rw [Matrix.mul_apply, Finset.sum_mul]
          congr 1; ext b; ring
      _ = ψ x := by
          rw [hU]; simp [Matrix.one_apply]

private lemma applyLocalGate_inv_left {N : ℕ} (g : LocalGate N) (ψ : QState N) :
    applyLocalGate (invLocalGate g) (applyLocalGate g ψ) = ψ := by
  have h := applyLocalGate_inv_right (invLocalGate g) ψ
  have hinv : invLocalGate (invLocalGate g) = g := by
    cases g <;> simp [invLocalGate, Matrix.conjTranspose_conjTranspose]
  rwa [hinv] at h

private lemma applyLocalGate_comm_disjoint {N : ℕ} {g1 g2 : LocalGate N}
    (hd : Disjoint g1.support g2.support) (ψ : QState N) :
    applyLocalGate g1 (applyLocalGate g2 ψ) = applyLocalGate g2 (applyLocalGate g1 ψ) := by
  cases g1 with
  | single q1 U1 =>
    cases g2 with
    | single q2 U2 =>
      have hne : q1 ≠ q2 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q1 ∈ _) (by simp [LocalGate.support] : q1 ∈ _)
      ext x; simp only [applyLocalGate, WithLp.ofLp_toLp, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; ext b2; congr 1; ext b1
      simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]; ring
    | two q2 q3 h23 U2 =>
      have h12 : q1 ≠ q2 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q1 ∈ _) (by simp [LocalGate.support] : q1 ∈ _)
      have h13 : q1 ≠ q3 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q1 ∈ _) (by simp [LocalGate.support] : q1 ∈ _)
      ext x; simp only [applyLocalGate, WithLp.ofLp_toLp, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; ext p; congr 1; ext b1
      have hup : Function.update (Function.update (Function.update x q1 b1) q2 p.1) q3 p.2 =
          Function.update (Function.update (Function.update x q2 p.1) q3 p.2) q1 b1 := by
        rw [Function.update_comm h12, Function.update_comm h13]
      simp only [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
        Function.update_of_ne h12, Function.update_of_ne h13, hup]; ring
  | two q1 q2 h12 U1 =>
    cases g2 with
    | single q3 U2 =>
      have h13 : q1 ≠ q3 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q1 ∈ _) (by simp [LocalGate.support] : q1 ∈ _)
      have h23 : q2 ≠ q3 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q2 ∈ _) (by simp [LocalGate.support] : q2 ∈ _)
      ext x; simp only [applyLocalGate, WithLp.ofLp_toLp, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; ext b3; congr 1; ext p
      have hup : Function.update (Function.update (Function.update x q1 p.1) q2 p.2) q3 b3 =
          Function.update (Function.update (Function.update x q3 b3) q1 p.1) q2 p.2 := by
        rw [Function.update_comm h23, Function.update_comm h13]
      simp only [Function.update_of_ne h13.symm, Function.update_of_ne h23.symm,
        Function.update_of_ne h13, Function.update_of_ne h23, hup]; ring
    | two q3 q4 h34 U2 =>
      have h13 : q1 ≠ q3 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q1 ∈ _) (by simp [LocalGate.support] : q1 ∈ _)
      have h14 : q1 ≠ q4 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q1 ∈ _) (by simp [LocalGate.support] : q1 ∈ _)
      have h23 : q2 ≠ q3 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q2 ∈ _) (by simp [LocalGate.support] : q2 ∈ _)
      have h24 : q2 ≠ q4 := by
        intro h; subst h
        exact Finset.disjoint_left.mp hd (by simp [LocalGate.support] : q2 ∈ _) (by simp [LocalGate.support] : q2 ∈ _)
      ext x; simp only [applyLocalGate, WithLp.ofLp_toLp, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; ext p2; congr 1; ext p1
      have hup : Function.update (Function.update (Function.update (Function.update x q1 p1.1) q2 p1.2) q3 p2.1) q4 p2.2 =
          Function.update (Function.update (Function.update (Function.update x q3 p2.1) q4 p2.2) q1 p1.1) q2 p1.2 := by
        ext i
        by_cases ha : i = q1 <;> [subst ha; by_cases hb : i = q2 <;> [subst hb; by_cases hc : i = q3 <;> [subst hc; by_cases hd' : i = q4 <;> [subst hd'; skip]]]]
        all_goals simp_all
      simp only [Function.update_of_ne h13, Function.update_of_ne h14, Function.update_of_ne h23,
        Function.update_of_ne h24, Function.update_of_ne h13.symm, Function.update_of_ne h14.symm,
        Function.update_of_ne h23.symm, Function.update_of_ne h24.symm, hup]; ring

private def SupportedOn {N : ℕ} (S : Finset (Fin N)) (O : QState N →ₗ[ℂ] QState N) : Prop :=
  ∃ M : (S → ZMod 2) → (S → ZMod 2) → ℂ, ∀ (ψ : QState N) (x : Fin N → ZMod 2),
    (O ψ) x = ∑ u : S → ZMod 2, M (fun i => x i.1) u *
      ψ (fun q => if h : q ∈ S then u ⟨q, h⟩ else x q)

private lemma localGate_lin {N : ℕ} (g : LocalGate N) :
    ∃ L : QState N →ₗ[ℂ] QState N, ∀ ψ, L ψ = applyLocalGate g ψ := by
  cases g with
  | single q U =>
    refine ⟨{ toFun := applyLocalGate (.single q U)
              map_add' := fun ψ φ => by ext x; simp [applyLocalGate, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c ψ => by ext x; simp [applyLocalGate, Finset.mul_sum]; congr 1; ext b; ring },
      fun _ => rfl⟩
  | two q1 q2 hne U =>
    refine ⟨{ toFun := applyLocalGate (.two q1 q2 hne U)
              map_add' := fun ψ φ => by ext x; simp [applyLocalGate, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c ψ => by ext x; simp [applyLocalGate, Finset.mul_sum]; congr 1; ext p; ring },
      fun _ => rfl⟩

private lemma pauliZ_supportedOn {N : ℕ} (w : Fin N) :
    SupportedOn {w}
      { toFun := pauliZOp w
        map_add' := fun ψ φ => by ext x; simp [pauliZOp, mul_add]
        map_smul' := fun c ψ => by ext x; simp [pauliZOp] } := by
  refine ⟨fun u v => if u = v then (if u ⟨w, by simp⟩ = 0 then 1 else -1) else 0, ?_⟩
  intro ψ x; simp only [pauliZOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single (fun i => x i.1)]
  · simp
  · intro u _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma supportedOn_mono {N : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T)
    {O : QState N →ₗ[ℂ] QState N} (hO : SupportedOn S O) : SupportedOn T O := by
  rcases hO with ⟨M, hM⟩
  let r (f : T → ZMod 2) : S → ZMod 2 := fun i => f ⟨i.1, hST i.2⟩
  refine ⟨fun u v => if (∀ i : T, i.1 ∉ S → u i = v i) then M (r u) (r v) else 0, ?_⟩
  intro ψ x; rw [hM]
  let e : (T → ZMod 2) ≃ (S → ZMod 2) × ({i : T // i.1 ∉ S} → ZMod 2) :=
    { toFun := fun v => (r v, fun j => v j.1)
      invFun := fun p i => if h : i.1 ∈ S then p.1 ⟨i.1, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun v => funext fun i => by by_cases h : i.1 ∈ S <;> simp [r, h]
      right_inv := fun ⟨u, w⟩ =>
        Prod.ext (funext fun i => by simp [r, i.2]) (funext fun j => by simp [j.2]) }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (fun j => x j.1.1)]
  · have hru : r (e.symm (u, fun j => x j.1.1)) = u := funext fun i => by simp [r, e, i.2]
    have hcond : ∀ i : T, i.1 ∉ S → x i.1 = e.symm (u, fun j => x j.1.1) i :=
      fun i hi => by simp [e, hi]
    have hx : (fun q => if h : q ∈ T then e.symm (u, fun j => x j.1.1) ⟨q, h⟩ else x q) =
        (fun q => if h : q ∈ S then u ⟨q, h⟩ else x q) := by
      ext q; by_cases hq : q ∈ S
      · simp [hq, hST hq, e]
      · by_cases ht : q ∈ T <;> simp [hq, ht, e]
    simp only [hru, hx, ite_eq_left hcond, r]
  · intro w _ hw
    have : ¬ ∀ i : T, i.1 ∉ S → x i.1 = e.symm (u, w) i := by
      intro hall; apply hw; funext j; simpa [e, j.2] using (hall j.1 j.2).symm
    simp only [this, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma conj_localGate_supportedOn {N : ℕ} {S : Finset (Fin N)}
    (g : LocalGate N) {O : QState N →ₗ[ℂ] QState N} (hO : SupportedOn S O) :
    ∃ O' : QState N →ₗ[ℂ] QState N,
      (∀ ψ, O' ψ = applyLocalGate g (O (applyLocalGate (invLocalGate g) ψ))) ∧
      SupportedOn (if Disjoint S g.support then S else S ∪ g.support) O' := by
  rcases localGate_lin g with ⟨Lg, hLg⟩
  rcases localGate_lin (invLocalGate g) with ⟨Li, hLi⟩
  refine ⟨Lg.comp (O.comp Li), fun ψ => by simp [hLg, hLi], ?_⟩
  by_cases hd : Disjoint S g.support
  · rw [ite_eq_left hd]
    rcases hO with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro ψ x
    -- Since g is disjoint from S, Lg commutes with O
    simp only [LinearMap.comp_apply, hLg, hLi]
    have hcomm : ∀ (f : Fin N → ZMod 2),
        (applyLocalGate g (O (applyLocalGate (invLocalGate g) ψ))) f =
        ∑ u : S → ZMod 2, M (fun i => f i.1) u *
          (applyLocalGate g (applyLocalGate (invLocalGate g) ψ))
            (fun q => if h : q ∈ S then u ⟨q, h⟩ else f q) := by
      intro f
      cases g with
      | single q U =>
        have hq : q ∉ S := fun h => Finset.disjoint_left.mp hd h (by simp [LocalGate.support])
        simp only [applyLocalGate, hM, Finset.mul_sum]
        rw [Finset.sum_comm]; congr 1; ext u
        have h1 : ∀ b : ZMod 2, (fun i : S => Function.update f q b i.1) = fun i : S => f i.1 := by
          intro b; funext i
          have hne : i.1 ≠ q := fun h => hq (by rw [← h]; exact i.2)
          exact Function.update_of_ne hne b f
        have h2 : ∀ b : ZMod 2,
            (fun q' => if h : q' ∈ S then u ⟨q', h⟩ else Function.update f q b q') =
            Function.update (fun q' => if h : q' ∈ S then u ⟨q', h⟩ else f q') q b := by
          intro b; funext q'; by_cases h' : q' = q
          · subst h'; simp [hq]
          · by_cases hs : q' ∈ S <;> simp [hs, h']
        simp_rw [h1, h2]
        simp only [hq, ↓reduceDIte]
        refine Finset.sum_congr rfl fun b _ => by ring
      | two q1 q2 hne U =>
        have hq1 : q1 ∉ S := fun h => Finset.disjoint_left.mp hd h (by simp [LocalGate.support])
        have hq2 : q2 ∉ S := fun h => Finset.disjoint_left.mp hd h (by simp [LocalGate.support])
        simp only [applyLocalGate, hM, Finset.mul_sum]
        rw [Finset.sum_comm]; congr 1; ext u
        have h1 : ∀ p : ZMod 2 × ZMod 2,
            (fun i : S => Function.update (Function.update f q1 p.1) q2 p.2 i.1) = fun i : S => f i.1 := by
          intro p; funext i
          have hne2 : i.1 ≠ q2 := fun h => hq2 (by rw [← h]; exact i.2)
          have hne1 : i.1 ≠ q1 := fun h => hq1 (by rw [← h]; exact i.2)
          rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
        have h2 : ∀ p : ZMod 2 × ZMod 2,
            (fun q' => if h : q' ∈ S then u ⟨q', h⟩ else Function.update (Function.update f q1 p.1) q2 p.2 q') =
            Function.update (Function.update (fun q' => if h : q' ∈ S then u ⟨q', h⟩ else f q') q1 p.1) q2 p.2 := by
          intro p; funext q'
          by_cases h2' : q' = q2
          · subst h2'; simp [hq2]
          · by_cases h1' : q' = q1
            · subst h1'; simp [hq1, h2']
            · by_cases hs : q' ∈ S <;> simp [hs, h1', h2']
        simp_rw [h1, h2]
        simp only [hq1, hq2, ↓reduceDIte]
        refine Finset.sum_congr rfl fun p _ => by ring
    rw [hcomm x]
    simp_rw [applyLocalGate_inv_right]
  · rw [ite_eq_right hd]
    -- Both Lg, O, Li are supported on T = S ∪ g.support
    have comp_supp : ∀ {T : Finset (Fin N)} {A B : QState N →ₗ[ℂ] QState N},
        SupportedOn T A → SupportedOn T B → SupportedOn T (A.comp B) := by
      intro T A B ⟨MA, hMA⟩ ⟨MB, hMB⟩
      refine ⟨fun u w => ∑ v : T → ZMod 2, MA u v * MB v w, ?_⟩
      intro ψ x; simp only [LinearMap.comp_apply, hMA, hMB, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; ext w
      simp only [Finset.sum_mul]
      congr 1; ext v
      have h1 : (fun i : T => if h : i.1 ∈ T then v ⟨i.1, h⟩ else x i.1) = v := by ext i; simp [i.2]
      have h2 : (fun q => if h : q ∈ T then w ⟨q, h⟩ else if h' : q ∈ T then v ⟨q, h'⟩ else x q) =
          (fun q => if h : q ∈ T then w ⟨q, h⟩ else x q) := by ext q; by_cases hq : q ∈ T <;> simp [hq]
      rw [h1, h2]; ring
    have gate_supp : ∀ (g' : LocalGate N) {L : QState N →ₗ[ℂ] QState N},
        (∀ ψ, L ψ = applyLocalGate g' ψ) → SupportedOn g'.support L := by
      intro g' L hL
      cases g' with
      | single q U =>
        refine ⟨fun u v => U.1 (u ⟨q, by simp [LocalGate.support]⟩) (v ⟨q, by simp [LocalGate.support]⟩), ?_⟩
        intro ψ x; simp only [hL, applyLocalGate]
        let e : (({q} : Finset (Fin N)) → ZMod 2) ≃ ZMod 2 :=
          { toFun := fun u => u ⟨q, Finset.mem_singleton_self q⟩
            invFun := fun b _ => b
            left_inv := fun u => funext fun i => by
              have hi : i = ⟨q, Finset.mem_singleton_self q⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
              rw [hi]
            right_inv := fun _ => rfl }
        refine (Fintype.sum_equiv e _ _ fun u => ?_).symm
        dsimp only [e, Equiv.coe_fn_mk]
        congr 1; apply congrArg ψ.ofLp; funext i
        by_cases h : i = q
        · subst h; simp [LocalGate.support]
        · simp [h, LocalGate.support]
      | two q1 q2 hne U =>
        let e : (({q1, q2} : Finset (Fin N)) → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
          { toFun := fun u => (u ⟨q1, by simp⟩, u ⟨q2, by simp⟩)
            invFun := fun p i => if i.1 = q1 then p.1 else p.2
            left_inv := fun u => funext fun i => by
              rcases Finset.mem_insert.mp i.2 with h1 | h2
              · have hi : i = ⟨q1, by simp⟩ := Subtype.ext h1; simp [hi]
              · have hi : i = ⟨q2, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp h2)
                simp [hi, hne.symm]
            right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp [hne.symm]) }
        refine ⟨fun u v => U.1 (e u) (e v), ?_⟩
        intro ψ x; simp only [hL, applyLocalGate]
        refine (Fintype.sum_equiv e _ _ fun u => ?_).symm
        congr 1; apply congrArg ψ.ofLp; funext i
        by_cases h2 : i = q2
        · subst h2; simp [e, hne.symm, LocalGate.support]
        · by_cases h1 : i = q1
          · subst h1; simp [e, h2, LocalGate.support]
          · simp [h1, h2, LocalGate.support]
    have hinv_supp : (invLocalGate g).support = g.support := by cases g <;> rfl
    have hLgS := supportedOn_mono (T := S ∪ g.support) Finset.subset_union_right (gate_supp g hLg)
    have hOS := supportedOn_mono (T := S ∪ g.support) Finset.subset_union_left hO
    have hLiS := supportedOn_mono (T := S ∪ g.support) (hinv_supp ▸ Finset.subset_union_right) (gate_supp (invLocalGate g) hLi)
    exact comp_supp hLgS (comp_supp hOS hLiS)

/-- Layer lightcone expansion: conjugating by a disjoint layer of `U(2)/U(4)` gates at most doubles `|S|`. -/
private lemma conj_layer_lightcone {N : ℕ} (L : GateLayer N) (S : Finset (Fin N))
    (O : QState N →ₗ[ℂ] QState N) (hO : SupportedOn S O) :
    ∃ (S' : Finset (Fin N)) (O' : QState N →ₗ[ℂ] QState N),
      S'.card ≤ 2 * S.card ∧
      (∀ ψ, O' ψ = L.gates.foldl (fun s g => applyLocalGate g s)
        (O (L.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) ψ))) ∧
      SupportedOn S' O' := by
  have haux : ∀ (gs : List (LocalGate N)),
      gs.Pairwise (fun a b => Disjoint a.support b.support) →
      ∀ (S0 : Finset (Fin N)) (O0 : QState N →ₗ[ℂ] QState N), SupportedOn S0 O0 →
      ∃ (S' : Finset (Fin N)) (O' : QState N →ₗ[ℂ] QState N),
        S'.card ≤ S0.card + (gs.filter fun g => ¬ Disjoint S0 g.support).length ∧
        (∀ ψ, O' ψ = gs.foldl (fun s g => applyLocalGate g s)
          (O0 (gs.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) ψ))) ∧
        SupportedOn S' O' := by
    intro gs; induction gs with
    | nil =>
      intro _ S0 O0 hO0; exact ⟨S0, O0, by simp, fun _ => rfl, hO0⟩
    | cons g rest ih =>
      intro hpw S0 O0 hO0
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hdisj, hpw_rest⟩
      rcases ih hpw_rest S0 O0 hO0 with ⟨Sr, Or, hSr_card, hOr_eq, hOr_supp⟩
      -- g is disjoint from every gate in rest!
      -- Step g outside: first show S0 ⊆ Sr? Even simpler: conjugate O0 by g first!
      rcases conj_localGate_supportedOn g hO0 with ⟨Og, hOg_eq, hOg_supp⟩
      set Sg := if Disjoint S0 g.support then S0 else S0 ∪ g.support
      have hgate_disj_rest : ∀ g' ∈ rest, Disjoint g.support g'.support := hdisj
      -- Note g' ∈ rest doesn't affect g.support ∩ S0!
      have hfilter_eq : (rest.filter fun g' => ¬ Disjoint Sg g'.support) =
          (rest.filter fun g' => ¬ Disjoint S0 g'.support) := by
        apply List.filter_congr; intro g' hg'
        have hd := hgate_disj_rest g' hg'
        by_cases h0 : Disjoint S0 g.support
        · simp [Sg, h0]
        · simp only [Sg, h0, ↓reduceIte, Finset.disjoint_union_left]
          simp [hd]
      rcases ih hpw_rest Sg Og hOg_supp with ⟨S', O', hS'_card, hO'_eq, hO'_supp⟩
      have hcard_Sg : Sg.card ≤ S0.card + (if Disjoint S0 g.support then 0 else 1) := by
        by_cases h0 : Disjoint S0 g.support
        · simp [Sg, h0]
        · simp only [Sg, h0, ↓reduceIte]
          cases g with
          | single q U =>
            have hq : q ∈ S0 := by
              by_contra hn; apply h0; simp [LocalGate.support, hn]
            have : S0 ∪ {q} = S0 := Finset.union_eq_left.mpr (by simpa)
            simp [LocalGate.support, this]
          | two q1 q2 hne U =>
            by_cases h1 : q1 ∈ S0
            · calc (S0 ∪ {q1, q2}).card ≤ S0.card + ({q2} : Finset (Fin N)).card := by
                    have : S0 ∪ {q1, q2} = S0 ∪ {q2} := by
                      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro (hi | rfl | rfl)
                        · exact .inl hi
                        · exact .inl h1
                        · exact .inr rfl
                      · rintro (hi | rfl)
                        · exact .inl hi
                        · exact .inr (.inr rfl)
                    rw [this]; exact Finset.card_union_le _ _
                _ = S0.card + 1 := by simp
            · have h2 : q2 ∈ S0 := by
                by_contra hn; apply h0
                simp only [LocalGate.support, Finset.disjoint_right, Finset.mem_insert, Finset.mem_singleton]
                rintro x (rfl | rfl) <;> assumption
              calc (S0 ∪ {q1, q2}).card ≤ S0.card + ({q1} : Finset (Fin N)).card := by
                    have : S0 ∪ {q1, q2} = S0 ∪ {q1} := by
                      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro (hi | rfl | rfl)
                        · exact .inl hi
                        · exact .inr rfl
                        · exact .inl h2
                      · rintro (hi | rfl)
                        · exact .inl hi
                        · exact .inr (.inl rfl)
                    rw [this]; exact Finset.card_union_le _ _
                _ = S0.card + 1 := by simp
      have hcomm_fwd : ∀ (gs' : List (LocalGate N)), (∀ g' ∈ gs', Disjoint g.support g'.support) →
          ∀ ψ, gs'.foldl (fun s g' => applyLocalGate g' s) (applyLocalGate g ψ) =
               applyLocalGate g (gs'.foldl (fun s g' => applyLocalGate g' s) ψ) := by
        intro gs'; induction gs' with
        | nil => intro _ _; rfl
        | cons g' rs ihr =>
          intro hds ψ; simp only [List.foldl_cons]
          rw [(applyLocalGate_comm_disjoint (hds g' (by simp)) ψ).symm]
          exact ihr (fun x hx => hds x (by simp [hx])) _
      have hcomm_inv : ∀ (gs' : List (LocalGate N)), (∀ g' ∈ gs', Disjoint g.support g'.support) →
          ∀ ψ, applyLocalGate (invLocalGate g) (gs'.reverse.foldl (fun s g' => applyLocalGate (invLocalGate g') s) ψ) =
               (gs' ++ [g]).reverse.foldl (fun s g' => applyLocalGate (invLocalGate g') s) ψ := by
        intro gs' hds ψ
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
        have hcomm_rev : ∀ (rs : List (LocalGate N)),
            (∀ g' ∈ rs, Disjoint g.support g'.support) →
            ∀ φ, applyLocalGate (invLocalGate g) (rs.foldl (fun s g' => applyLocalGate (invLocalGate g') s) φ) =
                 rs.foldl (fun s g' => applyLocalGate (invLocalGate g') s) (applyLocalGate (invLocalGate g) φ) := by
          intro rs; induction rs with
          | nil => intro _ _; rfl
          | cons g' ts iht =>
            intro hds' φ; simp only [List.foldl_cons]
            rw [iht (fun x hx => hds' x (by simp [hx]))]
            congr 1
            have hsup : Disjoint (invLocalGate g).support (invLocalGate g').support := by
              have h1 : (invLocalGate g).support = g.support := by cases g <;> rfl
              have h2 : (invLocalGate g').support = g'.support := by cases g' <;> rfl
              rw [h1, h2]; exact hds' g' (by simp)
            exact applyLocalGate_comm_disjoint hsup φ
        exact hcomm_rev gs'.reverse (fun x hx => hds x (List.mem_reverse.mp hx)) ψ
      refine ⟨S', O', ?_, ?_, hO'_supp⟩
      · rw [hfilter_eq] at hS'_card
        have hlen : ((g :: rest).filter fun g' => ¬ Disjoint S0 g'.support).length =
            (if Disjoint S0 g.support then 0 else 1) + (rest.filter fun g' => ¬ Disjoint S0 g'.support).length := by
          by_cases h0 : Disjoint S0 g.support
          · rw [ite_eq_left h0, List.filter_cons_of_neg (by simp [h0])]; omega
          · rw [ite_eq_right h0, List.filter_cons_of_pos (by simp [h0]), List.length_cons]; omega
        rw [hlen]
        by_cases h0 : Disjoint S0 g.support
        · simp only [Sg, ite_eq_left h0] at hS'_card ⊢; omega
        · simp only [Sg, ite_eq_right h0] at hS'_card ⊢
          have hc : (S0 ∪ g.support).card ≤ S0.card + 1 := by
            cases g with
            | single q _ =>
              calc (S0 ∪ {q}).card ≤ S0.card + ({q} : Finset (Fin N)).card := Finset.card_union_le _ _
                _ = S0.card + 1 := by simp
            | two q1 q2 _ _ =>
              by_cases h1 : q1 ∈ S0
              · have : S0 ∪ {q1, q2} = S0 ∪ {q2} := by
                  ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro (hi | rfl | rfl)
                    · exact .inl hi
                    · exact .inl h1
                    · exact .inr rfl
                  · rintro (hi | rfl)
                    · exact .inl hi
                    · exact .inr (.inr rfl)
                calc (S0 ∪ {q1, q2}).card = (S0 ∪ {q2}).card := by rw [this]
                  _ ≤ S0.card + 1 := (Finset.card_union_le _ _).trans (by simp)
              · have h2 : q2 ∈ S0 := by
                  by_contra hn; apply h0
                  simp only [LocalGate.support, Finset.disjoint_right, Finset.mem_insert, Finset.mem_singleton]
                  rintro x (rfl | rfl) <;> assumption
                have : S0 ∪ {q1, q2} = S0 ∪ {q1} := by
                  ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro (hi | rfl | rfl)
                    · exact .inl hi
                    · exact .inr rfl
                    · exact .inl h2
                  · rintro (hi | rfl)
                    · exact .inl hi
                    · exact .inr (.inl rfl)
                calc (S0 ∪ {q1, q2}).card = (S0 ∪ {q1}).card := by rw [this]
                  _ ≤ S0.card + 1 := (Finset.card_union_le _ _).trans (by simp)
          omega
      · intro ψ
        rw [hO'_eq ψ]
        simp_rw [hOg_eq]
        simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
  rcases haux L.gates L.disjoint S O hO with ⟨S', O', hcard, hEq, hSupp⟩
  -- Each vertex in S lies in at most one gate of L (pairwise disjoint!)
  have hhit_le : (L.gates.filter fun g => ¬ Disjoint S g.support).length ≤ S.card := by
    have hnd : ∀ (gs : List (LocalGate N)) (T : Finset (Fin N)),
        gs.Pairwise (fun a b => Disjoint a.support b.support) →
        (gs.filter fun g => ¬ Disjoint T g.support).length ≤ T.card := by
      intro gs; induction gs with
      | nil => intro T _; simp
      | cons g rs ih =>
        intro T hpw; rw [List.pairwise_cons] at hpw
        by_cases hhit : Disjoint T g.support
        · rw [List.filter_cons_of_neg (by simp [hhit])]; exact ih T hpw.2
        · rw [List.filter_cons_of_pos (by simp [hhit]), List.length_cons]
          have hsub : ∃ x ∈ T, x ∈ g.support := Finset.not_disjoint_iff.mp hhit
          rcases hsub with ⟨x, hxT, hxg⟩
          have hfilt : (rs.filter fun g' => ¬ Disjoint T g'.support) =
              (rs.filter fun g' => ¬ Disjoint (T.erase x) g'.support) := by
            apply List.filter_congr; intro g' hg'
            have hx_not : x ∉ g'.support := fun hx' => Finset.disjoint_left.mp (hpw.1 g' hg') hxg hx'
            simp only [decide_eq_decide]
            constructor <;> intro hn hd
            · exact hn (Finset.disjoint_left.mpr fun y hyT hy' =>
                if hxy : y = x then hx_not (hxy ▸ hy') else Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hxy, hyT⟩) hy')
            · exact hn (hd.mono_left (Finset.erase_subset x T))
          have hcard_er : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hxT
          have hrec := ih (T.erase x) hpw.2
          have : (rs.filter fun g' => ¬ Disjoint T g'.support).length ≤ (T.erase x).card := by
            rw [hfilt]; exact hrec
          omega
    exact hnd L.gates S L.disjoint
  exact ⟨S', O', by omega, hEq, hSupp⟩

private lemma applyLayer_inv_right {N : ℕ} (L : GateLayer N) (ψ : QState N) :
    L.gates.foldl (fun s g => applyLocalGate g s)
      (L.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) ψ) = ψ := by
  have h : ∀ (gs : List (LocalGate N)) (φ : QState N),
      gs.foldl (fun s g => applyLocalGate g s)
        (gs.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) φ) = φ := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g rs ih =>
      intro φ
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [applyLocalGate_inv_right, ih]
  exact h L.gates ψ

private lemma applyLayer_unitary {N : ℕ} (L : GateLayer N) (ψ φ : QState N) :
    @inner ℂ _ _ (L.gates.foldl (fun s g => applyLocalGate g s) ψ)
                 (L.gates.foldl (fun s g => applyLocalGate g s) φ) = @inner ℂ _ _ ψ φ := by
  have h : ∀ (gs : List (LocalGate N)) (a b : QState N),
      @inner ℂ _ _ (gs.foldl (fun s g => applyLocalGate g s) a)
                   (gs.foldl (fun s g => applyLocalGate g s) b) = @inner ℂ _ _ a b := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g rs ih => intro a b; simp only [List.foldl_cons]; rw [ih, applyLocalGate_unitary]
  exact h L.gates ψ φ

private lemma applyCircuit_unitary {N : ℕ} (C : TwoQubitCircuit N) (ψ φ : QState N) :
    @inner ℂ _ _ (applyCircuit C ψ) (applyCircuit C φ) = @inner ℂ _ _ ψ φ := by
  induction C generalizing ψ φ with
  | nil => rfl
  | cons L rs ih =>
    change @inner ℂ _ _ (applyCircuit rs _) (applyCircuit rs _) = _
    rw [ih, applyLayer_unitary]

private lemma circuit_lightcone {N : ℕ} (C : TwoQubitCircuit N) (w : Fin N) :
    ∃ (S : Finset (Fin N)) (O : QState N →ₗ[ℂ] QState N) (invC : QState N → QState N),
      S.card ≤ 2 ^ C.length ∧
      (∀ ψ, applyCircuit C (invC ψ) = ψ) ∧
      (∀ ψ, O ψ = applyCircuit C (pauliZOp w (invC ψ))) ∧
      SupportedOn S O := by
  induction C with
  | nil =>
    refine ⟨{w},
      { toFun := pauliZOp w
        map_add' := fun ψ φ => by ext x; simp [pauliZOp, mul_add]
        map_smul' := fun c ψ => by ext x; simp [pauliZOp] },
      id, by simp, fun _ => rfl, fun _ => rfl, pauliZ_supportedOn w⟩
  | cons L rs ih =>
    -- Build forward operator for L.gates * ... * rs, wait: applyCircuit (L :: rs) applies L FIRST, then rs!
    -- Apply layer L to Z_w first, then apply rs!
    rcases conj_layer_lightcone L {w}
      { toFun := pauliZOp w
        map_add' := fun ψ φ => by ext x; simp [pauliZOp, mul_add]
        map_smul' := fun c ψ => by ext x; simp [pauliZOp] } (pauliZ_supportedOn w)
      with ⟨S1, O1, hS1_card, hO1_eq, hO1_supp⟩
    -- Generalize ih to arbitrary SupportedOn S0 O0!
    have hgen : ∀ (C' : TwoQubitCircuit N) (S0 : Finset (Fin N)) (O0 : QState N →ₗ[ℂ] QState N),
        SupportedOn S0 O0 →
        ∃ (S' : Finset (Fin N)) (O' : QState N →ₗ[ℂ] QState N) (invC : QState N → QState N),
          S'.card ≤ 2 ^ C'.length * S0.card ∧
          (∀ ψ, applyCircuit C' (invC ψ) = ψ) ∧
          (∀ ψ, O' ψ = applyCircuit C' (O0 (invC ψ))) ∧
          SupportedOn S' O' := by
      intro C'; induction C' with
      | nil => intro S0 O0 hO0; exact ⟨S0, O0, id, by simp, fun _ => rfl, fun _ => rfl, hO0⟩
      | cons L' rs' ih' =>
        intro S0 O0 hO0
        rcases conj_layer_lightcone L' S0 O0 hO0 with ⟨S1', O1', hS1', hO1', hSupp1'⟩
        rcases ih' S1' O1' hSupp1' with ⟨S', O', invR, hS', hinvR, hO', hSupp'⟩
        refine ⟨S', O', fun ψ => L'.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) (invR ψ),
          ?_, ?_, ?_, hSupp'⟩
        · calc S'.card ≤ 2 ^ rs'.length * S1'.card := hS'
            _ ≤ 2 ^ rs'.length * (2 * S0.card) := Nat.mul_le_mul_left _ hS1'
            _ = 2 ^ (L' :: rs').length * S0.card := by simp [pow_succ]; ring
        · intro ψ
          change applyCircuit rs' (L'.gates.foldl (fun s g => applyLocalGate g s)
            (L'.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) (invR ψ))) = ψ
          rw [applyLayer_inv_right, hinvR]
        · intro ψ; rw [hO']
          exact congrArg (applyCircuit rs') (hO1' (invR ψ))
    rcases hgen rs S1 O1 hO1_supp with ⟨S', O', invR, hS', hinvR, hO', hSupp'⟩
    refine ⟨S', O', fun ψ => L.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) (invR ψ),
      ?_, ?_, ?_, hSupp'⟩
    · calc S'.card ≤ 2 ^ rs.length * S1.card := hS'
        _ ≤ 2 ^ rs.length * (2 * ({w} : Finset (Fin N)).card) := Nat.mul_le_mul_left _ hS1_card
        _ = 2 ^ (L :: rs).length := by simp [pow_succ]
    · intro ψ
      change applyCircuit rs (L.gates.foldl (fun s g => applyLocalGate g s)
        (L.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) (invR ψ))) = ψ
      rw [applyLayer_inv_right, hinvR]
    · intro ψ; rw [hO']
      exact congrArg (applyCircuit rs) (hO1_eq (invR ψ))

private lemma inner_supportedOn_tensor {N a : ℕ} {S : Finset (Fin (N + a))}
    {O : QState (N + a) →ₗ[ℂ] QState (N + a)} (hO : SupportedOn S O)
    (φ1 φ2 : QState N) (χ : QState a)
    (hdm : redDM (Finset.univ.filter fun i : Fin N => Fin.castAdd a i ∈ S) φ1 =
           redDM (Finset.univ.filter fun i : Fin N => Fin.castAdd a i ∈ S) φ2) :
    @inner ℂ _ _ (tensorState φ1 χ) (O (tensorState φ1 χ)) =
    @inner ℂ _ _ (tensorState φ2 χ) (O (tensorState φ2 χ)) := by
  rcases hO with ⟨M, hM⟩
  let Sp : Finset (Fin N) := Finset.univ.filter fun i : Fin N => Fin.castAdd a i ∈ S
  let Sa : Finset (Fin a) := Finset.univ.filter fun j : Fin a => Fin.natAdd N j ∈ S
  let eS : (S → ZMod 2) ≃ (Sp → ZMod 2) × (Sa → ZMod 2) :=
    { toFun := fun u => (fun i => u ⟨Fin.castAdd a i.1, (Finset.mem_filter.mp i.2).2⟩,
                         fun j => u ⟨Fin.natAdd N j.1, (Finset.mem_filter.mp j.2).2⟩)
      invFun := fun p q =>
        if h : q.1.1 < N then p.1 ⟨⟨q.1.1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : Fin.castAdd a ⟨q.1.1, h⟩ = q.1 := Fin.ext rfl
          rw [this]; exact q.2⟩⟩
        else p.2 ⟨⟨q.1.1 - N, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : Fin.natAdd N ⟨q.1.1 - N, by omega⟩ = q.1 := Fin.ext (by dsimp; omega)
          rw [this]; exact q.2⟩⟩
      left_inv := fun u => funext fun q => by
        by_cases h : q.1.1 < N
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨up, ua⟩ =>
        Prod.ext (funext fun i => by simp [i.1.2])
          (funext fun j => by
            have hlt : ¬ (N + j.1.1 < N) := by omega
            simp only [Fin.val_natAdd, dite_eq_right hlt]; congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))) }
  let eSc : ({q : Fin (N + a) // q ∉ S} → ZMod 2) ≃
      ({i : Fin N // i ∉ Sp} → ZMod 2) × ({j : Fin a // j ∉ Sa} → ZMod 2) :=
    { toFun := fun w => (fun i => w ⟨Fin.castAdd a i.1, fun h => i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
                         fun j => w ⟨Fin.natAdd N j.1, fun h => j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩)
      invFun := fun p q =>
        if h : q.1.1 < N then p.1 ⟨⟨q.1.1, h⟩, fun h' => q.2 (by
          have : Fin.castAdd a ⟨q.1.1, h⟩ = q.1 := Fin.ext rfl
          rw [← this]; exact (Finset.mem_filter.mp h').2)⟩
        else p.2 ⟨⟨q.1.1 - N, by omega⟩, fun h' => q.2 (by
          have : Fin.natAdd N ⟨q.1.1 - N, by omega⟩ = q.1 := Fin.ext (by dsimp; omega)
          rw [← this]; exact (Finset.mem_filter.mp h').2)⟩
      left_inv := fun w => funext fun q => by
        by_cases h : q.1.1 < N
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨wp, wa⟩ =>
        Prod.ext (funext fun i => by simp [i.1.2])
          (funext fun j => by
            have hlt : ¬ (N + j.1.1 < N) := by omega
            simp only [Fin.val_natAdd, dite_eq_right hlt]; congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))) }
  let splitAll : (Fin (N + a) → ZMod 2) ≃
      ((Sp → ZMod 2) × (Sa → ZMod 2)) × (({i : Fin N // i ∉ Sp} → ZMod 2) × ({j : Fin a // j ∉ Sa} → ZMod 2)) :=
    { toFun := fun x => (eS (fun q => x q.1), eSc (fun q => x q.1))
      invFun := fun p q =>
        if h : q ∈ S then eS.symm p.1 ⟨q, h⟩ else eSc.symm p.2 ⟨q, h⟩
      left_inv := fun x => funext fun q => by by_cases h : q ∈ S <;> simp [h]
      right_inv := fun ⟨u, w⟩ =>
        Prod.ext
          (eS.symm.injective (funext fun q => by simp))
          (eSc.symm.injective (funext fun q => by simp [q.2])) }
  have expand : ∀ φ : QState N,
      @inner ℂ _ _ (tensorState φ χ) (O (tensorState φ χ)) =
      ∑ up : Sp → ZMod 2, ∑ ua : Sa → ZMod 2, ∑ vp : Sp → ZMod 2, ∑ va : Sa → ZMod 2,
        M (eS.symm (up, ua)) (eS.symm (vp, va)) * redDM Sp φ up vp * redDM Sa χ ua va := by
    intro φ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, hM, Finset.sum_mul]
    have hcomm_x : ∀ x : Fin (N + a) → ZMod 2,
        ∑ v : S → ZMod 2, (M (fun i => x i.1) v *
          tensorState φ χ (fun q => if h : q ∈ S then v ⟨q, h⟩ else x q)) * star (tensorState φ χ x) =
        ∑ v : S → ZMod 2, star (tensorState φ χ x) *
          (M (fun i => x i.1) v * tensorState φ χ (fun q => if h : q ∈ S then v ⟨q, h⟩ else x q)) :=
      fun _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hrew : ∀ (up : Sp → ZMod 2) (ua : Sa → ZMod 2)
        (wp : {i : Fin N // i ∉ Sp} → ZMod 2) (wa : {j : Fin a // j ∉ Sa} → ZMod 2),
        (fun i : S => splitAll.symm ((up, ua), (wp, wa)) i.1) = eS.symm (up, ua) := fun up ua wp wa =>
      funext fun i => by simp [splitAll, i.2]
    have hts : ∀ (up : Sp → ZMod 2) (ua : Sa → ZMod 2)
        (wp : {i : Fin N // i ∉ Sp} → ZMod 2) (wa : {j : Fin a // j ∉ Sa} → ZMod 2),
        tensorState φ χ (splitAll.symm ((up, ua), (wp, wa))) =
        φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩) *
        χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩) := by
      intro up ua wp wa; unfold tensorState; dsimp only [WithLp.ofLp_toLp]; congr 1
      · apply congrArg φ.ofLp; funext i; by_cases h : i ∈ Sp
        · have hs : Fin.castAdd a i ∈ S := (Finset.mem_filter.mp h).2
          simp [splitAll, hs, eS, h]
        · have hs : Fin.castAdd a i ∉ S := fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
          simp [splitAll, hs, eSc, h]
      · apply congrArg χ.ofLp; funext j; by_cases h : j ∈ Sa
        · have hs : Fin.natAdd N j ∈ S := (Finset.mem_filter.mp h).2
          have hlt : ¬ (N + j.1 < N) := by omega
          simp only [splitAll, hs, ↓reduceDIte, eS, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hlt,
            Nat.add_sub_cancel_left, Fin.eta, h]
        · have hs : Fin.natAdd N j ∉ S := fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
          have hlt : ¬ (N + j.1 < N) := by omega
          simp only [splitAll, hs, ↓reduceDIte, eSc, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hlt,
            Nat.add_sub_cancel_left, Fin.eta, h]
    let g_fn (x : Fin (N + a) → ZMod 2) : ℂ :=
      ∑ v : S → ZMod 2, star (tensorState φ χ x) *
        (M (fun i => x i.1) v * tensorState φ χ (fun q => if h : q ∈ S then v ⟨q, h⟩ else x q))
    have hstep0 : ∑ x : Fin (N + a) → ZMod 2, ∑ v : S → ZMod 2,
        (M (fun i => x i.1) v * tensorState φ χ (fun q => if h : q ∈ S then v ⟨q, h⟩ else x q)) *
          star (tensorState φ χ x) = ∑ x, g_fn x :=
      Finset.sum_congr rfl fun x _ => hcomm_x x
    rw [hstep0, ← splitAll.symm.sum_comp g_fn, Fintype.sum_prod_type]
    have hstep1 : ∑ u : (Sp → ZMod 2) × (Sa → ZMod 2), ∑ w, g_fn (splitAll.symm (u, w)) =
        ∑ up : Sp → ZMod 2, ∑ ua : Sa → ZMod 2, ∑ vp : Sp → ZMod 2, ∑ va : Sa → ZMod 2,
          ∑ wp : {i : Fin N // i ∉ Sp} → ZMod 2, ∑ wa : {j : Fin a // j ∉ Sa} → ZMod 2,
          M (eS.symm (up, ua)) (eS.symm (vp, va)) *
          (star (φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩)) *
           φ (fun i => if h : i ∈ Sp then vp ⟨i, h⟩ else wp ⟨i, h⟩)) *
          (star (χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩)) *
           χ (fun j => if h : j ∈ Sa then va ⟨j, h⟩ else wa ⟨j, h⟩)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun up _ => Finset.sum_congr rfl fun ua _ => ?_
      let f (wp : {i : Fin N // i ∉ Sp} → ZMod 2) (wa : {j : Fin a // j ∉ Sa} → ZMod 2)
          (vp : Sp → ZMod 2) (va : Sa → ZMod 2) : ℂ :=
        M (eS.symm (up, ua)) (eS.symm (vp, va)) *
        (star (φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩)) *
         φ (fun i => if h : i ∈ Sp then vp ⟨i, h⟩ else wp ⟨i, h⟩)) *
        (star (χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩)) *
         χ (fun j => if h : j ∈ Sa then va ⟨j, h⟩ else wa ⟨j, h⟩))
      have hinner : ∑ w, g_fn (splitAll.symm ((up, ua), w)) = ∑ wp, ∑ wa, ∑ vp, ∑ va, f wp wa vp va := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun wp _ => Finset.sum_congr rfl fun wa _ => ?_
        dsimp only [g_fn]
        rw [← eS.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun vp _ => Finset.sum_congr rfl fun va _ => ?_
        have hrepl : (fun q => if h : q ∈ S then eS.symm (vp, va) ⟨q, h⟩ else splitAll.symm ((up, ua), (wp, wa)) q) =
            splitAll.symm ((vp, va), (wp, wa)) := by
          ext q; by_cases h : q ∈ S <;> simp [splitAll, h]
        rw [hrew up ua wp wa, hrepl, hts up ua wp wa, hts vp va wp wa, star_mul']; dsimp only [f]; ring
      rw [hinner]
      calc ∑ wp, ∑ wa, ∑ vp, ∑ va, f wp wa vp va
          = ∑ wp, ∑ vp, ∑ wa, ∑ va, f wp wa vp va := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ vp, ∑ wp, ∑ wa, ∑ va, f wp wa vp va := Finset.sum_comm
        _ = ∑ vp, ∑ wp, ∑ va, ∑ wa, f wp wa vp va := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ vp, ∑ va, ∑ wp, ∑ wa, f wp wa vp va := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hstep1]
    refine Finset.sum_congr rfl fun up _ => Finset.sum_congr rfl fun ua _ =>
      Finset.sum_congr rfl fun vp _ => Finset.sum_congr rfl fun va _ => ?_
    simp only [redDM]
    symm
    calc M (eS.symm (up, ua)) (eS.symm (vp, va)) *
          (∑ wp : {i : Fin N // i ∉ Sp} → ZMod 2,
            star (φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩)) *
            φ (fun i => if h : i ∈ Sp then vp ⟨i, h⟩ else wp ⟨i, h⟩)) *
          (∑ wa : {j : Fin a // j ∉ Sa} → ZMod 2,
            star (χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩)) *
            χ (fun j => if h : j ∈ Sa then va ⟨j, h⟩ else wa ⟨j, h⟩))
        = M (eS.symm (up, ua)) (eS.symm (vp, va)) *
          ((∑ wp : {i : Fin N // i ∉ Sp} → ZMod 2,
            star (φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩)) *
            φ (fun i => if h : i ∈ Sp then vp ⟨i, h⟩ else wp ⟨i, h⟩)) *
          (∑ wa : {j : Fin a // j ∉ Sa} → ZMod 2,
            star (χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩)) *
            χ (fun j => if h : j ∈ Sa then va ⟨j, h⟩ else wa ⟨j, h⟩))) := mul_assoc _ _ _
      _ = M (eS.symm (up, ua)) (eS.symm (vp, va)) *
          ∑ wp : {i : Fin N // i ∉ Sp} → ZMod 2, ∑ wa : {j : Fin a // j ∉ Sa} → ZMod 2,
            (star (φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩)) *
             φ (fun i => if h : i ∈ Sp then vp ⟨i, h⟩ else wp ⟨i, h⟩)) *
            (star (χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩)) *
             χ (fun j => if h : j ∈ Sa then va ⟨j, h⟩ else wa ⟨j, h⟩)) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun wp _ => Finset.mul_sum ..
      _ = ∑ wp : {i : Fin N // i ∉ Sp} → ZMod 2, ∑ wa : {j : Fin a // j ∉ Sa} → ZMod 2,
            M (eS.symm (up, ua)) (eS.symm (vp, va)) *
            (star (φ (fun i => if h : i ∈ Sp then up ⟨i, h⟩ else wp ⟨i, h⟩)) *
             φ (fun i => if h : i ∈ Sp then vp ⟨i, h⟩ else wp ⟨i, h⟩)) *
            (star (χ (fun j => if h : j ∈ Sa then ua ⟨j, h⟩ else wa ⟨j, h⟩)) *
             χ (fun j => if h : j ∈ Sa then va ⟨j, h⟩ else wa ⟨j, h⟩)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun wp _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun wa _ => (mul_assoc _ _ _).symm
  rw [expand φ1, expand φ2, hdm]

/-- **Tier 1 (`SU(4)`)**: Single-codeword preparation depth bound `d ≤ 2^D` for arbitrary ancillas `a`. -/
theorem su4_single_codeword_depth_bound_proved {N a d : ℕ} (Q : Submodule ℂ (QState N))
    (ψ : QState N) (χ : QState a) (C : TwoQubitCircuit (N + a))
    (hQ : IsCodeSubspace Q d) (hψ : ψ ∈ Q) (hnψ : ‖ψ‖ = 1) (hnχ : ‖χ‖ = 1)
    (hprep : applyCircuit C (WithLp.toLp 2 fun x => if x = 0 then (1 : ℂ) else 0) = tensorState ψ χ) :
    d ≤ 2 ^ C.length := by
  by_contra hlt
  push Not at hlt
  let ket0 : QState (N + a) := WithLp.toLp 2 fun x => if x = 0 then (1 : ℂ) else 0
  have hnorm_ket0 : ‖ket0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ x : Fin (N + a) → ZMod 2, ‖ket0 x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [ket0]
      · intro x _ hx; simp [ket0, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [this]
  have htensor_inner : ∀ (f1 f2 : QState N),
      @inner ℂ _ _ (tensorState f1 χ) (tensorState f2 χ) = @inner ℂ _ _ f1 f2 := by
    intro f1 f2
    have hχ1 : @inner ℂ _ _ χ χ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnχ]; norm_num
    let e : (Fin (N + a) → ZMod 2) ≃ (Fin N → ZMod 2) × (Fin a → ZMod 2) :=
      { toFun := fun x => (fun i => x (Fin.castAdd a i), fun j => x (Fin.natAdd N j))
        invFun := fun p q => if h : q.1 < N then p.1 ⟨q.1, h⟩ else p.2 ⟨q.1 - N, by omega⟩
        left_inv := fun x => by
          ext q; by_cases h : q.1 < N
          · simp [h]
          · simp [h]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨u, v⟩ => by
          refine Prod.ext (funext fun i => by simp [i.2]) (funext fun j => ?_)
          have : ¬ (N + j.1 < N) := by omega
          simp [this] }
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply] at hχ1 ⊢
    have h1 : ∀ u v, tensorState f1 χ (e.symm (u, v)) = f1 u * χ v := by
      intro u v; unfold tensorState; dsimp only; congr 1
      · apply congrArg f1.ofLp; funext i; simp [e, i.2]
      · apply congrArg χ.ofLp; funext j; have hlt : ¬ (N + j.1 < N) := by omega
        simp only [e, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have h2 : ∀ u v, tensorState f2 χ (e.symm (u, v)) = f2 u * χ v := by
      intro u v; unfold tensorState; dsimp only; congr 1
      · apply congrArg f2.ofLp; funext i; simp [e, i.2]
      · apply congrArg χ.ofLp; funext j; have hlt : ¬ (N + j.1 < N) := by omega
        simp only [e, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    calc ∑ x : Fin (N + a) → ZMod 2, tensorState f2 χ x * star (tensorState f1 χ x)
        = ∑ x : Fin (N + a) → ZMod 2, star (tensorState f1 χ x) * tensorState f2 χ x :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ p : (Fin N → ZMod 2) × (Fin a → ZMod 2), star (tensorState f1 χ (e.symm p)) * tensorState f2 χ (e.symm p) :=
          (e.symm.sum_comp _).symm
      _ = ∑ u, ∑ v, (star (f1 u) * star (χ v)) * (f2 u * χ v) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [h1 u v, h2 u v, star_mul']
      _ = (∑ u, star (f1 u) * f2 u) * (∑ v, star (χ v) * χ v) := by
          rw [Finset.sum_mul]; congr 1; ext u; rw [Finset.mul_sum]; congr 1; ext v; ring
      _ = ∑ u, star (f1 u) * f2 u := by
          have hχ1' : ∑ v, star (χ v) * χ v = 1 := by
            rw [← hχ1]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hχ1', mul_one]
      _ = ∑ u, f2 u * star (f1 u) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- Every unit vector φ ∈ Q satisfies tensorState φ χ = c • tensorState ψ χ for some scalar c
  have hcollinear : ∀ φ ∈ Q, ‖φ‖ = 1 → ∃ c : ℂ, φ = c • ψ := by
    intro φ hφ hnφ
    have hlin_sub : ∀ (C' : TwoQubitCircuit (N + a)) (a1 b1 : QState (N + a)),
        applyCircuit C' (a1 - b1) = applyCircuit C' a1 - applyCircuit C' b1 := by
      intro C'; induction C' with
      | nil => intro _ _; rfl
      | cons L rs ih =>
        intro a1 b1
        change applyCircuit rs (L.gates.foldl (fun s g => applyLocalGate g s) (a1 - b1)) =
          applyCircuit rs (L.gates.foldl (fun s g => applyLocalGate g s) a1) -
          applyCircuit rs (L.gates.foldl (fun s g => applyLocalGate g s) b1)
        have hgl : ∀ (gs : List (LocalGate (N + a))) (x y : QState (N + a)),
            gs.foldl (fun s g => applyLocalGate g s) (x - y) =
            gs.foldl (fun s g => applyLocalGate g s) x - gs.foldl (fun s g => applyLocalGate g s) y := by
          intro gs; induction gs with
          | nil => intro _ _; rfl
          | cons g r ihr =>
            intro x y; simp only [List.foldl_cons]
            rcases localGate_lin g with ⟨Lg, hLg⟩
            rw [← hLg (x - y), map_sub, hLg, hLg]; exact ihr _ _
        rw [hgl L.gates a1 b1, ih]
    have hinvC_ex : ∃ invC : QState (N + a) → QState (N + a), ∀ v, applyCircuit C (invC v) = v := by
      have : ∀ (C' : TwoQubitCircuit (N + a)), ∃ invC : QState (N + a) → QState (N + a), ∀ v, applyCircuit C' (invC v) = v := by
        intro C'; induction C' with
        | nil => exact ⟨id, fun _ => rfl⟩
        | cons L rs ih =>
          rcases ih with ⟨invR, hR⟩
          exact ⟨fun v => L.gates.reverse.foldl (fun s g => applyLocalGate (invLocalGate g) s) (invR v),
            fun v => by change applyCircuit rs (L.gates.foldl _ _) = v; rw [applyLayer_inv_right, hR]⟩
      exact this C
    rcases hinvC_ex with ⟨invC, hinvC⟩
    have hZfix : ∀ w : Fin (N + a), pauliZOp w (invC (tensorState φ χ)) = invC (tensorState φ χ) := by
      intro w
      rcases circuit_lightcone C w with ⟨S, O, invCw, hScard, hinvCw, hOeq, hOsupp⟩
      have hinv_eq : invCw = invC := by
        funext v
        have h1 : applyCircuit C (invCw v) = applyCircuit C (invC v) := by rw [hinvCw, hinvC]
        have hdiff : ‖invCw v - invC v‖ ^ 2 = 0 := by
          have h := applyCircuit_unitary C (invCw v - invC v) (invCw v - invC v)
          rw [hlin_sub, h1, sub_self, inner_zero_left] at h
          have hs := h.symm
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hs
          exact Complex.ofReal_eq_zero.mp (by simpa using hs)
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      have hSp_card : (Finset.univ.filter fun i : Fin N => Fin.castAdd a i ∈ S).card < d := by
        calc (Finset.univ.filter fun i : Fin N => Fin.castAdd a i ∈ S).card
            = ((Finset.univ.filter fun i : Fin N => Fin.castAdd a i ∈ S).image (Fin.castAdd a)).card :=
              (Finset.card_image_of_injective _ (Fin.castAdd_injective N a)).symm
          _ ≤ S.card := Finset.card_le_card (by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp hi).2)
          _ ≤ 2 ^ C.length := hScard
          _ < d := hlt
      have hdm := hQ.2 _ hSp_card φ ψ hφ hψ hnφ hnψ
      have hin_eq := inner_supportedOn_tensor hOsupp φ ψ χ hdm
      have hin_psi : @inner ℂ _ _ (tensorState ψ χ) (O (tensorState ψ χ)) = 1 := by
        rw [hOeq, hinv_eq]
        have hinv_psi : invC (tensorState ψ χ) = ket0 := by
          have h1 : applyCircuit C (invC (tensorState ψ χ)) = applyCircuit C ket0 := by rw [hinvC, hprep]
          have hdiff : ‖invC (tensorState ψ χ) - ket0‖ ^ 2 = 0 := by
            have h := applyCircuit_unitary C (invC (tensorState ψ χ) - ket0) (invC (tensorState ψ χ) - ket0)
            rw [hlin_sub, h1, sub_self, inner_zero_left] at h
            have hs := h.symm; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hs
            exact Complex.ofReal_eq_zero.mp (by simpa using hs)
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
        have hZket0 : pauliZOp w ket0 = ket0 := by
          ext x; by_cases hx : x = 0 <;> simp [pauliZOp, ket0, hx]
        rw [hinv_psi, hZket0, hprep, htensor_inner, inner_self_eq_norm_sq_to_K, hnψ]; norm_num
      rw [hin_psi, hOeq, hinv_eq] at hin_eq
      set v := invC (tensorState φ χ)
      have hnv : ‖v‖ = 1 := by
        have h1 : @inner ℂ _ _ v v = @inner ℂ _ _ (tensorState φ χ) (tensorState φ χ) := by
          rw [← applyCircuit_unitary C v v, hinvC]
        rw [htensor_inner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ, hnφ] at h1
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v] at h1
        have hsq : ‖v‖ ^ 2 = 1 := by
          have h1' : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by simpa using h1
          exact_mod_cast h1'
        nlinarith [norm_nonneg v]
      have hnZv : ‖pauliZOp w v‖ = 1 := by
        rw [EuclideanSpace.norm_eq] at hnv ⊢
        have : ∀ x : Fin (N + a) → ZMod 2, ‖pauliZOp w v x‖ ^ 2 = ‖v x‖ ^ 2 := by
          intro x; simp only [pauliZOp, WithLp.ofLp_toLp]; by_cases hx : x w = 0 <;> simp [hx]
        have hsum_eq : ∑ x : Fin (N + a) → ZMod 2, ‖pauliZOp w v x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 :=
          Finset.sum_congr rfl fun x _ => this x
        rw [hsum_eq]; exact hnv
      have hinner_v : @inner ℂ _ _ v (pauliZOp w v) = 1 := by
        have h1 := applyCircuit_unitary C v (pauliZOp w v)
        rw [hinvC] at h1; exact h1.symm.trans hin_eq
      have hdiff_sq : ‖pauliZOp w v - v‖ ^ 2 = 0 := by
        have h1 := @inner_sub_sub_self ℂ (QState (N + a)) _ _ _ (pauliZOp w v) v
        have h2 : @inner ℂ _ _ (pauliZOp w v) v = 1 := by
          rw [← inner_conj_symm, hinner_v]; simp
        have hs1 : @inner ℂ _ _ (pauliZOp w v) (pauliZOp w v) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hnZv]; norm_num
        have hs2 : @inner ℂ _ _ v v = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hnv]; norm_num
        rw [h2, hinner_v, hs1, hs2] at h1
        have h3 : ((‖pauliZOp w v - v‖ ^ 2 : ℝ) : ℂ) = 0 := by
          have hs : @inner ℂ _ _ (pauliZOp w v - v) (pauliZOp w v - v) =
              ((‖pauliZOp w v - v‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
          rw [← hs, h1]; ring
        exact_mod_cast h3
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    -- All Z_w fix v => v = c • ket0 => tensorState φ χ = c • tensorState ψ χ => φ = c • ψ
    let c : ℂ := invC (tensorState φ χ) 0
    have hv_eq : invC (tensorState φ χ) = c • ket0 := by
      ext x; by_cases hx : x = 0
      · subst hx; simp [c, ket0]
      · have hw : ∃ w : Fin (N + a), x w ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        rcases hw with ⟨w, hxw⟩
        have hfx := congrFun (congrArg WithLp.ofLp (hZfix w)) x
        simp only [pauliZOp, WithLp.ofLp_toLp, hxw, ↓reduceIte, neg_mul, one_mul] at hfx
        have hz : invC (tensorState φ χ) x = 0 := by linear_combination -hfx / 2
        simp [hz, ket0, hx]
    have ht_eq : tensorState φ χ = c • tensorState ψ χ := by
      have := congrArg (applyCircuit C) hv_eq
      rw [hinvC] at this
      have hlin_s : ∀ (C' : TwoQubitCircuit (N + a)) (s : ℂ) (v : QState (N + a)),
          applyCircuit C' (s • v) = s • applyCircuit C' v := by
        intro C'; induction C' with
        | nil => intro _ _; rfl
        | cons L rs ih =>
          intro s v
          change applyCircuit rs (L.gates.foldl (fun st g => applyLocalGate g st) (s • v)) =
            s • applyCircuit rs (L.gates.foldl (fun st g => applyLocalGate g st) v)
          have hgs : ∀ (gs : List (LocalGate (N + a))) (u : QState (N + a)),
              gs.foldl (fun st g => applyLocalGate g st) (s • u) =
              s • gs.foldl (fun st g => applyLocalGate g st) u := by
            intro gs; induction gs with
            | nil => intro _; rfl
            | cons g r ihr =>
              intro u; simp only [List.foldl_cons]
              rcases localGate_lin g with ⟨Lg, hLg⟩
              rw [← hLg (s • u), map_smul, hLg]; exact ihr _
          rw [hgs L.gates v, ih]
      rw [hlin_s, hprep] at this; exact this
    refine ⟨c, ?_⟩
    -- Extract φ = c • ψ by picking an index y with χ y ≠ 0
    have hy : ∃ y : Fin a → ZMod 2, χ y ≠ 0 := by
      by_contra hall; push Not at hall
      have : χ = 0 := by ext y; exact hall y
      rw [this, norm_zero] at hnχ; norm_num at hnχ
    rcases hy with ⟨y, hχy⟩
    ext x
    let z : Fin (N + a) → ZMod 2 := fun q => if h : q.1 < N then x ⟨q.1, h⟩ else y ⟨q.1 - N, by omega⟩
    have hz := congrFun (congrArg WithLp.ofLp ht_eq) z
    have hzx : (fun i : Fin N => z (Fin.castAdd a i)) = x := funext fun i => by simp [z, i.2]
    have hzy : (fun j : Fin a => z (Fin.natAdd N j)) = y := funext fun j => by
      have hlt : ¬ (N + j.1 < N) := by omega
      simp only [z, Fin.val_natAdd, hlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    change φ (fun i => z (Fin.castAdd a i)) * χ (fun j => z (Fin.natAdd N j)) =
      c * (ψ (fun i => z (Fin.castAdd a i)) * χ (fun j => z (Fin.natAdd N j))) at hz
    rw [hzx, hzy] at hz
    change φ x = c * ψ x
    exact mul_right_cancel₀ hχy (by linear_combination hz)
  -- Since finrank Q ≥ 2, there exists a vector φ ∈ Q linearly independent from ψ!
  have hQ_gt : ∃ φ ∈ Q, ∀ c : ℂ, φ ≠ c • ψ := by
    by_contra hall; push Not at hall
    have hle : Q ≤ Submodule.span ℂ {ψ} := by
      intro φ hφ; rcases hall φ hφ with ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton ψ))
    have hfr : Module.finrank ℂ Q ≤ Module.finrank ℂ (Submodule.span ℂ ({ψ} : Set (QState N))) :=
      Submodule.finrank_mono hle
    have hfr1 : Module.finrank ℂ (Submodule.span ℂ ({ψ} : Set (QState N))) ≤ 1 := by
      simpa using finrank_span_le_card ({ψ} : Set (QState N))
    have hdim := hQ.1
    omega
  rcases hQ_gt with ⟨φ, hφQ, hnot⟩
  have hφ_ne : φ ≠ 0 := fun h => hnot 0 (by simp [h])
  have hnφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  rcases hcollinear ((‖φ‖⁻¹ : ℂ) • φ) (Q.smul_mem _ hφQ) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnφ_pos.le,
      inv_mul_cancel₀ hnφ_pos.ne']) with ⟨c, hc⟩
  apply hnot ((‖φ‖ : ℂ) * c)
  have := congrArg (fun v : QState N => (‖φ‖ : ℂ) • v) hc
  simp only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnφ_pos.ne'), one_smul] at this
  exact this
end
end QLDPCDepthHierarchy
end
