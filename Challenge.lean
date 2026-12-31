module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
set_option autoImplicit false

/-! # Fixed-Depth Algebraic Hierarchies and Bell-Ricochet Separations: Challenge -/
@[expose] public section
namespace QLDPCDepthHierarchy
open Matrix
noncomputable section

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2
/-- Unique positive real Tribonacci root predicate `τ³ = τ² + τ + 1`. -/
def IsTribRoot (τ : ℝ) : Prop := 0 < τ ∧ τ ^ 3 = τ ^ 2 + τ + 1
/-- Exact Tribonacci exponent `α* = 1 + ln τ / ln (1 + τ⁻¹)`. -/
def tribAlpha (τ : ℝ) : ℝ := 1 + Real.log τ / Real.log (1 + τ⁻¹)
/-- Tribonacci sequence `T₀ = 0, T₁ = 0, T₂ = 1, T_{n+3} = T_{n+2} + T_{n+1} + T_n`. -/
def tribSeq : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1
  | n + 3 => tribSeq (n + 2) + tribSeq (n + 1) + tribSeq n

/-- `N`-qubit Hilbert space, local gates, layers, and circuits. -/
abbrev QState (N : ℕ) := EuclideanSpace ℂ (Fin N → ZMod 2)
inductive LocalGate (N : ℕ) where
  | single (q : Fin N) (U : Matrix.unitaryGroup (ZMod 2) ℂ)
  | two (q1 q2 : Fin N) (hne : q1 ≠ q2) (U : Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
def LocalGate.support {N : ℕ} : LocalGate N → Finset (Fin N)
  | .single q _ => {q}
  | .two q1 q2 _ _ => {q1, q2}
def applyLocalGate {N : ℕ} (g : LocalGate N) (ψ : QState N) : QState N := match g with
  | .single q U => WithLp.toLp 2 fun x => ∑ b : ZMod 2, U.1 (x q) b * ψ (Function.update x q b)
  | .two q1 q2 _ U => WithLp.toLp 2 fun x => ∑ p : ZMod 2 × ZMod 2,
      U.1 (x q1, x q2) p * ψ (Function.update (Function.update x q1 p.1) q2 p.2)
structure GateLayer (N : ℕ) where
  gates : List (LocalGate N)
  disjoint : gates.Pairwise (fun g1 g2 => Disjoint g1.support g2.support)
abbrev TwoQubitCircuit (N : ℕ) := List (GateLayer N)
def applyCircuit {N : ℕ} (C : TwoQubitCircuit N) (ψ : QState N) : QState N :=
  C.foldl (fun s L => L.gates.foldl (fun s' g => applyLocalGate g s') s) ψ
def tensorState {N a : ℕ} (φ : QState N) (χ : QState a) : QState (N + a) :=
  WithLp.toLp 2 fun x => φ (fun i => x (Fin.castAdd a i)) * χ (fun j => x (Fin.natAdd N j))
def redDM {N : ℕ} (S : Finset (Fin N)) (ψ : QState N) (u v : S → ZMod 2) : ℂ :=
  ∑ w : ({q : Fin N // q ∉ S} → ZMod 2),
    star (ψ (fun q => if h : q ∈ S then u ⟨q, h⟩ else w ⟨q, h⟩)) *
    ψ (fun q => if h : q ∈ S then v ⟨q, h⟩ else w ⟨q, h⟩)
def IsCodeSubspace {N : ℕ} (Q : Submodule ℂ (QState N)) (d : ℕ) : Prop :=
  2 ≤ Module.finrank ℂ Q ∧ ∀ S : Finset (Fin N), S.card < d →
    ∀ φ ψ : QState N, φ ∈ Q → ψ ∈ Q → ‖φ‖ = 1 → ‖ψ‖ = 1 → redDM S φ = redDM S ψ

/-- Single-qubit Pauli modulo phase, symplectic forms `Ω₂`, `Ω₄`, and groups `Sp₂`, `Sp₄`. -/
abbrev Pauli1 := ZMod 2 × ZMod 2
def omega2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![0, 1], ![1, 0]]
def omega4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
abbrev Sp2 := { g : Matrix (Fin 2) (Fin 2) (ZMod 2) // g.transpose * omega2 * g = omega2 }
abbrev Sp4 := { g : Matrix (Fin 4) (Fin 4) (ZMod 2) // g.transpose * omega4 * g = omega4 }
def packP2 (p q : Pauli1) : Fin 4 → ZMod 2 := ![p.1, p.2, q.1, q.2]
def unpackP2 (v : Fin 4 → ZMod 2) : Pauli1 × Pauli1 := ((v 0, v 1), (v 2, v 3))
def pauli2Wt (p : Pauli1 × Pauli1) : ℕ := (if p.1 = (0, 0) then 0 else 1) + (if p.2 = (0, 0) then 0 else 1)
def basisP2 (i : Fin 2) (k : Fin 3) : Fin 4 → ZMod 2 :=
  let a : Pauli1 := match k with | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1)
  if i = 0 then packP2 a (0, 0) else packP2 (0, 0) a
/-- Exact `4`-class partition of `Sp₄(𝔽₂)` by passive-axis pair (`72 + 72 + 288 + 288 = 720`). -/
def sp4Class (g : Sp4) : Fin 4 :=
  let img i k := unpackP2 (g.1.mulVec (basisP2 i k))
  let w1s i := Finset.univ.filter fun k : Fin 3 => pauli2Wt (img i k) = 1
  if (w1s 0).card = 3 then 0
  else
    let ax (v : Pauli1 × Pauli1) := if v.2 = (0, 0) then v.1 else v.2
    let yCnt := ((Finset.univ.filter fun k : Fin 3 => pauli2Wt (img 0 k) = 1 ∧ ax (img 0 k) = (1, 1)).card) +
                ((Finset.univ.filter fun k : Fin 3 => pauli2Wt (img 1 k) = 1 ∧ ax (img 1 k) = (1, 1)).card)
    if yCnt = 2 then 1 else if yCnt = 1 then 2 else 3
/-- Symmetric Tribonacci gate `g_{sym-Trib} = (H₀S₀ ⊗ S₁H₁) CNOT_{0→1}` on `(X₀,Z₀,X₁,Z₁)`. -/
def gSymTribMat : Matrix (Fin 4) (Fin 4) (ZMod 2) := ![![1, 1, 0, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 1, 1]]
def gSymTrib : Sp4 := ⟨gSymTribMat, by decide⟩
/-- Two-qubit Clifford gate, layer, and circuit (`depth = C.layers.length`). -/
structure TwoCliffGate (W : ℕ) where
  q1 : Fin W
  q2 : Fin W
  hne : q1 ≠ q2
  g : Sp4
structure CliffLayer (W : ℕ) where
  locals : Fin W → Sp2
  gates : List (TwoCliffGate W)
  disjoint : gates.Pairwise fun a b => Disjoint ({a.q1, a.q2} : Finset (Fin W)) {b.q1, b.q2}
structure CliffCircuit (W : ℕ) where
  layers : List (CliffLayer W)
  finalLocals : Fin W → Sp2
/-- Action of `Sp₂`, `TwoCliffGate`, and `CliffCircuit` on global Paulis. -/
def applySp2 (h : Sp2) (p : Pauli1) : Pauli1 := let v := h.1.mulVec ![p.1, p.2]; (v 0, v 1)
def applyTwoCliff {W : ℕ} (t : TwoCliffGate W) (p : Fin W → Pauli1) : Fin W → Pauli1 :=
  let o := unpackP2 (t.g.1.mulVec (packP2 (p t.q1) (p t.q2)))
  Function.update (Function.update p t.q1 o.1) t.q2 o.2
def applyCliff {W : ℕ} (C : CliffCircuit W) (p : Fin W → Pauli1) : Fin W → Pauli1 :=
  let mid := C.layers.foldl
    (fun s L => L.gates.foldl (fun s' t => applyTwoCliff t s') (fun q => applySp2 (L.locals q) (s q))) p
  fun q => applySp2 (C.finalLocals q) (mid q)
def singlePauli {W : ℕ} (w : Fin W) (P : Pauli1) : Fin W → Pauli1 := fun q => if q = w then P else (0, 0)
/-- Physical Pauli weight restricted to the first `N` wires of `Fin (N + a)`. -/
def physPauliWt (N : ℕ) {a : ℕ} (p : Fin (N + a) → Pauli1) : ℕ :=
  (Finset.univ.filter fun i : Fin N => p (Fin.castAdd a i) ≠ (0, 0)).card
/-- Slice-`t` `3`-axis-balance (`w_X = w_Y = w_Z`) for all `1 ≤ t ≤ D`. -/
def IsThreeAxisBalanced (N : ℕ) {a : ℕ} (C : CliffCircuit (N + a)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ C.layers.length →
    let suf : CliffCircuit (N + a) := ⟨C.layers.drop k, C.finalLocals⟩
    ∀ q : Fin (N + a),
      physPauliWt N (applyCliff suf (singlePauli q (1, 0))) = physPauliWt N (applyCliff suf (singlePauli q (0, 1))) ∧
      physPauliWt N (applyCliff suf (singlePauli q (1, 0))) = physPauliWt N (applyCliff suf (singlePauli q (1, 1)))
/-- Slice-`t` `X/Z`-balance (`w_X = w_Z`) for all `1 ≤ t ≤ D`. -/
def IsXZBalanced (N : ℕ) {a : ℕ} (C : CliffCircuit (N + a)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ C.layers.length →
    let suf : CliffCircuit (N + a) := ⟨C.layers.drop k, C.finalLocals⟩
    ∀ q : Fin (N + a),
      physPauliWt N (applyCliff suf (singlePauli q (1, 0))) = physPauliWt N (applyCliff suf (singlePauli q (0, 1)))

/-- Invertible `2 × 2` binary matrix group `GL₂(𝔽₂)` (`|GL₂(𝔽₂)| = 6`). -/
abbrev GL2 := { E : Matrix (Fin 2) (Fin 2) (ZMod 2) // IsUnit E.det }
structure TwoGL2Gate (W : ℕ) where
  q1 : Fin W
  q2 : Fin W
  hne : q1 ≠ q2
  E : GL2
structure GL2Layer (W : ℕ) where
  gates : List (TwoGL2Gate W)
  disjoint : gates.Pairwise fun a b => Disjoint ({a.q1, a.q2} : Finset (Fin W)) {b.q1, b.q2}
abbrev GL2Circuit (W : ℕ) := List (GL2Layer W)
def applyTwoGL2 {W : ℕ} (t : TwoGL2Gate W) (v : Fin W → ZMod 2) : Fin W → ZMod 2 :=
  let o := t.E.1.mulVec ![v t.q1, v t.q2]
  Function.update (Function.update v t.q1 (o 0)) t.q2 (o 1)
def gl2InvT (E : GL2) : GL2 :=
  ⟨(E.1⁻¹).transpose, by rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact E.2.ringInverse⟩
def applyGL2 {W : ℕ} (C : GL2Circuit W) (v : Fin W → ZMod 2) : Fin W → ZMod 2 :=
  C.foldl (fun s L => L.gates.foldl (fun s' t => applyTwoGL2 t s') s) v
def applyGL2Dual {W : ℕ} (C : GL2Circuit W) (v : Fin W → ZMod 2) : Fin W → ZMod 2 :=
  C.foldl (fun s L => L.gates.foldl (fun s' t => applyTwoGL2 ⟨t.q1, t.q2, t.hne, gl2InvT t.E⟩ s') s) v
def physBitWt (N : ℕ) {a : ℕ} (v : Fin (N + a) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin N => v (Fin.castAdd a i) ≠ 0).card
/-- Polarity-balanced `GL₂(𝔽₂)` circuit: each shear satisfies `x ≥ z` on control and `z ≥ x` on target. -/
def IsPolarityBalanced (N : ℕ) {a : ℕ} (C : GL2Circuit (N + a)) : Prop :=
  ∀ k (hk : k < C.length), let suf := C.drop (k + 1)
    let xw q := physBitWt N (applyGL2 suf (Pi.single q 1))
    let zw q := physBitWt N (applyGL2Dual suf (Pi.single q 1))
    ∀ (t : TwoGL2Gate (N + a)), t ∈ (C[k]'hk).gates →
      (t.E.1 1 0 = 1 ∧ t.E.1 1 1 = 1 → xw t.q1 ≥ zw t.q1 ∧ zw t.q2 ≥ xw t.q2) ∧
      (t.E.1 0 0 = 1 ∧ t.E.1 0 1 = 1 → xw t.q2 ≥ zw t.q2 ∧ zw t.q1 ≥ xw t.q1)
/-- Alternating `k`-step `GL₂(𝔽₂)` shear weight matrix product `E_{2-(k mod 2)} ⋯ E₂ E₁`. -/
def gl2AltProd : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => ((if k % 2 = 0 then ![![1, 1], ![0, 1]] else ![![1, 0], ![1, 1]]) : Matrix (Fin 2) (Fin 2) ℝ) * gl2AltProd k

/-- Real Pauli operator `X^b Z^a` on `Fin m → ZMod 2`. -/
def xzPauliMat (m : ℕ) (a b : Fin m → ZMod 2) : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  Matrix.of fun y x => if y = x + b then (if dotProduct a x = 0 then 1 else -1) else 0
def pauliXVec (n : ℕ) (x : Fin n → ZMod 2) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v => if u = v + x then 1 else 0
def pauliZVec (n : ℕ) (z : Fin n → ZMod 2) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v => if u = v then (if dotProduct z u = 0 then 1 else -1) else 0
/-- Entrywise complex conjugate `U*`. -/
def conjMat {ι : Type*} (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := U.map star
/-- Bell-basis preparation layer `B^{⊗ m}` (`B = CNOT_{0→1} H₀`). -/
def bellLayerMat (m : ℕ) :
    Matrix ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ℂ :=
  Matrix.of fun p q =>
    if p.2 = p.1 + q.2 then ((Real.sqrt 2 : ℂ)⁻¹) ^ m * (if dotProduct q.1 p.1 = 0 then 1 else -1) else 0
/-- Ricochet block `U_V = B†^{⊗ m} (V* ⊗ V) B^{⊗ m}` on `2m` qubits. -/
def ricochetU (m : ℕ) (V : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) :
    Matrix ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ℂ :=
  (bellLayerMat m)ᴴ * Matrix.of (fun p q => conjMat V p.1 q.1 * V p.2 q.2) * bellLayerMat m
/-- Inter-register `CNOT_{1→2}` on `(2m) + (2m)` qubits. -/
def cnot12Mat (m : ℕ) :
    Matrix (((Fin m → ZMod 2) × (Fin m → ZMod 2)) × ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
           (((Fin m → ZMod 2) × (Fin m → ZMod 2)) × ((Fin m → ZMod 2) × (Fin m → ZMod 2))) ℂ :=
  Matrix.of fun p q => if q.1 = p.1 ∧ q.2 = p.1 + p.2 then 1 else 0
/-- Phase-free `Bell-Ricochet` conjugation `Ũ_V = CNOT_{1→2} (U_V ⊗ U_V*) CNOT_{1→2}` on `4m` qubits. -/
def bellRicochetMat (m : ℕ) (V : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) :
    Matrix (((Fin m → ZMod 2) × (Fin m → ZMod 2)) × ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
           (((Fin m → ZMod 2) × (Fin m → ZMod 2)) × ((Fin m → ZMod 2) × (Fin m → ZMod 2))) ℂ :=
  cnot12Mat m * Matrix.of (fun p q => ricochetU m V p.1 q.1 * conjMat (ricochetU m V) p.2 q.2) * cnot12Mat m
/-- `T`-layer deterministic zero-collision `g_{sym-Trib}` shift circuit on `2 · 2^T` qubits (`4 · 2^T` bits). -/
def tribShiftCircuit (T : ℕ) : CliffCircuit (2 * 2 ^ T) :=
  let n := 2 ^ T
  let hn : 0 < n := Nat.two_pow_pos T
  let gS : Sp4 := ⟨gSymTribMat, by decide⟩
  let mkLayer (t : ℕ) : CliffLayer (2 * n) :=
    let cum := (2 ^ (t + 1) - 1) % n
    { locals := fun _ => ⟨1, by decide⟩
      gates := (List.finRange n).map fun i =>
        { q1 := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n Nat.two_pos)⟩
          q2 := ⟨n + (i.1 + n - cum) % n, Nat.two_mul n ▸ Nat.add_lt_add_left (Nat.mod_lt _ hn) n⟩
          hne := fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n _)) (congrArg Fin.val h), g := gS }
      disjoint := by
        rw [List.pairwise_map]; refine (List.nodup_finRange n).imp fun {i j} hij =>
          Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        rcases Finset.mem_insert.mp hx1 with rfl | hx1 <;> rcases Finset.mem_insert.mp hx2 with h | h
        · exact hij (Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n _)) (congrArg Fin.val (Finset.mem_singleton.mp h))
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n _)) (congrArg Fin.val ((Finset.mem_singleton.mp hx1).symm.trans h))
        · have hm := Nat.add_left_cancel (congrArg Fin.val ((Finset.mem_singleton.mp hx1).symm.trans (Finset.mem_singleton.mp h)))
          have hme : (i.1 + n - cum) + cum ≡ (j.1 + n - cum) + cum [MOD n] := Nat.ModEq.add_right cum hm
          rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hn)) (Nat.le_add_left n i.1)),
              Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hn)) (Nat.le_add_left n j.1))] at hme
          have hme' : i.1 ≡ j.1 [MOD n] := Nat.ModEq.add_right_cancel' n hme
          rw [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hme'; exact hij (Fin.ext hme') }
  ⟨(List.range T).map mkLayer, fun _ => ⟨1, by decide⟩⟩
/-- Symplectic matrix action of `tribShiftCircuit T` on `Fin (4 * 2 ^ T) → ZMod 2`. -/
def tribShiftGL2Map (T : ℕ) (x : Fin (4 * 2 ^ T) → ZMod 2) : Fin (4 * 2 ^ T) → ZMod 2 :=
  let p : Fin (2 * 2 ^ T) → Pauli1 := fun q =>
    (x ⟨2 * q.1, Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left q.2 Nat.two_pos) (Nat.mul_assoc 2 2 (2 ^ T)).symm⟩,
     x ⟨2 * q.1 + 1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (2 * q.1 + 1)) (Nat.mul_succ 2 q.1).symm)
       (Nat.mul_le_mul_left 2 q.2)) (Nat.mul_assoc 2 2 (2 ^ T)).symm⟩)
  let out := applyCliff (tribShiftCircuit T) p
  fun idx => let r := out ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_assoc 2 2 (2 ^ T)))⟩
    if idx.1 % 2 = 0 then r.1 else r.2
/-- Column-weight triple evolution `(w_X, w_Y, w_Z)` of `g_{sym-Trib}` on a bipartite matching. -/
def tribMirrorStep (s : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let ((ax, ay, az), (bx, by_, bz)) := s; ((ay + bz, az + bz, ax), (bz, ax + bx, ax + by_))

/-! ## Target Theorems -/
/-- Tier 1 (`SU(4)`): single-codeword preparation obeys `d ≤ 2^D` for arbitrary ancillas `a`. -/
theorem su4_single_codeword_depth_bound {N a d : ℕ} (Q : Submodule ℂ (QState N))
    (ψ : QState N) (χ : QState a) (C : TwoQubitCircuit (N + a))
    (hQ : IsCodeSubspace Q d) (hψ : ψ ∈ Q) (hnψ : ‖ψ‖ = 1) (hnχ : ‖χ‖ = 1)
    (hprep : applyCircuit C (WithLp.toLp 2 fun x => if x = 0 then (1 : ℂ) else 0) = tensorState ψ χ) :
    d ≤ 2 ^ C.length := by sorry
/-- Exact `Sp₄(𝔽₂)` cardinality and passive-axis partition `72 + 72 + 288 + 288 = 720`. -/
theorem sp4_card_and_partition :
    Fintype.card Sp4 = 720 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 0).card = 72 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 1).card = 72 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 2).card = 288 ∧
    (Finset.univ.filter fun g : Sp4 => sp4Class g = 3).card = 288 := by sorry
/-- Tier 2 (`Sp₄(𝔽₂)`): Tribonacci depth wall `K · d^{α*} ≤ N · τ^{α* D}` with zero `a`-dilution. -/
theorem sp4_tribonacci_depth_bound {N K d a : ℕ} {τ : ℝ} (hτ : IsTribRoot τ)
    (C : CliffCircuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hdist : ∀ (j : Fin K) (P : Pauli1), P ≠ (0, 0) →
      d ≤ physPauliWt N (applyCliff C (singlePauli (loc j) P))) :
    (K : ℝ) * (d : ℝ) ^ tribAlpha τ ≤ (N : ℝ) * (τ ^ tribAlpha τ) ^ C.layers.length := by sorry
/-- `Sp₄(𝔽₂)` axis-balanced walls: `3`-axis `(5/3)` and Class-III `X/Z`-balanced `(2 + √(3/2))`. -/
theorem sp4_axis_balanced_walls {N K d a : ℕ} (C : CliffCircuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hdist : ∀ (j : Fin K) (P : Pauli1), P ≠ (0, 0) →
      d ≤ physPauliWt N (applyCliff C (singlePauli (loc j) P))) :
    (IsThreeAxisBalanced N C → (K : ℝ) * (d : ℝ) ≤ (N : ℝ) * ((5 : ℝ) / 3) ^ C.layers.length) ∧
    ((∀ L ∈ C.layers, ∀ t ∈ L.gates, sp4Class t.g = 0 ∨ sp4Class t.g = 3) → IsXZBalanced N C →
      (K : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) * (2 + Real.sqrt ((3 : ℝ) / 2)) ^ C.layers.length) := by sorry
/-- Tier 3 (`GL₂(𝔽₂)`): Golden-ratio depth wall `K · max(d_X, d_Z)² ≤ N · φ^{2D}` with zero `a`-dilution. -/
theorem gl2_golden_depth_bound {N K dX dZ a : ℕ} (C : GL2Circuit (N + a)) (loc : Fin K ↪ Fin (N + a))
    (hX : ∀ j : Fin K, dX ≤ physBitWt N (applyGL2 C (Pi.single (loc j) 1)))
    (hZ : ∀ j : Fin K, dZ ≤ physBitWt N (applyGL2Dual C (Pi.single (loc j) 1))) :
    (K : ℝ) * ((max dX dZ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) * goldenPhi ^ (2 * C.length) := by sorry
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
      (K : ℝ) * ((dX : ℝ) ^ 2 + (dZ : ℝ) ^ 2) ≤ 2 * (N : ℝ) * ((5 : ℝ) / 2) ^ C.length) := by sorry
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
      ((∀ v, dotProduct z' (L v) = dotProduct z v) → U * pauliZVec n z * Uᴴ = pauliZVec n z')) := by sorry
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
        tribShiftGL2Map T x) → (Real.logb 2 τ / Real.logb 2 goldenPhi) * (T : ℝ) - 1 ≤ (C.length : ℝ)) := by sorry
end
end QLDPCDepthHierarchy
end
