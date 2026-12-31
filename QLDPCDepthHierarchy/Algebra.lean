module

public import QLDPCDepthHierarchy.Spec
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false

/-!
# Algebraic Inequalities for the Golden-Ratio and Tribonacci Depth Bounds

Proves the derivative-free rational brackets on `φ` and `τ`, the 1-line Golden
sum-of-squares inequality, and the `F_Trib` single-gate contraction inequality
via `convexOn_rpow` (with one elementary monotonicity step in Case AB-1).
-/
@[expose] public section
namespace QLDPCDepthHierarchy
noncomputable section

/-! ## Golden Ratio `φ = (1 + √5) / 2` -/

lemma goldenPhi_pos : 0 < goldenPhi := by
  unfold goldenPhi; positivity

lemma goldenPhi_gt_one : 1 < goldenPhi := by
  unfold goldenPhi
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  unfold goldenPhi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma goldenPhi_inv : goldenPhi⁻¹ = goldenPhi - 1 := by
  have h := goldenPhi_sq
  have hne : goldenPhi ≠ 0 := goldenPhi_pos.ne'
  field_simp [hne]; linarith

lemma goldenPhi_gt_1618 : (1618 : ℝ) / 1000 < goldenPhi := by
  unfold goldenPhi
  have : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma goldenPhi_lt_1619 : goldenPhi < (1619 : ℝ) / 1000 := by
  unfold goldenPhi
  have : Real.sqrt 5 < (2238 : ℝ) / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2238 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma goldenPhi_lt_two : goldenPhi < 2 := by
  linarith [goldenPhi_lt_1619]

/-- One-line Golden-ratio sum-of-squares inequality:
    `φ² (x² + y²) - ((x + y)² + y²) = (√φ x - φ⁻¹/² y)² ≥ 0`. -/
lemma golden_sos (x y : ℝ) :
    (x + y) ^ 2 + y ^ 2 ≤ goldenPhi ^ 2 * (x ^ 2 + y ^ 2) := by
  have hφ : 0 < goldenPhi := goldenPhi_pos
  have hsq : goldenPhi ^ 2 = goldenPhi + 1 := goldenPhi_sq
  have hinv : goldenPhi⁻¹ = goldenPhi - 1 := goldenPhi_inv
  have hid : goldenPhi ^ 2 * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2) =
      (Real.sqrt goldenPhi * x - (Real.sqrt goldenPhi)⁻¹ * y) ^ 2 := by
    have hs : Real.sqrt goldenPhi ^ 2 = goldenPhi := Real.sq_sqrt hφ.le
    have hsinv : (Real.sqrt goldenPhi)⁻¹ ^ 2 = goldenPhi⁻¹ := by rw [inv_pow, hs]
    have hsm : Real.sqrt goldenPhi * (Real.sqrt goldenPhi)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hφ).ne'
    calc goldenPhi ^ 2 * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2)
        = (goldenPhi ^ 2 - 1) * x ^ 2 + (goldenPhi ^ 2 - 2) * y ^ 2 - 2 * x * y := by ring
      _ = goldenPhi * x ^ 2 + (goldenPhi - 1) * y ^ 2 - 2 * x * y := by rw [hsq]; ring
      _ = (Real.sqrt goldenPhi) ^ 2 * x ^ 2 + (Real.sqrt goldenPhi)⁻¹ ^ 2 * y ^ 2
            - 2 * (Real.sqrt goldenPhi * (Real.sqrt goldenPhi)⁻¹) * x * y := by
          rw [hs, hsinv, hinv, hsm]; ring
      _ = (Real.sqrt goldenPhi * x - (Real.sqrt goldenPhi)⁻¹ * y) ^ 2 := by ring
  linarith [sq_nonneg (Real.sqrt goldenPhi * x - (Real.sqrt goldenPhi)⁻¹ * y)]

/-- Polarity-balanced `GL₂(𝔽₂)` one-line `5/2`-SOS inequality:
    `(x + y)² + y² + x² + (x + y)²?` Specifically, for `x_u ≥ z_u`, `z_v ≥ x_v`
    under `CNOT(u → v)`: `(x_u + x_v)² + x_v² + z_u² + (z_u + z_v)² ≤ (5/2)(x_u² + x_v² + z_u² + z_v²)`. -/
lemma polarity_balanced_sos {xu xv zu zv : ℝ}
    (hx : 0 ≤ xu) (_hxv : 0 ≤ xv) (_hzu : 0 ≤ zu) (hzv : 0 ≤ zv)
    (h1 : zu ≤ xu) (h2 : xv ≤ zv) :
    (xu + xv) ^ 2 + xv ^ 2 + zu ^ 2 + (zu + zv) ^ 2 ≤
      ((5 : ℝ) / 2) * (xu ^ 2 + xv ^ 2 + zu ^ 2 + zv ^ 2) := by
  by_cases ha : xv + zv ≤ 4 * xu
  · by_cases hb : zu + xu ≤ 4 * zv
    · have hid : 2 * (((5 : ℝ) / 2) * (xu ^ 2 + xv ^ 2 + zu ^ 2 + zv ^ 2) -
          ((xu + xv) ^ 2 + xv ^ 2 + zu ^ 2 + (zu + zv) ^ 2)) =
          4 * (xu - zv) ^ 2 + (zv - xv) * (4 * xu - xv - zv) + (xu - zu) * (4 * zv - zu - xu) := by ring
      nlinarith [sq_nonneg (xu - zv), mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ 4 * xu - xv - zv),
        mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 4 * zv - zu - xu)]
    · push Not at hb
      have hxu_gt : 2 * zv < xu := by linarith
      have hx_lb : 3 * xu ^ 2 - 4 * xu * zv + zv ^ 2 ≤ 3 * xu ^ 2 - 4 * xu * xv + xv ^ 2 := by
        nlinarith [sub_nonneg.mpr h2]
      have hz_lb : -zv ^ 2 ≤ 3 * zv ^ 2 - 4 * zu * zv + zu ^ 2 := by
        nlinarith [sq_nonneg (zu - 2 * zv)]
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ 3 * xu - 4 * zv)]
  · push Not at ha
    have hzv_gt : 2 * xu < zv := by linarith
    have hx_lb : -xu ^ 2 ≤ 3 * xu ^ 2 - 4 * xu * xv + xv ^ 2 := by
      nlinarith [sq_nonneg (xv - 2 * xu)]
    have hz_lb : 3 * zv ^ 2 - 4 * xu * zv + xu ^ 2 ≤ 3 * zv ^ 2 - 4 * zu * zv + zu ^ 2 := by
      nlinarith [sub_nonneg.mpr h1]
    nlinarith [mul_nonneg hzv (by linarith : 0 ≤ 3 * zv - 4 * xu)]

/-! ## Tribonacci Root `τ`, Exponent `α*`, and Rational Brackets -/

lemma tribRoot_gt_18392 {τ : ℝ} (hτ : IsTribRoot τ) : (18392 : ℝ) / 10000 < τ := by
  by_contra h
  push Not at h
  have h1 : τ ^ 2 ≤ ((18392 : ℝ) / 10000) ^ 2 := by nlinarith [hτ.1]
  have h2 : τ ^ 3 = τ ^ 2 + τ + 1 := hτ.2
  have h3 : (τ - 18392 / 10000) * (τ ^ 2 + τ * (18392 / 10000) + (18392 / 10000) ^ 2
      - (τ + 18392 / 10000) - 1) ≤ 0 := by nlinarith [hτ.1]
  have hpos : 0 < τ ^ 2 + τ * (18392 / 10000) + (18392 / 10000) ^ 2 - (τ + 18392 / 10000) - 1 := by
    have hgt1 : 1 < τ := by nlinarith [hτ.1, hτ.2]
    nlinarith [hτ.1]
  have hpoly : τ ^ 3 - τ ^ 2 - τ - 1 - ((18392 / 10000 : ℝ) ^ 3 - (18392 / 10000) ^ 2 - 18392 / 10000 - 1) =
      (τ - 18392 / 10000) * (τ ^ 2 + τ * (18392 / 10000) + (18392 / 10000) ^ 2 - (τ + 18392 / 10000) - 1) := by ring
  have hval : (18392 / 10000 : ℝ) ^ 3 - (18392 / 10000) ^ 2 - 18392 / 10000 - 1 < 0 := by norm_num
  have hzero : τ ^ 3 - τ ^ 2 - τ - 1 = 0 := by linarith [hτ.2]
  have hlt : 0 < (τ - 18392 / 10000) * (τ ^ 2 + τ * (18392 / 10000) + (18392 / 10000) ^ 2 - (τ + 18392 / 10000) - 1) := by
    linarith
  linarith

lemma tribRoot_lt_18393 {τ : ℝ} (hτ : IsTribRoot τ) : τ < (18393 : ℝ) / 10000 := by
  by_contra h
  push Not at h
  have hgt1 : 1 < τ := by linarith
  have hpos : 0 < τ ^ 2 + τ * (18393 / 10000) + (18393 / 10000) ^ 2 - (τ + 18393 / 10000) - 1 := by
    nlinarith
  have hpoly : τ ^ 3 - τ ^ 2 - τ - 1 - ((18393 / 10000 : ℝ) ^ 3 - (18393 / 10000) ^ 2 - 18393 / 10000 - 1) =
      (τ - 18393 / 10000) * (τ ^ 2 + τ * (18393 / 10000) + (18393 / 10000) ^ 2 - (τ + 18393 / 10000) - 1) := by ring
  have hval : 0 < (18393 / 10000 : ℝ) ^ 3 - (18393 / 10000) ^ 2 - 18393 / 10000 - 1 := by norm_num
  have hzero : τ ^ 3 - τ ^ 2 - τ - 1 = 0 := by linarith [hτ.2]
  have : 0 ≤ (τ - 18393 / 10000) * (τ ^ 2 + τ * (18393 / 10000) + (18393 / 10000) ^ 2 - (τ + 18393 / 10000) - 1) :=
    mul_nonneg (by linarith) hpos.le
  linarith

lemma tribRoot_gt_one {τ : ℝ} (hτ : IsTribRoot τ) : 1 < τ := by
  linarith [tribRoot_gt_18392 hτ]

lemma tribRoot_lt_two {τ : ℝ} (hτ : IsTribRoot τ) : τ < 2 := by
  linarith [tribRoot_lt_18393 hτ]

lemma trib_b_pos {τ : ℝ} (hτ : IsTribRoot τ) : 0 < 1 + τ⁻¹ := by
  have := hτ.1; positivity

lemma trib_b_gt_one {τ : ℝ} (hτ : IsTribRoot τ) : 1 < 1 + τ⁻¹ := by
  have : 0 < τ⁻¹ := inv_pos.mpr hτ.1; linarith

lemma trib_b_pow_alpha_sub_one {τ : ℝ} (hτ : IsTribRoot τ) :
    (1 + τ⁻¹) ^ (tribAlpha τ - 1) = τ := by
  have hb : 0 < 1 + τ⁻¹ := trib_b_pos hτ
  have hlb : Real.log (1 + τ⁻¹) ≠ 0 := (Real.log_pos (trib_b_gt_one hτ)).ne'
  rw [Real.rpow_def_of_pos hb]
  unfold tribAlpha
  have : Real.log (1 + τ⁻¹) * (1 + Real.log τ / Real.log (1 + τ⁻¹) - 1) = Real.log τ := by
    field_simp [hlb]; ring
  rw [this, Real.exp_log hτ.1]

lemma trib_alpha_gt_12_5 {τ : ℝ} (hτ : IsTribRoot τ) : (12 : ℝ) / 5 < tribAlpha τ := by
  have htlo := tribRoot_gt_18392 hτ
  have hthi := tribRoot_lt_18393 hτ
  have hbpos := trib_b_pos hτ
  have hblt : 1 + τ⁻¹ < 1 + ((18392 : ℝ) / 10000)⁻¹ := by
    have : τ⁻¹ < ((18392 : ℝ) / 10000)⁻¹ := inv_strictAnti₀ (by norm_num) htlo
    linarith
  have hpow : (1 + τ⁻¹) ^ ((7 : ℝ) / 5) < τ := by
    have h1 : (1 + τ⁻¹) ^ ((7 : ℝ) / 5) < (1 + ((18392 : ℝ) / 10000)⁻¹) ^ ((7 : ℝ) / 5) :=
      Real.rpow_lt_rpow hbpos.le hblt (by norm_num)
    have h2 : (1 + ((18392 : ℝ) / 10000)⁻¹) ^ ((7 : ℝ) / 5) < (18392 : ℝ) / 10000 := by
      have : (1 + ((18392 : ℝ) / 10000)⁻¹) ^ (7 : ℕ) < ((18392 : ℝ) / 10000) ^ (5 : ℕ) := by norm_num
      have hl : ((1 + ((18392 : ℝ) / 10000)⁻¹) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) =
          (1 + ((18392 : ℝ) / 10000)⁻¹) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      by_contra hc; push Not at hc
      have : ((18392 : ℝ) / 10000) ^ (5 : ℕ) ≤ ((1 + ((18392 : ℝ) / 10000)⁻¹) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hc 5
      linarith
    linarith
  have : (7 : ℝ) / 5 < tribAlpha τ - 1 := by
    have hpow' : (1 + τ⁻¹) ^ ((7 : ℝ) / 5) < (1 + τ⁻¹) ^ (tribAlpha τ - 1) := by
      rwa [trib_b_pow_alpha_sub_one hτ]
    exact (Real.rpow_lt_rpow_left_iff (trib_b_gt_one hτ)).mp hpow'
  linarith

lemma trib_alpha_lt_29_12 {τ : ℝ} (hτ : IsTribRoot τ) : tribAlpha τ < (29 : ℝ) / 12 := by
  have hthi := tribRoot_lt_18393 hτ
  have hbpos := trib_b_pos hτ
  have hblt : 1 + ((18393 : ℝ) / 10000)⁻¹ < 1 + τ⁻¹ := by
    have : ((18393 : ℝ) / 10000)⁻¹ < τ⁻¹ := inv_strictAnti₀ hτ.1 hthi
    linarith
  have hpow : τ < (1 + τ⁻¹) ^ ((17 : ℝ) / 12) := by
    have h1 : (1 + ((18393 : ℝ) / 10000)⁻¹) ^ ((17 : ℝ) / 12) < (1 + τ⁻¹) ^ ((17 : ℝ) / 12) :=
      Real.rpow_lt_rpow (by positivity) hblt (by norm_num)
    have h2 : (18393 : ℝ) / 10000 < (1 + ((18393 : ℝ) / 10000)⁻¹) ^ ((17 : ℝ) / 12) := by
      have : ((18393 : ℝ) / 10000) ^ (12 : ℕ) < (1 + ((18393 : ℝ) / 10000)⁻¹) ^ (17 : ℕ) := by norm_num
      have hl : ((1 + ((18393 : ℝ) / 10000)⁻¹) ^ ((17 : ℝ) / 12)) ^ (12 : ℕ) =
          (1 + ((18393 : ℝ) / 10000)⁻¹) ^ (17 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      by_contra hc; push Not at hc
      have : ((1 + ((18393 : ℝ) / 10000)⁻¹) ^ ((17 : ℝ) / 12)) ^ (12 : ℕ) ≤ ((18393 : ℝ) / 10000) ^ (12 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hc 12
      linarith
    linarith
  have : tribAlpha τ - 1 < (17 : ℝ) / 12 := by
    have hpow' : (1 + τ⁻¹) ^ (tribAlpha τ - 1) < (1 + τ⁻¹) ^ ((17 : ℝ) / 12) := by
      rwa [trib_b_pow_alpha_sub_one hτ]
    exact (Real.rpow_lt_rpow_left_iff (trib_b_gt_one hτ)).mp hpow'
  linarith

lemma trib_alpha_gt_one {τ : ℝ} (hτ : IsTribRoot τ) : 1 < tribAlpha τ := by
  linarith [trib_alpha_gt_12_5 hτ]

lemma trib_eta_pos {τ : ℝ} (hτ : IsTribRoot τ) : 0 < τ ^ (3 - tribAlpha τ) - 1 := by
  have h1 : 1 < τ ^ (3 - tribAlpha τ) :=
    Real.one_lt_rpow (tribRoot_gt_one hτ) (by linarith [trib_alpha_lt_29_12 hτ])
  linarith

/-! ## Derivative-Free `F_Trib` Single-Gate Contraction -/

/-- Exact Tribonacci potential `F_Trib(x, y, z) = x^{α*} + y^{α*} + z^{α*} + η max(x, y, z)^{α*}`. -/
def F_trib (τ x y z : ℝ) : ℝ :=
  let α := tribAlpha τ
  let η := τ ^ (3 - α) - 1
  x ^ α + y ^ α + z ^ α + η * (max (max x y) z) ^ α

lemma F_trib_perm12 (τ x y z : ℝ) : F_trib τ y x z = F_trib τ x y z := by
  unfold F_trib; dsimp only; rw [max_comm y x]; ring

lemma F_trib_perm23 (τ x y z : ℝ) : F_trib τ x z y = F_trib τ x y z := by
  unfold F_trib; dsimp only
  have : max (max x z) y = max (max x y) z := by
    rw [max_assoc, max_comm z y, ← max_assoc]
  rw [this]; ring

lemma F_trib_mono {τ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (hτ : IsTribRoot τ)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hz₁ : 0 ≤ z₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    F_trib τ x₁ y₁ z₁ ≤ F_trib τ x₂ y₂ z₂ := by
  have hα : 0 ≤ tribAlpha τ := by linarith [trib_alpha_gt_one hτ]
  have hη : 0 ≤ τ ^ (3 - tribAlpha τ) - 1 := (trib_eta_pos hτ).le
  unfold F_trib; dsimp only
  have h1 := Real.rpow_le_rpow hx₁ hx hα
  have h2 := Real.rpow_le_rpow hy₁ hy hα
  have h3 := Real.rpow_le_rpow hz₁ hz hα
  have h4 := Real.rpow_le_rpow (le_trans hx₁ (le_trans (le_max_left x₁ y₁) (le_max_left _ z₁)))
    (max_le_max (max_le_max hx hy) hz) hα
  nlinarith

/-- Two-line convexity lemma replacing calculus: for `α ≥ 1`, `λ ∈ (0, 1)`, `u, v ≥ 0`,
    `(u + v)^α ≤ λ^{1-α} u^α + (1 - λ)^{1-α} v^α`. -/
lemma rpow_add_le_weighted {α lam u v : ℝ} (hα : 1 ≤ α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ α ≤ lam ^ (1 - α) * u ^ α + (1 - lam) ^ (1 - α) * v ^ α := by
  have h1l : 0 < 1 - lam := by linarith
  have hc := (convexOn_rpow hα).2 (Set.mem_Ici.mpr (div_nonneg hu hlam0.le))
    (Set.mem_Ici.mpr (div_nonneg hv h1l.le)) hlam0.le h1l.le (by ring)
  simp only [smul_eq_mul] at hc
  have harg : lam * (u / lam) + (1 - lam) * (v / (1 - lam)) = u + v := by
    field_simp [hlam0.ne', h1l.ne']
  rw [harg] at hc
  have hL : lam * (u / lam) ^ α = lam ^ (1 - α) * u ^ α := by
    rw [Real.div_rpow hu hlam0.le, div_eq_mul_inv, ← Real.rpow_neg hlam0.le]
    have : lam * (u ^ α * lam ^ (-α)) = (lam ^ (1 : ℝ) * lam ^ (-α)) * u ^ α := by
      rw [Real.rpow_one]; ring
    rw [this, ← Real.rpow_add hlam0]; ring_nf
  have hR : (1 - lam) * (v / (1 - lam)) ^ α = (1 - lam) ^ (1 - α) * v ^ α := by
    rw [Real.div_rpow hv h1l.le, div_eq_mul_inv, ← Real.rpow_neg h1l.le]
    have : (1 - lam) * (v ^ α * (1 - lam) ^ (-α)) = ((1 - lam) ^ (1 : ℝ) * (1 - lam) ^ (-α)) * v ^ α := by
      rw [Real.rpow_one]; ring
    rw [this, ← Real.rpow_add h1l]; ring_nf
  linarith

/-- Helper: elementary `rpow` lower bound from a natural power inequality `c^q ≤ b^p`. -/
private lemma rpow_ge_of_pow_le {b c : ℝ} {p q : ℕ} (hb : 0 ≤ b) (_hc : 0 ≤ c) (hq : 0 < q)
    (h : c ^ q ≤ b ^ p) : c ≤ b ^ ((p : ℝ) / q) := by
  by_contra hlt; push Not at hlt
  have h1 : (b ^ ((p : ℝ) / q)) ^ q < c ^ q := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hb _) hq.ne'
  have h2 : (b ^ ((p : ℝ) / q)) ^ q = b ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  linarith

/-- Helper: elementary `rpow` upper bound from a natural power inequality `b^p ≤ c^q`. -/
private lemma rpow_le_of_pow_le {b c : ℝ} {p q : ℕ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 < q)
    (h : b ^ p ≤ c ^ q) : b ^ ((p : ℝ) / q) ≤ c := by
  by_contra hlt; push Not at hlt
  have h1 : c ^ q < (b ^ ((p : ℝ) / q)) ^ q := pow_lt_pow_left₀ hlt hc hq.ne'
  have h2 : (b ^ ((p : ℝ) / q)) ^ q = b ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  linarith

private lemma trib_ineq_g1 {τ r x : ℝ} (hτ : IsTribRoot τ) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    let α := tribAlpha τ
    let w := τ ^ (3 - α)
    w * (r + x) ^ α ≤ τ ^ α * r ^ α + τ ^ 2 * x ^ α := by
  intro α w
  have hα : 1 ≤ α := (trib_alpha_gt_one hτ).le
  have ht1 : 1 < τ := tribRoot_gt_one hτ
  have hlam0 : 0 < 1 - τ⁻¹ := by have : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1; linarith
  have hlam1 : 1 - τ⁻¹ < 1 := by have : 0 < τ⁻¹ := inv_pos.mpr hτ.1; linarith
  have hconv := rpow_add_le_weighted hα hlam0 hlam1 hr hx
  have hwpos : 0 < w := Real.rpow_pos_of_pos hτ.1 _
  have hmul := mul_le_mul_of_nonneg_left hconv hwpos.le
  have hcoeff1 : w * (1 - τ⁻¹) ^ (1 - α) = τ ^ α := by
    have hrel : 1 - τ⁻¹ = (1 + τ⁻¹) / τ ^ 2 := by
      field_simp [hτ.1.ne']; linarith [hτ.2]
    rw [hrel, Real.div_rpow (trib_b_pos hτ).le (by positivity)]
    have hnum : (1 + τ⁻¹) ^ (1 - α) = τ⁻¹ := by
      rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg (trib_b_pos hτ).le, trib_b_pow_alpha_sub_one hτ]
    have hden : (τ ^ 2) ^ (1 - α) = τ ^ (2 - 2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]; norm_num; ring_nf
    rw [hnum, hden, div_eq_mul_inv, ← Real.rpow_neg hτ.1.le, show τ⁻¹ = τ ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
    change τ ^ (3 - α) * (τ ^ (-1 : ℝ) * τ ^ (-(2 - 2 * α))) = τ ^ α
    rw [← Real.rpow_add hτ.1, ← Real.rpow_add hτ.1]; ring_nf
  have hcoeff2 : w * (1 - (1 - τ⁻¹)) ^ (1 - α) = τ ^ 2 := by
    rw [sub_sub_cancel, Real.inv_rpow hτ.1.le, ← Real.rpow_neg hτ.1.le]
    change τ ^ (3 - α) * τ ^ (-(1 - α)) = τ ^ (2 : ℕ)
    rw [← Real.rpow_add hτ.1, show (3 - α) + -(1 - α) = (2 : ℝ) by ring, ← Real.rpow_natCast]; norm_num
  calc w * (r + x) ^ α
      ≤ w * ((1 - τ⁻¹) ^ (1 - α) * r ^ α + (1 - (1 - τ⁻¹)) ^ (1 - α) * x ^ α) := hmul
    _ = (w * (1 - τ⁻¹) ^ (1 - α)) * r ^ α + (w * (1 - (1 - τ⁻¹)) ^ (1 - α)) * x ^ α := by ring
    _ = τ ^ α * r ^ α + τ ^ 2 * x ^ α := by rw [hcoeff1, hcoeff2]

private lemma trib_ineq_g2 {τ r x : ℝ} (hτ : IsTribRoot τ) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    let α := tribAlpha τ
    (r + x) ^ α ≤ τ ^ α * r ^ α + τ * x ^ α := by
  intro α
  have hα : 1 ≤ α := (trib_alpha_gt_one hτ).le
  have hlam0 : 0 < (τ + 1)⁻¹ := inv_pos.mpr (by linarith [hτ.1])
  have hlam1 : (τ + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [tribRoot_gt_one hτ])
  have hconv := rpow_add_le_weighted hα hlam0 hlam1 hr hx
  have hcoeff1 : ((τ + 1)⁻¹) ^ (1 - α) = τ ^ α := by
    rw [Real.inv_rpow (by linarith [hτ.1]), ← Real.rpow_neg (by linarith [hτ.1]), show -(1 - α) = α - 1 by ring]
    have : τ + 1 = τ * (1 + τ⁻¹) := by field_simp [hτ.1.ne']
    rw [this, Real.mul_rpow hτ.1.le (trib_b_pos hτ).le, trib_b_pow_alpha_sub_one hτ]
    rw [show τ ^ (α - 1) * τ = τ ^ (α - 1) * τ ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hτ.1]; ring_nf
  have hcoeff2 : (1 - (τ + 1)⁻¹) ^ (1 - α) = τ := by
    have : 1 - (τ + 1)⁻¹ = (1 + τ⁻¹)⁻¹ := by
      field_simp [hτ.1.ne', show τ + 1 ≠ 0 by linarith [hτ.1], show 1 + τ ≠ 0 by linarith [hτ.1]]
      ring
    rw [this, Real.inv_rpow (trib_b_pos hτ).le, ← Real.rpow_neg (trib_b_pos hτ).le, show -(1 - α) = α - 1 by ring]
    exact trib_b_pow_alpha_sub_one hτ
  rw [hcoeff1, hcoeff2] at hconv
  exact hconv

/-- Canonical Case (AB-1) bound on `h_s(a) = (a + s)^α - τ^α a^α` for `a ∈ [0, 1 - s]` and `s ≥ 2/3`. -/
private lemma h_s_max_endpoint {τ s a : ℝ} (hτ : IsTribRoot τ)
    (hs : (2 : ℝ) / 3 ≤ s) (_hs1 : s ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 - s) :
    (a + s) ^ tribAlpha τ - τ ^ tribAlpha τ * a ^ tribAlpha τ ≤
      1 - τ ^ tribAlpha τ * (1 - s) ^ tribAlpha τ := by
  set α := tribAlpha τ
  have hα : 1 < α := trib_alpha_gt_one hτ
  let f : ℝ → ℝ := fun u => (u + s) ^ α - τ ^ α * u ^ α
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 - s → f u ≤ f v := by
    intro u v hu huv hv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn f (Set.Icc u v) :=
        ((Continuous.rpow (continuous_id.add continuous_const) continuous_const
          (fun _ => Or.inr (by linarith))).sub
          (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith)))).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo u v,
          HasDerivAt f (α * (t + s) ^ (α - 1) - τ ^ α * (α * t ^ (α - 1))) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_le_of_lt hu ht.1
        have hd1 : HasDerivAt (fun x : ℝ => (x + s) ^ α) (α * (t + s) ^ (α - 1)) t := by
          simpa using ((hasDerivAt_id t).add_const s).rpow_const (Or.inl (by linarith : t + s ≠ 0))
        have hd2 : HasDerivAt (fun x : ℝ => τ ^ α * x ^ α) (τ ^ α * (α * t ^ (α - 1))) t := by
          have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht0.ne')).const_mul (τ ^ α)
          simpa [mul_assoc] using h
        exact hd1.sub hd2
      have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) :=
        fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope f hlt hcont hdiff with ⟨c, hc, hslope⟩
      have hfd_eq : deriv f c = α * (c + s) ^ (α - 1) - τ ^ α * (α * c ^ (α - 1)) :=
        (hderiv c hc).deriv
      rw [hfd_eq] at hslope
      have hc0 : 0 < c := lt_of_le_of_lt hu hc.1
      have hc1 : c < 1 - s := lt_of_lt_of_le hc.2 hv
      have hratio : τ ^ α * c ^ (α - 1) ≤ (c + s) ^ (α - 1) := by
        have hbase : (τ + 1) * c ≤ c + s := by
          have ht : τ < 2 := tribRoot_lt_two hτ
          nlinarith
        have hpow : ((τ + 1) * c) ^ (α - 1) ≤ (c + s) ^ (α - 1) :=
          Real.rpow_le_rpow (by nlinarith [hτ.1]) hbase (by linarith)
        have heq : (τ + 1) ^ (α - 1) = τ ^ α := by
          have : τ + 1 = τ * (1 + τ⁻¹) := by field_simp [hτ.1.ne']
          rw [this, Real.mul_rpow hτ.1.le (trib_b_pos hτ).le, trib_b_pow_alpha_sub_one hτ,
            show τ ^ (α - 1) * τ = τ ^ (α - 1) * τ ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hτ.1]
          ring_nf
        rwa [Real.mul_rpow (by linarith [hτ.1]) hc0.le, heq] at hpow
      have hfd_nn : 0 ≤ α * (c + s) ^ (α - 1) - τ ^ α * (α * c ^ (α - 1)) := by nlinarith
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hfd_nn
      linarith
  have hle := hmono a (1 - s) ha0 ha1 le_rfl
  dsimp [f] at hle
  have : (1 - s + s) ^ α = 1 := by ring_nf; exact Real.one_rpow α
  linarith

private lemma rat_2_3_pow : ((2 : ℝ) / 3) ^ ((12 : ℝ) / 5) ≤ (38 : ℝ) / 100 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_t_29_12 : ((18393 : ℝ) / 10000) ^ ((29 : ℝ) / 12) ≤ (439 : ℝ) / 100 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_3_17_12 : (3 : ℝ) ^ ((17 : ℝ) / 12) ≤ (475 : ℝ) / 100 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_3_2_17_12 : ((3 : ℝ) / 2) ^ ((17 : ℝ) / 12) ≤ (178 : ℝ) / 100 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_8_3_17_12 : ((8 : ℝ) / 3) ^ ((17 : ℝ) / 12) ≤ (402 : ℝ) / 100 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_8_5_17_12 : ((8 : ℝ) / 5) ^ ((17 : ℝ) / 12) ≤ (195 : ℝ) / 100 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_ta_lo : (43 : ℝ) / 10 ≤ ((18392 : ℝ) / 10000) ^ ((12 : ℝ) / 5) :=
  rpow_ge_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma rat_w_hi : ((18393 : ℝ) / 10000) ^ ((3 : ℝ) / 5) ≤ (1442 : ℝ) / 1000 :=
  rpow_le_of_pow_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma ab1_psi_bound {τ s a1 a1' : ℝ} (hτ : IsTribRoot τ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha1_0 : 0 ≤ a1) (ha1'_0 : 0 ≤ a1')
    (ha1_1 : a1 ≤ 1 - s) (ha1'_1 : a1' ≤ 1 - s) :
    ((a1 + s) ^ tribAlpha τ - τ ^ tribAlpha τ * a1 ^ tribAlpha τ) +
      ((a1' + s) ^ tribAlpha τ - τ ^ tribAlpha τ * a1' ^ tribAlpha τ) +
      (1 - τ ^ tribAlpha τ) * s ^ tribAlpha τ ≤ (20 : ℝ) / 100 := by
  set α := tribAlpha τ
  set ta := τ ^ α
  have hα : 1 < α := trib_alpha_gt_one hτ
  have htlo : (18392 : ℝ) / 10000 < τ := tribRoot_gt_18392 hτ
  have hthi : τ < (18393 : ℝ) / 10000 := tribRoot_lt_18393 hτ
  have halo : (12 : ℝ) / 5 < α := trib_alpha_gt_12_5 hτ
  have hahi : α < (29 : ℝ) / 12 := trib_alpha_lt_29_12 hτ
  have hta_lo : (43 : ℝ) / 10 < ta := calc
    (43 : ℝ) / 10 ≤ ((18392 : ℝ) / 10000) ^ ((12 : ℝ) / 5) := rat_ta_lo
    _ < τ ^ ((12 : ℝ) / 5) := Real.rpow_lt_rpow (by norm_num) htlo (by norm_num)
    _ ≤ ta := Real.rpow_le_rpow_of_exponent_le (tribRoot_gt_one hτ).le halo.le
  by_cases hs_lo : s ≤ (2 : ℝ) / 3
  · have h1 := trib_ineq_g2 hτ ha1_0 hs0
    have h2 := trib_ineq_g2 hτ ha1'_0 hs0
    have hsα : s ^ α ≤ (38 : ℝ) / 100 := calc
      s ^ α ≤ ((2 : ℝ) / 3) ^ α := Real.rpow_le_rpow hs0 hs_lo (by linarith)
      _ ≤ ((2 : ℝ) / 3) ^ ((12 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) halo.le
      _ ≤ (38 : ℝ) / 100 := rat_2_3_pow
    have hprod : (2 * τ + 1 - ta) * s ^ α ≤ (2 * (18393 / 10000) + 1 - 43 / 10) * (38 / 100) :=
      mul_le_mul (by linarith) hsα (Real.rpow_nonneg hs0 _) (by norm_num)
    linarith only [h1, h2, hprod]
  · push Not at hs_lo
    have h1 := h_s_max_endpoint hτ hs_lo.le hs1 ha1_0 ha1_1
    have h2 := h_s_max_endpoint hτ hs_lo.le hs1 ha1'_0 ha1'_1
    have hcv := rpow_add_le_weighted hα.le (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 : ℝ) / 3 < 1) (by linarith : 0 ≤ 1 - s) hs0
    have hone : (1 - s + s) ^ α = 1 := by ring_nf; exact Real.one_rpow α
    rw [hone] at hcv
    have h3p : ((1 : ℝ) / 3) ^ (1 - α) = (3 : ℝ) ^ (α - 1) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
    have h32p : (1 - (1 : ℝ) / 3) ^ (1 - α) = ((3 : ℝ) / 2) ^ (α - 1) := by
      rw [show (1 : ℝ) - 1 / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]; ring_nf
    rw [h3p, h32p] at hcv
    have h3hi : (3 : ℝ) ^ (α - 1) ≤ (475 : ℝ) / 100 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans rat_3_17_12
    have h32hi : ((3 : ℝ) / 2) ^ (α - 1) ≤ (178 : ℝ) / 100 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans rat_3_2_17_12
    have hc1 : (180 : ℝ) / 100 * (3 : ℝ) ^ (α - 1) ≤ 2 * ta := by linarith only [h3hi, hta_lo]
    have hc2 : (180 : ℝ) / 100 * ((3 : ℝ) / 2) ^ (α - 1) ≤ ta - 1 := by linarith only [h32hi, hta_lo]
    have hmul := mul_le_mul_of_nonneg_left hcv (by norm_num : (0 : ℝ) ≤ 180 / 100)
    have ht1 := mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (by linarith : 0 ≤ 1 - s) α)
    have ht2 := mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hs0 α)
    linarith only [h1, h2, hmul, ht1, ht2]

private lemma F_trib_gate_bound_ordered {τ z1 r1 r1' x2 r2 r2' : ℝ} (hτ : IsTribRoot τ)
    (hz1 : 0 ≤ z1) (hr1 : 0 ≤ r1) (hr1' : 0 ≤ r1') (hx2 : 0 ≤ x2) (hr2 : 0 ≤ r2) (hr2' : 0 ≤ r2')
    (h1ord : r1' ≤ r1) (h2ord : r2' ≤ r2) (hA2 : x2 ≤ r2 + z1) :
    F_trib τ (r1 + x2) (r1' + x2) z1 + F_trib τ (r2 + z1) (r2' + z1) x2 ≤
      τ ^ tribAlpha τ * (F_trib τ z1 r1 r1' + F_trib τ x2 r2 r2') := by
  set α := tribAlpha τ with hα_def
  set w := τ ^ (3 - α) with hw_def
  set η := w - 1 with hη_def
  set ta := τ ^ α with hta_def
  have hα : 1 < α := trib_alpha_gt_one hτ
  have hη : 0 < η := trib_eta_pos hτ
  have hwpos : 0 < w := by linarith
  have hta_pos : 0 < ta := Real.rpow_pos_of_pos hτ.1 _
  have hw_ta : ta * w = τ ^ 3 := by
    rw [hta_def, hw_def, ← Real.rpow_add hτ.1, show α + (3 - α) = (3 : ℝ) by ring, ← Real.rpow_natCast]; norm_num
  have hτ3 : τ ^ 3 = τ ^ 2 + τ + 1 := hτ.2
  have hg1a : w * (r1 + x2) ^ α ≤ ta * r1 ^ α + τ ^ 2 * x2 ^ α := trib_ineq_g1 hτ hr1 hx2
  have hg1b : w * (r2 + z1) ^ α ≤ ta * r2 ^ α + τ ^ 2 * z1 ^ α := trib_ineq_g1 hτ hr2 hz1
  have hg2a : (r1' + x2) ^ α ≤ ta * r1' ^ α + τ * x2 ^ α := trib_ineq_g2 hτ hr1' hx2
  have hg2b : (r2' + z1) ^ α ≤ ta * r2' ^ α + τ * z1 ^ α := trib_ineq_g2 hτ hr2' hz1
  have hm1 : max (max (r1 + x2) (r1' + x2)) z1 = max (r1 + x2) z1 := by
    rw [max_eq_left (by linarith : r1' + x2 ≤ r1 + x2)]
  have hm2 : max (max (r2 + z1) (r2' + z1)) x2 = max (r2 + z1) x2 := by
    rw [max_eq_left (by linarith : r2' + z1 ≤ r2 + z1)]
  have hmx1_ge : z1 ^ α ≤ (max (max z1 r1) r1') ^ α :=
    Real.rpow_le_rpow hz1 (le_trans (le_max_left z1 r1) (le_max_left _ r1')) (by linarith)
  have hmx2_ge : x2 ^ α ≤ (max (max x2 r2) r2') ^ α :=
    Real.rpow_le_rpow hx2 (le_trans (le_max_left x2 r2) (le_max_left _ r2')) (by linarith)
  have hmx2_r2 : r2 ^ α ≤ (max (max x2 r2) r2') ^ α :=
    Real.rpow_le_rpow hr2 (le_trans (le_max_right x2 r2) (le_max_left _ r2')) (by linarith)
  -- Rational brackets used in Cases AB-1, AB-2, BB
  have htlo : (18392 : ℝ) / 10000 < τ := tribRoot_gt_18392 hτ
  have hthi : τ < (18393 : ℝ) / 10000 := tribRoot_lt_18393 hτ
  have halo : (12 : ℝ) / 5 < α := trib_alpha_gt_12_5 hτ
  have hahi : α < (29 : ℝ) / 12 := trib_alpha_lt_29_12 hτ
  have hta_lo : (43 : ℝ) / 10 < ta := calc
    (43 : ℝ) / 10 ≤ ((18392 : ℝ) / 10000) ^ ((12 : ℝ) / 5) := rat_ta_lo
    _ < τ ^ ((12 : ℝ) / 5) := Real.rpow_lt_rpow (by norm_num) htlo (by norm_num)
    _ ≤ ta := Real.rpow_le_rpow_of_exponent_le (tribRoot_gt_one hτ).le halo.le
  have hw_hi : w < (1443 : ℝ) / 1000 := by
    have h1 := (Real.rpow_le_rpow hτ.1.le hthi.le (by linarith : 0 ≤ 3 - α)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 3 - α ≤ (3 : ℝ) / 5)).trans rat_w_hi)
    linarith only [h1]
  have hL : F_trib τ (r1 + x2) (r1' + x2) z1 + F_trib τ (r2 + z1) (r2' + z1) x2 =
      ((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * (max (r1 + x2) z1) ^ α) +
      ((r2 + z1) ^ α + (r2' + z1) ^ α + x2 ^ α + η * (max (r2 + z1) x2) ^ α) := by
    unfold F_trib; dsimp only; rw [hm1, hm2]
  have hR : ta * (F_trib τ z1 r1 r1' + F_trib τ x2 r2 r2') =
      ta * (z1 ^ α + r1 ^ α + r1' ^ α + η * (max (max z1 r1) r1') ^ α +
           (x2 ^ α + r2 ^ α + r2' ^ α + η * (max (max x2 r2) r2') ^ α)) := rfl
  rw [hL, hR]
  -- Split into Case (AA) and Case (AB) (since `hA2 : x2 ≤ r2 + z1`)
  by_cases hA1 : z1 ≤ r1 + x2
  · -- Case (AA)
    rw [max_eq_left hA1, max_eq_left hA2]
    have hsum : w * (r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α +
        (w * (r2 + z1) ^ α + (r2' + z1) ^ α + x2 ^ α) ≤
        ta * (r1 ^ α + r1' ^ α + r2 ^ α + r2' ^ α) + (τ ^ 2 + τ + 1) * (z1 ^ α + x2 ^ α) := by
      linarith [hg1a, hg1b, hg2a, hg2b]
    have hcoef : τ ^ 2 + τ + 1 = ta * w := by linarith [hτ3, hw_ta]
    rw [hcoef] at hsum
    have hmx1' : η * z1 ^ α ≤ η * (max (max z1 r1) r1') ^ α := mul_le_mul_of_nonneg_left hmx1_ge hη.le
    have hmx2' : η * x2 ^ α ≤ η * (max (max x2 r2) r2') ^ α := mul_le_mul_of_nonneg_left hmx2_ge hη.le
    have hRHS : ta * (w * (z1 ^ α + x2 ^ α)) ≤
        ta * ((z1 ^ α + η * (max (max z1 r1) r1') ^ α) + (x2 ^ α + η * (max (max x2 r2) r2') ^ α)) := by
      apply mul_le_mul_of_nonneg_left _ hta_pos.le
      rw [hη_def]; linarith
    have hL' : ((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * (r1 + x2) ^ α) +
        ((r2 + z1) ^ α + (r2' + z1) ^ α + x2 ^ α + η * (r2 + z1) ^ α) =
        w * (r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α +
        (w * (r2 + z1) ^ α + (r2' + z1) ^ α + x2 ^ α) := by rw [hη_def]; ring
    linarith
  · -- Case (AB): r1 + x2 < z1 and x2 ≤ r2 + z1
    push Not at hA1
    rw [max_eq_right hA1.le, max_eq_left hA2]
    have hz1_pos : 0 < z1 := by linarith
    have hcAB1 : (1 + w) * τ + w - τ ^ 3 < -(28 : ℝ) / 100 := by
      nlinarith [htlo, hthi, hw_hi]
    by_cases hAB : x2 ≤ r2
    · -- Subcase (AB-1): x2 ≤ r2
      have hg2_r2 : (r2 + z1) ^ α ≤ ta * r2 ^ α + τ * z1 ^ α := trib_ineq_g2 hτ hr2 hz1
      have hs1_le : x2 / z1 ≤ 1 := (div_le_one hz1_pos).mpr (by linarith)
      have h_b2 : (r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α - ta * (r2 ^ α + r2' ^ α + η * r2 ^ α) ≤
          (1 + w) * τ * z1 ^ α := by
        have hsum : w * (r2 + z1) ^ α + (r2' + z1) ^ α ≤ ta * (w * r2 ^ α + r2' ^ α) + (w + 1) * τ * z1 ^ α := by
          have hw_g2 : w * (r2 + z1) ^ α ≤ w * (ta * r2 ^ α + τ * z1 ^ α) := mul_le_mul_of_nonneg_left hg2_r2 hwpos.le
          linarith [hw_g2, hg2b]
        rw [hη_def]; linarith
      have h_b1_raw : ((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * z1 ^ α) + x2 ^ α -
          ta * (z1 ^ α + r1 ^ α + r1' ^ α + η * z1 ^ α + x2 ^ α) =
          (((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) + (1 - ta) * x2 ^ α) +
          (w - τ ^ 3) * z1 ^ α := by
        have : ta * w = τ ^ 3 := hw_ta
        rw [hη_def]
        calc ((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + (w - 1) * z1 ^ α) + x2 ^ α -
              ta * (z1 ^ α + r1 ^ α + r1' ^ α + (w - 1) * z1 ^ α + x2 ^ α)
            = (((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) + (1 - ta) * x2 ^ α) +
              (w - ta * w) * z1 ^ α := by ring
          _ = (((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) + (1 - ta) * x2 ^ α) +
              (w - τ ^ 3) * z1 ^ α := by rw [this]
      set s := x2 / z1
      set a1 := r1 / z1
      set a1' := r1' / z1
      have hs0 : 0 ≤ s := div_nonneg hx2 hz1_pos.le
      have ha1_0 : 0 ≤ a1 := div_nonneg hr1 hz1_pos.le
      have ha1'_0 : 0 ≤ a1' := div_nonneg hr1' hz1_pos.le
      have ha1_1 : a1 ≤ 1 - s := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hz1_pos]; linarith
      have ha1'_1 : a1' ≤ 1 - s := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hz1_pos]; linarith
      have hψ := ab1_psi_bound hτ hs0 hs1_le ha1_0 ha1'_0 ha1_1 ha1'_1
      have hscale : ((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) + (1 - ta) * x2 ^ α =
          z1 ^ α * (((a1 + s) ^ α - ta * a1 ^ α) + ((a1' + s) ^ α - ta * a1' ^ α) + (1 - ta) * s ^ α) := by
        have hp (u : ℝ) (hu : 0 ≤ u) : u ^ α = z1 ^ α * (u / z1) ^ α := by
          rw [Real.div_rpow hu hz1_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hz1_pos _).ne']
        have hpa : (r1 + x2) ^ α = z1 ^ α * (a1 + s) ^ α := by
          rw [hp (r1 + x2) (by linarith)]; congr 2; rw [add_div]
        have hpa' : (r1' + x2) ^ α = z1 ^ α * (a1' + s) ^ α := by
          rw [hp (r1' + x2) (by linarith)]; congr 2; rw [add_div]
        rw [hpa, hpa', hp r1 hr1, hp r1' hr1', hp x2 hx2]; ring
      have hz1α : 0 ≤ z1 ^ α := Real.rpow_nonneg hz1 _
      have h_b1 : ((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) + (1 - ta) * x2 ^ α ≤
          ((20 : ℝ) / 100) * z1 ^ α := by
        rw [hscale]
        calc z1 ^ α * (((a1 + s) ^ α - ta * a1 ^ α) + ((a1' + s) ^ α - ta * a1' ^ α) + (1 - ta) * s ^ α)
            ≤ z1 ^ α * (20 / 100) := mul_le_mul_of_nonneg_left hψ hz1α
          _ = (20 / 100) * z1 ^ α := by ring
      have hcb := mul_le_mul_of_nonneg_right hcAB1.le hz1α
      have hmx1_eq : max (max z1 r1) r1' = z1 := by
        rw [max_eq_left (by linarith : r1 ≤ z1), max_eq_left (by linarith : r1' ≤ z1)]
      have hmx2_eq : max (max x2 r2) r2' = r2 := by
        rw [max_eq_right hAB, max_eq_left h2ord]
      rw [hmx1_eq, hmx2_eq]
      have hsum_le :
          (((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * z1 ^ α) + x2 ^ α -
            ta * (z1 ^ α + r1 ^ α + r1' ^ α + η * z1 ^ α + x2 ^ α)) +
          ((r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α -
            ta * (r2 ^ α + r2' ^ α + η * r2 ^ α)) ≤ 0 := by
        have hstep := add_le_add h_b1 h_b2
        have hlhs_eq :
            (((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * z1 ^ α) + x2 ^ α -
              ta * (z1 ^ α + r1 ^ α + r1' ^ α + η * z1 ^ α + x2 ^ α)) +
            ((r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α -
              ta * (r2 ^ α + r2' ^ α + η * r2 ^ α)) =
            (((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) + (1 - ta) * x2 ^ α) +
            ((r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α -
              ta * (r2 ^ α + r2' ^ α + η * r2 ^ α)) + (w - τ ^ 3) * z1 ^ α := by
          rw [h_b1_raw]; ring
        rw [hlhs_eq]
        linarith only [hstep, hcb, hz1α]
      linarith only [hsum_le]
    · -- Subcase (AB-2): r2 < x2 (derivative-free λ = 3/8!)
      push Not at hAB
      have hcs : 2 * τ + 1 - τ ^ 3 < -(154 : ℝ) / 100 := by
        have ht3_lo : (18392 / 10000 : ℝ) ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (by norm_num) htlo.le 3
        linarith only [ht3_lo, hthi]
      have h_b1_2 : (r1 + x2) ^ α + (r1' + x2) ^ α + x2 ^ α -
          ta * (r1 ^ α + r1' ^ α + x2 ^ α + η * x2 ^ α) ≤
          -((154 : ℝ) / 100) * r2 ^ α := by
        have h1 := trib_ineq_g2 hτ hr1 hx2
        have h2 := trib_ineq_g2 hτ hr1' hx2
        have hr2_le_x2 : r2 ^ α ≤ x2 ^ α := Real.rpow_le_rpow hr2 hAB.le (by linarith)
        have hx2α : 0 ≤ x2 ^ α := Real.rpow_nonneg hx2 _
        have hstep1 : (r1 + x2) ^ α + (r1' + x2) ^ α + x2 ^ α -
            ta * (r1 ^ α + r1' ^ α + x2 ^ α + η * x2 ^ α) ≤ (2 * τ + 1 - τ ^ 3) * x2 ^ α := by
          rw [hη_def]
          calc (r1 + x2) ^ α + (r1' + x2) ^ α + x2 ^ α -
                ta * (r1 ^ α + r1' ^ α + x2 ^ α + (w - 1) * x2 ^ α)
              = ((r1 + x2) ^ α - ta * r1 ^ α) + ((r1' + x2) ^ α - ta * r1' ^ α) +
                (1 - ta * w) * x2 ^ α := by ring
            _ ≤ τ * x2 ^ α + τ * x2 ^ α + (1 - τ ^ 3) * x2 ^ α := by
                rw [hw_ta]; linarith only [h1, h2]
            _ = (2 * τ + 1 - τ ^ 3) * x2 ^ α := by ring
        have hstep2 := mul_le_mul_of_nonneg_right hcs.le hx2α
        linarith only [hstep1, hstep2, hr2_le_x2]
      have hconv := rpow_add_le_weighted hα.le (by norm_num : (0 : ℝ) < 3 / 8)
        (by norm_num : (3 : ℝ) / 8 < 1) hr2 hz1
      have h38 : ((3 : ℝ) / 8) ^ (1 - α) ≤ (402 : ℝ) / 100 := by
        rw [show (3 : ℝ) / 8 = ((8 : ℝ) / 3)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans rat_8_3_17_12
      have h58 : (1 - (3 : ℝ) / 8) ^ (1 - α) ≤ (195 : ℝ) / 100 := by
        rw [show (1 : ℝ) - 3 / 8 = ((8 : ℝ) / 5)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans rat_8_5_17_12
      have hw_r2 : w * ((3 : ℝ) / 8) ^ (1 - α) ≤ ta + (154 : ℝ) / 100 := by
        have hm := mul_le_mul hw_hi.le h38 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        linarith only [hm, hta_lo]
      have hw_z1 : w * (1 - (3 : ℝ) / 8) ^ (1 - α) + τ + w - τ ^ 3 ≤ 0 := by
        have hm := mul_le_mul hw_hi.le h58 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        have ht3_lo : (18392 / 10000 : ℝ) ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (by norm_num) htlo.le 3
        linarith only [hm, ht3_lo, hthi, hw_hi]
      have hm_conv := mul_le_mul_of_nonneg_left hconv hwpos.le
      have hr2α : 0 ≤ r2 ^ α := Real.rpow_nonneg hr2 _
      have hz1α : 0 ≤ z1 ^ α := Real.rpow_nonneg hz1 _
      have ht_r2 := mul_le_mul_of_nonneg_right hw_r2 hr2α
      have ht_z1 := mul_le_mul_of_nonneg_right hw_z1 hz1α
      have hmx1' : η * z1 ^ α ≤ η * (max (max z1 r1) r1') ^ α := mul_le_mul_of_nonneg_left hmx1_ge hη.le
      have hmx2' : η * x2 ^ α ≤ η * (max (max x2 r2) r2') ^ α := mul_le_mul_of_nonneg_left hmx2_ge hη.le
      have hb2_bound : (r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α -
          ta * (r2 ^ α + r2' ^ α) ≤
          (154 : ℝ) / 100 * r2 ^ α + (w * (1 - (3 : ℝ) / 8) ^ (1 - α) + τ) * z1 ^ α := by
        calc (r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α - ta * (r2 ^ α + r2' ^ α)
            = w * (r2 + z1) ^ α + ((r2' + z1) ^ α - ta * r2' ^ α) - ta * r2 ^ α := by
              rw [hη_def]; ring
          _ ≤ w * ((3 / 8) ^ (1 - α) * r2 ^ α + (1 - 3 / 8) ^ (1 - α) * z1 ^ α) + τ * z1 ^ α - ta * r2 ^ α := by
              linarith only [hm_conv, hg2b]
          _ = (w * (3 / 8) ^ (1 - α) * r2 ^ α - ta * r2 ^ α) +
              (w * (1 - 3 / 8) ^ (1 - α) + τ) * z1 ^ α := by ring
          _ ≤ (154 / 100) * r2 ^ α + (w * (1 - 3 / 8) ^ (1 - α) + τ) * z1 ^ α := by
              linarith only [ht_r2]
      have hzb1 : z1 ^ α + η * z1 ^ α - ta * (z1 ^ α + η * (max (max z1 r1) r1') ^ α) ≤
          (w - τ ^ 3) * z1 ^ α := by
        have h := mul_le_mul_of_nonneg_left hmx1' hta_pos.le
        calc z1 ^ α + η * z1 ^ α - ta * (z1 ^ α + η * (max (max z1 r1) r1') ^ α)
            = w * z1 ^ α - ta * z1 ^ α - ta * (η * (max (max z1 r1) r1') ^ α) := by
              rw [hη_def]; ring
          _ ≤ w * z1 ^ α - ta * z1 ^ α - ta * (η * z1 ^ α) := by linarith only [h]
          _ = (w - ta * w) * z1 ^ α := by rw [hη_def]; ring
          _ = (w - τ ^ 3) * z1 ^ α := by rw [hw_ta]
      have hmx2_t := mul_le_mul_of_nonneg_left hmx2' hta_pos.le
      have hsum_all :
          ((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * z1 ^ α) +
          ((r2 + z1) ^ α + (r2' + z1) ^ α + x2 ^ α + η * (r2 + z1) ^ α) -
          ta * (z1 ^ α + r1 ^ α + r1' ^ α + η * (max (max z1 r1) r1') ^ α +
                (x2 ^ α + r2 ^ α + r2' ^ α + η * (max (max x2 r2) r2') ^ α)) ≤ 0 := by
        have htot := add_le_add (add_le_add h_b1_2 hb2_bound) hzb1
        have hrew :
            ((r1 + x2) ^ α + (r1' + x2) ^ α + z1 ^ α + η * z1 ^ α) +
            ((r2 + z1) ^ α + (r2' + z1) ^ α + x2 ^ α + η * (r2 + z1) ^ α) -
            ta * (z1 ^ α + r1 ^ α + r1' ^ α + η * (max (max z1 r1) r1') ^ α +
                  (x2 ^ α + r2 ^ α + r2' ^ α + η * (max (max x2 r2) r2') ^ α)) =
            ((r1 + x2) ^ α + (r1' + x2) ^ α + x2 ^ α - ta * (r1 ^ α + r1' ^ α + x2 ^ α + η * x2 ^ α)) +
            ((r2 + z1) ^ α + (r2' + z1) ^ α + η * (r2 + z1) ^ α - ta * (r2 ^ α + r2' ^ α)) +
            (z1 ^ α + η * z1 ^ α - ta * (z1 ^ α + η * (max (max z1 r1) r1') ^ α)) +
            (ta * (η * x2 ^ α) - ta * (η * (max (max x2 r2) r2') ^ α)) := by ring
        rw [hrew]
        linarith only [htot, ht_z1, hmx2_t]
      linarith only [hsum_all]

/-- Key single-gate inequality: `F_Trib(r₁ + x₂, r₁' + x₂, z₁) + F_Trib(r₂ + z₁, r₂' + z₁, x₂)
    ≤ τ^{α*} (F_Trib(z₁, r₁, r₁') + F_Trib(x₂, r₂, r₂'))` for all nonnegative 6-tuples. -/
theorem F_trib_gate_bound {τ z1 r1 r1' x2 r2 r2' : ℝ} (hτ : IsTribRoot τ)
    (hz1 : 0 ≤ z1) (hr1 : 0 ≤ r1) (hr1' : 0 ≤ r1') (hx2 : 0 ≤ x2) (hr2 : 0 ≤ r2) (hr2' : 0 ≤ r2') :
    F_trib τ (r1 + x2) (r1' + x2) z1 + F_trib τ (r2 + z1) (r2' + z1) x2 ≤
      τ ^ tribAlpha τ * (F_trib τ z1 r1 r1' + F_trib τ x2 r2 r2') := by
  have hsym : ∀ {z1 r1 r1' x2 r2 r2' : ℝ},
      0 ≤ z1 → 0 ≤ r1 → 0 ≤ r1' → 0 ≤ x2 → 0 ≤ r2 → 0 ≤ r2' →
      r1' ≤ r1 → r2' ≤ r2 →
      F_trib τ (r1 + x2) (r1' + x2) z1 + F_trib τ (r2 + z1) (r2' + z1) x2 ≤
        τ ^ tribAlpha τ * (F_trib τ z1 r1 r1' + F_trib τ x2 r2 r2') := by
    intro z1 r1 r1' x2 r2 r2' hz1 hr1 hr1' hx2 hr2 hr2' h1 h2
    by_cases hA2 : x2 ≤ r2 + z1
    · exact F_trib_gate_bound_ordered hτ hz1 hr1 hr1' hx2 hr2 hr2' h1 h2 hA2
    · by_cases hA1 : z1 ≤ r1 + x2
      · have h := F_trib_gate_bound_ordered hτ hx2 hr2 hr2' hz1 hr1 hr1' h2 h1 hA1
        linarith
      · push Not at hA1 hA2
        linarith
  rcases le_total r1' r1 with h1 | h1 <;> rcases le_total r2' r2 with h2 | h2
  · exact hsym hz1 hr1 hr1' hx2 hr2 hr2' h1 h2
  · have h := hsym hz1 hr1 hr1' hx2 hr2' hr2 h1 h2
    rwa [F_trib_perm12 τ (r2 + z1) (r2' + z1) x2, F_trib_perm23 τ x2 r2 r2'] at h
  · have h := hsym hz1 hr1' hr1 hx2 hr2 hr2' h1 h2
    rwa [F_trib_perm12 τ (r1 + x2) (r1' + x2) z1, F_trib_perm23 τ z1 r1 r1'] at h
  · have h := hsym hz1 hr1' hr1 hx2 hr2' hr2 h1 h2
    rwa [F_trib_perm12 τ (r1 + x2) (r1' + x2) z1, F_trib_perm23 τ z1 r1 r1',
         F_trib_perm12 τ (r2 + z1) (r2' + z1) x2, F_trib_perm23 τ x2 r2 r2'] at h
end
end QLDPCDepthHierarchy
end
