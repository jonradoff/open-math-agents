import OMAStatements.S_mo_433804

open Matrix

namespace Sol433804

/-- The conclusion of `main` for the data `(red, green, blue, a, b)`. -/
def RingSol (red green blue : Fin 3 → ℝ) (a b : ℝ) : Prop :=
  ∃ u w : Fin 3 → ℝ, dotProduct u u = 1 ∧ dotProduct w w = 1 ∧ dotProduct u w = 0 ∧
    dotProduct red u = 0 ∧ dotProduct green (Real.cos a • u + Real.sin a • w) = 0 ∧
    dotProduct blue (Real.cos b • u + Real.sin b • w) = 0

/-- A squashed ring: all conditions except `|w| = 1`, which is weakened to `|w| ≤ 1`. -/
def Squashed (red green blue : Fin 3 → ℝ) (a b : ℝ) (u w : Fin 3 → ℝ) : Prop :=
  dotProduct u u = 1 ∧ dotProduct w w ≤ 1 ∧ dotProduct u w = 0 ∧
    dotProduct red u = 0 ∧ dotProduct green (Real.cos a • u + Real.sin a • w) = 0 ∧
    dotProduct blue (Real.cos b • u + Real.sin b • w) = 0

/-- The red great circle through `u₀`. -/
noncomputable def uφ (red u₀ : Fin 3 → ℝ) (φ : ℝ) : Fin 3 → ℝ :=
  Real.cos φ • u₀ + Real.sin φ • crossProduct red u₀

/-- The determinant `det(u, green, blue)` of the linear system for `w`. -/
noncomputable def Dt (green blue u : Fin 3 → ℝ) : ℝ :=
  dotProduct u (crossProduct green blue)

/-- Cramer numerator: `N(u) = c_g (blue × u) + c_b (u × green)`. -/
noncomputable def Nv (green blue : Fin 3 → ℝ) (a b : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(Real.cos a / Real.sin a) * dotProduct green u) • crossProduct blue u +
    (-(Real.cos b / Real.sin b) * dotProduct blue u) • crossProduct u green

/-- Step 0: relabelling the colours rotates the ring. -/
theorem relabel (red green blue : Fin 3 → ℝ) (a b : ℝ)
    (h : RingSol blue red green (Real.pi - b) (Real.pi - b + a)) :
    RingSol red green blue a b := by
  rcases h with ⟨u₀, w₀, hu, hw, huw, hblue, hred, hgreen⟩
  let s : ℝ := Real.pi - b
  let u : Fin 3 → ℝ := Real.cos s • u₀ + Real.sin s • w₀
  let w : Fin 3 → ℝ := (-Real.sin s) • u₀ + Real.cos s • w₀
  have hwu : dotProduct w₀ u₀ = 0 := by
    rw [dotProduct_comm, huw]
  have hc := Real.sin_sq_add_cos_sq s
  have hrot (t : ℝ) : Real.cos t • u + Real.sin t • w =
      Real.cos (t + s) • u₀ + Real.sin (t + s) • w₀ := by
    ext i
    simp only [u, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.cos_add, Real.sin_add]
    ring
  refine ⟨u, w, ?_, ?_, ?_, hred, ?_, ?_⟩
  · simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hw, huw, hwu]
    nlinarith [hc]
  · simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hw, huw, hwu]
    nlinarith [hc]
  · simp only [u, w, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hw, huw, hwu]
    ring
  · rw [hrot]
    simpa only [s, add_comm a (Real.pi - b)] using hgreen
  · rw [hrot]
    have hs : b + s = Real.pi := by dsimp [s]; ring
    rw [hs]
    simp [Real.cos_pi, Real.sin_pi, dotProduct_smul, hblue]

/-- The gap hypotheses when the middle gap is the largest. -/
theorem trig_facts (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    (h1 : a ≤ b - a) (h2 : Real.pi - b ≤ b - a) (h3 : b - a ≤ Real.pi / 2) :
    0 < Real.cos a ∧ Real.cos b < 0 ∧ 0 ≤ Real.cos (b - a) ∧ 0 < Real.sin a ∧
      0 < Real.sin b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · linarith
  · apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · linarith
    · linarith [Real.pi_pos]
  · apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by linarith [Real.pi_pos], h3⟩
  · exact Real.sin_pos_of_pos_of_lt_pi ha (lt_trans hab hb)
  · exact Real.sin_pos_of_pos_of_lt_pi (lt_trans ha hab) hb

/-- Step 1, analysis: the quadratic has a root in `[-1, 1]`. -/
theorem exists_mu (Δ γ p q s : ℝ) (hp : p < 0) (hpq : 0 ≤ p + q) :
    ∃ μ : ℝ, -1 ≤ μ ∧ μ ≤ 1 ∧ Δ * (p + μ ^ 2 * q) - μ * γ * s = 0 := by
  by_cases hΔ : Δ = 0
  · refine ⟨0, by norm_num, by norm_num, ?_⟩
    simp [hΔ]
  let f : ℝ → ℝ := fun μ => Δ * (Δ * (p + μ ^ 2 * q) - μ * γ * s)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hzero : f 0 ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Δ) hp.le
    dsimp [f]
    nlinarith
  have hsum : 0 ≤ f 1 + f (-1) := by
    have h := mul_nonneg (sq_nonneg Δ) hpq
    dsimp [f]
    nlinarith
  by_cases hone : 0 ≤ f 1
  · obtain ⟨μ, hμ, hroot⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn
        (show 0 ∈ Set.Icc (f 0) (f 1) from ⟨hzero, hone⟩)
    refine ⟨μ, le_trans (by norm_num) hμ.1, hμ.2, ?_⟩
    exact (mul_eq_zero.mp hroot).resolve_left hΔ
  · have hneg : 0 ≤ f (-1) := by linarith
    obtain ⟨μ, hμ, hroot⟩ :=
      intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hf.continuousOn
        (show 0 ∈ Set.Icc (f 0) (f (-1)) from ⟨hzero, hneg⟩)
    refine ⟨μ, hμ.1, le_trans hμ.2 (by norm_num), ?_⟩
    exact (mul_eq_zero.mp hroot).resolve_left hΔ

/-- Step 1, algebra: a root `μ` gives a flat squashed ring. -/
theorem squashed_of_mu (red green blue : Fin 3 → ℝ) (a b μ : ℝ)
    (hr : dotProduct red red = 1) (hg : dotProduct green green = 1)
    (hrg : |dotProduct red green| < 1) (hca : 0 < Real.cos a) (hμ1 : -1 ≤ μ) (hμ2 : μ ≤ 1)
    (hroot : dotProduct red (crossProduct green blue) *
        (Real.cos a * Real.cos b + μ ^ 2 * (Real.sin a * Real.sin b)) -
        μ * (dotProduct green blue - dotProduct green red * dotProduct blue red) *
          Real.sin (b - a) = 0) :
    ∃ u w, Squashed red green blue a b u w := by
  let d := dotProduct red green
  let t := crossProduct red green
  let z := green - d • red
  have hgr : dotProduct green red = d := dotProduct_comm _ _
  have hrt : dotProduct red t = 0 := dot_self_cross _ _
  have hgt : dotProduct green t = 0 := dot_cross_self _ _
  have htr : dotProduct t red = 0 := by rw [dotProduct_comm]; exact hrt
  have htg : dotProduct t green = 0 := by rw [dotProduct_comm]; exact hgt
  have hrz : dotProduct red z = 0 := by
    simp [z, dotProduct_sub, dotProduct_smul, hr, d]
  have htz : dotProduct t z = 0 := by
    simp [z, dotProduct_sub, dotProduct_smul, htg, htr]
  have hzt : dotProduct z t = 0 := by rw [dotProduct_comm]; exact htz
  have htt : dotProduct t t = 1 - d ^ 2 := by
    simp only [t, cross_dot_cross, hr, hg, hgr]
    dsimp [d]
    ring
  have hzz : dotProduct z z = 1 - d ^ 2 := by
    simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hr, hg, hgr]
    dsimp [d]
    ring
  have hcross_t : crossProduct red t = -z := by
    simp only [t, cross_cross_eq_smul_sub_smul', hr, one_smul]
    simp [z, d]
  have hcross_z : crossProduct red z = t := by
    simp [z, t, map_sub, map_smul]
  let v := Real.cos a • t + (μ * Real.sin a) • z
  have hrv : dotProduct red v = 0 := by
    simp [v, dotProduct_add, dotProduct_smul, hrt, hrz]
  have hcross_v : crossProduct red v =
      -(Real.cos a) • z + (μ * Real.sin a) • t := by
    simp [v, map_add, map_smul, hcross_t, hcross_z]
  have hvv : dotProduct v v =
      (1 - d ^ 2) * (Real.cos a ^ 2 + (μ * Real.sin a) ^ 2) := by
    simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, htt, hzz, htz, hzt]
    ring
  have hd : 0 < 1 - d ^ 2 := by
    have h := abs_lt.mp hrg
    dsimp [d]
    nlinarith [mul_pos (by linarith : 0 < 1 - dotProduct red green)
      (by linarith : 0 < 1 + dotProduct red green)]
  have hvpos : 0 < dotProduct v v := by
    rw [hvv]
    apply mul_pos hd
    nlinarith only [sq_nonneg (μ * Real.sin a), sq_pos_of_pos hca]
  have hgz : dotProduct green z = 1 - d ^ 2 := by
    simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hg, hgr]
    ring
  have hgreen : dotProduct green
      (Real.cos a • v + Real.sin a • (μ • crossProduct red v)) = 0 := by
    rw [hcross_v]
    simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul, hgt, hgz]
    ring
  have hbt : dotProduct blue t = dotProduct red (crossProduct green blue) := by
    exact triple_product_permutation _ _ _
  have hbz : dotProduct blue z =
      dotProduct green blue - dotProduct green red * dotProduct blue red := by
    simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hgr]
    rw [dotProduct_comm blue green]
  have hblue : dotProduct blue
      (Real.cos b • v + Real.sin b • (μ • crossProduct red v)) = 0 := by
    rw [hcross_v]
    simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul, hbt, hbz]
    rw [Real.sin_sub] at hroot
    linear_combination hroot
  let c := (Real.sqrt (dotProduct v v))⁻¹
  let u := c • v
  let w := μ • crossProduct red u
  have hs : Real.sqrt (dotProduct v v) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hvpos)
  have hc : c * c * dotProduct v v = 1 := by
    dsimp [c]
    field_simp [hs]
    nlinarith only [Real.sq_sqrt (le_of_lt hvpos)]
  have huu : dotProduct u u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nlinarith only [hc]
  have hru : dotProduct red u = 0 := by
    simp [u, dotProduct_smul, hrv]
  refine ⟨u, w, huu, ?_, ?_, hru, ?_, ?_⟩
  · have hur : dotProduct u red = 0 := by rw [dotProduct_comm]; exact hru
    simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      cross_dot_cross, hr, huu, hru, hur]
    nlinarith only [mul_nonneg (by linarith only [hμ1] : 0 ≤ μ + 1)
      (by linarith only [hμ2] : 0 ≤ 1 - μ)]
  · simp [w, dotProduct_smul, dot_cross_self]
  · have heq : Real.cos a • u + Real.sin a • w =
        c • (Real.cos a • v + Real.sin a • (μ • crossProduct red v)) := by
      simp [u, w, map_smul, smul_add, smul_smul]
      <;> module
    rw [heq, dotProduct_smul, hgreen, smul_zero]
  · have heq : Real.cos b • u + Real.sin b • w =
        c • (Real.cos b • v + Real.sin b • (μ • crossProduct red v)) := by
      simp [u, w, map_smul, smul_add, smul_smul]
      <;> module
    rw [heq, dotProduct_smul, hblue, smul_zero]


/-- Unit vectors that are not parallel have a nonzero cross product. -/
theorem cross_ne_zero_of_unit (g bl : Fin 3 → ℝ) (hg : dotProduct g g = 1)
    (hb : dotProduct bl bl = 1) (h : |dotProduct g bl| < 1) : crossProduct g bl ≠ 0 := by
  intro hz
  have hc := cross_dot_cross g bl g bl
  rw [hz, zero_dotProduct, hg, hb, dotProduct_comm bl g] at hc
  have hs : (dotProduct g bl) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h
  nlinarith

/-- (S): a squashed ring plus a nonzero direction orthogonal to `u`, green and blue
gives a genuine ring. -/
theorem singular_case (red green blue : Fin 3 → ℝ) (a b : ℝ) (u w k : Fin 3 → ℝ)
    (hS : Squashed red green blue a b u w) (hk : k ≠ 0) (hku : dotProduct k u = 0)
    (hkg : dotProduct k green = 0) (hkb : dotProduct k blue = 0) :
    RingSol red green blue a b := by
  rcases hS with ⟨hu, hw, huw, hru, hg, hb⟩
  have hkk : 0 ≤ dotProduct k k := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)
  have hkn : dotProduct k k ≠ 0 := by
    intro h
    exact hk (dotProduct_self_eq_zero.mp h)
  let A := dotProduct k k
  let B := dotProduct w k
  let C := dotProduct w w
  let D := B ^ 2 + A * (1 - C)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (sq_nonneg B) (mul_nonneg hkk (sub_nonneg.mpr hw))
  let t := (-B + Real.sqrt D) / A
  have hAt : A * t = -B + Real.sqrt D := by
    dsimp [t]
    field_simp [show A ≠ 0 from hkn]
  have hs : (A * t + B) ^ 2 = D := by
    rw [hAt]
    convert Real.sq_sqrt hD using 1 <;> ring
  have hp : A * (C + 2 * t * B + t ^ 2 * A - 1) = 0 := by
    dsimp [D] at hs
    nlinarith [hs]
  have hq : C + 2 * t * B + t ^ 2 * A = 1 := by
    have hz := (mul_eq_zero.mp hp).resolve_left hkn
    linarith
  have hunit : dotProduct (w + t • k) (w + t • k) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [dotProduct_comm k w]
    change C + t * B + t * (B + t * A) = 1
    nlinarith [hq]
  have huk : dotProduct u k = 0 := by rwa [dotProduct_comm]
  have hgk : dotProduct green k = 0 := by rwa [dotProduct_comm]
  have hbk : dotProduct blue k = 0 := by rwa [dotProduct_comm]
  refine ⟨u, w + t • k, hu, hunit, ?_, hru, ?_, ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, huw, huk, mul_zero,
      add_zero]
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hg ⊢
    rw [hgk]
    simpa only [mul_zero, add_zero] using hg
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hb ⊢
    rw [hbk]
    simpa only [mul_zero, add_zero] using hb

/-- The red circle consists of unit vectors orthogonal to red. -/
theorem uφ_props (red u₀ : Fin 3 → ℝ) (hr : dotProduct red red = 1)
    (hu : dotProduct u₀ u₀ = 1) (hru : dotProduct red u₀ = 0) (φ : ℝ) :
    dotProduct (uφ red u₀ φ) (uφ red u₀ φ) = 1 ∧ dotProduct red (uφ red u₀ φ) = 0 := by
  have hc : dotProduct (crossProduct red u₀) (crossProduct red u₀) = 1 := by
    rw [cross_dot_cross, hr, hu, hru]
    ring
  have hcu : dotProduct (crossProduct red u₀) u₀ = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self red u₀
  constructor
  · simp only [uφ, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hc, dot_cross_self, hcu,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  · simp [uφ, dotProduct_add, dotProduct_smul, hru, dot_self_cross]

/-- Half a turn reverses the point of the red circle. -/
theorem uφ_pi (red u₀ : Fin 3 → ℝ) : uφ red u₀ Real.pi = -u₀ := by
  simp [uφ, Real.cos_pi, Real.sin_pi]

/-- Cramer's rule: for `det ≠ 0` the vector `N / det` solves the green and blue conditions. -/
theorem cramer_sol (green blue : Fin 3 → ℝ) (a b : ℝ) (u : Fin 3 → ℝ)
    (hsa : Real.sin a ≠ 0) (hsb : Real.sin b ≠ 0) (hD : Dt green blue u ≠ 0) :
    dotProduct u ((Dt green blue u)⁻¹ • Nv green blue a b u) = 0 ∧
      dotProduct green (Real.cos a • u + Real.sin a • ((Dt green blue u)⁻¹ • Nv green blue a b u))
        = 0 ∧
      dotProduct blue (Real.cos b • u + Real.sin b • ((Dt green blue u)⁻¹ • Nv green blue a b u))
        = 0 := by
  have hgD : dotProduct green (crossProduct blue u) = Dt green blue u := by
    exact (triple_product_permutation u green blue).symm
  have hbD : dotProduct blue (crossProduct u green) = Dt green blue u := by
    exact triple_product_permutation blue u green
  constructor
  · simp [Nv, dotProduct_add, dotProduct_smul]
  constructor
  · simp only [Nv, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dot_cross_self, hgD, mul_zero, add_zero]
    field_simp
    <;> ring
  · simp only [Nv, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dot_self_cross, hbD, mul_zero, zero_add]
    field_simp
    <;> ring

/-- Cramer's rule: for `det ≠ 0` the solution is unique. -/
theorem cramer_unique (green blue : Fin 3 → ℝ) (a b : ℝ) (u w : Fin 3 → ℝ)
    (hsa : Real.sin a ≠ 0) (hsb : Real.sin b ≠ 0) (hD : Dt green blue u ≠ 0)
    (hu : dotProduct u w = 0) (hg : dotProduct green (Real.cos a • u + Real.sin a • w) = 0)
    (hb : dotProduct blue (Real.cos b • u + Real.sin b • w) = 0) :
    w = (Dt green blue u)⁻¹ • Nv green blue a b u := by
  have hgw : dotProduct green w =
      -(Real.cos a / Real.sin a) * dotProduct green u := by
    have hg' := hg
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hg'
    calc
      dotProduct green w = (-Real.cos a * dotProduct green u) / Real.sin a := by
        apply (eq_div_iff hsa).2
        nlinarith [hg']
      _ = -(Real.cos a / Real.sin a) * dotProduct green u := by ring
  have hbw : dotProduct blue w =
      -(Real.cos b / Real.sin b) * dotProduct blue u := by
    have hb' := hb
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hb'
    calc
      dotProduct blue w = (-Real.cos b * dotProduct blue u) / Real.sin b := by
        apply (eq_div_iff hsb).2
        nlinarith [hb']
      _ = -(Real.cos b / Real.sin b) * dotProduct blue u := by ring
  have hid : dotProduct u (crossProduct green blue) • w =
      dotProduct u w • crossProduct green blue +
        dotProduct green w • crossProduct blue u +
        dotProduct blue w • crossProduct u green := by
    funext i
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, cross_apply, Pi.smul_apply] <;> ring
  rw [hu, hgw, hbw, zero_smul, zero_add] at hid
  change Dt green blue u • w = Nv green blue a b u at hid
  calc
    w = (Dt green blue u)⁻¹ • (Dt green blue u • w) := by
      rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
    _ = (Dt green blue u)⁻¹ • Nv green blue a b u :=
      congrArg (fun v => (Dt green blue u)⁻¹ • v) hid

namespace CodexW42439

theorem cont_cross {X : Type*} [TopologicalSpace X]
    {f g : X → Fin 3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => crossProduct (f x) (g x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] <;> fun_prop

theorem coord_bound (w : Fin 3 → ℝ) (hw : dotProduct w w ≤ 1) :
    ∀ i, -1 ≤ w i ∧ w i ≤ 1 := by
  intro i
  have hi : w i * w i ≤ dotProduct w w := by
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
  constructor <;> nlinarith [sq_nonneg (w i + 1), sq_nonneg (w i - 1)]

end CodexW42439

/-- Step 2: a squashed ring gives a genuine ring. -/
theorem squash (red green blue : Fin 3 → ℝ) (a b : ℝ) (hr : dotProduct red red = 1)
    (hgb : crossProduct green blue ≠ 0) (hsa : 0 < Real.sin a) (hsb : 0 < Real.sin b)
    (u₀ w₀ : Fin 3 → ℝ) (hS : Squashed red green blue a b u₀ w₀) :
    RingSol red green blue a b := by
  classical
  let U : ℝ → Fin 3 → ℝ := uφ red u₀
  let D : ℝ → ℝ := fun t => Dt green blue (U t)
  have hU : Continuous U := by
    change Continuous (fun t => Real.cos t • u₀ + Real.sin t • crossProduct red u₀)
    fun_prop
  have hD : Continuous D := hU.dotProduct continuous_const
  have hU0 : U 0 = u₀ := by simp [U, uφ]
  have hUpi : U Real.pi = -u₀ := uφ_pi red u₀
  have hDpi : D Real.pi = -D 0 := by
    simp only [D, Dt, hUpi, hU0, neg_dotProduct]
  have hprops (t : ℝ) : dotProduct (U t) (U t) = 1 ∧ dotProduct red (U t) = 0 :=
    uφ_props red u₀ hr hS.1 hS.2.2.2.1 t
  have hsing (t : ℝ) (w : Fin 3 → ℝ)
      (hs : Squashed red green blue a b (U t) w) (hd : D t = 0) :
      RingSol red green blue a b := by
    apply singular_case red green blue a b (U t) w (crossProduct green blue) hs hgb
    · rw [dotProduct_comm]
      exact hd
    · rw [dotProduct_comm, dot_self_cross]
    · rw [dotProduct_comm, dot_cross_self]
  by_cases hD0 : D 0 = 0
  · exact hsing 0 w₀ (by simpa only [hU0] using hS) hD0
  let S : Set (ℝ × (Fin 3 → ℝ)) := {p | 0 ≤ p.1 ∧ p.1 ≤ Real.pi ∧
    0 ≤ D p.1 * D 0 ∧ Squashed red green blue a b (U p.1) p.2}
  have hclosed : IsClosed S := by
    dsimp [S]
    unfold Squashed
    simp only [Set.ofPred_and]
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_const ?_).inter
      ((isClosed_eq ?_ continuous_const).inter
      ((isClosed_le ?_ continuous_const).inter
      ((isClosed_eq ?_ continuous_const).inter
      ((isClosed_eq ?_ continuous_const).inter
      ((isClosed_eq ?_ continuous_const).inter
      (isClosed_eq ?_ continuous_const))))))))
    all_goals fun_prop
  have hcompact : IsCompact S := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc : IsCompact (Set.Icc
        ((0 : ℝ), fun _ : Fin 3 => (-1 : ℝ))
        (Real.pi, fun _ : Fin 3 => (1 : ℝ)))) hclosed
    intro p hp
    have hw := CodexW42439.coord_bound p.2 hp.2.2.2.2.1
    exact ⟨⟨hp.1, fun i => (hw i).1⟩, ⟨hp.2.1, fun i => (hw i).2⟩⟩
  have hmem : (0, w₀) ∈ S := by
    exact ⟨le_rfl, Real.pi_pos.le, mul_self_nonneg _, by simpa only [hU0] using hS⟩
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn ⟨(0, w₀), hmem⟩
    continuous_fst.continuousOn
  have hpS : Squashed red green blue a b (U p.1) p.2 := hp.2.2.2
  by_cases hdp : D p.1 = 0
  · exact hsing p.1 p.2 hpS hdp
  by_cases hnorm : dotProduct p.2 p.2 = 1
  · exact ⟨U p.1, p.2, hpS.1, hnorm, hpS.2.2⟩
  have hnormlt : dotProduct p.2 p.2 < 1 := lt_of_le_of_ne hpS.2.1 hnorm
  have hsign : 0 < D p.1 * D 0 :=
    lt_of_le_of_ne hp.2.2.1 (Ne.symm (mul_ne_zero hdp hD0))
  have hppi : p.1 < Real.pi := by
    apply lt_of_le_of_ne hp.2.1
    intro he
    have hh := hp.2.2.1
    rw [he, hDpi] at hh
    nlinarith [sq_pos_of_ne_zero hD0]
  let W : ℝ → Fin 3 → ℝ := fun t => (D t)⁻¹ • Nv green blue a b (U t)
  have hN : Continuous (fun t => Nv green blue a b (U t)) := by
    unfold Nv
    apply Continuous.add
    · have hc : Continuous (fun t => -(Real.cos a / Real.sin a) * dotProduct green (U t)) :=
        continuous_const.mul (continuous_const.dotProduct hU)
      exact hc.smul (CodexW42439.cont_cross continuous_const hU)
    · have hc : Continuous (fun t => -(Real.cos b / Real.sin b) * dotProduct blue (U t)) :=
        continuous_const.mul (continuous_const.dotProduct hU)
      exact hc.smul (CodexW42439.cont_cross hU continuous_const)
  have hW : ContinuousAt W p.1 :=
    (hD.continuousAt.inv₀ hdp).smul hN.continuousAt
  have hWp : W p.1 = p.2 := by
    symm
    exact cramer_unique green blue a b (U p.1) p.2 hsa.ne' hsb.ne' hdp
      hpS.2.2.1 hpS.2.2.2.2.1 hpS.2.2.2.2.2
  have hWW : ContinuousAt (fun t => dotProduct (W t) (W t)) p.1 := by
    have hc : Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => dotProduct q.1 q.2) :=
      continuous_fst.dotProduct continuous_snd
    exact hc.continuousAt.comp (hW.prodMk hW)
  have he1 : ∀ᶠ t in nhds p.1, dotProduct (W t) (W t) < 1 :=
    hWW.eventually_lt continuousAt_const (by simpa only [hWp] using hnormlt)
  have he2 : ∀ᶠ t in nhds p.1, 0 < D t * D 0 :=
    continuousAt_const.eventually_lt (hD.mul continuous_const).continuousAt hsign
  have he3 : ∀ᶠ t in nhds p.1, t < Real.pi :=
    continuousAt_id.eventually_lt continuousAt_const hppi
  have he : ∀ᶠ t in nhdsWithin p.1 (Set.Ioi p.1),
      dotProduct (W t) (W t) < 1 ∧ 0 < D t * D 0 ∧ t < Real.pi :=
    nhdsWithin_le_nhds (he1.and (he2.and he3))
  obtain ⟨t, ht, hgt⟩ := (he.and self_mem_nhdsWithin).exists
  have hdt : D t ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ht
    exact (lt_irrefl 0) ht.2.1
  have hsol := cramer_sol green blue a b (U t) hsa.ne' hsb.ne' hdt
  have hst : (t, W t) ∈ S := by
    exact ⟨le_trans hp.1 (le_of_lt hgt), ht.2.2.le, ht.2.1.le,
      (hprops t).1, ht.1.le, hsol.1, (hprops t).2, hsol.2⟩
  exact False.elim ((not_lt_of_ge (hmax hst)) hgt)

/-- The case in which the middle gap `b - a` is the largest. -/
theorem core (red green blue : Fin 3 → ℝ) (a b : ℝ)
    (hr : dotProduct red red = 1) (hg : dotProduct green green = 1)
    (hb : dotProduct blue blue = 1) (hrg : |dotProduct red green| < 1)
    (hgb : |dotProduct green blue| < 1) (ha : 0 < a) (hab : a < b) (hbpi : b < Real.pi)
    (h1 : a ≤ b - a) (h2 : Real.pi - b ≤ b - a) (h3 : b - a ≤ Real.pi / 2) :
    RingSol red green blue a b := by
  obtain ⟨hca, hcb, hcba, hsa, hsb⟩ := trig_facts a b ha hab hbpi h1 h2 h3
  have hp : Real.cos a * Real.cos b < 0 := mul_neg_of_pos_of_neg hca hcb
  have hpq : 0 ≤ Real.cos a * Real.cos b + Real.sin a * Real.sin b := by
    nlinarith [Real.cos_sub b a]
  obtain ⟨μ, hμ1, hμ2, hroot⟩ := exists_mu
    (dotProduct red (crossProduct green blue))
    (dotProduct green blue - dotProduct green red * dotProduct blue red)
    (Real.cos a * Real.cos b) (Real.sin a * Real.sin b) (Real.sin (b - a)) hp hpq
  obtain ⟨u, w, hS⟩ := squashed_of_mu red green blue a b μ hr hg hrg hca hμ1 hμ2 hroot
  exact squash red green blue a b hr (cross_ne_zero_of_unit green blue hg hb hgb)
    hsa hsb u w hS

end Sol433804

theorem OMA.solution : type_of% @OMA.S_mo_433804.main := by
  intro red green blue hr hg hb hrg hgb hbr a b ha hab hbpi ha2 hba2 hpib2
  change Sol433804.RingSol red green blue a b
  have hcases :
      (a ≤ b - a ∧ Real.pi - b ≤ b - a) ∨
      (b - a ≤ a ∧ Real.pi - b ≤ a) ∨
      (a ≤ Real.pi - b ∧ b - a ≤ Real.pi - b) := by
    by_cases h1 : a ≤ b - a
    · by_cases h2 : Real.pi - b ≤ b - a
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · by_cases h2 : Real.pi - b ≤ a
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Sol433804.core red green blue a b hr hg hb hrg hgb
      ha hab hbpi h1 h2 hba2
  · apply Sol433804.relabel red green blue a b
    exact Sol433804.core blue red green (Real.pi - b) (Real.pi - b + a)
      hb hr hg hbr hrg (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · apply Sol433804.relabel red green blue a b
    apply Sol433804.relabel blue red green (Real.pi - b) (Real.pi - b + a)
    have e1 : Real.pi - (Real.pi - b + a) = b - a := by ring
    have e2 : Real.pi - (Real.pi - b + a) + (Real.pi - b) = Real.pi - a := by ring
    rw [e2, e1]
    exact Sol433804.core green blue red (b - a) (Real.pi - a)
      hg hb hr hgb hbr (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
