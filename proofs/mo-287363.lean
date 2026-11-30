import OMAStatements.S_mo_287363

/-!
mo-287363 (pending statement): a dimension-free Azuma inequality for vector martingales.

Route (Pinelis 1994, Hilbert-space case). For `‖d‖ ≤ b`, writing `a = ‖x‖` and `p = ⟪x, d⟫`
(`|p| ≤ a b`), `‖x + d‖² ≤ a² + b² + 2p = θ (a + b)² + (1 - θ) (a - b)²` with `θ = (ab + p)/(2ab)`.
Since `u ↦ cosh √u` is convex (`cosh_sqrt_convex`, from the power series of `cosh`),
`cosh(l‖x + d‖) ≤ cosh(l a) cosh(l b) + (sinh(l b)/b) ⟪w(x), d⟫` with `w(x) = (sinh(l‖x‖)/‖x‖) x`
(`cosh_norm_add_le`). The linear term has conditional mean zero, so
`E cosh(l‖S_{n+1}‖) ≤ cosh(l bₙ) E cosh(l‖Sₙ‖)` (`cosh_step`), hence
`E cosh(l‖S_N‖) ≤ ∏ cosh(l bᵢ) ≤ exp(l² ∑ bᵢ²/2)` (`cosh_mgf_le`), and Markov's inequality with
`l = r/∑ bᵢ²` gives `P(‖S_N‖ ≥ r) ≤ 2 exp(-r²/(2 ∑ bᵢ²))` (`vector_azuma`), stronger than the
statement's `4 ∑ Bᵢ²`.
-/

namespace VecAzuma

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

/-- `u ↦ cosh √u` is convex on `[0, ∞)`, in two-point form. -/
theorem cosh_sqrt_convex {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cosh (Real.sqrt (θ * s ^ 2 + (1 - θ) * t ^ 2)) ≤ θ * cosh s + (1 - θ) * cosh t := by
  have hθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hu : 0 ≤ θ * s ^ 2 + (1 - θ) * t ^ 2 := by positivity
  refine hasSum_le (fun n => ?_)
    (Real.hasSum_cosh (Real.sqrt (θ * s ^ 2 + (1 - θ) * t ^ 2)))
    (((Real.hasSum_cosh s).mul_left θ).add
      ((Real.hasSum_cosh t).mul_left (1 - θ)))
  have hp : (θ * s ^ 2 + (1 - θ) * t ^ 2) ^ n ≤
      θ * (s ^ 2) ^ n + (1 - θ) * (t ^ 2) ^ n := by
    simpa only [smul_eq_mul] using
      (convexOn_pow (𝕜 := ℝ) n).2 (sq_nonneg s) (sq_nonneg t)
        hθ0 hθ (by ring : θ + (1 - θ) = 1)
  simp only [pow_mul, Real.sq_sqrt hu]
  calc
    (θ * s ^ 2 + (1 - θ) * t ^ 2) ^ n / (Nat.factorial (2 * n) : ℝ) ≤
        (θ * (s ^ 2) ^ n + (1 - θ) * (t ^ 2) ^ n) / (Nat.factorial (2 * n) : ℝ) :=
      div_le_div_of_nonneg_right hp (by positivity)
    _ = θ * ((s ^ 2) ^ n / (Nat.factorial (2 * n) : ℝ)) +
        (1 - θ) * ((t ^ 2) ^ n / (Nat.factorial (2 * n) : ℝ)) := by ring

/-- The vector `(sinh(l ‖x‖)/‖x‖) x` (zero at `x = 0`). -/
noncomputable def wvec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (l : ℝ) (x : E) :
    E :=
  (sinh (l * ‖x‖) / ‖x‖) • x

/-- Pinelis's pointwise inequality in a real inner product space. -/
theorem cosh_norm_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l b : ℝ}
    (hl : 0 ≤ l) (hb : 0 ≤ b) (x d : E) (hd : ‖d‖ ≤ b) :
    cosh (l * ‖x + d‖) ≤ cosh (l * ‖x‖) * cosh (l * b) + (sinh (l * b) / b) * ⟪wvec l x, d⟫ := by
  by_cases hb0 : b = 0
  · have hd0 : d = 0 := norm_le_zero_iff.mp (by simpa [hb0] using hd)
    simp [hb0, hd0]
  by_cases hx0 : x = 0
  · subst x
    simp only [zero_add, norm_zero, mul_zero, cosh_zero, one_mul, wvec,
      sinh_zero, zero_div, zero_smul, inner_zero_left, mul_zero, add_zero]
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hl (norm_nonneg d)), abs_of_nonneg (mul_nonneg hl hb)]
    exact mul_le_mul_of_nonneg_left hd hl
  let a : ℝ := ‖x‖
  let p : ℝ := ⟪x, d⟫
  have ha : 0 < a := norm_pos_iff.mpr hx0
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hp : |p| ≤ a * b :=
    (abs_real_inner_le_norm x d).trans (mul_le_mul_of_nonneg_left hd ha.le)
  have hp' := abs_le.mp hp
  let θ : ℝ := (a * b + p) / (2 * a * b)
  have hden : 0 < 2 * a * b := by positivity
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hp'.1]) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith [hp'.2])
  have hmix : θ * (l * (a + b)) ^ 2 + (1 - θ) * (l * |a - b|) ^ 2 =
      l ^ 2 * (a ^ 2 + b ^ 2 + 2 * p) := by
    simp only [mul_pow, sq_abs]
    dsimp [θ]
    field_simp
    <;> ring
  have hnorm : ‖x + d‖ ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * p := by
    rw [norm_add_sq_real]
    have hdsq : ‖d‖ ^ 2 ≤ b ^ 2 := by nlinarith [norm_nonneg d]
    change a ^ 2 + 2 * p + ‖d‖ ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * p
    linarith
  have hsq : (l * ‖x + d‖) ^ 2 ≤
      θ * (l * (a + b)) ^ 2 + (1 - θ) * (l * |a - b|) ^ 2 := by
    rw [hmix, mul_pow]
    exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg l)
  have hcosh : cosh (l * ‖x + d‖) ≤
      cosh (Real.sqrt (θ * (l * (a + b)) ^ 2 + (1 - θ) * (l * |a - b|) ^ 2)) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hl (norm_nonneg _)), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hc := cosh_sqrt_convex (mul_nonneg hl (by positivity : 0 ≤ a + b))
    (mul_nonneg hl (abs_nonneg (a - b))) hθ0 hθ1
  have habs : cosh (l * |a - b|) = cosh (l * (a - b)) := by
    have he : l * |a - b| = |l * (a - b)| := by rw [abs_mul, abs_of_nonneg hl]
    rw [he, Real.cosh_abs]
  calc
    cosh (l * ‖x + d‖) ≤ θ * cosh (l * (a + b)) +
        (1 - θ) * cosh (l * |a - b|) := hcosh.trans hc
    _ = cosh (l * ‖x‖) * cosh (l * b) +
        (sinh (l * b) / b) * ⟪wvec l x, d⟫ := by
      rw [habs, mul_add, mul_sub, Real.cosh_add, Real.cosh_sub]
      simp only [wvec, real_inner_smul_left]
      change θ * (cosh (l * a) * cosh (l * b) + sinh (l * a) * sinh (l * b)) +
        (1 - θ) * (cosh (l * a) * cosh (l * b) - sinh (l * a) * sinh (l * b)) =
        cosh (l * a) * cosh (l * b) + (sinh (l * b) / b) * ((sinh (l * a) / a) * p)
      dsimp [θ]
      field_simp
      <;> ring

/-- `‖w(x)‖ ≤ sinh(l ‖x‖)`. -/
theorem norm_wvec_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : ℝ}
    (hl : 0 ≤ l) (x : E) : ‖wvec l x‖ ≤ sinh (l * ‖x‖) := by
  unfold wvec
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : 0 ≤ sinh (l * ‖x‖) := Real.sinh_nonneg_iff.mpr (by positivity)
    rw [abs_div, abs_of_nonneg hs, abs_of_pos hxpos, div_mul_cancel₀ _ hxpos.ne']

/-- `w` is measurable. -/
theorem measurable_wvec {d : ℕ} (l : ℝ) :
    Measurable (wvec (E := EuclideanSpace ℝ (Fin d)) l) := by
  unfold wvec
  fun_prop

/-- The martingale property kills the linear term: `E ⟪W, Y⟫ = 0` when `W` is `m`-measurable and
`E[Y | m] = 0`. -/
theorem integral_inner_condExp_zero {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {d : ℕ} {W Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hW : StronglyMeasurable[m] W) (hWY : Integrable (fun ω => ⟪W ω, Y ω⟫) μ)
    (hY : Integrable Y μ) (hc : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪W ω, Y ω⟫ ∂μ = 0 := by
  have hp := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hW hWY hY
  calc
    ∫ ω, ⟪W ω, Y ω⟫ ∂μ = ∫ ω, (μ[fun ω => ⟪W ω, Y ω⟫ | m]) ω ∂μ :=
      (integral_condExp hm).symm
    _ = ∫ ω, ⟪W ω, (μ[Y | m]) ω⟫ ∂μ := integral_congr_ae hp
    _ = ∫ ω, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hc] with ω hω
      simp only [Pi.zero_apply] at hω
      rw [hω, inner_zero_right]
    _ = 0 := integral_zero Ω ℝ

/-- One martingale step: `E cosh(l‖S + Y‖) ≤ cosh(l b) E cosh(l‖S‖)`. -/
theorem cosh_step {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {d : ℕ} {S Y : Ω → EuclideanSpace ℝ (Fin d)} {l b M : ℝ} (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hS : StronglyMeasurable[m] S) (hSM : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ M)
    (hY : StronglyMeasurable[mΩ] Y) (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ b) (hc : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, cosh (l * ‖S ω + Y ω‖) ∂μ ≤ cosh (l * b) * ∫ ω, cosh (l * ‖S ω‖) ∂μ := by
  have hS' : StronglyMeasurable[mΩ] S := hS.mono hm
  have hbound : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ |M| :=
    hSM.mono fun ω hω => hω.trans (le_abs_self M)
  have hcosh : ∀ (X : Ω → EuclideanSpace ℝ (Fin d)) (C : ℝ),
      StronglyMeasurable[mΩ] X → 0 ≤ C →
      (∀ᵐ ω ∂μ, ‖X ω‖ ≤ C) → Integrable (fun ω => cosh (l * ‖X ω‖)) μ := by
    intro X C hX hC hXC
    apply Integrable.of_bound
      (Real.continuous_cosh.comp_stronglyMeasurable (hX.norm.const_mul l)).aestronglyMeasurable
      (cosh (l * C))
    filter_upwards [hXC] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hl (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hl hC)]
    exact mul_le_mul_of_nonneg_left hω hl
  have hCS : Integrable (fun ω => cosh (l * ‖S ω‖)) μ :=
    hcosh S |M| hS' (abs_nonneg M) hbound
  have hCSY : Integrable (fun ω => cosh (l * ‖S ω + Y ω‖)) μ := by
    apply hcosh (fun ω => S ω + Y ω) (|M| + b) (hS'.add hY)
      (add_nonneg (abs_nonneg M) hb)
    filter_upwards [hbound, hYb] with ω hω hy
    exact (norm_add_le _ _).trans (add_le_add hω hy)
  have hW : StronglyMeasurable[m] (fun ω => wvec l (S ω)) :=
    ((measurable_wvec l).comp hS.measurable).stronglyMeasurable
  have hWY : Integrable (fun ω => ⟪wvec l (S ω), Y ω⟫) μ := by
    apply Integrable.of_bound ((hW.mono hm).inner hY).aestronglyMeasurable
      (sinh (l * |M|) * b)
    filter_upwards [hbound, hYb] with ω hω hy
    have hw : ‖wvec l (S ω)‖ ≤ sinh (l * |M|) :=
      (norm_wvec_le hl (S ω)).trans
        (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hω hl))
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hw hy (norm_nonneg _) ((norm_nonneg _).trans hw))
  have hYi : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable b hYb
  have hz : (∫ ω, ⟪wvec l (S ω), Y ω⟫ ∂μ) = 0 :=
    integral_inner_condExp_zero hm hW hWY hYi hc
  calc
    (∫ ω, cosh (l * ‖S ω + Y ω‖) ∂μ) ≤
        ∫ ω, cosh (l * ‖S ω‖) * cosh (l * b) +
          (sinh (l * b) / b) * ⟪wvec l (S ω), Y ω⟫ ∂μ := by
      apply integral_mono_ae hCSY
        ((hCS.mul_const _).add (hWY.const_mul _))
      filter_upwards [hYb] with ω hy
      exact cosh_norm_add_le hl hb (S ω) (Y ω) hy
    _ = cosh (l * b) * ∫ ω, cosh (l * ‖S ω‖) ∂μ := by
      rw [integral_add (hCS.mul_const _) (hWY.const_mul _),
        integral_mul_const, integral_const_mul, hz]
      ring

/-- Iterating along a filtration: `E cosh(l‖∑_{i<N} εᵢ‖) ≤ ∏_{i<N} cosh(l bᵢ)`. -/
theorem cosh_mgf_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (b : ℕ → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (hb : ∀ i, 0 ≤ b i) (N : ℕ)
    (h : ∀ i < N, StronglyMeasurable[ℱ (i + 1)] (ε i) ∧ μ[ε i | ℱ i] =ᵐ[μ] 0 ∧
      ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ b i) :
    ∫ ω, cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖) ∂μ ≤ ∏ i ∈ Finset.range N, cosh (l * b i) := by
  revert h
  induction N with
  | zero =>
      intro h
      simp
  | succ N ih =>
      intro h
      have hprev : ∀ i < N, StronglyMeasurable[ℱ (i + 1)] (ε i) ∧
          μ[ε i | ℱ i] =ᵐ[μ] 0 ∧ ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ b i := by
        intro i hi
        exact h i (Nat.lt_trans hi (Nat.lt_succ_self N))
      have hS : StronglyMeasurable[ℱ N]
          (fun ω => ∑ i ∈ Finset.range N, ε i ω) := by
        apply Finset.stronglyMeasurable_fun_sum
        intro i hi
        exact (hprev i (Finset.mem_range.mp hi)).1.mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      have hSM : ∀ᵐ ω ∂μ,
          ‖∑ i ∈ Finset.range N, ε i ω‖ ≤ ∑ i ∈ Finset.range N, b i := by
        have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range N, ‖ε i ω‖ ≤ b i := by
          apply (Filter.eventually_all_finset (Finset.range N)).mpr
          intro i hi
          exact (hprev i (Finset.mem_range.mp hi)).2.2
        filter_upwards [hall] with ω hω
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hω)
      have hN := h N (Nat.lt_succ_self N)
      have hstep := cosh_step (ℱ.le N) hl (hb N) hS hSM
        (hN.1.mono (ℱ.le (N + 1))) hN.2.2 hN.2.1
      simp only [Finset.sum_range_succ, Finset.prod_range_succ]
      exact hstep.trans (by
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left (ih hprev) (le_of_lt (Real.cosh_pos (l * b N))))

/-- Dimension-free Azuma–Hoeffding inequality (Pinelis): `P(‖∑ εᵢ‖ ≥ r) ≤ 2 exp(-r²/(2 ∑ bᵢ²))`. -/
theorem vector_azuma {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (N : ℕ)
    (h : ∀ i < N, StronglyMeasurable[ℱ (i + 1)] (ε i) ∧ μ[ε i | ℱ i] =ᵐ[μ] 0 ∧
      ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ b i)
    {r : ℝ} (hr : 0 < r) (hB : 0 < ∑ i ∈ Finset.range N, b i ^ 2) :
    μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} ≤
      2 * exp (-(r ^ 2) / (2 * ∑ i ∈ Finset.range N, b i ^ 2)) := by
  let s : ℝ := ∑ i ∈ Finset.range N, b i ^ 2
  let l : ℝ := r / s
  have hs : 0 < s := hB
  have hl : 0 ≤ l := le_of_lt (div_pos hr hs)
  have hsum : StronglyMeasurable (fun ω => ∑ i ∈ Finset.range N, ε i ω) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    exact ((h i (Finset.mem_range.mp hi)).1).mono (ℱ.le (i + 1))
  have hbound : ∀ᵐ ω ∂μ, ‖∑ i ∈ Finset.range N, ε i ω‖ ≤
      ∑ i ∈ Finset.range N, b i := by
    have hi : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range N, ‖ε i ω‖ ≤ b i :=
      (Filter.eventually_all_finset _).2 (fun i hi =>
        (h i (Finset.mem_range.mp hi)).2.2)
    filter_upwards [hi] with ω hω
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hω)
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range N, b i :=
    Finset.sum_nonneg (fun i _ => hb i)
  have hint : Integrable (fun ω => cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖)) μ := by
    apply Integrable.of_bound
      (Real.continuous_cosh.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul hsum.norm)).aestronglyMeasurable
      (cosh (l * ∑ i ∈ Finset.range N, b i))
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    apply Real.cosh_le_cosh.mpr
    change |l * ‖∑ i ∈ Finset.range N, ε i ω‖| ≤
      |l * ∑ i ∈ Finset.range N, b i|
    rw [abs_of_nonneg (mul_nonneg hl (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hl hnonneg)]
    exact mul_le_mul_of_nonneg_left hω hl
  have hmgf : (∫ ω, cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖) ∂μ) ≤
      exp (l ^ 2 * s / 2) := by
    calc
      _ ≤ ∏ i ∈ Finset.range N, cosh (l * b i) := cosh_mgf_le ℱ ε b hl hb N h
      _ ≤ ∏ i ∈ Finset.range N, exp ((l * b i) ^ 2 / 2) := by
        apply Finset.prod_le_prod
        · intro i hi
          exact (Real.cosh_pos _).le
        · intro i hi
          exact Real.cosh_le_exp_half_sq _
      _ = exp (l ^ 2 * s / 2) := by
        rw [← Real.exp_sum]
        congr 1
        simp only [s, mul_pow, Finset.sum_div, Finset.mul_sum]
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖))
    (Filter.Eventually.of_forall (fun ω => (Real.cosh_pos _).le)) hint (cosh (l * r))
  have hset : μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} ≤
      μ.real {ω | cosh (l * r) ≤ cosh (l * ‖∑ i ∈ Finset.range N, ε i ω‖)} := by
    refine measureReal_mono ?_ (by finiteness)
    intro ω hω
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hl hr.le),
      abs_of_nonneg (mul_nonneg hl (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hω hl
  have hp : cosh (l * r) * μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} ≤
      exp (l ^ 2 * s / 2) :=
    (mul_le_mul_of_nonneg_left hset (Real.cosh_pos _).le).trans (hmark.trans hmgf)
  have he : exp (l * r) ≤ 2 * cosh (l * r) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(l * r))]
  have hp0 : 0 ≤ μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} :=
    measureReal_nonneg
  have heP := mul_le_mul_of_nonneg_right he hp0
  have hquot : μ.real {ω | r ≤ ‖∑ i ∈ Finset.range N, ε i ω‖} ≤
      2 * exp (l ^ 2 * s / 2 - l * r) := by
    rw [Real.exp_sub, ← mul_div_assoc]
    apply (le_div_iff₀ (Real.exp_pos _)).2
    nlinarith [hp, heP]
  have halg : l ^ 2 * s / 2 - l * r = -(r ^ 2) / (2 * s) := by
    dsimp [l]
    field_simp [ne_of_gt hs]
    <;> ring
  rw [halg] at hquot
  exact hquot

end VecAzuma

open MeasureTheory ProbabilityTheory VecAzuma in
theorem OMA.solution : type_of% @OMA.S_mo_287363.main := by
  refine ⟨2, by norm_num, ?_⟩
  intro Ω m μ hμ d N ℱ ε B h r hr
  have hs : 0 ≤ ∑ i ∈ Finset.range N, B i ^ 2 :=
    Finset.sum_nonneg fun i hi => sq_nonneg (B i)
  by_cases hz : (∑ i ∈ Finset.range N, B i ^ 2) = 0
  · simp only [hz, mul_zero, div_zero, Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := μ)).trans (by norm_num)
  · have hp : 0 < ∑ i ∈ Finset.range N, B i ^ 2 := lt_of_le_of_ne hs (Ne.symm hz)
    have ha : ∀ i < N, StronglyMeasurable[ℱ (i + 1)] (ε i) ∧
        μ[ε i | ℱ i] =ᵐ[μ] 0 ∧ ∀ᵐ ω ∂μ, ‖ε i ω‖ ≤ |B i| := by
      intro i hi
      refine ⟨(h i hi).1, (h i hi).2.2.1, ?_⟩
      filter_upwards [(h i hi).2.2.2] with ω hω
      exact hω.trans (le_abs_self (B i))
    have hb : 0 < ∑ i ∈ Finset.range N, |B i| ^ 2 := by
      simpa only [sq_abs] using hp
    have haz := VecAzuma.vector_azuma ℱ ε (fun i => |B i|)
      (fun i => abs_nonneg (B i)) N ha hr hb
    simp only [sq_abs] at haz
    apply haz.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (sq_nonneg r)
    · positivity
    · linarith
