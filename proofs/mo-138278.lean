import OMAStatements.S_mo_138278

namespace OMA.P138278

open MeasureTheory Set
open scoped FourierTransform ContDiff

/-- Angular (unnormalized) Fourier transform: `G f p = ∫ f w * exp(-i⟪w,p⟫)`. -/
noncomputable def G (f : ℂ → ℝ) (p : ℂ) : ℂ :=
  (𝓕 (fun z : ℂ => (f z : ℂ))) (p / (2 * Real.pi))

/-- The regularized logarithmic kernel (zero on the diagonal). -/
noncomputable def Kr (s : ℝ) (v : ℂ) : ℝ :=
  if v = 0 then 0 else (Real.exp (-(s * ‖v‖ ^ 2)) - Real.exp (-s)) / s

theorem frullani (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (Real.exp (-(s * a)) - Real.exp (-s)) / s) (Ioi 0) ∧
    ∫ s in Ioi (0:ℝ), (Real.exp (-(s * a)) - Real.exp (-s)) / s = - Real.log a := by
  have hint : IntegrableOn
      (fun s : ℝ => (Real.exp (-(s * a)) - Real.exp (-s)) / s) (Ioi 0) := by
    have hm : 0 < min a 1 := lt_min ha zero_lt_one
    have hmajor := (exp_neg_integrableOn_Ioi 0 hm).const_mul |1 - a|
    have hmeas : Measurable (fun s : ℝ =>
        (Real.exp (-(s * a)) - Real.exp (-s)) / s) := by fun_prop
    refine hmajor.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    have hleft : -s ∈ Iic (-(min a 1) * s) := by
      change -s ≤ -(min a 1) * s
      nlinarith [min_le_right a 1]
    have hright : -(s * a) ∈ Iic (-(min a 1) * s) := by
      change -(s * a) ≤ -(min a 1) * s
      nlinarith [min_le_left a 1]
    have hb := (convex_Iic (-(min a 1) * s)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => Real.differentiableAt_exp)
      (fun x hx => by
        simpa only [Real.deriv_exp, Real.norm_eq_abs, Real.abs_exp] using
          Real.exp_le_exp.mpr hx) hleft hright
    calc
      ‖(Real.exp (-(s * a)) - Real.exp (-s)) / s‖ =
          ‖Real.exp (-(s * a)) - Real.exp (-s)‖ / s := by
        rw [norm_div, Real.norm_eq_abs s, abs_of_pos hs]
      _ ≤ (Real.exp (-(min a 1) * s) * ‖-(s * a) - -s‖) / s :=
        div_le_div_of_nonneg_right hb hs.le
      _ = |1 - a| * Real.exp (-(min a 1) * s) := by
        rw [show -(s * a) - -s = s * (1 - a) by ring, norm_mul,
          Real.norm_eq_abs s, abs_of_pos hs, Real.norm_eq_abs]
        field_simp
  refine ⟨hint, ?_⟩
  have hc : Continuous (fun x : ℝ => Real.exp (-x)) := by fun_prop
  have hL : Filter.Tendsto (fun x : ℝ => Real.exp (-x))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hv := Frullani.integral_Ioi_eq (b := 1)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) ha zero_lt_one hL
    Real.tendsto_exp_neg_atTop_nhds_zero
    (by simpa only [smul_eq_mul, one_mul, mul_one, div_eq_mul_inv,
      mul_comm] using hint)
  simpa only [smul_eq_mul, one_mul, div_eq_mul_inv, mul_comm,
    sub_zero, mul_one, one_div, Real.log_inv] using hv

theorem Kr_facts (v : ℂ) :
    IntegrableOn (fun s : ℝ => Kr s v) (Ioi 0) ∧
    Real.log (‖v‖⁻¹) = (1/2) * ∫ s in Ioi (0:ℝ), Kr s v ∧
    ∫ s in Ioi (0:ℝ), |Kr s v| = 2 * |Real.log ‖v‖| := by
  by_cases hv : v = 0
  · subst v
    simp [Kr]
  have hp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  obtain ⟨hi, he⟩ := frullani (‖v‖ ^ 2) hp
  have hk : (fun s : ℝ => Kr s v) =
      (fun s : ℝ => (Real.exp (-(s * ‖v‖ ^ 2)) - Real.exp (-s)) / s) := by
    funext s
    simp [Kr, hv]
  have he' : (∫ s in Ioi (0 : ℝ), Kr s v) = -Real.log (‖v‖ ^ 2) := by
    rw [hk]
    exact he
  refine ⟨by rwa [hk], ?_, ?_⟩
  · rw [he', Real.log_inv, Real.log_pow]
    ring
  · have habs : (∫ s in Ioi (0 : ℝ), |Kr s v|) =
        |∫ s in Ioi (0 : ℝ), Kr s v| := by
      by_cases ha : ‖v‖ ^ 2 ≤ 1
      · have hs : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ Kr s v := by
          intro s hs
          have hs' : 0 < s := hs
          simp only [Kr, if_neg hv]
          apply div_nonneg _ hs'.le
          apply sub_nonneg.mpr
          apply Real.exp_le_exp.mpr
          nlinarith
        rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi hs)]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs'
        exact abs_of_nonneg (hs s hs')
      · have hs : ∀ s ∈ Ioi (0 : ℝ), Kr s v ≤ 0 := by
          intro s hs
          have hs' : 0 < s := hs
          simp only [Kr, if_neg hv]
          apply div_nonpos_of_nonpos_of_nonneg _ hs'.le
          apply sub_nonpos.mpr
          apply Real.exp_le_exp.mpr
          nlinarith
        rw [abs_of_nonpos (setIntegral_nonpos measurableSet_Ioi hs), ← integral_neg]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs'
        exact abs_of_nonpos (hs s hs')
    rw [habs, he', abs_neg, Real.log_pow, abs_mul]
    norm_num

theorem log_loc (R : ℝ) :
    Integrable (fun v : ℂ => (Metric.closedBall (0:ℂ) R).indicator (fun v => |Real.log ‖v‖|) v) := by
  apply (integrable_indicator_iff measurableSet_closedBall).2
  have h : IntegrableOn (fun v : ℂ => |Real.log ‖v‖|)
      (Metric.ball (0 : ℂ) (R + 1)) := by
    apply (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
      (f := fun y : ℝ => |Real.log y|)).2
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    have hc : IntegrableOn (fun y : ℝ => |y * Real.log y|) (Icc 0 (R + 1)) :=
      Real.continuous_mul_log.abs.continuousOn.integrableOn_Icc
    apply (hc.mono_set Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
    intro y hy
    simp only [abs_mul, abs_of_pos hy.1]
  exact h.mono_set (Metric.closedBall_subset_ball (by linarith))

theorem pair_int (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x : ℂ × ℂ => |f x.1 * f x.2| * |Real.log ‖x.1 - x.2‖|)
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let h : ℂ → ℝ := (Metric.closedBall (0 : ℂ) (2 * R)).indicator
    (fun v => |Real.log ‖v‖|)
  have hh : Integrable h := log_loc (2 * R)
  have hfi : Integrable (fun z => |f z|) := by
    simpa only [Real.norm_eq_abs] using (hf.integrable_of_hasCompactSupport hfc).norm
  have hconv : Integrable (fun x : ℂ × ℂ => |f x.2| * h (x.1 - x.2))
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    exact hfi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hh
  have hn : ∀ v, 0 ≤ h v := by
    intro v
    by_cases hv : v ∈ Metric.closedBall (0 : ℂ) (2 * R)
    · simp only [h, indicator_of_mem hv]
      exact abs_nonneg _
    · simp only [h, indicator_of_notMem hv, le_refl]
  refine (hconv.const_mul M).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (((hf.measurable.comp measurable_fst).mul
      (hf.measurable.comp measurable_snd)).abs.mul
      ((measurable_fst.sub measurable_snd).norm.log.abs)).aestronglyMeasurable
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    by_cases hz : f x.1 = 0
    · simp only [hz, zero_mul, abs_zero, zero_mul]
      exact mul_nonneg hM0 (mul_nonneg (abs_nonneg _) (hn _))
    by_cases hw : f x.2 = 0
    · simp [hw]
    have hzR : ‖x.1‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hR (subset_tsupport f hz)
    have hwR : ‖x.2‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hR (subset_tsupport f hw)
    have hxR : x.1 - x.2 ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖x.1 - x.2‖ ≤ ‖x.1‖ + ‖x.2‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    dsimp only [h]
    rw [indicator_of_mem hxR, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM x.1)
        (abs_nonneg _)) (abs_nonneg _)

theorem fubini_B (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ z : ℂ, ∫ w : ℂ, f z * f w * Real.log (‖z - w‖⁻¹)) =
      (1/2) * ∫ s in Ioi (0:ℝ), ∫ z : ℂ, ∫ w : ℂ, f z * f w * Kr s (z - w) := by
  let μ : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : (ℂ × ℂ) × ℝ → ℝ := fun p =>
    f p.1.1 * f p.1.2 * Kr p.2 (p.1.1 - p.1.2)
  have hm : Measurable F := by
    dsimp [F]
    apply Measurable.mul
    · exact (hf.measurable.comp (measurable_fst.comp measurable_fst)).mul
        (hf.measurable.comp (measurable_snd.comp measurable_fst))
    · unfold Kr
      apply Measurable.ite
      · exact measurableSet_eq_fun
          ((measurable_fst.comp measurable_fst).sub
            (measurable_snd.comp measurable_fst)) measurable_const
      · exact measurable_const
      · fun_prop
  have hn (x : ℂ × ℂ) :
      (∫ s, ‖F (x, s)‖ ∂ν) =
        2 * (|f x.1 * f x.2| * |Real.log ‖x.1 - x.2‖|) := by
    simp only [F, Real.norm_eq_abs, abs_mul]
    rw [integral_const_mul]
    change (|f x.1| * |f x.2|) *
      (∫ s in Ioi (0 : ℝ), |Kr s (x.1 - x.2)|) = _
    rw [(Kr_facts (x.1 - x.2)).2.2]
    ring
  have hF : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall fun x =>
        (Kr_facts (x.1 - x.2)).1.const_mul (f x.1 * f x.2)
    · simpa only [hn] using (pair_int f hf hfc).const_mul 2
  have hp (z w : ℂ) :
      f z * f w * Real.log (‖z - w‖⁻¹) =
        (1 / 2 : ℝ) * ∫ s, F ((z, w), s) ∂ν := by
    change f z * f w * Real.log (‖z - w‖⁻¹) =
      (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), f z * f w * Kr s (z - w)
    rw [integral_const_mul, (Kr_facts (z - w)).2.1]
    ring
  calc
    _ = (1 / 2 : ℝ) * ∫ z : ℂ, ∫ w : ℂ, ∫ s, F ((z, w), s) ∂ν := by
      simp_rw [hp, integral_const_mul]
    _ = (1 / 2 : ℝ) * ∫ x : ℂ × ℂ, (∫ s, F (x, s) ∂ν) ∂μ := by
      rw [integral_prod _ hF.integral_prod_left]
    _ = (1 / 2 : ℝ) * ∫ s, (∫ x : ℂ × ℂ, F (x, s) ∂μ) ∂ν := by
      rw [integral_integral_swap hF]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with s hs
      exact integral_prod (fun x : ℂ × ℂ => F (x, s)) hs

theorem cancel_C (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (h0 : (∫ z : ℂ, f z) = 0) (s : ℝ) (hs : 0 < s) :
    (∫ z : ℂ, ∫ w : ℂ, f z * f w * Kr s (z - w)) =
      (1/s) * ∫ z : ℂ, ∫ w : ℂ, f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2)) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  have he : Continuous (fun w : ℂ => Real.exp (-(s * ‖z - w‖ ^ 2))) := by
    fun_prop
  have hi : Integrable (fun w : ℂ => f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2))) :=
    ((continuous_const.mul hf).mul he).integrable_of_hasCompactSupport
      (hfc.mul_left.mul_right)
  have hc : Integrable (fun w : ℂ => f z * f w * Real.exp (-s)) :=
    (hfi.const_mul (f z)).mul_const (Real.exp (-s))
  calc
    (∫ w : ℂ, f z * f w * Kr s (z - w)) =
        ∫ w : ℂ, (1 / s) *
          (f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2)) -
            f z * f w * Real.exp (-s)) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne z] with w hw
      rw [Kr, if_neg (sub_ne_zero.mpr (Ne.symm hw))]
      ring
    _ = (1 / s) * ((∫ w : ℂ, f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2))) -
          ∫ w : ℂ, f z * f w * Real.exp (-s)) := by
      rw [integral_const_mul, integral_sub hi hc]
    _ = (1 / s) * ∫ w : ℂ, f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2)) := by
      rw [integral_mul_const, integral_const_mul, h0]
      simp

theorem gauss_ft (s : ℝ) (hs : 0 < s) (v : ℂ) :
    ∫ p : ℂ, ((Real.exp (-(‖p‖ ^ 2 / (4 * s))) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ v p : ℝ) : ℂ)) =
      ((4 * Real.pi * s * Real.exp (-(s * ‖v‖ ^ 2)) : ℝ) : ℂ) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hb : 0 < (1 / (4 * (s:ℂ))).re := by
    rw [show (1 / (4 * (s:ℂ))) = ((1 / (4 * s) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    positivity
  have key := fourier_gaussian_innerProductSpace' hb ((1 / (2 * Real.pi)) • v) (0 : ℂ)
  rw [Real.fourier_eq] at key
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, sub_zero,
    Complex.finrank_real_complex] at key
  have h1 : ∀ p : ℂ, ((Real.exp (-(‖p‖ ^ 2 / (4 * s))) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((inner ℝ v p : ℝ) : ℂ)) =
      Complex.exp (-(1 / (4 * (s:ℂ))) * (‖p‖:ℂ) ^ 2 + 2 * (Real.pi:ℂ) * Complex.I *
        ((inner ℝ ((1 / (2 * Real.pi)) • v) p : ℝ) : ℂ)) := by
    intro p
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [real_inner_smul_left]
    have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
  simp_rw [h1]
  rw [key]
  have hn : ‖(1 / (2 * Real.pi)) • v‖ = ‖v‖ / (2 * Real.pi) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  rw [hn]
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpi' : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have h2 : ((((2:ℕ):ℂ)) / 2) = (1:ℂ) := by norm_num
  rw [h2, Complex.cpow_one]
  push_cast
  have h3 : -(Real.pi:ℂ) ^ 2 * ((‖v‖:ℂ) / (2 * (Real.pi:ℂ))) ^ 2 / (1 / (4 * (s:ℂ))) =
      -((s:ℂ) * (‖v‖:ℂ) ^ 2) := by
    field_simp
    ring
  rw [h3]
  field_simp

theorem G_facts (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (G f) ∧ (∀ p, ‖G f p‖ ≤ ∫ w : ℂ, |f w|) ∧
    (∀ p, G f p = ∫ w : ℂ, (f w : ℂ) * Complex.exp (-(Complex.I * ((inner ℝ w p : ℝ) : ℂ)))) ∧
    (∀ p, (starRingEnd ℂ) (G f p) = ∫ z : ℂ, (f z : ℂ) * Complex.exp (Complex.I * ((inner ℝ z p : ℝ) : ℂ))) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hint : Integrable (fun z : ℂ => (f z : ℂ)) :=
    (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport (hfc.comp_left (by simp))
  have hdiv : ∀ p : ℂ, p / (2 * (Real.pi:ℂ)) = ((1 / (2 * Real.pi)) : ℝ) • p := by
    intro p
    rw [Complex.real_smul]
    push_cast
    ring
  have h3 : ∀ p, G f p = ∫ w : ℂ, (f w : ℂ) * Complex.exp (-(Complex.I * ((inner ℝ w p : ℝ) : ℂ))) := by
    intro p
    rw [G, Real.fourier_eq', hdiv]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    rw [real_inner_smul_right]
    have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
  refine ⟨?_, ?_, h3, ?_⟩
  · have hc : Continuous (𝓕 (fun z : ℂ => (f z : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hint
    exact hc.comp (continuous_id.div_const _)
  · intro p
    rw [G, Real.fourier_eq]
    apply (norm_integral_le_integral_norm _).trans
    simp_rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl
  · intro p
    rw [h3, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
      neg_mul, neg_neg]

namespace CodexW21347

noncomputable def phase (z p : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ z p : ℝ) : ℂ))

theorem phase_cont : Continuous (fun x : ℂ × ℂ => phase x.1 x.2) := by
  unfold phase
  fun_prop

theorem phase_norm (z p : ℂ) : ‖phase z p‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_sub (z w p : ℂ) :
    phase (z - w) p = phase z p * phase (-w) p := by
  simp only [phase, inner_sub_left, inner_neg_left, Complex.ofReal_sub,
    Complex.ofReal_neg, mul_sub, mul_neg, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv]

end CodexW21347

theorem parseval_s (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (s : ℝ) (hs : 0 < s) :
    (∫ z : ℂ, ∫ w : ℂ, f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2))) =
      (1 / (4 * Real.pi * s)) * ∫ p : ℂ, Real.exp (-(‖p‖ ^ 2 / (4 * s))) * ‖G f p‖ ^ 2 := by
  let g : ℂ → ℝ := fun p => Real.exp (-(‖p‖ ^ 2 / (4 * s)))
  let a : ℂ × ℂ → ℝ := fun x => f x.1 * f x.2
  let k : ℂ × ℂ → ℝ := fun x => Real.exp (-(s * ‖x.1 - x.2‖ ^ 2))
  have hc : 4 * Real.pi * s ≠ 0 := ne_of_gt (by positivity)
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hg0 : (∫ p : ℂ, (g p : ℂ)) = (4 * Real.pi * s : ℝ) := by
    simpa [g] using gauss_ft s hs 0
  have hgc : Integrable (fun p : ℂ => (g p : ℂ)) := by
    apply Integrable.of_integral_ne_zero
    rw [hg0]
    exact_mod_cast hc
  have hgi : Integrable g := by
    simpa using hgc.re
  have hgp (p : ℂ) : 0 ≤ g p := Real.exp_nonneg _
  have hgpcont : Continuous g := by unfold g; fun_prop
  have hap : Integrable (fun x : ℂ × ℂ => ‖f x.1‖ * ‖f x.2‖) := by
    simpa only [Measure.volume_eq_prod] using hfi.norm.mul_prod hfi.norm
  have hki : Integrable (fun x : ℂ × ℂ => a x * k x) := by
    refine hap.mono' (by unfold a k; exact (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    filter_upwards [] with x
    have hk : k x ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (mul_nonneg hs.le (sq_nonneg _))
    have hk0 : 0 ≤ k x := Real.exp_nonneg _
    simpa [a, norm_mul, Real.norm_eq_abs, abs_of_nonneg hk0] using
      mul_le_mul_of_nonneg_left hk (mul_nonneg (norm_nonneg (f x.1)) (norm_nonneg (f x.2)))
  have ht : Integrable (fun y : (ℂ × ℂ) × ℂ =>
      (a y.1 : ℂ) * ((g y.2 : ℂ) * CodexW21347.phase (y.1.1 - y.1.2) y.2)) := by
    have hb := hap.mul_prod hgi
    rw [← Measure.volume_eq_prod] at hb
    refine hb.mono' (by
      have hh : Continuous (fun y : (ℂ × ℂ) × ℂ =>
          (a y.1 : ℂ) * ((g y.2 : ℂ) * CodexW21347.phase (y.1.1 - y.1.2) y.2)) := by
        unfold a CodexW21347.phase
        fun_prop
      exact hh.aestronglyMeasurable) ?_
    filter_upwards [] with y
    simp [a, norm_mul, CodexW21347.phase_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hgp y.2)]
  have hswap :
      (∫ x : ℂ × ℂ, ∫ p : ℂ,
        (a x : ℂ) * ((g p : ℂ) * CodexW21347.phase (x.1 - x.2) p)) =
      ∫ p : ℂ, ∫ x : ℂ × ℂ,
        (a x : ℂ) * ((g p : ℂ) * CodexW21347.phase (x.1 - x.2) p) := by
    apply integral_integral_swap
    convert ht using 1 <;> rfl
  have hpair (p : ℂ) :
      (∫ x : ℂ × ℂ, (a x : ℂ) * CodexW21347.phase (x.1 - x.2) p) =
      (‖G f p‖ ^ 2 : ℝ) := by
    calc
      _ = ∫ x : ℂ × ℂ,
          ((f x.1 : ℂ) * CodexW21347.phase x.1 p) *
          ((f x.2 : ℂ) * CodexW21347.phase (-x.2) p) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [a, Complex.ofReal_mul, CodexW21347.phase_sub]
        ring
      _ = (∫ z : ℂ, (f z : ℂ) * CodexW21347.phase z p) *
          (∫ w : ℂ, (f w : ℂ) * CodexW21347.phase (-w) p) := by
        rw [Measure.volume_eq_prod]
        convert integral_prod_mul
          (fun z : ℂ => (f z : ℂ) * CodexW21347.phase z p)
          (fun w : ℂ => (f w : ℂ) * CodexW21347.phase (-w) p) using 1 <;> infer_instance
      _ = (starRingEnd ℂ) (G f p) * G f p := by
        congr 1
        · exact ((G_facts f hf hfc).2.2.2 p).symm
        · simpa only [CodexW21347.phase, inner_neg_left, Complex.ofReal_neg, mul_neg] using
            ((G_facts f hf hfc).2.2.1 p).symm
      _ = _ := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heq :
      (4 * Real.pi * s : ℝ) * (∫ x : ℂ × ℂ, (a x * k x : ℝ)) =
      ∫ p : ℂ, g p * ‖G f p‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul]
    rw [← integral_complex_ofReal (f := fun x : ℂ × ℂ => a x * k x),
      ← integral_complex_ofReal (f := fun p : ℂ => g p * ‖G f p‖ ^ 2),
      ← integral_const_mul]
    calc
      _ = ∫ x : ℂ × ℂ, ∫ p : ℂ,
          (a x : ℂ) * ((g p : ℂ) * CodexW21347.phase (x.1 - x.2) p) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [integral_const_mul]
        have hg := gauss_ft s hs (x.1 - x.2)
        change (4 * Real.pi * s : ℝ) * ((a x * k x : ℝ) : ℂ) =
          (a x : ℂ) * (∫ p : ℂ, (g p : ℂ) * CodexW21347.phase (x.1 - x.2) p)
        rw [show (∫ p : ℂ, (g p : ℂ) * CodexW21347.phase (x.1 - x.2) p) =
          ((4 * Real.pi * s * k x : ℝ) : ℂ) from hg]
        push_cast
        ring
      _ = _ := hswap
      _ = ∫ p : ℂ, ((g p * ‖G f p‖ ^ 2 : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards [] with p
        calc
          _ = (g p : ℂ) * (∫ x : ℂ × ℂ,
              (a x : ℂ) * CodexW21347.phase (x.1 - x.2) p) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := by rw [hpair]; push_cast; rfl
  have hp : (∫ x : ℂ × ℂ, a x * k x) =
      ∫ z : ℂ, ∫ w : ℂ, f z * f w * Real.exp (-(s * ‖z - w‖ ^ 2)) := by
    simpa only [a, k, Measure.volume_eq_prod] using integral_prod _
      (show Integrable (fun x : ℂ × ℂ => a x * k x) (volume.prod volume) by
        simpa only [← Measure.volume_eq_prod] using hki)
  rw [hp] at heq
  change _ = (1 / (4 * Real.pi * s)) * (∫ p : ℂ, g p * ‖G f p‖ ^ 2)
  rw [← heq]
  field_simp [hc]

theorem s_integral (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-(a / (4 * s))) / (8 * Real.pi * s ^ 2)) (Ioi 0) ∧
    ∫ s in Ioi (0:ℝ), Real.exp (-(a / (4 * s))) / (8 * Real.pi * s ^ 2) = 1 / (2 * Real.pi * a) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  set g : ℝ → ℝ := fun y => Real.exp (-(a / 4) * y) / (8 * Real.pi) with hg
  have hp : (-1:ℝ) ≠ 0 := by norm_num
  have hpt : EqOn (fun x : ℝ => (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) • g (x ^ (-1:ℝ)))
      (fun s : ℝ => Real.exp (-(a / (4 * s))) / (8 * Real.pi * s ^ 2)) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    have hx0 : x ≠ 0 := hx.ne'
    simp only [hg, smul_eq_mul]
    rw [show (-1:ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx.le, Real.rpow_two,
      Real.rpow_neg_one, abs_neg, abs_one, one_mul]
    rw [show -(a / 4) * x⁻¹ = -(a / (4 * x)) by field_simp]
    field_simp
  have hint_g : IntegrableOn g (Ioi 0) := by
    have := exp_neg_integrableOn_Ioi 0 (show 0 < a / 4 by positivity)
    exact this.div_const _
  have hval_g : ∫ y in Ioi (0:ℝ), g y = 1 / (2 * Real.pi * a) := by
    simp only [hg]
    rw [integral_div, integral_exp_mul_Ioi (show -(a / 4) < 0 by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  constructor
  · exact ((integrableOn_Ioi_comp_rpow_iff g hp).mpr hint_g).congr_fun hpt measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hpt, integral_comp_rpow_Ioi g hp, hval_g]

theorem tonelli_D (f : ℂ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ s in Ioi (0:ℝ), (1/2) * ((1/s) * ((1 / (4 * Real.pi * s)) *
        ∫ p : ℂ, Real.exp (-(‖p‖ ^ 2 / (4 * s))) * ‖G f p‖ ^ 2))) =
      ∫ p : ℂ, ‖G f p‖ ^ 2 / (2 * Real.pi * ‖p‖ ^ 2) := by
  let F : ℝ → ℂ → ℝ := fun s p =>
    Real.exp (-(‖p‖ ^ 2 / (4 * s))) / (8 * Real.pi * s ^ 2) * ‖G f p‖ ^ 2
  have hG := (G_facts f hf hfc).1
  have hF : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hFn (s : ℝ) (p : ℂ) : 0 ≤ F s p := by
    dsimp [F]
    positivity
  have hFi (s : ℝ) (hs : 0 < s) : Integrable (F s) := by
    have hg : Integrable (fun p : ℂ =>
        ((Real.exp (-(‖p‖ ^ 2 / (4 * s))) : ℝ) : ℂ)) := by
      by_contra hh
      have he : (∫ p : ℂ, ((Real.exp (-(‖p‖ ^ 2 / (4 * s))) : ℝ) : ℂ)) =
          ((4 * Real.pi * s : ℝ) : ℂ) := by
        simpa using gauss_ft s hs 0
      rw [integral_undef hh] at he
      have hn : (4 * Real.pi * s : ℝ) ≠ 0 := ne_of_gt (by positivity)
      apply hn
      exact_mod_cast he.symm
    have hgr : Integrable (fun p : ℂ => Real.exp (-(‖p‖ ^ 2 / (4 * s)))) := by
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hg.re
    have hb := (hgr.div_const (8 * Real.pi * s ^ 2)).mul_const
      ((∫ w : ℂ, |f w|) ^ 2)
    apply hb.mono' ((hF.comp measurable_prodMk_left).aestronglyMeasurable)
    filter_upwards with p
    change ‖F s p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hFn s p)]
    dsimp [F]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hbound := (G_facts f hf hfc).2.1 p
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hFs (p : ℂ) (hp : p ≠ 0) :
      IntegrableOn (fun s => F s p) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), F s p) = ‖G f p‖ ^ 2 / (2 * Real.pi * ‖p‖ ^ 2) := by
    have hp' : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
    obtain ⟨hi, he⟩ := s_integral (‖p‖ ^ 2) hp'
    refine ⟨hi.mul_const _, ?_⟩
    dsimp [F]
    rw [integral_mul_const, he]
    ring
  have hleft : (∫ s in Ioi (0:ℝ), (1/2) * ((1/s) * ((1 / (4 * Real.pi * s)) *
        ∫ p : ℂ, Real.exp (-(‖p‖ ^ 2 / (4 * s))) * ‖G f p‖ ^ 2))) =
      ∫ s in Ioi (0 : ℝ), ∫ p : ℂ, F s p := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp [F]
    rw [show (fun p : ℂ => Real.exp (-(‖p‖ ^ 2 / (4 * s))) /
        (8 * Real.pi * s ^ 2) * ‖G f p‖ ^ 2) =
        (fun p : ℂ => (1 / (8 * Real.pi * s ^ 2)) *
          (Real.exp (-(‖p‖ ^ 2 / (4 * s))) * ‖G f p‖ ^ 2)) by
      funext p
      ring]
    rw [integral_const_mul]
    field_simp
    <;> ring
  rw [hleft]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun s => integral_nonneg (hFn s)))
    hF.stronglyMeasurable.integral_prod_right.aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun p : ℂ => show 0 ≤
      ‖G f p‖ ^ 2 / (2 * Real.pi * ‖p‖ ^ 2) by positivity))
    (by
      have hm : Measurable (fun p : ℂ =>
          ‖G f p‖ ^ 2 / (2 * Real.pi * ‖p‖ ^ 2)) := by fun_prop
      exact hm.aestronglyMeasurable)]
  congr 1
  calc
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (∫ p : ℂ, F s p)) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ p : ℂ, ENNReal.ofReal (F s p) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact ofReal_integral_eq_lintegral_ofReal (hFi s hs)
        (Filter.Eventually.of_forall (hFn s))
    _ = ∫⁻ p : ℂ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (F s p) :=
      lintegral_lintegral_swap hF.ennreal_ofReal.aemeasurable
    _ = ∫⁻ p : ℂ, ENNReal.ofReal (‖G f p‖ ^ 2 / (2 * Real.pi * ‖p‖ ^ 2)) := by
      apply lintegral_congr_ae
      filter_upwards [(volume : Measure ℂ).ae_ne 0] with p hp
      obtain ⟨hi, he⟩ := hFs p hp
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun s => hFn s p)), he]


theorem rhs_eq (f : ℂ → ℝ) :
    2 * Real.pi * ∫ p : ℂ, ‖OMA.S_mo_138278.fourierHat f p / p‖ ^ 2 =
      ∫ p : ℂ, ‖G f p‖ ^ 2 / (2 * Real.pi * ‖p‖ ^ 2) := by
  rw [← integral_const_mul]
  congr 1
  funext p
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have h2 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    norm_num
  simp only [OMA.S_mo_138278.fourierHat, G, norm_div, h2]
  rcases eq_or_ne ‖p‖ 0 with h | h
  · simp [h]
  · field_simp

end OMA.P138278

theorem OMA.solution : type_of% @OMA.S_mo_138278.main := by
  intro f hf hfc h0
  have hfcont : Continuous f := hf.continuous
  rw [OMA.P138278.fubini_B f hfcont hfc, OMA.P138278.rhs_eq f,
    ← OMA.P138278.tonelli_D f hfcont hfc, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  rw [OMA.P138278.cancel_C f hfcont hfc h0 s hs, OMA.P138278.parseval_s f hfcont hfc s hs]
