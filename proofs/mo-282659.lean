import OMAStatements.S_mo_282659

open MeasureTheory ProbabilityTheory
open OMA.S_mo_282659

namespace OMA.P282659

noncomputable def mu1 (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict S_mo_282659.unitInterval).withDensity fun x => ENNReal.ofReal (f x)

noncomputable def mean (μ : Measure ℝ) (h x : ℝ) : ℝ := ∫ y, box h (x - y) ∂μ

noncomputable def cov (h x : ℝ) : ℝ := ∫ y in S_mo_282659.unitInterval, box h (x - y)

lemma samples_eq (f : ℝ → ℝ) (n : ℕ) :
    samples f n = Measure.pi (fun _ : Fin n => mu1 f) := rfl

lemma mu1_prob (f : ℝ → ℝ) (hf : IsDensity f) : IsProbabilityMeasure (mu1 f) := by
  constructor
  rw [mu1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 ?_]
  · rw [hf.2.2.2, ENNReal.ofReal_one]
  · exact (ae_restrict_iff' (measurableSet_Icc : MeasurableSet (Set.Icc (0:ℝ) 1))).2
      (Filter.Eventually.of_forall fun x hx => hf.2.1 x hx)

lemma box_measurable (h : ℝ) : Measurable (box h) := by
  have : box h = fun x => if |x| ≤ h then (2 * h)⁻¹ else 0 := rfl
  rw [this]
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

lemma box_nonneg (h x : ℝ) (hh : 0 < h) : 0 ≤ box h x := by
  unfold box; split_ifs <;> positivity

lemma box_le (h x : ℝ) (hh : 0 < h) : box h x ≤ (2 * h)⁻¹ := by
  unfold box; split_ifs
  · exact le_rfl
  · positivity

lemma box_sq (h x : ℝ) : box h x ^ 2 = (2 * h)⁻¹ * box h x := by
  unfold box; split_ifs <;> ring

lemma box_symm (h x y : ℝ) : box h (x - y) = box h (y - x) := by
  unfold box; rw [abs_sub_comm]

lemma box_indicator (h x : ℝ) :
    box h x = Set.indicator (Set.Icc (-h) h) (fun _ => (2 * h)⁻¹) x := by
  simp only [box, Set.indicator_apply, Set.mem_Icc, abs_le]

lemma box_integrable (h y : ℝ) : Integrable (fun x => box h (x - y)) := by
  have e : (fun x => box h (x - y))
      = fun x => Set.indicator (Set.Icc (-h) h) (fun _ => (2 * h)⁻¹) (x - y) := by
    funext x; exact box_indicator h (x - y)
  rw [e]
  exact ((integrableOn_const (C := (2 * h)⁻¹) (s := Set.Icc (-h) h)
    (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).comp_sub_right y

lemma box_int (h y : ℝ) (hh : 0 < h) : ∫ x, box h (x - y) = 1 := by
  rw [integral_sub_right_eq_self (fun x => box h x) y]
  simp_rw [box_indicator]
  rw [integral_indicator_const _ measurableSet_Icc]
  simp [Real.volume_Icc, measureReal_def]
  rw [ENNReal.toReal_ofReal (by linarith)]
  field_simp
  ring

lemma kernel_int (h x : ℝ) (hh : 0 < h) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ y, box h (x - y) * g (y - x) = (2 * h)⁻¹ * ∫ t in (-h)..h, g t := by
  calc
    (∫ y, box h (x - y) * g (y - x)) =
        ∫ t, box h (x - (t + x)) * g ((t + x) - x) :=
      (MeasureTheory.integral_add_right_eq_self
        (fun y => box h (x - y) * g (y - x)) x).symm
    _ = ∫ t, box h t * g t := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [box_symm h x (t + x)]
      simp only [add_sub_cancel_right]
    _ = ∫ t, Set.indicator (Set.Icc (-h) h)
        (fun t => (2 * h)⁻¹ * g t) t := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [box_indicator]
      by_cases ht : t ∈ Set.Icc (-h) h <;> simp [Set.indicator_apply, ht]
    _ = ∫ t in Set.Icc (-h) h, (2 * h)⁻¹ * g t :=
      integral_indicator measurableSet_Icc
    _ = (2 * h)⁻¹ * ∫ t in Set.Icc (-h) h, g t :=
      integral_const_mul _ _
    _ = (2 * h)⁻¹ * ∫ t in (-h)..h, g t := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]


lemma unit_prob : IsProbabilityMeasure (volume.restrict S_mo_282659.unitInterval) := by
  constructor
  rw [Measure.restrict_apply_univ]
  show volume (Set.Icc (0:ℝ) 1) = 1
  simp [Real.volume_Icc]


lemma abs_int_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Ω → ℝ) (hY : MemLp Y 2 ν) : ∫ ω, |Y ω| ∂ν ≤ Real.sqrt (∫ ω, Y ω ^ 2 ∂ν) := by
  have hA : MemLp (fun ω => |Y ω|) 2 ν := hY.abs
  have hv := variance_nonneg (fun ω => |Y ω|) ν
  rw [variance_eq_sub hA] at hv
  have e : ∫ ω, ((fun ω => |Y ω|) ^ 2) ω ∂ν = ∫ ω, Y ω ^ 2 ∂ν := by
    congr 1; funext ω; simp [sq_abs]
  rw [e] at hv
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by linarith))

lemma est_measurable (h : ℝ) (n : ℕ) (x : ℝ) :
    Measurable (fun z : Fin n → ℝ => estimator h z x) := by
  unfold estimator
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (box_measurable h).comp (measurable_const.sub (measurable_pi_apply i))

lemma est_jmeas (h : ℝ) (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × ℝ => estimator h p.1 p.2) := by
  unfold estimator
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (box_measurable h).comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst))

lemma est_nonneg (h : ℝ) (hh : 0 < h) (n : ℕ) (z : Fin n → ℝ) (x : ℝ) :
    0 ≤ estimator h z x := by
  unfold estimator
  exact div_nonneg (Finset.sum_nonneg fun i _ => box_nonneg h _ hh) (Nat.cast_nonneg n)

lemma est_le (h : ℝ) (hh : 0 < h) (n : ℕ) (hn : 0 < n) (z : Fin n → ℝ) (x : ℝ) :
    estimator h z x ≤ (2 * h)⁻¹ := by
  unfold estimator
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  calc ∑ i, box h (x - z i) ≤ ∑ _i : Fin n, (2 * h)⁻¹ :=
        Finset.sum_le_sum fun i _ => box_le h _ hh
    _ = (2 * h)⁻¹ * n := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

lemma mean_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) :
    Measurable (mean μ h) := by
  have hm : StronglyMeasurable (Function.uncurry fun (x y : ℝ) => box h (x - y)) :=
    ((box_measurable h).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (hm.integral_prod_right (ν := μ)).measurable

lemma mean_nonneg (μ : Measure ℝ) (h : ℝ) (hh : 0 < h) (x : ℝ) : 0 ≤ mean μ h x := by
  exact integral_nonneg fun y => box_nonneg h _ hh

lemma mean_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) (x : ℝ) :
    mean μ h x ≤ (2 * h)⁻¹ := by
  unfold mean
  calc ∫ y, box h (x - y) ∂μ ≤ ∫ y, (2 * h)⁻¹ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => box_nonneg h _ hh)
          (integrable_const _) (Filter.Eventually.of_forall fun y => box_le h _ hh)
    _ = (2 * h)⁻¹ := by simp


lemma est_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∫ z, estimator h z x ∂(Measure.pi fun _ : Fin n => μ) = mean μ h x := by
  unfold estimator
  rw [integral_div, integral_finsetSum _ (fun i _ => ?_)]
  · have e : ∀ i : Fin n, ∫ z, box h (x - z i) ∂(Measure.pi fun _ : Fin n => μ) = mean μ h x :=
      fun i => integral_comp_eval (μ := fun _ : Fin n => μ) (f := fun y => box h (x - y))
        ((box_measurable h).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · exact Integrable.of_bound ((box_measurable h).comp
      (measurable_const.sub (measurable_pi_apply i))).aestronglyMeasurable ((2 * h)⁻¹)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (box_nonneg h _ hh)]; exact box_le h _ hh)

lemma est_var (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    variance (fun z => estimator h z x) (Measure.pi fun _ : Fin n => μ)
      ≤ mean μ h x / (2 * h * n) := by
  classical
  let g : ℝ → ℝ := fun y => box h (x - y)
  have hg : Measurable g := (box_measurable h).comp (measurable_const.sub measurable_id)
  have hg2 : MemLp g 2 μ := by
    apply MemLp.of_bound hg.aestronglyMeasurable ((2 * h)⁻¹)
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (box_nonneg h (x - y) hh)]
      exact box_le h (x - y) hh
  have hv : variance g μ ≤ (2 * h)⁻¹ * mean μ h x := by
    calc
      variance g μ ≤ ∫ y, g y ^ 2 ∂μ := variance_le_expectation_sq hg.aestronglyMeasurable
      _ = ∫ y, (2 * h)⁻¹ * g y ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => box_sq h (x - y)
      _ = (2 * h)⁻¹ * mean μ h x := by rw [integral_const_mul]; rfl
  have hs : variance (fun z : Fin n → ℝ => ∑ i, g (z i))
      (Measure.pi fun _ : Fin n => μ) = (n : ℝ) * variance g μ := by
    have he : (fun z : Fin n → ℝ => ∑ i, g (z i)) =
        ∑ i : Fin n, (fun z : Fin n → ℝ => g (z i)) := by
      funext z
      simp only [Finset.sum_apply]
    rw [he]
    simpa only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using
      (variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => g) (fun _ => hg2))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  calc
    variance (fun z => estimator h z x) (Measure.pi fun _ : Fin n => μ)
        = ((n : ℝ) * variance g μ) * ((n : ℝ)⁻¹) ^ 2 := by
          simp only [estimator, div_eq_mul_inv, variance_mul_const]
          rw [hs]
    _ ≤ ((n : ℝ) * ((2 * h)⁻¹ * mean μ h x)) * ((n : ℝ)⁻¹) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)) (sq_nonneg _)
    _ = mean μ h x / (2 * h * n) := by
      field_simp
      <;> ring

lemma var_pt (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∫ z, |estimator h z x - mean μ h x| ∂(Measure.pi fun _ : Fin n => μ)
      ≤ Real.sqrt (mean μ h x / (2 * h * n)) := by
  set P := Measure.pi fun _ : Fin n => μ with hP
  have hmeas := est_measurable h n x
  have hY : MemLp (fun z => estimator h z x - mean μ h x) 2 P := by
    refine MemLp.of_bound (hmeas.sub measurable_const).aestronglyMeasurable
      ((2 * h)⁻¹ + (2 * h)⁻¹) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have := est_nonneg h hh n z x; have := est_le h hh n hn z x
    have := mean_nonneg μ h hh x; have := mean_le μ h hh x
    rw [abs_le]; constructor <;> linarith
  have h1 := abs_int_le_sqrt P _ hY
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  have hv := est_var μ h hh n hn x
  rw [variance_eq_integral hmeas.aemeasurable] at hv
  have e : ∫ z, (fun z => estimator h z x) z ∂P = mean μ h x := est_integral μ h hh n hn x
  rw [e] at hv
  exact hv

lemma mean_int_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h) :
    ∫ x in S_mo_282659.unitInterval, mean μ h x ≤ 1 := by
  have := unit_prob
  have hjm : Measurable (Function.uncurry fun (x y : ℝ) => box h (x - y)) :=
    (box_measurable h).comp (measurable_fst.sub measurable_snd)
  have hint : Integrable (Function.uncurry fun (x y : ℝ) => box h (x - y))
      ((volume.restrict S_mo_282659.unitInterval).prod μ) :=
    Integrable.of_bound hjm.aestronglyMeasurable ((2 * h)⁻¹) (Filter.Eventually.of_forall fun p => by
      simp only [Function.uncurry, Real.norm_eq_abs]
      rw [abs_of_nonneg (box_nonneg h _ hh)]; exact box_le h _ hh)
  unfold mean
  rw [integral_integral_swap hint]
  calc ∫ y, (∫ x in S_mo_282659.unitInterval, box h (x - y)) ∂μ ≤ ∫ y, (1:ℝ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            setIntegral_nonneg (show MeasurableSet S_mo_282659.unitInterval from measurableSet_Icc)
              (fun x _ => box_nonneg h _ hh))
          (integrable_const 1)
          (Filter.Eventually.of_forall fun y => (setIntegral_le_integral (box_integrable h y)
            (Filter.Eventually.of_forall fun x => box_nonneg h _ hh)).trans (box_int h y hh).le)
    _ = 1 := by simp

lemma var_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) (hh : 0 < h)
    (n : ℕ) (hn : 0 < n) :
    ∫ x in S_mo_282659.unitInterval, Real.sqrt (mean μ h x / (2 * h * n))
      ≤ (Real.sqrt (2 * n * h))⁻¹ := by
  have := unit_prob
  have hmm := mean_measurable μ h
  have hY : MemLp (fun x => Real.sqrt (mean μ h x / (2 * h * n))) 2
      (volume.restrict S_mo_282659.unitInterval) := by
    refine MemLp.of_bound ((hmm.div_const _).sqrt).aestronglyMeasurable
      (Real.sqrt ((2 * h)⁻¹ / (2 * h * n))) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mean_le μ h hh x) (by positivity))
  have h1 := abs_int_le_sqrt _ _ hY
  have ea : ∀ x, |Real.sqrt (mean μ h x / (2 * h * n))| = Real.sqrt (mean μ h x / (2 * h * n)) :=
    fun x => abs_of_nonneg (Real.sqrt_nonneg _)
  simp only [ea] at h1
  refine h1.trans ?_
  have h2 : ∫ x in S_mo_282659.unitInterval, Real.sqrt (mean μ h x / (2 * h * n)) ^ 2
      = (∫ x in S_mo_282659.unitInterval, mean μ h x) / (2 * h * n) := by
    rw [← integral_div]
    congr 1; funext x
    rw [Real.sq_sqrt (div_nonneg (mean_nonneg μ h hh x) (by positivity))]
  rw [h2]
  have h3 := mean_int_le μ h hh
  calc Real.sqrt ((∫ x in S_mo_282659.unitInterval, mean μ h x) / (2 * h * n))
        ≤ Real.sqrt (1 / (2 * h * n)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h3 (by positivity))
    _ = (Real.sqrt (2 * n * h))⁻¹ := by rw [one_div, Real.sqrt_inv, mul_right_comm]

lemma risk_swap (f : ℝ → ℝ) (hf : IsDensity f) (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : 0 < h) :
    risk f n h = ∫ x in S_mo_282659.unitInterval, ∫ z, |estimator h z x - f x| ∂(samples f n) := by
  haveI : IsProbabilityMeasure (mu1 f) := mu1_prob f hf
  haveI : IsProbabilityMeasure (samples f n) := by
    rw [samples_eq]
    infer_instance
  haveI : IsProbabilityMeasure (volume.restrict S_mo_282659.unitInterval) := unit_prob
  have hfint : Integrable (fun x => |f x|)
      (volume.restrict S_mo_282659.unitInterval) := by
    simpa only [Real.norm_eq_abs] using hf.2.2.1.norm
  have hbound : Integrable
      (fun p : (Fin n → ℝ) × ℝ => (2 * h)⁻¹ + |f p.2|)
      ((samples f n).prod (volume.restrict S_mo_282659.unitInterval)) :=
    (integrable_const _).add (hfint.comp_snd (samples f n))
  have hint : Integrable
      (fun p : (Fin n → ℝ) × ℝ => |estimator h p.1 p.2 - f p.2|)
      ((samples f n).prod (volume.restrict S_mo_282659.unitInterval)) := by
    apply hbound.mono'
    · exact ((est_jmeas h n).sub (hf.1.comp measurable_snd)).abs.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro p
      simp only [Real.norm_eq_abs, abs_abs]
      calc
        |estimator h p.1 p.2 - f p.2| ≤ |estimator h p.1 p.2| + |f p.2| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (estimator h p.1 p.2) (f p.2)
        _ ≤ (2 * h)⁻¹ + |f p.2| := by
          rw [abs_of_nonneg (est_nonneg h hh n p.1 p.2)]
          exact add_le_add (est_le h hh n hn p.1 p.2) (le_refl _)
  exact integral_integral_swap hint

lemma risk_upper (f : ℝ → ℝ) (hf : IsDensity f) (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : 0 < h) :
    risk f n h ≤ (∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x|)
      + (Real.sqrt (2 * n * h))⁻¹ := by
  have := mu1_prob f hf
  have := unit_prob
  have hm : IntegrableOn (mean (mu1 f) h) S_mo_282659.unitInterval := by
    apply Integrable.of_bound (mean_measurable (mu1 f) h).aestronglyMeasurable ((2 * h)⁻¹)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mean_nonneg (mu1 f) h hh x)] using
        mean_le (mu1 f) h hh x
  have hb : IntegrableOn (fun x => |mean (mu1 f) h x - f x|)
      S_mo_282659.unitInterval := (hm.sub hf.2.2.1).abs
  have hv : IntegrableOn (fun x => Real.sqrt (mean (mu1 f) h x / (2 * h * n)))
      S_mo_282659.unitInterval := by
    apply Integrable.of_bound
      (((mean_measurable (mu1 f) h).div_const (2 * h * n)).sqrt.aestronglyMeasurable)
      (Real.sqrt ((2 * h)⁻¹ / (2 * h * n)))
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right (mean_le (mu1 f) h hh x) (by positivity)
  have hp (x : ℝ) :
      (∫ z, |estimator h z x - f x| ∂(Measure.pi fun _ : Fin n => mu1 f)) ≤
        Real.sqrt (mean (mu1 f) h x / (2 * h * n)) + |mean (mu1 f) h x - f x| := by
    have he : Integrable (fun z : Fin n → ℝ => estimator h z x)
        (Measure.pi fun _ : Fin n => mu1 f) := by
      apply Integrable.of_bound (est_measurable h n x).aestronglyMeasurable ((2 * h)⁻¹)
      exact Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (est_nonneg h hh n z x)] using
          est_le h hh n hn z x
    have hd : Integrable (fun z : Fin n → ℝ => |estimator h z x - mean (mu1 f) h x|)
        (Measure.pi fun _ : Fin n => mu1 f) :=
      (he.sub (integrable_const (mean (mu1 f) h x))).abs
    calc
      (∫ z, |estimator h z x - f x| ∂(Measure.pi fun _ : Fin n => mu1 f)) ≤
          ∫ z, (|estimator h z x - mean (mu1 f) h x| + |mean (mu1 f) h x - f x|)
            ∂(Measure.pi fun _ : Fin n => mu1 f) := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => abs_nonneg _) (hd.add (integrable_const _))
        exact Filter.Eventually.of_forall fun z => abs_sub_le _ _ _
      _ = (∫ z, |estimator h z x - mean (mu1 f) h x|
            ∂(Measure.pi fun _ : Fin n => mu1 f)) + |mean (mu1 f) h x - f x| := by
        rw [integral_add hd (integrable_const _)]
        simp
      _ ≤ _ := add_le_add (var_pt (mu1 f) h hh n hn x) le_rfl
  rw [risk_swap f hf n hn h hh, samples_eq]
  calc
    (∫ x in S_mo_282659.unitInterval,
        ∫ z, |estimator h z x - f x| ∂(Measure.pi fun _ : Fin n => mu1 f)) ≤
        ∫ x in S_mo_282659.unitInterval,
          (Real.sqrt (mean (mu1 f) h x / (2 * h * n)) + |mean (mu1 f) h x - f x|) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => integral_nonneg fun z => abs_nonneg _)
        (hv.add hb)
      exact Filter.Eventually.of_forall hp
    _ = (∫ x in S_mo_282659.unitInterval, Real.sqrt (mean (mu1 f) h x / (2 * h * n))) +
        (∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x|) := integral_add hv hb
    _ ≤ _ := by
      have hvb := var_int (mu1 f) h hh n hn
      linarith

lemma risk_lower (f : ℝ → ℝ) (hf : IsDensity f) (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : 0 < h) :
    (∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x|) ≤ risk f n h := by
  haveI : IsProbabilityMeasure (mu1 f) := mu1_prob f hf
  haveI : IsProbabilityMeasure (volume.restrict S_mo_282659.unitInterval) := unit_prob
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => mu1 f)
  have hest (x : ℝ) : Integrable (fun z : Fin n → ℝ => estimator h z x) P := by
    refine (integrable_const ((2 * h)⁻¹)).mono'
      (est_measurable h n x).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (est_nonneg h hh n z x)] using
        est_le h hh n hn z x
  have hbound (x : ℝ) (z : Fin n → ℝ) :
      |estimator h z x - f x| ≤ (2 * h)⁻¹ + |f x| := by
    calc
      |estimator h z x - f x| ≤ |estimator h z x| + |f x| := abs_sub _ _
      _ ≤ (2 * h)⁻¹ + |f x| := by
        rw [abs_of_nonneg (est_nonneg h hh n z x)]
        linarith [est_le h hh n hn z x]
  have hj : StronglyMeasurable
      (fun p : (Fin n → ℝ) × ℝ => |estimator h p.1 p.2 - f p.2|) :=
    ((est_jmeas h n).sub (hf.1.comp measurable_snd)).abs.stronglyMeasurable
  have hg : Integrable
      (fun x => ∫ z, |estimator h z x - f x| ∂P)
      (volume.restrict S_mo_282659.unitInterval) := by
    refine ((integrable_const ((2 * h)⁻¹)).add hf.2.2.1.abs).mono'
      hj.integral_prod_left'.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun z => abs_nonneg _))]
    calc
      (∫ z, |estimator h z x - f x| ∂P) ≤ ∫ _ : Fin n → ℝ, ((2 * h)⁻¹ + |f x|) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall (hbound x))
      _ = (2 * h)⁻¹ + |f x| := by simp
  rw [risk_swap f hf n hn h hh, samples_eq]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hg
  refine Filter.Eventually.of_forall fun x => ?_
  have heq : (∫ z, (estimator h z x - f x) ∂P) = mean (mu1 f) h x - f x := by
    rw [integral_sub (hest x) (integrable_const _)]
    simp [P, est_integral (mu1 f) h hh n hn x]
  change |mean (mu1 f) h x - f x| ≤ ∫ z, |estimator h z x - f x| ∂P
  rw [← heq]
  exact abs_integral_le_integral_abs

lemma mean_eq (f : ℝ → ℝ) (hf : IsDensity f) (h x : ℝ) :
    mean (mu1 f) h x = ∫ y in S_mo_282659.unitInterval, box h (x - y) * f y := by
  unfold mean mu1
  rw [integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (show MeasurableSet S_mo_282659.unitInterval from measurableSet_Icc)
    (fun y hy => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hf.2.1 y hy)]
  ring

lemma cov_formula (h x : ℝ) (hh : 0 < h) (hx : x ∈ S_mo_282659.unitInterval) :
    cov h x = (2 * h)⁻¹ * (min (x + h) 1 - max (x - h) 0) := by
  have hf : (fun y => box h (x - y)) =
      (Set.Icc (x - h) (x + h)).indicator (fun _ => (2 * h)⁻¹) := by
    funext y
    have hm : |x - y| ≤ h ↔ x - h ≤ y ∧ y ≤ x + h := by
      rw [abs_le]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [box, Set.indicator_apply, Set.mem_Icc, hm]
  have hx' : 0 ≤ x ∧ x ≤ 1 := hx
  have hl : 0 ≤ min (x + h) 1 - max (x - h) 0 := by
    have h₁ : max (x - h) 0 ≤ x := max_le (by linarith) hx'.1
    have h₂ : x ≤ min (x + h) 1 := le_min (by linarith) hx'.2
    linarith
  unfold cov
  rw [hf, setIntegral_indicator measurableSet_Icc]
  unfold S_mo_282659.unitInterval
  rw [Set.inter_comm, Set.Icc_inter_Icc, setIntegral_const]
  simp only [Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal hl, smul_eq_mul]
  exact mul_comm _ _

lemma ramp_int (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    ∫ x in S_mo_282659.unitInterval, (max 0 (h - x) + max 0 (x + h - 1)) = h ^ 2 := by
  have h0 : 0 ≤ h := hh.le
  have h1 : h ≤ 1 := by linarith
  have hc : 0 ≤ 1 - h := by linarith
  have hd : 1 - h ≤ 1 := by linarith
  have cf : Continuous (fun x : ℝ => max 0 (h - x)) :=
    continuous_const.max (continuous_const.sub continuous_id)
  have cg : Continuous (fun x : ℝ => max 0 (x + h - 1)) :=
    continuous_const.max ((continuous_id.add continuous_const).sub continuous_const)
  have hf0 : (∫ x in (0 : ℝ)..h, max 0 (h - x)) = h ^ 2 / 2 := by
    calc
      (∫ x in (0 : ℝ)..h, max 0 (h - x)) = ∫ x in (0 : ℝ)..h, h - x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le h0] at hx
        exact max_eq_right (sub_nonneg.mpr hx.2)
      _ = h ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ => h) (g := fun x : ℝ => x)
          (continuous_const.intervalIntegrable _ _)
          (continuous_id.intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
        ring
  have hf1 : (∫ x in h..(1 : ℝ), max 0 (h - x)) = 0 := by
    calc
      (∫ x in h..(1 : ℝ), max 0 (h - x)) = ∫ _ in h..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le h1] at hx
        exact max_eq_left (sub_nonpos.mpr hx.1)
      _ = 0 := by simp
  have hf : (∫ x in (0 : ℝ)..1, max 0 (h - x)) = h ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cf.intervalIntegrable (a := 0) (b := h))
      (cf.intervalIntegrable (a := h) (b := 1)), hf0, hf1, add_zero]
  have hg0 : (∫ x in (0 : ℝ)..(1 - h), max 0 (x + h - 1)) = 0 := by
    calc
      (∫ x in (0 : ℝ)..(1 - h), max 0 (x + h - 1)) =
          ∫ _ in (0 : ℝ)..(1 - h), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hc] at hx
        apply max_eq_left
        linarith [hx.2]
      _ = 0 := by simp
  have hg1 : (∫ x in (1 - h)..(1 : ℝ), max 0 (x + h - 1)) = h ^ 2 / 2 := by
    calc
      (∫ x in (1 - h)..(1 : ℝ), max 0 (x + h - 1)) =
          ∫ x in (1 - h)..(1 : ℝ), x + h - 1 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hd] at hx
        apply max_eq_right
        linarith [hx.1]
      _ = h ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub
          (f := fun x : ℝ => x + h) (g := fun _ : ℝ => 1)
          ((continuous_id.add continuous_const).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ : ℝ => h)
          (continuous_id.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
        ring
  have hg : (∫ x in (0 : ℝ)..1, max 0 (x + h - 1)) = h ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cg.intervalIntegrable (a := 0) (b := 1 - h))
      (cg.intervalIntegrable (a := 1 - h) (b := 1)), hg0, hg1, zero_add]
  rw [S_mo_282659.unitInterval, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _), hf, hg]
  ring

lemma boundary (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    ∫ x in S_mo_282659.unitInterval, (1 - cov h x) = h / 2 := by
  have hc : ∀ x ∈ S_mo_282659.unitInterval,
      1 - cov h x = (2 * h)⁻¹ * (max 0 (h - x) + max 0 (x + h - 1)) := by
    intro x hx
    have e1 : min (x + h) 1 = x + h - max 0 (x + h - 1) := by
      rcases le_total (x + h) 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith)]; ring
    have e2 : max (x - h) 0 = x - h + max 0 (h - x) := by
      rcases le_total (x - h) 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h1, max_eq_left (by linarith)]; ring
    rw [cov_formula h x hh hx, e1, e2]
    field_simp
    ring
  rw [setIntegral_congr_fun (show MeasurableSet S_mo_282659.unitInterval from measurableSet_Icc) hc,
    integral_const_mul, ramp_int h hh hh2]
  field_simp

lemma cov_le_one (h x : ℝ) (hh : 0 < h) : cov h x ≤ 1 := by
  unfold cov
  have e : (fun y => box h (x - y)) = fun y => box h (y - x) := funext fun y => box_symm h x y
  have hi : Integrable (fun y => box h (x - y)) := by rw [e]; exact box_integrable h x
  calc ∫ y in S_mo_282659.unitInterval, box h (x - y) ≤ ∫ y, box h (x - y) :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => box_nonneg h _ hh)
    _ = 1 := by rw [e]; exact box_int h x hh

lemma lip_kernel (h x : ℝ) (hh : 0 < h) :
    ∫ y, box h (x - y) * |y - x| = h / 2 := by
  rw [kernel_int h x hh (fun t => |t|) continuous_abs]
  have hneg : (∫ t in (-h)..0, |t|) = ∫ t in (-h)..0, -t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -h ≤ (0 : ℝ))] at ht
    exact abs_of_nonpos ht.2
  have hpos : (∫ t in (0 : ℝ)..h, |t|) = ∫ t in (0 : ℝ)..h, t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hh.le] at ht
    exact abs_of_nonneg ht.1
  have habs : (∫ t in (-h)..h, |t|) = h ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-h) 0)
      (continuous_abs.intervalIntegrable 0 h)]
    rw [hneg, hpos, intervalIntegral.integral_neg,
      integral_id, integral_id]
    ring
  rw [habs]
  field_simp
  <;> ring

lemma bias1_pt (f : ℝ → ℝ) (hf : IsDensity f) (h L M : ℝ) (hh : 0 < h) (hL : 0 ≤ L)
    (hM : ∀ x ∈ S_mo_282659.unitInterval, f x ≤ M)
    (hLip : ∀ x ∈ S_mo_282659.unitInterval, ∀ y ∈ S_mo_282659.unitInterval, |f x - f y| ≤ L * |x - y|)
    (x : ℝ) (hx : x ∈ S_mo_282659.unitInterval) :
    |mean (mu1 f) h x - f x| ≤ L * h / 2 + M * (1 - cov h x) := by
  have hk : Integrable (fun y => box h (x - y)) := by
    exact (box_integrable h x).congr
      (Filter.Eventually.of_forall fun y => box_symm h y x)
  have hkI := hk.integrableOn (s := S_mo_282659.unitInterval)
  have hd : Integrable (fun y => box h (x - y) * |y - x|) := by
    apply Integrable.of_integral_ne_zero
    rw [lip_kernel h x hh]
    positivity
  have hg := hd.const_mul L
  have hgI := hg.integrableOn (s := S_mo_282659.unitInterval)
  have hb : ∀ᵐ y ∂volume.restrict S_mo_282659.unitInterval,
      |box h (x - y) * (f y - f x)| ≤ L * (box h (x - y) * |y - x|) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S_mo_282659.unitInterval
      from measurableSet_Icc)] with y hy
    rw [abs_mul, abs_of_nonneg (box_nonneg h (x - y) hh)]
    calc
      box h (x - y) * |f y - f x| ≤ box h (x - y) * (L * |y - x|) :=
        mul_le_mul_of_nonneg_left (hLip y hy x hx) (box_nonneg h (x - y) hh)
      _ = L * (box h (x - y) * |y - x|) := by ring
  have hdiff : IntegrableOn (fun y => box h (x - y) * (f y - f x))
      S_mo_282659.unitInterval := by
    apply hgI.mono'
    · exact ((box_measurable h).comp (measurable_const.sub measurable_id) |>.mul
        (hf.1.sub measurable_const)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hb
  have hprod : IntegrableOn (fun y => box h (x - y) * f y)
      S_mo_282659.unitInterval := by
    exact (hdiff.add (hkI.mul_const (f x))).congr
      (Filter.Eventually.of_forall fun y => by dsimp; ring)
  have hsplit : (∫ y in S_mo_282659.unitInterval, box h (x - y) * (f y - f x)) =
      mean (mu1 f) h x - cov h x * f x := by
    rw [mean_eq f hf]
    calc
      (∫ y in S_mo_282659.unitInterval, box h (x - y) * (f y - f x)) =
          ∫ y in S_mo_282659.unitInterval,
            (box h (x - y) * f y - box h (x - y) * f x) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun y => mul_sub _ _ _
      _ = _ := by rw [integral_sub hprod (hkI.mul_const (f x)), integral_mul_const]; rfl
  have hbound : |∫ y in S_mo_282659.unitInterval, box h (x - y) * (f y - f x)|
      ≤ L * h / 2 := by
    calc
      _ ≤ ∫ y in S_mo_282659.unitInterval, |box h (x - y) * (f y - f x)| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ y in S_mo_282659.unitInterval, L * (box h (x - y) * |y - x|) :=
        integral_mono_ae hdiff.abs hgI hb
      _ ≤ ∫ y, L * (box h (x - y) * |y - x|) :=
        setIntegral_le_integral hg (Filter.Eventually.of_forall fun y =>
          mul_nonneg hL (mul_nonneg (box_nonneg h (x - y) hh) (abs_nonneg _)))
      _ = L * h / 2 := by rw [integral_const_mul, lip_kernel h x hh]; ring
  have hc : |f x * (1 - cov h x)| ≤ M * (1 - cov h x) := by
    have hc0 : 0 ≤ 1 - cov h x := sub_nonneg.mpr (cov_le_one h x hh)
    rw [abs_of_nonneg (mul_nonneg (hf.2.1 x hx) hc0)]
    exact mul_le_mul_of_nonneg_right (hM x hx) hc0
  have heq : mean (mu1 f) h x - f x =
      (∫ y in S_mo_282659.unitInterval, box h (x - y) * (f y - f x)) -
        f x * (1 - cov h x) := by
    rw [hsplit]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add hbound hc)

lemma bias1 (f : ℝ → ℝ) (hf : IsDensity f) (h L M : ℝ) (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hL : 0 ≤ L) (hM : ∀ x ∈ S_mo_282659.unitInterval, f x ≤ M)
    (hLip : ∀ x ∈ S_mo_282659.unitInterval, ∀ y ∈ S_mo_282659.unitInterval, |f x - f y| ≤ L * |x - y|) :
    ∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x| ≤ (L + M) * h / 2 := by
  have := unit_prob
  have := mu1_prob f hf
  have hmm := mean_measurable (mu1 f) h
  have hcm : Measurable (cov h) := mean_measurable (volume.restrict S_mo_282659.unitInterval) h
  have hmi : IntegrableOn (mean (mu1 f) h) S_mo_282659.unitInterval :=
    Integrable.of_bound hmm.aestronglyMeasurable ((2 * h)⁻¹) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mean_nonneg _ h hh x)]; exact mean_le _ h hh x)
  have hint1 : IntegrableOn (fun x => |mean (mu1 f) h x - f x|) S_mo_282659.unitInterval :=
    (hmi.sub hf.2.2.1).abs
  have hci : Integrable (cov h) (volume.restrict S_mo_282659.unitInterval) :=
    Integrable.of_bound hcm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cov h x from
        mean_nonneg (volume.restrict S_mo_282659.unitInterval) h hh x)]
      exact cov_le_one h x hh)
  have hint3 : Integrable (fun x => 1 - cov h x) (volume.restrict S_mo_282659.unitInterval) :=
    (integrable_const 1).sub hci
  have hint2 : IntegrableOn (fun x => L * h / 2 + M * (1 - cov h x)) S_mo_282659.unitInterval :=
    (integrable_const _).add (hint3.const_mul M)
  calc ∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x|
        ≤ ∫ x in S_mo_282659.unitInterval, (L * h / 2 + M * (1 - cov h x)) :=
          setIntegral_mono_on hint1 hint2
            (show MeasurableSet S_mo_282659.unitInterval from measurableSet_Icc)
            (fun x hx => bias1_pt f hf h L M hh hL hM hLip x hx)
    _ = L * h / 2 + M * (h / 2) := by
          rw [integral_add (integrable_const _) (hint3.const_mul M), integral_const_mul,
            boundary h hh hh2, integral_const]
          simp
    _ = (L + M) * h / 2 := by ring

lemma taylor2 (f : ℝ → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, |deriv (deriv f) x| ≤ M) (x y : ℝ) :
    |f y - f x - deriv f x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
  by_cases hxy : x = y
  · subst y
    simp
  obtain ⟨z, hz, heq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy hf.contDiffOn
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd : iteratedDerivWithin 1 f (Set.uIcc x y) x = deriv f x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      hf1.contDiffAt (Set.left_mem_uIcc)]
    simp [iteratedDeriv_succ]
  have ht : taylorWithinEval f 1 (Set.uIcc x y) x y =
      f x + deriv f x * (y - x) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ]
    simp [hd, mul_comm]
  rw [ht] at heq
  have heq' : f y - f x - deriv f x * (y - x) =
      deriv (deriv f) z * (y - x) ^ 2 / 2 := by
    simpa [iteratedDeriv_succ, sub_sub, Nat.factorial] using heq
  rw [heq', abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y - x))]
  norm_num
  have hb := mul_le_mul_of_nonneg_right (hM z) (sq_nonneg (y - x))
  nlinarith

lemma kernel_first (h x : ℝ) (hh : 0 < h) : ∫ y, box h (x - y) * (y - x) = 0 := by
  have := kernel_int h x hh (fun t => t) continuous_id
  rw [this, integral_id]; ring

lemma kernel_second (h x : ℝ) (hh : 0 < h) :
    ∫ y, box h (x - y) * (y - x) ^ 2 = h ^ 2 / 3 := by
  have := kernel_int h x hh (fun t => t ^ 2) (continuous_pow 2)
  rw [this, integral_pow]
  field_simp
  ring

namespace CodexW72101

lemma weighted_integrable (h x : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun y => box h (x - y) * g y) := by
  have heq : (fun y => box h (x - y) * g y) =
      Set.indicator (Set.Icc (x - h) (x + h)) (fun y => (2 * h)⁻¹ * g y) := by
    funext y
    by_cases hy : y ∈ Set.Icc (x - h) (x + h)
    · have hb : |x - y| ≤ h := abs_le.mpr ⟨by have := hy.2; linarith,
          by have := hy.1; linarith⟩
      simp [box, hb, Set.indicator_of_mem hy]
    · have hb : ¬ |x - y| ≤ h := by
        intro hb
        have hb' := abs_le.mp hb
        exact hy ⟨by linarith [hb'.2], by linarith [hb'.1]⟩
      simp [box, hb, Set.indicator_of_notMem hy]
  rw [heq]
  exact ((continuous_const.mul hg).integrableOn_Icc).integrable_indicator measurableSet_Icc

end CodexW72101

lemma bias2_pt (f : ℝ → ℝ) (hf : IsDensity f) (h M : ℝ) (hh : 0 < h) (hC : ContDiff ℝ 2 f)
    (h0 : ∀ x ∉ S_mo_282659.unitInterval, f x = 0) (hM : ∀ x, |deriv (deriv f) x| ≤ M) (x : ℝ) :
    |mean (mu1 f) h x - f x| ≤ M * h ^ 2 / 6 := by
  have hi (g : ℝ → ℝ) (hg : Continuous g) :=
    CodexW72101.weighted_integrable h x g hg
  have hmean : mean (mu1 f) h x = ∫ y, box h (x - y) * f y := by
    rw [mean_eq f hf h x]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [h0 y hy, mul_zero]
  have hc : (∫ y, box h (x - y) * f x) = f x := by
    rw [integral_mul_const]
    have hb : (∫ y, box h (x - y)) = 1 := by
      simpa only [box_symm h x] using box_int h x hh
    rw [hb, one_mul]
  have hl : (∫ y, box h (x - y) * (deriv f x * (y - x))) = 0 := by
    calc
      _ = deriv f x * ∫ y, box h (x - y) * (y - x) := by
        rw [← integral_const_mul]
        congr 1
        funext y
        ring
      _ = 0 := by rw [kernel_first h x hh, mul_zero]
  have heq : mean (mu1 f) h x - f x =
      ∫ y, box h (x - y) * (f y - f x - deriv f x * (y - x)) := by
    have hfun : (fun y => box h (x - y) * (f y - f x - deriv f x * (y - x))) =
        (fun y => (box h (x - y) * f y - box h (x - y) * f x) -
          box h (x - y) * (deriv f x * (y - x))) := by
      funext y
      ring
    have hisub : Integrable (fun y => box h (x - y) * f y - box h (x - y) * f x) :=
      (hi f hC.continuous).sub (hi (fun _ => f x) continuous_const)
    rw [hfun, integral_sub hisub
      (hi (fun y => deriv f x * (y - x)) (by fun_prop)),
      integral_sub (hi f hC.continuous) (hi (fun _ => f x) continuous_const),
      ← hmean, hc, hl, sub_zero]
  rw [heq]
  calc
    _ ≤ ∫ y, box h (x - y) * (M / 2 * (y - x) ^ 2) := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le
        (hi (fun y => M / 2 * (y - x) ^ 2) (by fun_prop))
      filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (box_nonneg h (x - y) hh)]
      exact mul_le_mul_of_nonneg_left (taylor2 f M hC hM x y) (box_nonneg h (x - y) hh)
    _ = M * h ^ 2 / 6 := by
      calc
        _ = M / 2 * ∫ y, box h (x - y) * (y - x) ^ 2 := by
          rw [← integral_const_mul]
          congr 1
          funext y
          ring
        _ = M * h ^ 2 / 6 := by rw [kernel_second h x hh]; ring

lemma bias2 (f : ℝ → ℝ) (hf : IsDensity f) (h M : ℝ) (hh : 0 < h) (hC : ContDiff ℝ 2 f)
    (h0 : ∀ x ∉ S_mo_282659.unitInterval, f x = 0) (hM : ∀ x, |deriv (deriv f) x| ≤ M) :
    ∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x| ≤ M * h ^ 2 / 6 := by
  have := unit_prob
  calc ∫ x in S_mo_282659.unitInterval, |mean (mu1 f) h x - f x|
        ≤ ∫ x in S_mo_282659.unitInterval, M * h ^ 2 / 6 :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
            (integrable_const _)
            (Filter.Eventually.of_forall fun x => bias2_pt f hf h M hh hC h0 hM x)
    _ = M * h ^ 2 / 6 := by simp

lemma one_density : IsDensity (fun _ => (1 : ℝ)) := by
  have := unit_prob
  refine ⟨measurable_const, fun _ _ => zero_le_one, ?_, ?_⟩
  · exact integrable_const _
  · show ∫ x in S_mo_282659.unitInterval, (1:ℝ) = 1
    rw [integral_const]; simp

lemma part3 (n : ℕ) (h : ℝ) (hn : 0 < n) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    h / 2 ≤ risk (fun _ => 1) n h := by
  have h1 := risk_lower (fun _ => 1) one_density n hn h hh
  have h2 : ∫ x in S_mo_282659.unitInterval, |mean (mu1 (fun _ => (1:ℝ))) h x - 1| = h / 2 := by
    rw [← boundary h hh hh2]
    refine setIntegral_congr_fun (show MeasurableSet S_mo_282659.unitInterval from measurableSet_Icc)
      (fun x hx => ?_)
    have e : mean (mu1 (fun _ => (1:ℝ))) h x = cov h x := by
      rw [mean_eq _ one_density]; simp only [mul_one]; rfl
    rw [e, abs_of_nonpos (by linarith [cov_le_one h x hh]), neg_sub]
  rw [← h2]
  exact h1

end OMA.P282659

open OMA.P282659 in
theorem OMA.solution : type_of% @OMA.S_mo_282659.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f n h L M hf hn hh hh2 hL hM hLip
    have h1 := risk_upper f hf n hn h hh
    have h2 := bias1 f hf h L M hh hh2 hL hM hLip
    linarith
  · intro f n h M hf hn hh hh2 hC h0 hM
    have h1 := risk_upper f hf n hn h hh
    have h2 := bias2 f hf h M hh hC h0 hM
    linarith
  · intro n h hn hh hh2
    exact part3 n h hn hh hh2
