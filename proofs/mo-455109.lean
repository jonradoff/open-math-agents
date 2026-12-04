import OMAStatements.S_mo_455109

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace OMA.S_mo_455109_pf

open OMA.S_mo_455109

lemma fwd_const_mul (b v f : ℝ → ℝ) (c y : ℝ) :
    forward b v (fun z => c * f z) y = c * forward b v f y := by
  have h1 : (fun z => b z * (c * f z)) = fun z => c * (b z * f z) := by
    funext z; ring
  have h2 : (fun z => v z * (c * f z)) = fun z => c * (v z * f z) := by
    funext z; ring
  show -deriv (fun z => b z * (c * f z)) y + deriv (deriv (fun z => v z * (c * f z))) y / 2
      = c * (-deriv (fun z => b z * f z) y + deriv (deriv (fun z => v z * f z)) y / 2)
  have h3 : deriv (fun z => c * (v z * f z)) = fun w => c * deriv (fun z => v z * f z) w :=
    deriv_const_mul_field' c
  have h4 : deriv (fun z => c * (b z * f z)) y = c * deriv (fun z => b z * f z) y :=
    deriv_const_mul_field c
  rw [h1, h2, h3, h4, deriv_const_mul_field]
  ring

lemma core_ident (v f g : ℝ → ℝ) (hv : ContDiff ℝ 2 v)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun z => v z * (f z * g z))) x
      = deriv (deriv (fun z => v z * f z)) x * g x
        + 2 * (deriv (fun z => v z * f z) x * deriv g x)
        + v x * f x * deriv (deriv g) x := by
  have hVc : ContDiff ℝ 2 (fun z => v z * f z) := hv.mul hf
  have hV : Differentiable ℝ (fun z => v z * f z) := hVc.differentiable (by norm_num)
  have hV' : Differentiable ℝ (deriv (fun z => v z * f z)) := hVc.differentiable_deriv_two
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have e1 : (fun z => v z * (f z * g z)) = fun z => v z * f z * g z := by
    funext z; ring
  have e2 : deriv (fun z => v z * (f z * g z))
      = fun z => deriv (fun w => v w * f w) z * g z + v z * f z * deriv g z := by
    rw [e1]; funext z
    have h0 : HasDerivAt (fun z => v z * f z * g z) _ z :=
      (hV z).hasDerivAt.mul (hg1 z).hasDerivAt
    exact h0.deriv
  rw [e2]
  have h3 : HasDerivAt (fun z => deriv (fun w => v w * f w) z * g z + v z * f z * deriv g z) _ x :=
    ((hV' x).hasDerivAt.mul (hg1 x).hasDerivAt).add ((hV x).hasDerivAt.mul (hg' x).hasDerivAt)
  rw [h3.deriv]
  ring

lemma bridge_ident (b v f g : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hg0 : ∀ z, g z ≠ 0) (x : ℝ) :
    forward (fun z => b z + v z * deriv g z / g z) v (fun z => f z * g z) x
      = forward b v f x * g x - f x * generator b v g x := by
  have hW : Differentiable ℝ (fun z => b z * f z) :=
    (hb.differentiable (by norm_num)).mul (hf.differentiable (by norm_num))
  have hVc : ContDiff ℝ 2 (fun z => v z * f z) := hv.mul hf
  have hV : Differentiable ℝ (fun z => v z * f z) := hVc.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have e3 : (fun z => (b z + v z * deriv g z / g z) * (f z * g z))
      = fun z => b z * f z * g z + v z * f z * deriv g z := by
    funext z
    have hc : deriv g z / g z * g z = deriv g z := div_mul_cancel₀ _ (hg0 z)
    linear_combination (v z * f z) * hc
  have h4 : HasDerivAt (fun z => b z * f z * g z + v z * f z * deriv g z) _ x :=
    ((hW x).hasDerivAt.mul (hg1 x).hasDerivAt).add ((hV x).hasDerivAt.mul (hg' x).hasDerivAt)
  show -deriv (fun z => (b z + v z * deriv g z / g z) * (f z * g z)) x
      + deriv (deriv (fun z => v z * (f z * g z))) x / 2
      = (-deriv (fun z => b z * f z) x + deriv (deriv (fun z => v z * f z)) x / 2) * g x
        - f x * (b x * deriv g x + v x * deriv (deriv g) x / 2)
  rw [e3, h4.deriv, core_ident v f g hv hf hg x]
  ring

lemma reverse_ident (b v f g : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hf0 : ∀ z, f z ≠ 0) (x : ℝ) :
    -forward (fun z => -b z + deriv (fun w => v w * f w) z / f z) v (fun z => f z * g z) x
      = forward b v f x * g x - f x * generator b v g x := by
  have hW : Differentiable ℝ (fun z => b z * f z) :=
    (hb.differentiable (by norm_num)).mul (hf.differentiable (by norm_num))
  have hVc : ContDiff ℝ 2 (fun z => v z * f z) := hv.mul hf
  have hV' : Differentiable ℝ (deriv (fun z => v z * f z)) := hVc.differentiable_deriv_two
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have e3 : (fun z => (-b z + deriv (fun w => v w * f w) z / f z) * (f z * g z))
      = fun z => -(b z * f z * g z) + deriv (fun w => v w * f w) z * g z := by
    funext z
    have hc : deriv (fun w => v w * f w) z / f z * f z = deriv (fun w => v w * f w) z :=
      div_mul_cancel₀ _ (hf0 z)
    linear_combination (g z) * hc
  have h4 : HasDerivAt (fun z => -(b z * f z * g z) + deriv (fun w => v w * f w) z * g z) _ x :=
    ((hW x).hasDerivAt.mul (hg1 x).hasDerivAt).neg.add ((hV' x).hasDerivAt.mul (hg1 x).hasDerivAt)
  show -(-deriv (fun z => (-b z + deriv (fun w => v w * f w) z / f z) * (f z * g z)) x
      + deriv (deriv (fun z => v z * (f z * g z))) x / 2)
      = (-deriv (fun z => b z * f z) x + deriv (deriv (fun z => v z * f z)) x / 2) * g x
        - f x * (b x * deriv g x + v x * deriv (deriv g) x / 2)
  rw [e3, h4.deriv, core_ident v f g hv hf hg x]
  ring

lemma lag_deriv (b a r : Field) (p : Transition) (h : ClassicalData b a r p)
    (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => r s x * p (s, s + δ) x y)
      (forward (b t) (variance a t) (r t) x * p (t, t + δ) x y
        + r t x * (-generator (b t) (variance a t) (fun z => p (t, t + δ) z y) x
          + forward (b (t + δ)) (variance a (t + δ)) (fun z => p (t, t + δ) x z) y)) t := by
  have hδt : t < t + δ := by linarith
  have hP : DifferentiableAt ℝ (fun z => p z x y) (t, t + δ) :=
    h.time_regular t ht (t + δ) hδt x y
  have hγ : HasDerivAt (fun s : ℝ => (s, s + δ)) ((1 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const δ)
  have hγ1 : HasDerivAt (fun s : ℝ => (s, t + δ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (t + δ))
  have hγ2 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (t + δ) :=
    (hasDerivAt_const (t + δ) t).prodMk (hasDerivAt_id' (t + δ))
  have hc0 := HasFDerivAt.comp_hasDerivAt t hP.hasFDerivAt hγ
  have hc10 := HasFDerivAt.comp_hasDerivAt t hP.hasFDerivAt hγ1
  have hc20 := HasFDerivAt.comp_hasDerivAt (t + δ) hP.hasFDerivAt hγ2
  have hc : HasDerivAt (fun s => p (s, s + δ) x y)
      (fderiv ℝ (fun z => p z x y) (t, t + δ) ((1 : ℝ), (1 : ℝ))) t := hc0
  have hc1 : HasDerivAt (fun s => p (s, t + δ) x y)
      (fderiv ℝ (fun z => p z x y) (t, t + δ) ((1 : ℝ), (0 : ℝ))) t := hc10
  have hc2 : HasDerivAt (fun s => p (t, s) x y)
      (fderiv ℝ (fun z => p z x y) (t, t + δ) ((0 : ℝ), (1 : ℝ))) (t + δ) := hc20
  have kb := h.kernel_backward t ht (t + δ) hδt x y
  have kf := h.kernel_forward t ht (t + δ) hδt x y
  rw [hc1.deriv] at kb
  rw [hc2.deriv] at kf
  have hsplit : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    simp
  rw [hsplit, map_add, kb, kf] at hc
  exact (h.marginal_forward t ht x).mul hc

end OMA.S_mo_455109_pf

open OMA.S_mo_455109 OMA.S_mo_455109_pf in
theorem OMA.solution : type_of% @OMA.S_mo_455109.main := by
  intro b a r p h δ t hδ ht hr hp hmk μ _ K _ hm hK
  have hrc : ContDiff ℝ 2 (r t) := h.marginal_smooth t ht
  have hrm : Measurable (r t) := hrc.continuous.measurable
  refine ⟨?_, ?_⟩
  · subst hm
    ext s hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs,
      lintegral_withDensity_eq_lintegral_mul _ hrm.ennreal_ofReal
        (Kernel.measurable_kernel_prodMk_left hs),
      ← lintegral_indicator hs, Measure.volume_eq_prod ℝ ℝ, lintegral_prod]
    · refine lintegral_congr (fun x => ?_)
      rw [Pi.mul_apply, hK x, withDensity_apply _ (measurable_prodMk_left hs),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator (measurable_prodMk_left hs)]
      refine lintegral_congr (fun y => ?_)
      by_cases hxy : (x, y) ∈ s
      · have hy : y ∈ Prod.mk x ⁻¹' s := hxy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        simp only [lagDensity]
        rw [ENNReal.ofReal_mul (hr x).le]
      · have hy : y ∉ Prod.mk x ⁻¹' s := hxy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
    · exact ((((hrm.comp measurable_fst).mul hmk).ennreal_ofReal).indicator hs).aemeasurable
  · intro x y
    have hb : ContDiff ℝ 2 (b t) := h.drift_smooth t ht
    have hv : ContDiff ℝ 2 (variance a t) := h.variance_smooth t ht
    have hg : ContDiff ℝ 2 (fun z => p (t, t + δ) z y) :=
      h.kernel_smooth t ht (t + δ) (by linarith) y
    have hd := lag_deriv b a r p h δ t hδ ht x y
    have kc : forward (b (t + δ)) (variance a (t + δ)) (lagDensity r p δ t x) y
        = r t x * forward (b (t + δ)) (variance a (t + δ)) (fun z => p (t, t + δ) x z) y :=
      fwd_const_mul _ _ (fun z => p (t, t + δ) x z) (r t x) y
    have kb : forward (bridgeDrift b a p δ t y) (variance a t) (fun z => lagDensity r p δ t z y) x
        = forward (b t) (variance a t) (r t) x * p (t, t + δ) x y
          - r t x * generator (b t) (variance a t) (fun z => p (t, t + δ) z y) x :=
      bridge_ident (b t) (variance a t) (r t) (fun z => p (t, t + δ) z y) hb hv hrc hg
        (fun z => (hp z y).ne') x
    have kr : -forward (reverseDrift b a r t) (variance a t) (fun z => lagDensity r p δ t z y) x
        = forward (b t) (variance a t) (r t) x * p (t, t + δ) x y
          - r t x * generator (b t) (variance a t) (fun z => p (t, t + δ) z y) x :=
      reverse_ident (b t) (variance a t) (r t) (fun z => p (t, t + δ) z y) hb hv hrc hg
        (fun z => (hr z).ne') x
    refine ⟨hd.congr_deriv ?_, hd.congr_deriv ?_⟩
    · linear_combination -kb - kc
    · linear_combination -kr - kc
