import OMAStatements.S_mo_418004

open MeasureTheory Set Filter Topology

namespace OMA.Disproof418004

/-- The sign function of the first coordinate (value at zero is minus one). -/
noncomputable def sgn1 (x : Fin 1 → ℝ) : ℝ := if 0 < x 0 then 1 else -1

/-- The 1 by 1 coefficient matrix whose single entry is `sgn1`. -/
noncomputable def sig (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => sgn1 x

lemma sgn1_mul_self (x : Fin 1 → ℝ) : sgn1 x * sgn1 x = 1 := by
  unfold sgn1; split_ifs <;> norm_num

lemma sgn1_locInt : LocallyIntegrable sgn1 volume := by
  have hm : MeasurableSet {x : Fin 1 → ℝ | 0 < x 0} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0)
  have h : sgn1 = fun x => {x : Fin 1 → ℝ | 0 < x 0}.indicator (fun _ => (2:ℝ)) x - 1 := by
    funext x
    by_cases hx : 0 < x 0
    · simp [sgn1, hx]; norm_num
    · simp [sgn1, hx]
  rw [h]
  exact ((locallyIntegrable_const (2:ℝ)).indicator hm).sub (locallyIntegrable_const 1)

/-- The one-dimensional computation: the pairing of `sgn1` with a derivative is `-2 g(0)`. -/
lemma bv_bound (φ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (hC : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ)
    (hB : ∀ x, ∑ i : Fin 1, (φ x i) ^ 2 ≤ 1) :
    |∫ x, sgn1 x * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i| ≤ 2 := by
  set g : ℝ → ℝ := fun t => φ (fun _ => t) 0 with hg_def
  have hLc : ContDiff ℝ 1 (fun t : ℝ => (fun _ : Fin 1 => t)) :=
    contDiff_pi.2 (fun _ => contDiff_id)
  have hg : ContDiff ℝ 1 g := contDiff_pi.1 (hC.comp hLc) 0
  have hgK : HasCompactSupport g := by
    refine HasCompactSupport.intro (hK.isCompact.image (continuous_apply 0)) ?_
    intro t ht
    have hn : (fun _ : Fin 1 => t) ∉ tsupport φ := fun h => ht ⟨_, h, rfl⟩
    simp [g, image_eq_zero_of_notMem_tsupport hn]
  have hd : ∀ t, deriv g t = fderiv ℝ φ (fun _ => t) (Pi.single 0 1) 0 := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (fun _ : Fin 1 => s)) (fun _ => (1:ℝ)) t :=
      hasDerivAt_pi.2 (fun _ => hasDerivAt_id t)
    have h2 : HasFDerivAt φ (fderiv ℝ φ (fun _ => t)) (fun _ => t) :=
      ((hC.differentiable one_ne_zero) _).hasFDerivAt
    have h4 := hasDerivAt_pi.1 (h2.comp_hasDerivAt t h1) 0
    have e : (fun _ : Fin 1 => (1:ℝ)) = Pi.single 0 1 := by
      funext j; fin_cases j; rfl
    rw [e] at h4
    exact h4.deriv
  have hint : Integrable (deriv g) :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgK.deriv
  have htr : ∫ x, sgn1 x * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i
      = ∫ t : ℝ, ((Ioi (0:ℝ)).indicator (deriv g) t - (Iic (0:ℝ)).indicator (deriv g) t) := by
    have hT := (MeasurePreserving.symm _ (volume_preserving_funUnique (Fin 1) ℝ)).integral_comp'
      (fun x => sgn1 x * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i)
    refine Eq.trans hT.symm ?_
    congr 1
    funext t
    have hL : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t := rfl
    rw [hL]
    by_cases ht : 0 < t
    · simp [sgn1, ht, indicator, not_le.2 ht, hd t]
    · simp [sgn1, ht, indicator, not_lt.1 ht, hd t]
  rw [htr, integral_sub (hint.indicator measurableSet_Ioi) (hint.indicator measurableSet_Iic),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
    hgK.integral_Ioi_deriv_eq hg 0, hgK.integral_Iic_deriv_eq hg 0]
  have h0 := hB (fun _ => 0)
  simp only [Fin.sum_univ_one] at h0
  have h00 : (g 0) ^ 2 ≤ 1 := h0
  rw [abs_le]
  constructor <;> nlinarith

lemma bv : OMA.S_mo_418004.HasBoundedVariation 1 sgn1 :=
  ⟨sgn1_locInt, 2, fun φ hC hK hB => bv_bound φ hC hK hB⟩

lemma ell : OMA.S_mo_418004.UniformlyElliptic 1 1 sig := by
  refine ⟨one_pos, fun x ξ => ?_⟩
  have hs := sgn1_mul_self x
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, sig]
  nlinarith [hs]

/-- Any admissible approximant differs from `sig` on a set of volume at least one. -/
lemma key (c : ℝ) (τ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
    (hlip : OMA.S_mo_418004.IsLocallyLipschitz 1 τ)
    (hell : OMA.S_mo_418004.UniformlyElliptic 1 c τ) :
    (1 : ENNReal) ≤ volume {x : Fin 1 → ℝ | τ x ≠ sig x} := by
  set f : (Fin 1 → ℝ) → ℝ := fun x => τ x 0 0 with hf
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨U, hU, K, hK⟩ := hlip 0 0 x
    exact hK.continuousOn.continuousAt hU
  have hne : ∀ x, f x ≠ 0 := by
    intro x hx
    have h := hell.2 x (fun _ => 1)
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply] at h
    have h' : τ x 0 0 = 0 := hx
    rw [h'] at h
    linarith [hell.1]
  have hsign : (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
    obtain ⟨z, hz⟩ := intermediate_value_univ a b hcont ⟨ha, hb⟩
    exact hne z hz
  rcases hsign with hpos | hneg
  · calc (1 : ENNReal) = volume (Set.pi univ (fun _ : Fin 1 => Ioo (-1:ℝ) 0)) := by
          rw [Real.volume_pi_Ioo]; simp
      _ ≤ _ := by
          apply measure_mono
          intro x hx
          have hx0 : x 0 < 0 := (hx 0 (mem_univ _)).2
          intro h
          have h2 := congrFun (congrFun h 0) 0
          have h1 := hpos x
          simp only [hf] at h1
          rw [h2] at h1
          simp [sig, sgn1, not_lt.2 hx0.le] at h1
          linarith
  · calc (1 : ENNReal) = volume (Set.pi univ (fun _ : Fin 1 => Ioo (0:ℝ) 1)) := by
          rw [Real.volume_pi_Ioo]; simp
      _ ≤ _ := by
          apply measure_mono
          intro x hx
          have hx0 : 0 < x 0 := (hx 0 (mem_univ _)).1
          intro h
          have h2 := congrFun (congrFun h 0) 0
          have h1 := hneg x
          simp only [hf] at h1
          rw [h2] at h1
          simp [sig, sgn1, hx0] at h1
          linarith

end OMA.Disproof418004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418004.main) := by
  intro h
  obtain ⟨c, σn, hlip, hell, htend⟩ :=
    h 1 le_rfl OMA.Disproof418004.sig (fun _ _ => OMA.Disproof418004.bv) ⟨1, OMA.Disproof418004.ell⟩
  have hev := htend (Iio_mem_nhds (show (0:ENNReal) < 1 from one_pos))
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hev
  have hlt : volume {x : Fin 1 → ℝ | σn N x ≠ OMA.Disproof418004.sig x} < 1 := hN N le_rfl
  exact absurd (OMA.Disproof418004.key c (σn N) (hlip N) (hell N)) (not_le.2 hlt)
