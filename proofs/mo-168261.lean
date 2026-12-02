import OMAStatements.S_mo_168261

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace OMA.P168261

/-- A compact subset of an open set of reals, together with a point of it, lies in an open
interval whose endpoints are in the set. -/
lemma cover_Ioo {J : Set ℝ} (hJ : IsOpen J) {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ J) {t0 : ℝ} (ht0 : t0 ∈ J) :
    ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < t0 ∧ t0 < b ∧ K ⊆ Ioo a b := by
  let L : Set ℝ := insert t0 K
  have hL : IsCompact L := hK.insert t0
  have hLne : L.Nonempty := ⟨t0, mem_insert t0 K⟩
  have hLJ : L ⊆ J := insert_subset ht0 hKJ
  have hm : sInf L ∈ J := hLJ (hL.sInf_mem hLne)
  have hM : sSup L ∈ J := hLJ (hL.sSup_mem hLne)
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.mp hJ (sInf L) hm
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.mp hJ (sSup L) hM
  have ha : sInf L - ε / 2 ∈ J := by
    apply hεJ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hb : sSup L + δ / 2 ∈ J := by
    apply hδJ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlow : ∀ x ∈ L, sInf L - ε / 2 < x := by
    intro x hx
    have hx' := csInf_le hL.bddBelow hx
    linarith
  have hupp : ∀ x ∈ L, x < sSup L + δ / 2 := by
    intro x hx
    have hx' := le_csSup hL.bddAbove hx
    linarith
  refine ⟨sInf L - ε / 2, sSup L + δ / 2, ha, hb,
    hlow t0 (mem_insert t0 K), hupp t0 (mem_insert t0 K), ?_⟩
  intro x hx
  exact ⟨hlow x (mem_insert_of_mem t0 hx), hupp x (mem_insert_of_mem t0 hx)⟩

/-- Interval integrability inside an interval on which a function is locally integrable. -/
lemma iint_of_mem {E : Type*} [NormedAddCommGroup E] {J : Set ℝ} (hJc : J.OrdConnected)
    {g : ℝ → E} (hg : LocallyIntegrableOn g J volume) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    IntervalIntegrable g volume a b := by
  exact (hg.integrableOn_compact_subset (hJc.uIcc_subset ha hb) isCompact_uIcc).intervalIntegrable

/-- A compactly supported continuous function times a locally integrable one is integrable. -/
lemma integrable_test_mul {J : Set ℝ} {f : ℝ → ℝ} (hf : LocallyIntegrableOn f J volume)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψJ : tsupport ψ ⊆ J) :
    Integrable (fun t => ψ t * f t) := by
  have hK : IsCompact (tsupport ψ) := hψc
  have h1 : IntegrableOn f (tsupport ψ) volume := hf.integrableOn_compact_subset hψJ hK
  have h2 : IntegrableOn (fun t => ψ t * f t) (tsupport ψ) volume :=
    IntegrableOn.continuousOn_mul hψ.continuousOn h1 hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro t ht
  apply subset_tsupport
  intro h0
  apply ht
  simp [h0]

/-- Components of a locally integrable vector function are locally integrable. -/
lemma locInt_eval {n : ℕ} {J : Set ℝ} {g : ℝ → Fin n → ℝ}
    (hg : LocallyIntegrableOn g J volume) (i : Fin n) :
    LocallyIntegrableOn (fun t => g t i) J volume := by
  intro t ht
  obtain ⟨s, hs, hint⟩ := hg t ht
  exact ⟨s, hs, Integrable.eval hint i⟩

/-- Evaluating an interval integral of a vector function at a coordinate. -/
lemma eval_iint {n : ℕ} {g : ℝ → Fin n → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (i : Fin n) :
    (∫ r in a..b, g r) i = ∫ r in a..b, g r i := by
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hg
  simpa using this.symm

/-- The primitive of a locally integrable function is continuous on the open interval. -/
lemma primitive_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {g : ℝ → E} (hg : LocallyIntegrableOn g J volume) {t0 : ℝ} (ht0 : t0 ∈ J) :
    ContinuousOn (fun t => ∫ r in t0..t, g r) J := by
  intro t ht
  obtain ⟨a, b, ha, hb, hat0, ht0b, hsub⟩ :=
    cover_Ioo hJ isCompact_singleton (singleton_subset_iff.mpr ht) ht0
  have hab : a ≤ b := (hat0.trans ht0b).le
  have htI : t ∈ Ioo a b := hsub (mem_singleton t)
  have hint : IntervalIntegrable g volume a b := iint_of_mem hJc hg ha hb
  have ht0I : t0 ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨hat0.le, ht0b.le⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hint ht0I
  have hn : uIcc a b ∈ 𝓝 t := by
    rw [uIcc_of_le hab]
    exact Icc_mem_nhds htI.1 htI.2
  exact (hc.continuousAt hn).continuousWithinAt

/-- Integration by parts against the primitive of a locally integrable function. -/
lemma ibp_scalar {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {g : ℝ → ℝ} (hg : LocallyIntegrableOn g J volume) {t0 : ℝ} (ht0 : t0 ∈ J)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφJ : tsupport φ ⊆ J) :
    ∫ t, deriv φ t * (∫ r in t0..t, g r) = -∫ t, φ t * g t := by
  obtain ⟨a, b, ha, hb, hat, htb, hs⟩ := cover_Ioo hJ hφc hφJ ht0
  have hab : a ≤ b := le_of_lt (hat.trans htb)
  have ht : t0 ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨hat.le, htb.le⟩
  have hpa : φ a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hx
    exact (lt_irrefl a) (hs hx).1)
  have hpb : φ b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hx
    exact (lt_irrefl b) (hs hx).2)
  let G : ℝ → ℝ := fun t => ∫ r in t0..t, g r
  have hgab : IntervalIntegrable g volume a b := iint_of_mem hJc hg ha hb
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hgab.absolutelyContinuousOnInterval_intervalIntegral ht
  have hp : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.contDiffOn.of_le (by simp) : ContDiffOn ℝ 1 φ (uIcc a b)).absolutelyContinuousOnInterval
  have hd : (∫ t in a..b, deriv G t * φ t) = ∫ t in a..b, g t * φ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hgab.ae_hasDerivAt_integral] with t hdt hti
    have he : deriv G t = g t := (hdt (uIoc_subset_uIcc hti) t0 ht).deriv
    rw [he]
  have hleft : (∫ t, deriv φ t * G t) = ∫ t in a..b, deriv φ t * G t := by
    rw [intervalIntegral.integral_of_le hab]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro t hti
    have hz : deriv φ t = 0 := by
      by_contra hn
      have hx := hs (support_deriv_subset hn)
      exact hti ⟨hx.1, hx.2.le⟩
    simp [hz]
  have hright : (∫ t, φ t * g t) = ∫ t in a..b, φ t * g t := by
    rw [intervalIntegral.integral_of_le hab]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro t hti
    have hz : φ t = 0 := image_eq_zero_of_notMem_tsupport (by
      intro hx
      exact hti ⟨(hs hx).1, (hs hx).2.le⟩)
    simp [hz]
  change (∫ t, deriv φ t * G t) = -∫ t, φ t * g t
  rw [hleft, hright]
  have hi := hG.integral_mul_deriv_eq_deriv_mul hp
  rw [hd, hpa, hpb] at hi
  simpa only [mul_comm, mul_zero, zero_mul, sub_self, zero_sub] using hi

namespace PrimHelp

lemma primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Ioo a b) (hi : ∫ x, g x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Icc a b ∧ deriv φ = g := by
  let φ : ℝ → ℝ := fun t => ∫ x in a..t, g x
  have hd : deriv φ = g := funext (fun t => hg.continuous.deriv_integral g a t)
  have hc : ContDiff ℝ ∞ φ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hg.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt, ?_⟩
    rwa [hd]
  have hsup : Function.support φ ⊆ Icc a b := by
    intro t ht
    by_contra hn
    have hz : φ t = 0 := by
      rcases lt_or_ge t a with hta | hat
      · change (∫ x in a..t, g x) = 0
        rw [intervalIntegral.integral_symm]
        have hz : (∫ x in t..a, g x) = ∫ x in t..a, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hta.le] at hx
          by_contra hne
          exact (not_lt_of_ge hx.2) (hs hne).1
        simp [hz]
      · have hbt : b < t := by
          by_contra hb
          exact hn ⟨hat, le_of_not_gt hb⟩
        change (∫ x in a..t, g x) = 0
        rw [intervalIntegral.integral_eq_integral_of_support_subset, hi]
        intro x hx
        exact ⟨(hs hx).1, (hs hx).2.le.trans hbt.le⟩
    exact ht hz
  exact ⟨φ, hc, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup,
    closure_minimal hsup isClosed_Icc, hd⟩

end PrimHelp

/-- du Bois-Reymond: a locally integrable function with zero weak derivative on an open
interval is almost everywhere constant there. -/
lemma dbr {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (hJne : J.Nonempty)
    {w : ℝ → ℝ} (hw : LocallyIntegrableOn w J volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
      ∫ t, deriv φ t * w t = 0) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict J), w t = c := by
  obtain ⟨t0, ht0⟩ := hJne
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.mp hJ t0 ht0
  let B : ContDiffBump t0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let ψ : ℝ → ℝ := B.normed volume
  have hψ : ContDiff ℝ ∞ ψ := B.contDiff_normed
  have hψc : HasCompactSupport ψ := B.hasCompactSupport_normed
  have hψJ : tsupport ψ ⊆ J := by
    rw [show tsupport ψ = Metric.closedBall t0 (ε / 2) from B.tsupport_normed_eq]
    intro x hx
    apply hεJ
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)
  have hψi : Integrable ψ := B.integrable_normed
  have hψone : ∫ t, ψ t = 1 := B.integral_normed
  let c : ℝ := ∫ t, ψ t * w t
  refine ⟨c, ?_⟩
  have hz : ∀ᵐ t ∂volume, t ∈ J → w t - c = 0 := by
    apply hJ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.sub (locallyIntegrableOn_const c))
    intro χ hχ hχc hχJ
    let k : ℝ := ∫ t, χ t
    let g : ℝ → ℝ := fun t => χ t - k * ψ t
    have hg : ContDiff ℝ ∞ g := hχ.sub (contDiff_const.mul hψ)
    have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
    have hgi : ∫ t, g t = 0 := by
      dsimp [g]
      rw [integral_sub hχi (hψi.const_mul k), integral_const_mul, hψone]
      simp [k]
    obtain ⟨a, b, ha, hb, hat, htb, hK⟩ :=
      cover_Ioo hJ (hχc.union hψc) (union_subset hχJ hψJ) ht0
    have hgs : Function.support g ⊆ Ioo a b := by
      intro t ht
      apply hK
      by_contra hn
      have hχz : χ t = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hh => hn (Or.inl hh)
      have hψz : ψ t = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hh => hn (Or.inr hh)
      exact ht (by simp [g, hχz, hψz])
    obtain ⟨φ, hφ, hφc, hφs, hd⟩ := PrimHelp.primitive hg hgs hgi
    have hφJ : tsupport φ ⊆ J := hφs.trans (hJc.out ha hb)
    have he := h φ hφ hφc hφJ
    rw [hd] at he
    have hχw : Integrable (fun t => χ t * w t) :=
      integrable_test_mul hw hχ.continuous hχc hχJ
    have hψw : Integrable (fun t => ψ t * w t) :=
      integrable_test_mul hw hψ.continuous hψc hψJ
    have heq : (∫ t, χ t * w t) - k * c = 0 := by
      calc
        _ = ∫ t, (χ t * w t - k * (ψ t * w t)) := by
          rw [integral_sub hχw (hψw.const_mul k), integral_const_mul]
        _ = ∫ t, g t * w t := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun t => by dsimp [g]; ring)
        _ = 0 := he
    simp only [smul_eq_mul]
    calc
      (∫ t, χ t * (w t - c)) = ∫ t, (χ t * w t - χ t * c) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun t => mul_sub _ _ _)
      _ = (∫ t, χ t * w t) - k * c := by
        rw [integral_sub hχw (hχi.mul_const c), integral_mul_const]
      _ = 0 := heq
  rw [ae_restrict_iff' hJ.measurableSet]
  filter_upwards [hz] with t ht hmem
  exact sub_eq_zero.mp (ht hmem)

end OMA.P168261

open OMA.P168261

theorem OMA.solution : type_of% @OMA.S_mo_168261.main := by
  intro n hn J hJ hJc hJne A x hx
  obtain ⟨hxi, hgi, hweak⟩ := hx
  obtain ⟨t0, ht0⟩ := hJne
  set g : ℝ → Fin n → ℝ := fun t => (A t).mulVec (x t) with hg_def
  set F : ℝ → Fin n → ℝ := fun t => ∫ r in t0..t, g r with hF_def
  have hFc : ContinuousOn F J := primitive_continuousOn hJ hJc hgi ht0
  have hw : ∀ i : Fin n, ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict J), x t i - F t i = c := by
    intro i
    have hFic : ContinuousOn (fun t => F t i) J :=
      (continuous_apply i).comp_continuousOn hFc
    have hFil : LocallyIntegrableOn (fun t => F t i) J volume :=
      hFic.locallyIntegrableOn hJ.measurableSet
    apply dbr hJ hJc ⟨t0, ht0⟩ ((locInt_eval hxi i).sub hFil)
    intro φ hφ hφc hφJ
    have hdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hdcs : HasCompactSupport (deriv φ) := hφc.deriv
    have hdJ : tsupport (deriv φ) ⊆ J := (tsupport_deriv_subset).trans hφJ
    have h1 : Integrable (fun t => deriv φ t * x t i) :=
      integrable_test_mul (locInt_eval hxi i) hdc hdcs hdJ
    have h2 : Integrable (fun t => deriv φ t * F t i) :=
      integrable_test_mul hFil hdc hdcs hdJ
    have h3 : ∫ t, deriv φ t * F t i = -∫ t, φ t * g t i := by
      rw [← ibp_scalar hJ hJc (locInt_eval hgi i) ht0 φ hφ hφc hφJ]
      apply integral_congr_ae
      refine Eventually.of_forall (fun t => ?_)
      by_cases ht : t ∈ J
      · show deriv φ t * (∫ r in t0..t, g r) i = deriv φ t * ∫ r in t0..t, g r i
        rw [eval_iint (iint_of_mem hJc hgi ht0 ht) i]
      · have : deriv φ t = 0 := by
          by_contra hne
          exact ht (hdJ (subset_tsupport _ hne))
        simp [this]
    have h4 := hweak φ hφ hφc hφJ i
    show ∫ t, deriv φ t * (x t i - F t i) = 0
    rw [show (fun t => deriv φ t * (x t i - F t i)) =
        fun t => deriv φ t * x t i - deriv φ t * F t i from funext fun t => mul_sub _ _ _]
    rw [integral_sub h1 h2, h4, h3]
    ring
  choose c hc using hw
  have hyx : ∀ᵐ t ∂(volume.restrict J), F t + c = x t := by
    have hall : ∀ᵐ t ∂(volume.restrict J), ∀ i, x t i - F t i = c i := ae_all_iff.2 hc
    filter_upwards [hall] with t ht
    funext i
    have := ht i
    simp only [Pi.add_apply]
    linarith
  refine ⟨fun t => F t + c, ?_, hyx, ?_⟩
  · exact hFc.add continuousOn_const
  · intro s hs t ht
    have hst : uIcc s t ⊆ J := hJc.uIcc_subset hs ht
    have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc s t → (A r).mulVec (F r + c) = g r := by
      have h1 := hyx
      rw [ae_restrict_iff' hJ.measurableSet] at h1
      filter_upwards [h1] with r hr hrI
      rw [hr (hst (uIoc_subset_uIcc hrI))]
    have hint_eq : ∫ r in s..t, (A r).mulVec (F r + c) = ∫ r in s..t, g r :=
      intervalIntegral.integral_congr_ae hae
    show F t + c = F s + c + ∫ r in s..t, (A r).mulVec (F r + c)
    rw [hint_eq]
    have h1 := iint_of_mem hJc hgi ht0 hs
    have h2 := iint_of_mem hJc hgi hs ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    show (∫ r in t0..t, g r) + c = (∫ r in t0..s, g r) + c + ∫ r in s..t, g r
    rw [← hadd]
    abel
