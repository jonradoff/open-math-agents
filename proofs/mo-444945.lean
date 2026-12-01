import OMAStatements.S_mo_444945

namespace OMA.Sol444945

open MeasureTheory Set Filter Topology Pointwise

abbrev E := Fin 1 → ℝ

def cst (r : ℝ) : E := fun _ => r

lemma ext0 {x y : E} (h : x 0 = y 0) : x = y := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact h

def rel (x y : E) : Prop := ∃ q : ℚ, x 0 - y 0 = q

lemma rel_trans {x y z : E} (h1 : rel x y) (h2 : rel y z) : rel x z := by
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  exact ⟨q + r, by push_cast; linarith⟩

lemma rel_symm {x y : E} (h : rel x y) : rel y x := by
  obtain ⟨q, hq⟩ := h
  exact ⟨-q, by push_cast; linarith⟩

def repP (x : E) (y : E) : Prop := rel x y ∧ y 0 ∈ Ico (0:ℝ) 1

lemma repP_exists (x : E) : ∃ y, repP x y := by
  refine ⟨cst (Int.fract (x 0)), ⟨(⌊x 0⌋ : ℚ), ?_⟩, ?_⟩
  · rw [show cst (Int.fract (x 0)) 0 = Int.fract (x 0) from rfl, Int.self_sub_fract]
    norm_cast
  · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

noncomputable def rep (x : E) : E := Classical.epsilon (repP x)

lemma rep_spec (x : E) : repP x (rep x) := Classical.epsilon_spec (repP_exists x)

lemma rep_eq {x x' : E} (h : rel x x') : rep x = rep x' := by
  have hP : repP x = repP x' := by
    funext y
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨rel_trans (rel_symm h) h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨rel_trans h h1, h2⟩
  unfold rep
  rw [hP]

def V : Set E := range rep

lemma V_box {x : E} (hx : x ∈ V) : x 0 ∈ Ico (0:ℝ) 1 := by
  obtain ⟨y, rfl⟩ := hx
  exact (rep_spec y).2

lemma V_eq {a b : E} (ha : a ∈ V) (hb : b ∈ V) (hab : rel a b) : a = b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  apply rep_eq
  exact rel_trans (rep_spec x).1 (rel_trans hab (rel_symm (rep_spec y).1))

lemma V_cover (x : E) : ∃ q : ℚ, x + cst (-(q:ℝ)) ∈ V := by
  obtain ⟨q, hq⟩ := (rep_spec x).1
  refine ⟨q, ⟨x, ?_⟩⟩
  apply ext0
  simp only [Pi.add_apply, cst]
  linarith

lemma meas_sub_V_zero {S : Set E} (hS : MeasurableSet S) (hSV : S ⊆ V) : volume S = 0 := by
  by_contra hne
  have hpos : 0 < volume S := pos_iff_ne_zero.mpr hne
  have hnhds : S - S ∈ 𝓝 (0:E) := Measure.sub_mem_nhds_zero_of_addHaar_pos volume S hS hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
  have hmem : cst (q:ℝ) ∈ S - S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖cst (q:ℝ)‖ = ‖(q:ℝ)‖ := pi_norm_const (q:ℝ)
    rw [this, Real.norm_eq_abs, abs_of_pos hq0]
    exact hqδ
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have hrel : rel a b := ⟨q, by have := congrFun hab 0; simpa [cst] using this⟩
  have heq := V_eq (hSV ha) (hSV hb) hrel
  subst heq
  have := congrFun hab 0
  simp [cst] at this
  exact (ne_of_gt hq0) (by exact_mod_cast this.symm)

lemma nm_sub_V_zero {S : Set E} (hS : NullMeasurableSet S volume) (hSV : S ⊆ V) :
    volume S = 0 := by
  obtain ⟨t, hts, htm, hte⟩ := hS.exists_measurable_subset_ae_eq
  rw [← measure_congr hte]
  exact meas_sub_V_zero htm (hts.trans hSV)

lemma vol_diff_V {B : Set E} (hB : MeasurableSet B) : volume (B \ V) = volume B := by
  apply le_antisymm (measure_mono sdiff_subset)
  have hM : MeasurableSet (toMeasurable volume (B \ V)) := measurableSet_toMeasurable _ _
  have h1 : B \ toMeasurable volume (B \ V) ⊆ V := by
    intro x hx
    by_contra hxV
    exact hx.2 (subset_toMeasurable _ _ ⟨hx.1, hxV⟩)
  have h2 : volume (B \ toMeasurable volume (B \ V)) = 0 := meas_sub_V_zero (hB.diff hM) h1
  calc volume B = volume (B ∩ toMeasurable volume (B \ V))
        + volume (B \ toMeasurable volume (B \ V)) := (measure_inter_add_sdiff B hM).symm
    _ ≤ volume (toMeasurable volume (B \ V)) + 0 := by
        rw [h2]
        exact add_le_add (measure_mono (μ := (volume : Measure E)) inter_subset_right) le_rfl
    _ = volume (B \ V) := by rw [add_zero]; exact measure_toMeasurable (B \ V)

lemma V_not_nm : ¬ NullMeasurableSet V volume := by
  intro hV
  have h0 : volume V = 0 := nm_sub_V_zero hV subset_rfl
  have hcov : (univ : Set E) ⊆ ⋃ q : ℚ, (fun x => x + cst (-(q:ℝ))) ⁻¹' V := by
    intro x _
    obtain ⟨q, hq⟩ := V_cover x
    exact mem_iUnion.mpr ⟨q, hq⟩
  have hu : volume (univ : Set E) = 0 := by
    apply measure_mono_null hcov
    apply measure_iUnion_null
    intro q
    rw [measure_preimage_add_right]
    exact h0
  rw [Measure.measure_univ_eq_zero] at hu
  exact NeZero.ne (volume : Measure E) hu

/-! The extended sigma-algebra. -/

def σ' : MeasurableSpace E where
  MeasurableSet' X := ∃ B : Set E, NullMeasurableSet B volume ∧ X \ V = B \ V
  measurableSet_empty := ⟨∅, nullMeasurableSet_empty, rfl⟩
  measurableSet_compl X := by
    rintro ⟨B, hB, h⟩
    refine ⟨Bᶜ, hB.compl, ?_⟩
    ext x
    have hx := congrArg (fun S => x ∈ S) h
    simp only [Set.mem_sdiff, mem_compl_iff, eq_iff_iff] at hx ⊢
    tauto
  measurableSet_iUnion f hf := by
    choose B hB h using hf
    refine ⟨⋃ i, B i, NullMeasurableSet.iUnion hB, ?_⟩
    rw [iUnion_sdiff, iUnion_sdiff]
    simp only [h]

lemma mem_σ' {X : Set E} :
    MeasurableSet[σ'] X ↔ ∃ B : Set E, NullMeasurableSet B volume ∧ X \ V = B \ V := Iff.rfl

lemma hle : (inferInstance : MeasurableSpace E) ≤ σ' := by
  intro B hB
  exact mem_σ'.mpr ⟨B, hB.nullMeasurableSet, rfl⟩

noncomputable def ν : OuterMeasure E := OuterMeasure.restrict Vᶜ (volume : Measure E).toOuterMeasure

lemma ν_apply (s : Set E) : ν s = volume (s ∩ Vᶜ) := by
  simp [ν, OuterMeasure.restrict_apply]

lemma σ'_le_car : σ' ≤ ν.caratheodory := by
  intro X hX
  obtain ⟨B, hB, h⟩ := mem_σ'.mp hX
  show ν.IsCaratheodory X
  intro t
  rw [ν_apply, ν_apply, ν_apply]
  have e1 : t ∩ X ∩ Vᶜ = (t ∩ Vᶜ) ∩ B := by
    ext x
    have hx := congrArg (fun S => x ∈ S) h
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, eq_iff_iff] at hx ⊢
    tauto
  have e2 : (t \ X) ∩ Vᶜ = (t ∩ Vᶜ) \ B := by
    ext x
    have hx := congrArg (fun S => x ∈ S) h
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, eq_iff_iff] at hx ⊢
    tauto
  rw [e1, e2, measure_inter_add_sdiff₀ _ hB]

noncomputable def μ' : @Measure E σ' := @OuterMeasure.toMeasure E σ' ν σ'_le_car

lemma μ'_apply {X : Set E} (hX : MeasurableSet[σ'] X) : μ' X = volume (X ∩ Vᶜ) := by
  rw [μ', @toMeasure_apply E σ' ν σ'_le_car X hX, ν_apply]

lemma μ'_le (s : Set E) : μ' s ≤ volume s := by
  have hT : MeasurableSet[σ'] (toMeasurable volume s) := hle _ (measurableSet_toMeasurable _ _)
  calc μ' s ≤ μ' (toMeasurable volume s) := measure_mono (subset_toMeasurable _ _)
    _ = volume (toMeasurable volume s ∩ Vᶜ) := μ'_apply hT
    _ ≤ volume (toMeasurable volume s) := measure_mono inter_subset_left
    _ = volume s := measure_toMeasurable s

lemma ae_vol_to_μ' {p : E → Prop} (h : ∀ᵐ x ∂(volume : Measure E), p x) : ∀ᵐ x ∂μ', p x := by
  rw [ae_iff] at h ⊢
  exact nonpos_iff_eq_zero.mp ((μ'_le _).trans h.le)

lemma trim_eq : μ'.trim hle = volume := by
  ext B hB
  rw [trim_measurableSet_eq hle hB, μ'_apply (hle _ hB), ← sdiff_eq, vol_diff_V hB]

lemma hyp1 (f : E → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable f μ' ∧ ∫ x, f x ∂μ' = ∫ x, f x := by
  have hsm : StronglyMeasurable f := hf.stronglyMeasurable
  have hint : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  refine ⟨integrable_of_integrable_trim hle (by rw [trim_eq]; exact hint), ?_⟩
  rw [integral_trim hle hsm, trim_eq]

lemma hyp3 (A B : Set E) (hAB : A ⊆ B) (hB : MeasurableSet[σ'] B) (h0 : μ' B = 0) :
    MeasurableSet[σ'] A := by
  rw [μ'_apply hB] at h0
  have hsub : A \ V ⊆ B ∩ Vᶜ := fun x hx => ⟨hAB hx.1, hx.2⟩
  have hA0 : volume (A \ V) = 0 := measure_mono_null hsub h0
  exact mem_σ'.mpr ⟨A \ V, NullMeasurableSet.of_null hA0, by rw [sdiff_sdiff, union_self]⟩

lemma V_meas : MeasurableSet[σ'] V := mem_σ'.mpr ⟨∅, nullMeasurableSet_empty, by simp⟩

lemma μ'_V : μ' V = 0 := by
  rw [μ'_apply V_meas]
  simp

lemma ae_borel {X : Set E} (hX : MeasurableSet[σ'] X) :
    ∃ B' : Set E, MeasurableSet B' ∧ X =ᵐ[μ'] B' := by
  obtain ⟨B, hB, h⟩ := mem_σ'.mp hX
  refine ⟨toMeasurable volume B, measurableSet_toMeasurable _ _, ?_⟩
  have h1 : X =ᵐ[μ'] B := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null _ μ'_V
      intro x hx
      by_contra hxV
      have hx' : x ∈ X \ V := ⟨hx.1, hxV⟩
      rw [h] at hx'
      exact hx.2 hx'.1
    · apply measure_mono_null _ μ'_V
      intro x hx
      by_contra hxV
      have hx' : x ∈ B \ V := ⟨hx.1, hxV⟩
      rw [← h] at hx'
      exact hx.2 hx'.1
  have h2 : B =ᵐ[μ'] toMeasurable volume B := ae_vol_to_μ' hB.toMeasurable_ae_eq.symm
  exact h1.trans h2

lemma cont_aesm (g : E → ℝ) (hg : Continuous g) : AEStronglyMeasurable[σ'] g μ' :=
  (hg.stronglyMeasurable.mono hle).aestronglyMeasurable

lemma approx_ind (c : ℝ) {s : Set E} (hs : MeasurableSet[σ'] s) (hfin : μ' s < ⊤)
    {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ g : E → ℝ, eLpNorm (g - s.indicator fun _ => c) 1 μ' ≤ ε ∧
      (Continuous g ∧ HasCompactSupport g) := by
  obtain ⟨B, hBm, hsB⟩ := ae_borel hs
  have hBfin : volume B < ⊤ := by
    rw [← trim_eq, trim_measurableSet_eq hle hBm, ← measure_congr hsB]
    exact hfin
  have hmem : MemLp (B.indicator fun _ => c) 1 volume :=
    memLp_indicator_const 1 hBm c (Or.inr hBfin.ne)
  obtain ⟨g, hgc, hgε, hgcont, -⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top hε
  refine ⟨g, ?_, hgcont, hgc⟩
  have hind : (s.indicator fun _ => c) =ᵐ[μ'] (B.indicator fun _ => c) :=
    @indicator_ae_eq_of_ae_eq_set E ℝ σ' μ' s B _ _ hsB
  have hsm : StronglyMeasurable (g - B.indicator fun _ => c) :=
    hgcont.stronglyMeasurable.sub (stronglyMeasurable_const.indicator hBm)
  calc eLpNorm (g - s.indicator fun _ => c) 1 μ'
      = eLpNorm (g - B.indicator fun _ => c) 1 μ' := by
        apply eLpNorm_congr_ae
        filter_upwards [hind] with x hx
        simp [hx]
    _ = eLpNorm (g - B.indicator fun _ => c) 1 (μ'.trim hle) := (eLpNorm_trim hle hsm).symm
    _ = eLpNorm ((B.indicator fun _ => c) - g) 1 volume := by rw [trim_eq, eLpNorm_sub_comm]
    _ ≤ ε := hgε

lemma hyp2 (f : E → ℝ) (hf : Integrable f μ') (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ ∫ x, |f x - g x| ∂μ' < ε := by
  have hmem : MemLp f 1 μ' := memLp_one_iff_integrable.mpr hf
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨g, hg, hgc, hgs⟩ := @MemLp.induction_dense E ℝ σ' _ 1 μ' ENNReal.one_ne_top
    (fun g => Continuous g ∧ HasCompactSupport g)
    (fun c s hs hfin ε hε => approx_ind c hs hfin hε)
    (fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩)
    (fun g hg => cont_aesm g hg.1) f hmem _ hε2
  refine ⟨g, hgc, hgs, ?_⟩
  have hgi : Integrable g μ' := (hyp1 g hgc hgs).1
  have hfg : Integrable (f - g) μ' := hf.sub hgi
  have hval : ∫ x, |f x - g x| ∂μ' = (eLpNorm (f - g) 1 μ').toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hfg.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rw [hval]
  calc (eLpNorm (f - g) 1 μ').toReal ≤ (ENNReal.ofReal (ε / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
    _ < ε := by linarith

def hvec : E := cst 2

lemma not_meas_shift : ¬ MeasurableSet[σ'] ((fun x => x + hvec) '' V) := by
  intro hW
  obtain ⟨B, hB, h⟩ := mem_σ'.mp hW
  have hT : MeasurableSet {x : E | x 0 ∈ Ico (2:ℝ) 3} :=
    measurableSet_Ico.preimage (measurable_pi_apply 0)
  have hWT : (fun x => x + hvec) '' V = B ∩ {x : E | x 0 ∈ Ico (2:ℝ) 3} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hb := V_box hv
      have hxT : v + hvec ∈ {x : E | x 0 ∈ Ico (2:ℝ) 3} := by
        simp only [mem_ofPred_eq, Pi.add_apply, hvec, cst, mem_Ico]
        constructor <;> linarith [hb.1, hb.2]
      have hxV : v + hvec ∉ V := by
        intro hx
        have h2 := V_box hx
        simp only [Pi.add_apply, hvec, cst, mem_Ico] at h2
        linarith [h2.2, hb.1]
      have hx' : v + hvec ∈ (fun x => x + hvec) '' V \ V := ⟨⟨v, hv, rfl⟩, hxV⟩
      rw [h] at hx'
      exact ⟨hx'.1, hxT⟩
    · rintro ⟨hxB, hxT⟩
      have hxV : x ∉ V := by
        intro hx
        have h2 := V_box hx
        simp only [mem_ofPred_eq, mem_Ico] at hxT
        linarith [h2.2, hxT.1]
      have hx' : x ∈ B \ V := ⟨hxB, hxV⟩
      rw [← h] at hx'
      exact hx'.1
  have hWnm : NullMeasurableSet ((fun x => x + hvec) '' V) volume := by
    rw [hWT]
    exact hB.inter hT.nullMeasurableSet
  have hVW : V = (fun x => x + hvec) ⁻¹' ((fun x => x + hvec) '' V) :=
    (preimage_image_eq V (add_left_injective hvec)).symm
  apply V_not_nm
  rw [hVW]
  exact hWnm.preimage (measurePreserving_add_right volume hvec).quasiMeasurePreserving

end OMA.Sol444945

theorem OMA.solution : type_of% @OMA.S_mo_444945.main := by
  intro H
  have := H 1 OMA.Sol444945.σ' OMA.Sol444945.μ' OMA.Sol444945.hyp1 OMA.Sol444945.hyp2
    OMA.Sol444945.hyp3 OMA.Sol444945.V OMA.Sol444945.hvec OMA.Sol444945.V_meas
  exact OMA.Sol444945.not_meas_shift this.1
