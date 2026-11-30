import OMAStatements.S_mo_358376

/-!
Witness: X is the set of points (x, y) of the plane with x - f y rational, where f y = √2 for
rational y and f y = 0 otherwise; the additive rationals (written multiplicatively) translate the
first coordinate. Each orbit is the horizontal slice of X at one height, so it is closed. The path
t ↦ [(f t, t)] in the orbit space is continuous because every slice is dense in its line. A lift
would give a continuous x on [0, 1] with x t - f t rational; the midpoint of x 0 and x (√2 - 1)
is then a value of x that is neither rational nor √2 plus a rational.
-/

namespace OMAPf358376

noncomputable def fz : ℝ → ℝ := Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ => Real.sqrt 2)

def S : Set (ℝ × ℝ) := {p | ∃ q : ℚ, p.1 = fz p.2 + q}

abbrev X := ↥S

abbrev G := Multiplicative ℚ

noncomputable def tr (g : G) (z : X) : X :=
  ⟨((z : ℝ × ℝ).1 + ((Multiplicative.toAdd g : ℚ) : ℝ), (z : ℝ × ℝ).2), by
    obtain ⟨q, hq⟩ := z.property
    refine ⟨q + Multiplicative.toAdd g, ?_⟩
    simp only [hq, Rat.cast_add]
    ring⟩

lemma tr_val (g : G) (z : X) :
    ((tr g z : X) : ℝ × ℝ) = ((z : ℝ × ℝ).1 + ((Multiplicative.toAdd g : ℚ) : ℝ), (z : ℝ × ℝ).2) :=
  rfl

noncomputable instance act : MulAction G X where
  smul := tr
  one_smul z := by
    apply Subtype.ext
    show ((tr 1 z : X) : ℝ × ℝ) = z
    rw [tr_val]
    simp
  mul_smul g h z := by
    apply Subtype.ext
    show ((tr (g * h) z : X) : ℝ × ℝ) = ((tr g (tr h z) : X) : ℝ × ℝ)
    rw [tr_val, tr_val, tr_val]
    simp only [toAdd_mul, Rat.cast_add]
    ext
    · simp only
      ring
    · rfl

lemma smul_val (g : G) (z : X) :
    ((g • z : X) : ℝ × ℝ) = ((z : ℝ × ℝ).1 + ((Multiplicative.toAdd g : ℚ) : ℝ), (z : ℝ × ℝ).2) :=
  rfl

instance : ContinuousSMul G X where
  continuous_smul := by
    apply continuous_induced_rng.2
    have e : (Subtype.val ∘ fun p : G × X => p.1 • p.2) =
        fun p : G × X => ((p.2 : ℝ × ℝ).1 + ((Multiplicative.toAdd p.1 : ℚ) : ℝ), (p.2 : ℝ × ℝ).2) :=
      funext fun p => rfl
    rw [e]
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).add
        (Rat.continuous_coe_real.comp (continuous_toAdd.comp continuous_fst))
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)

lemma orbit_eq (z : X) :
    MulAction.orbit G z = {w : X | (w : ℝ × ℝ).2 = (z : ℝ × ℝ).2} := by
  ext w
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro hw
    have hw' : (w : ℝ × ℝ).2 = (z : ℝ × ℝ).2 := hw
    obtain ⟨q1, h1⟩ := w.property
    obtain ⟨q2, h2⟩ := z.property
    refine ⟨Multiplicative.ofAdd (q1 - q2), ?_⟩
    apply Subtype.ext
    rw [smul_val]
    ext
    · simp only [toAdd_ofAdd, Rat.cast_sub]
      rw [h1, h2, hw']
      ring
    · exact hw'.symm

lemma orbit_closed (z : X) : IsClosed (MulAction.orbit G z) := by
  rw [orbit_eq]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

noncomputable def sec (t : unitInterval) : X := ⟨(fz t, t), ⟨0, by simp⟩⟩

lemma sec_cont :
    Continuous (fun t : unitInterval => Quotient.mk (MulAction.orbitRel G X) (sec t)) := by
  rw [continuous_def]
  intro U hU
  have hW : IsOpen ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹' U) := hU
  rw [Metric.isOpen_iff] at hW ⊢
  intro t ht
  obtain ⟨ε, εpos, hball⟩ := hW (sec t) ht
  refine ⟨ε, εpos, fun s hs => ?_⟩
  have hs' : dist (s : ℝ) (t : ℝ) < ε := hs
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (show fz t - fz s - ε < fz t - fz s + ε by linarith)
  have hmemw : ((fz s + q, (s : ℝ)) : ℝ × ℝ) ∈ S := ⟨q, rfl⟩
  have hw : (⟨(fz s + q, (s : ℝ)), hmemw⟩ : X) ∈ Metric.ball (sec t) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    refine max_lt ?_ hs'
    show dist (fz s + q) (fz t) < ε
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hmk : Quotient.mk (MulAction.orbitRel G X) (⟨(fz s + q, (s : ℝ)), hmemw⟩ : X) =
      Quotient.mk (MulAction.orbitRel G X) (sec s) := by
    apply Quotient.sound
    refine MulAction.orbitRel_apply.2 ⟨Multiplicative.ofAdd q, ?_⟩
    apply Subtype.ext
    rw [smul_val]
    rfl
  show Quotient.mk (MulAction.orbitRel G X) (sec s) ∈ U
  rw [← hmk]
  exact hball hw

lemma no_cont (x : unitInterval → ℝ) (xc : Continuous x)
    (key : ∀ t : unitInterval, ∃ q : ℚ, x t = fz t + q) : False := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlo : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 ≤ 2 := by nlinarith
  let t1 : unitInterval := ⟨Real.sqrt 2 - 1, by constructor <;> linarith⟩
  have f0 : fz ((0 : unitInterval) : ℝ) = Real.sqrt 2 := by
    apply Set.indicator_of_mem
    exact ⟨0, by simp⟩
  have f1 : fz (t1 : ℝ) = 0 := by
    apply Set.indicator_of_notMem
    rintro ⟨r, hr⟩
    have hr' : (r : ℝ) = Real.sqrt 2 - 1 := hr
    exact irrational_sqrt_two ⟨r + 1, by push_cast; linarith⟩
  obtain ⟨q0, hq0⟩ := key 0
  obtain ⟨q1, hq1⟩ := key t1
  rw [f0] at hq0
  rw [f1] at hq1
  have hm : (x 0 + x t1) / 2 ∈ Set.range x := by
    rcases le_total (x 0) (x t1) with hle | hle
    · exact intermediate_value_univ 0 t1 xc ⟨by linarith, by linarith⟩
    · exact intermediate_value_univ t1 0 xc ⟨by linarith, by linarith⟩
  obtain ⟨s, hs⟩ := hm
  obtain ⟨qs, hqs⟩ := key s
  rcases Set.indicator_eq_zero_or_self (Set.range ((↑) : ℚ → ℝ)) (fun _ => Real.sqrt 2) (s : ℝ)
    with hf | hf
  · have hf' : fz s = 0 := hf
    rw [hf'] at hqs
    exact irrational_sqrt_two ⟨2 * qs - q0 - q1, by push_cast; linarith⟩
  · have hf' : fz s = Real.sqrt 2 := hf
    rw [hf'] at hqs
    exact irrational_sqrt_two ⟨q0 + q1 - 2 * qs, by push_cast; linarith⟩

lemma no_lift (lift : C(unitInterval, X))
    (h : ∀ t, Quotient.mk (MulAction.orbitRel G X) (lift t) =
      Quotient.mk (MulAction.orbitRel G X) (sec t)) : False := by
  refine no_cont (fun t => ((lift t : X) : ℝ × ℝ).1)
    (continuous_fst.comp (continuous_subtype_val.comp lift.continuous)) ?_
  intro t
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (h t))
  refine ⟨Multiplicative.toAdd g, ?_⟩
  show ((lift t : X) : ℝ × ℝ).1 = fz t + ((Multiplicative.toAdd g : ℚ) : ℝ)
  rw [← hg]
  rfl

end OMAPf358376

open OMAPf358376 in
theorem OMA.solution : type_of% @OMA.S_mo_358376.main := by
  refine ⟨G, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, act,
    inferInstance, orbit_closed, ?_⟩
  refine ⟨⟨fun t => Quotient.mk (MulAction.orbitRel G X) (sec t), sec_cont⟩, ?_⟩
  rintro ⟨lift, hlift⟩
  exact no_lift lift hlift
