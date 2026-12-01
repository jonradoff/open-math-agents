import OMAStatements.S_mo_139876

/-!
mo-139876: a constant-width body whose interior has no linear measure

The body `KK` has support function `1 + mm u` with `mm u = (u₁³ − 3u₁u₂²)/10`, i.e.
`p(θ) = 1 + cos(3θ)/10` in polar form, so its width is `2` in every direction and `mm` is the
midpoint of its projections. It is cut out by half-planes; the point `sp u` (the gradient of the
homogeneous support function) touches the supporting line with normal `u`, by a polynomial
identity (`support_ineq`).

If a measure `μ` had every projection equal to `c` times Lebesgue measure on
`[mm u − 1, mm u + 1]`, the mean of `proj u` would be `2c · mm u`, which must be linear in `u`.
The directions `(1,0)`, `(0,1)`, `(3/5,4/5)` give `−234c/1250 = 150c/1250`, so `c = 0`.
-/

namespace OMA.Sol139876

open Set MeasureTheory OMA.S_mo_139876
open scoped NNReal ENNReal

/-- The cubic `cos 3θ` in coordinates. -/
def q (u : ℝ × ℝ) : ℝ := u.1 ^ 3 - 3 * u.1 * u.2 ^ 2

/-- The midpoint function of the projections. -/
noncomputable def mm (u : ℝ × ℝ) : ℝ := q u / 10

/-- The body cut out by the support function `1 + mm`. -/
def KK : Set (ℝ × ℝ) := {x | ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → proj u x ≤ 1 + mm u}

/-- The boundary point with outer normal `u`. -/
noncomputable def sp (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 + (3 * u.1 ^ 2 - 3 * u.2 ^ 2 - 2 * q u * u.1) / 10,
   u.2 + (-6 * u.1 * u.2 - 2 * q u * u.2) / 10)

lemma continuous_proj (u : ℝ × ℝ) : Continuous (proj u) := by
  unfold proj
  fun_prop

lemma proj_neg (u x : ℝ × ℝ) : proj (-u) x = -proj u x := by
  simp only [proj, Prod.fst_neg, Prod.snd_neg]
  ring

lemma mm_neg (u : ℝ × ℝ) : mm (-u) = -mm u := by
  simp only [mm, q, Prod.fst_neg, Prod.snd_neg]
  ring

lemma unit_neg {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) : (-u).1 ^ 2 + (-u).2 ^ 2 = 1 := by
  simp only [Prod.fst_neg, Prod.snd_neg, neg_sq]
  exact hu

/-- The support inequality, by an explicit polynomial identity. -/
lemma support_ineq {u v : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    proj v (sp u) ≤ 1 + mm v := by
  obtain ⟨a1, a2⟩ := u
  obtain ⟨b1, b2⟩ := v
  simp only at hu hv
  have hcs : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = 1 := by
    linear_combination (b1 ^ 2 + b2 ^ 2) * hu + hv
  have hAB : (a1 ^ 3 - 3 * a1 * a2 ^ 2) ^ 2 + (3 * a1 ^ 2 * a2 - a2 ^ 3) ^ 2 = 1 := by
    linear_combination ((a1 ^ 2 + a2 ^ 2) ^ 2 + (a1 ^ 2 + a2 ^ 2) + 1) * hu
  have hE : ((3 * a1 ^ 2 * a2 - a2 ^ 3) * (a1 * b2 - a2 * b1)
        - (a1 ^ 3 - 3 * a1 * a2 ^ 2) * (a1 * b1 + a2 * b2)) ^ 2
      + ((3 * a1 ^ 2 * a2 - a2 ^ 3) * (a1 * b1 + a2 * b2)
        + (a1 ^ 3 - 3 * a1 * a2 ^ 2) * (a1 * b2 - a2 * b1)) ^ 2 = 1 := by
    linear_combination ((a1 * b2 - a2 * b1) ^ 2 + (a1 * b1 + a2 * b2) ^ 2) * hAB + hcs
  have hid : 1 + mm (b1, b2) - proj (b1, b2) (sp (a1, a2)) =
      (1 - (a1 * b1 + a2 * b2)) * (1 + 2 / 5 * (1 + (a1 * b1 + a2 * b2)) *
        ((3 * a1 ^ 2 * a2 - a2 ^ 3) * (a1 * b2 - a2 * b1)
          - (a1 ^ 3 - 3 * a1 * a2 ^ 2) * (a1 * b1 + a2 * b2))) := by
    simp only [mm, q, proj, sp]
    linear_combination
      (-2*a1^4*b1^3/5 + 2*a1^2*a2^2*b1^3/5 + 6*a1^2*a2^2*b1*b2^2/5 - 2*a1^2*b1^3/5
        + 3*a1^2*b1/5 + 4*a1*a2^3*b1^2*b2/5 + 4*a1*a2^3*b2^3/5 - 3*a1*a2*b2/5
        + 2*a2^4*b1*b2^2/5 + 4*a2^2*b1^3/5 + 6*a2^2*b1*b2^2/5 - 6*a2^2*b1/5
        - 2*b1^3/5 + 3*b1/10) * hu
      + (4*a1*a2^3*b2/5 - 4*a2^4*b1/5 + 6*a2^2*b1/5 - 3*b1/10) * hv
  generalize a1 * b1 + a2 * b2 = c at hcs hE hid
  generalize a1 * b2 - a2 * b1 = s at hcs hE hid
  generalize (3 * a1 ^ 2 * a2 - a2 ^ 3) * s - (a1 ^ 3 - 3 * a1 * a2 ^ 2) * c = e at hE hid
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hc2 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have he : -1 ≤ e := by
    nlinarith [sq_nonneg ((3 * a1 ^ 2 * a2 - a2 ^ 3) * c + (a1 ^ 3 - 3 * a1 * a2 ^ 2) * s)]
  have h1 : 0 ≤ (1 + c) * (e + 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - c) * (1 + 2 / 5 * (1 + c) * e) := mul_nonneg (by linarith) (by nlinarith)
  linarith

lemma proj_sp_self {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) : proj u (sp u) = 1 + mm u := by
  obtain ⟨a1, a2⟩ := u
  simp only at hu
  simp only [mm, q, proj, sp]
  linear_combination (1 - (a1 ^ 3 - 3 * a1 * a2 ^ 2) / 5) * hu

lemma sp_mem {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) : sp u ∈ KK :=
  fun _ hv => support_ineq hu hv

lemma isClosed_KK : IsClosed KK := by
  simp only [KK, Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (continuous_proj u) continuous_const

lemma KK_subset : KK ⊆ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
  intro x hx
  have h1 := hx (1, 0) (by norm_num)
  have h2 := hx (-1, 0) (by norm_num)
  have h3 := hx (0, 1) (by norm_num)
  have h4 := hx (0, -1) (by norm_num)
  simp only [proj, mm, q] at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma isCompact_KK : IsCompact KK :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_KK KK_subset

lemma convex_KK : Convex ℝ KK := by
  simp only [KK, Set.ofPred_forall]
  refine convex_iInter fun u => convex_iInter fun _ => convex_halfSpace_le ?_ _
  refine ⟨fun x y => ?_, fun r x => ?_⟩
  · simp only [proj, Prod.fst_add, Prod.snd_add]
    ring
  · simp only [proj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma zero_mem_interior_KK : (0 : ℝ × ℝ) ∈ interior KK := by
  refine mem_interior.2 ⟨Metric.ball 0 (1 / 4), fun x hx u hu => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_lt, abs_lt] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hx
  have hB : (u.1 ^ 3 - 3 * u.1 * u.2 ^ 2) ^ 2 + (3 * u.1 ^ 2 * u.2 - u.2 ^ 3) ^ 2 = 1 := by
    linear_combination ((u.1 ^ 2 + u.2 ^ 2) ^ 2 + (u.1 ^ 2 + u.2 ^ 2) + 1) * hu
  have hq : -1 ≤ q u := by
    simp only [q]
    nlinarith [sq_nonneg (3 * u.1 ^ 2 * u.2 - u.2 ^ 3)]
  have hp : proj u x ^ 2 + (u.1 * x.2 - u.2 * x.1) ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    simp only [proj]
    linear_combination (x.1 ^ 2 + x.2 ^ 2) * hu
  have hx1' : x.1 ^ 2 < 1 / 16 := by nlinarith
  have hx2' : x.2 ^ 2 < 1 / 16 := by nlinarith
  have hp2 : proj u x ^ 2 < 1 / 8 := by nlinarith [sq_nonneg (u.1 * x.2 - u.2 * x.1)]
  have hp3 : proj u x < 1 / 2 := by nlinarith
  simp only [mm]
  linarith

lemma KK_width {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    IsLeast (proj u '' KK) (mm u - 2 / 2) ∧ IsGreatest (proj u '' KK) (mm u + 2 / 2) := by
  have hnu := unit_neg hu
  refine ⟨⟨⟨sp (-u), sp_mem hnu, ?_⟩, ?_⟩, ⟨⟨sp u, sp_mem hu, ?_⟩, ?_⟩⟩
  · have h := proj_sp_self hnu
    rw [proj_neg, mm_neg] at h
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    have h := hx (-u) hnu
    rw [proj_neg, mm_neg] at h
    linarith
  · rw [proj_sp_self hu]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    have h := hx u hu
    linarith

/-- A measure whose pushforward under `f` is `c` times Lebesgue on `[l, r]` has `f`-mean
`c (r² − l²)/2`. -/
lemma moment_of_Ioc (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (hf : Continuous f) (c : ℝ≥0)
    (l r : ℝ) (hlr : l ≤ r)
    (h : ∀ a b : ℝ, μ (f ⁻¹' Ioc a b) = (c : ℝ≥0∞) * volume (Ioc a b ∩ Icc l r)) :
    Integrable f μ ∧ ∫ x, f x ∂μ = (c : ℝ) * ((r ^ 2 - l ^ 2) / 2) := by
  have hmap : μ.map f = (c : ℝ≥0∞) • volume.restrict (Icc l r) := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b _ => ?_)
    · rw [Measure.map_apply hf.measurable measurableSet_Ioc, h]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left))
    · rw [Measure.map_apply hf.measurable measurableSet_Ioc, h, Measure.smul_apply,
        Measure.restrict_apply measurableSet_Ioc, smul_eq_mul]
  have hid : Integrable (fun y : ℝ => y) (μ.map f) := by
    rw [hmap]
    exact (show Integrable (fun y : ℝ => y) (volume.restrict (Icc l r)) from
      continuous_id.integrableOn_Icc).smul_measure ENNReal.coe_ne_top
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure hid.aestronglyMeasurable hf.aemeasurable).1 hid
  · have e0 : ∫ x, f x ∂μ = ∫ y, y ∂(μ.map f) :=
      (integral_map hf.aemeasurable aestronglyMeasurable_id).symm
    rw [e0, hmap, integral_smul_measure,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr, integral_id]
    simp

/-- No measure has all projections equal to `c` times Lebesgue on `[mm u − 1, mm u + 1]`. -/
lemma no_measure (μ : Measure (ℝ × ℝ)) (c : ℝ≥0) (hc : 0 < c)
    (h : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → ∀ a b : ℝ,
      μ (proj u ⁻¹' Ioc a b) = (c : ℝ≥0∞) * volume (Ioc a b ∩ Icc (mm u - 2 / 2) (mm u + 2 / 2))) :
    False := by
  have key : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      Integrable (proj u) μ ∧ ∫ x, proj u x ∂μ = (c : ℝ) * (2 * mm u) := by
    intro u hu
    obtain ⟨hi, he⟩ := moment_of_Ioc μ (proj u) (continuous_proj u) c _ _ (by linarith) (h u hu)
    refine ⟨hi, he.trans ?_⟩
    ring
  obtain ⟨i1, e1⟩ := key (1, 0) (by norm_num)
  obtain ⟨i2, e2⟩ := key (0, 1) (by norm_num)
  obtain ⟨-, e3⟩ := key (3 / 5, 4 / 5) (by norm_num)
  have lin : ∫ x, proj (3 / 5, 4 / 5) x ∂μ =
      3 / 5 * ∫ x, proj (1, 0) x ∂μ + 4 / 5 * ∫ x, proj (0, 1) x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    congr 1
    ext x
    simp only [proj]
    ring
  rw [e1, e2, e3] at lin
  simp only [mm, q] at lin
  norm_num at lin
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  linarith

end OMA.Sol139876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139876.main) := by
  intro H
  obtain ⟨μ, c, hc, -, h⟩ := H OMA.Sol139876.KK 2 OMA.Sol139876.mm OMA.Sol139876.isCompact_KK
    OMA.Sol139876.convex_KK ⟨0, OMA.Sol139876.zero_mem_interior_KK⟩ two_pos
    (fun u hu => OMA.Sol139876.KK_width hu)
  exact OMA.Sol139876.no_measure μ c hc h
