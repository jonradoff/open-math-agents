import OMAStatements.S_mo_100941

/-!
Disproof of the connected-set form of Bonnesen's inequality (MathOverflow 100941).

The set `K` is two unit circles, centred at `(0, 0)` and `(40, 0)`, joined by the segment from
`(1, 0)` to `(39, 0)`. It is compact, connected and has length at most `4π + 38`. It encloses both
open disks, so `R_out ≥ 20` (the two centres are enclosed and lie `40` apart), while every enclosed
point has `|y| ≤ 1` (the half-planes `y > 1` and `y < -1` are unbounded, connected and miss `K`),
so `R_in ≤ 1`. Then `π² (R_out − R_in)² ≥ 361 π² > (4π + 38)² ≥ L² − 4πA`.
-/

open MeasureTheory Real Set Metric

namespace Sol100941

open OMA.S_mo_100941

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)`. -/
def pt (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

/-- The unit circle about `(c, 0)`, by angle. -/
noncomputable def circ (c θ : ℝ) : E2 := pt (c + Real.cos θ) (Real.sin θ)

/-- The two circles and the segment joining them. -/
def S1 : Set E2 := sphere (pt 0 0) 1
def S2 : Set E2 := sphere (pt 40 0) 1
def T : Set E2 := (fun t => pt t 0) '' Icc 1 39
def K : Set E2 := (S1 ∪ T) ∪ S2

@[simp] lemma pt_apply_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]

@[simp] lemma pt_apply_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma eq_pt (x : E2) : x = pt (x 0) (x 1) := by
  ext i
  fin_cases i <;> simp [pt]

lemma dist_sq (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma norm_sq_eq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have h := dist_sq x 0
  rw [dist_zero_right] at h
  simpa using h

lemma abs_le_of_sq_eq {a b d : ℝ} (hd : 0 ≤ d) (h : d ^ 2 = a ^ 2 + b ^ 2) : |a| ≤ d := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + d), sq_nonneg (a - d)]

lemma pt_decomp (a b : ℝ) : pt a b = a • pt 1 0 + b • pt 0 1 := by
  ext i
  fin_cases i <;> simp [pt]

/-- Every point of the unit circle about `(c, 0)` is `circ c θ` for some `θ ∈ [-π, π]`. -/
lemma sphere_subset_circ (c : ℝ) : sphere (pt c 0) 1 ⊆ circ c '' Icc (-π) π := by
  intro z hz
  have hd : dist z (pt c 0) = 1 := mem_sphere.mp hz
  have h2 : (z 0 - c) ^ 2 + z 1 ^ 2 = 1 := by
    have h := dist_sq z (pt c 0)
    rw [hd] at h
    simp at h
    linarith
  set w : ℂ := ⟨z 0 - c, z 1⟩ with hw_def
  have hwn : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have h0 : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hwn
    exact zero_ne_one hwn
  refine ⟨Complex.arg w, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩, ?_⟩
  rw [circ, Complex.cos_arg hw0, Complex.sin_arg, hwn, div_one, div_one]
  rw [eq_pt z]
  simp [hw_def]

lemma hasDerivAt_circ (c θ : ℝ) :
    HasDerivAt (circ c) (pt (-Real.sin θ) (Real.cos θ)) θ := by
  have h1 : HasDerivAt (fun θ => (c + Real.cos θ) • pt 1 0 + Real.sin θ • pt 0 1)
      ((-Real.sin θ) • pt 1 0 + Real.cos θ • pt 0 1) θ := by
    have ha : HasDerivAt (fun θ => c + Real.cos θ) (-Real.sin θ) θ := by
      simpa using (Real.hasDerivAt_cos θ).const_add c
    exact (ha.smul_const (pt 1 0)).add ((Real.hasDerivAt_sin θ).smul_const (pt 0 1))
  have hf : circ c = fun θ => (c + Real.cos θ) • pt 1 0 + Real.sin θ • pt 0 1 := by
    funext θ
    rw [circ, pt_decomp]
  have hv : pt (-Real.sin θ) (Real.cos θ) = (-Real.sin θ) • pt 1 0 + Real.cos θ • pt 0 1 :=
    pt_decomp _ _
  rw [hf, hv]
  exact h1

lemma norm_pt_sin_cos (θ : ℝ) : ‖pt (-Real.sin θ) (Real.cos θ)‖ = 1 := by
  have h := norm_sq_eq (pt (-Real.sin θ) (Real.cos θ))
  simp only [pt_apply_zero, pt_apply_one] at h
  have h1 : ‖pt (-Real.sin θ) (Real.cos θ)‖ ^ 2 = 1 := by
    rw [h]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h0 : 0 ≤ ‖pt (-Real.sin θ) (Real.cos θ)‖ := norm_nonneg _
  nlinarith

/-- Length bound for a curve with bounded speed (the W5 toolkit). -/
theorem hausdorffMeasure_image_Icc_le_of_norm_le {γ γ' : ℝ → E2} {s t M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x ∈ Icc s t, HasDerivWithinAt γ (γ' x) (Icc s t) x)
    (hb : ∀ x ∈ Icc s t, ‖γ' x‖ ≤ M) :
    μH[1] (γ '' Icc s t) ≤ ENNReal.ofReal (M * (t - s)) := by
  have hL : LipschitzOnWith M.toNNReal γ (Icc s t) :=
    (convex_Icc s t).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd (fun x hx => by
      rw [← norm_toNNReal]; exact Real.toNNReal_le_toNNReal (hb x hx))
  calc μH[1] (γ '' Icc s t) ≤ (M.toNNReal : ENNReal) ^ (1 : ℝ) * μH[1] (Icc s t) :=
        hL.hausdorffMeasure_image_le zero_le_one
    _ = ENNReal.ofReal (M * (t - s)) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one, ENNReal.ofReal_mul hM]
        rfl

lemma sphere_H1 (c : ℝ) : μH[1] (sphere (pt c 0) 1) ≤ ENNReal.ofReal (2 * π) := by
  calc μH[1] (sphere (pt c 0) 1) ≤ μH[1] (circ c '' Icc (-π) π) :=
        measure_mono (sphere_subset_circ c)
    _ ≤ ENNReal.ofReal (1 * (π - -π)) :=
        hausdorffMeasure_image_Icc_le_of_norm_le zero_le_one
          (fun x _ => (hasDerivAt_circ c x).hasDerivWithinAt)
          (fun x _ => (norm_pt_sin_cos x).le)
    _ = ENNReal.ofReal (2 * π) := by ring_nf

lemma T_H1 : μH[1] T ≤ ENNReal.ofReal 38 := by
  have hd : ∀ x ∈ Icc (1 : ℝ) 39, HasDerivWithinAt (fun t => pt t 0) (pt 1 0) (Icc 1 39) x := by
    intro x _
    have h : (fun t : ℝ => pt t 0) = fun t => t • pt 1 0 := by
      funext t
      rw [pt_decomp]
      simp
    rw [h]
    simpa using ((hasDerivAt_id x).smul_const (pt 1 0)).hasDerivWithinAt
  have hn : ‖pt 1 0‖ = 1 := by
    have h := norm_sq_eq (pt 1 0)
    simp only [pt_apply_zero, pt_apply_one] at h
    have h0 : 0 ≤ ‖pt 1 0‖ := norm_nonneg _
    nlinarith
  calc μH[1] T ≤ ENNReal.ofReal (1 * (39 - 1)) :=
        hausdorffMeasure_image_Icc_le_of_norm_le zero_le_one hd (fun x _ => hn.le)
    _ = ENNReal.ofReal 38 := by norm_num

lemma K_H1 : μH[1] K ≤ ENNReal.ofReal (4 * π + 38) := by
  have hpi : 0 ≤ π := Real.pi_pos.le
  calc μH[1] K ≤ μH[1] (S1 ∪ T) + μH[1] S2 := measure_union_le _ _
    _ ≤ (μH[1] S1 + μH[1] T) + μH[1] S2 := by gcongr; exact measure_union_le _ _
    _ ≤ (ENNReal.ofReal (2 * π) + ENNReal.ofReal 38) + ENNReal.ofReal (2 * π) := by
        gcongr
        · exact sphere_H1 0
        · exact T_H1
        · exact sphere_H1 40
    _ = ENNReal.ofReal (4 * π + 38) := by
        rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

lemma K_conn : IsConnected K := by
  have hrank : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h1 : IsConnected S1 := isConnected_sphere hrank _ zero_le_one
  have h2 : IsConnected S2 := isConnected_sphere hrank _ zero_le_one
  have hc : Continuous fun t : ℝ => pt t 0 := by
    have h : (fun t : ℝ => pt t 0) = fun t => t • pt 1 0 := by
      funext t
      rw [pt_decomp]
      simp
    rw [h]
    fun_prop
  have hT : IsConnected T := (isConnected_Icc (by norm_num : (1 : ℝ) ≤ 39)).image _ hc.continuousOn
  have hp : pt 1 0 ∈ S1 := by
    rw [S1, mem_sphere]
    apply (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1
    rw [dist_sq]
    simp
  have hq : pt 39 0 ∈ S2 := by
    rw [S2, mem_sphere]
    apply (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1
    rw [dist_sq]
    norm_num
  have hpT : pt 1 0 ∈ T := ⟨1, by norm_num, rfl⟩
  have hqT : pt 39 0 ∈ T := ⟨39, by norm_num, rfl⟩
  exact IsConnected.union ⟨pt 39 0, Or.inr hqT, hq⟩ (IsConnected.union ⟨pt 1 0, hp, hpT⟩ h1 hT) h2

/-- Every point of `K` lies in the box `[-1, 41] × [-1, 1]`. -/
lemma K_bound {z : E2} (hz : z ∈ K) : |z 1| ≤ 1 ∧ -1 ≤ z 0 ∧ z 0 ≤ 41 := by
  rcases hz with (hz | hz) | hz
  · have h := dist_sq z (pt 0 0)
    rw [mem_sphere.mp hz] at h
    simp at h
    refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (z 0)], by nlinarith [sq_nonneg (z 0)]⟩,
      by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 1)]⟩
  · obtain ⟨t, ht, rfl⟩ := hz
    simp only [pt_apply_zero, pt_apply_one, abs_zero]
    exact ⟨zero_le_one, by linarith [ht.1], by linarith [ht.2]⟩
  · have h := dist_sq z (pt 40 0)
    rw [mem_sphere.mp hz] at h
    simp at h
    refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (z 0 - 40)], by nlinarith [sq_nonneg (z 0 - 40)]⟩,
      by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 1)]⟩

/-- A point off `K` inside a sphere contained in `K` is enclosed by `K`. -/
lemma mem_inside_of_sphere {L : Set E2} {c x : E2} {r : ℝ} (hS : sphere c r ⊆ L)
    (hx : x ∈ ball c r) (hxL : x ∉ L) : x ∈ inside L := by
  refine ⟨hxL, ?_⟩
  have hsub : connectedComponentIn Lᶜ x ⊆ ball c r := by
    have hvo : IsOpen (closedBall c r)ᶜ := isClosed_closedBall.isOpen_compl
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      hvo ?_ ?_ ?_
    · exact Set.disjoint_compl_right_iff_subset.mpr ball_subset_closedBall
    · intro y hy
      have hyL : y ∉ L := connectedComponentIn_subset _ _ hy
      by_cases h : dist y c < r
      · exact Or.inl h
      · refine Or.inr fun hcl => hyL (hS ?_)
        exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hcl) (not_lt.mp h))
    · exact ⟨x, mem_connectedComponentIn hxL, hx⟩
  exact isBounded_ball.subset hsub

/-- A point of an unbounded preconnected set off `L` is not enclosed by `L`. -/
lemma not_mem_inside_of {L H : Set E2} {x : E2} (hH : IsPreconnected H) (hHL : H ⊆ Lᶜ)
    (hx : x ∈ H) (hunb : ¬ Bornology.IsBounded H) : x ∉ inside L := by
  rintro ⟨hxL, hb⟩
  exact hunb (hb.subset (hH.subset_connectedComponentIn hx hHL))

lemma center_mem_inside (c : ℝ) (hc : c = 0 ∨ c = 40) : pt c 0 ∈ inside K := by
  have hS : sphere (pt c 0) 1 ⊆ K := by
    rcases hc with rfl | rfl
    · intro z hz; exact Or.inl (Or.inl hz)
    · intro z hz; exact Or.inr hz
  refine mem_inside_of_sphere hS (mem_ball_self one_pos) ?_
  rintro ((h | h) | h)
  · rw [S1, mem_sphere] at h
    have h2 := dist_sq (pt c 0) (pt 0 0)
    rw [h] at h2
    simp at h2
    rcases hc with rfl | rfl <;> norm_num at h2
  · obtain ⟨t, ht, he⟩ := h
    have := congrArg (fun z : E2 => z 0) he
    simp at this
    rcases hc with rfl | rfl <;> linarith [ht.1, ht.2]
  · rw [S2, mem_sphere] at h
    have h2 := dist_sq (pt c 0) (pt 40 0)
    rw [h] at h2
    simp at h2
    rcases hc with rfl | rfl <;> norm_num at h2

lemma isPreconnected_gt (i : Fin 2) (a : ℝ) : IsPreconnected {z : E2 | a < z i} := by
  apply Convex.isPreconnected
  exact convex_halfSpace_gt ⟨fun x y => by simp, fun r x => by simp⟩ a

lemma isPreconnected_lt (i : Fin 2) (a : ℝ) : IsPreconnected {z : E2 | z i < a} := by
  apply Convex.isPreconnected
  exact convex_halfSpace_lt ⟨fun x y => by simp, fun r x => by simp⟩ a

lemma not_bounded_gt (i : Fin 2) (a : ℝ) : ¬ Bornology.IsBounded {z : E2 | a < z i} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set t := max a R + 1 with ht
  have hta : a < t := by linarith [le_max_left a R]
  have htR : R < t := by linarith [le_max_right a R]
  fin_cases i
  · have h1 := hR (pt t 0) (by simpa using hta)
    have hn := norm_sq_eq (pt t 0)
    have h0 := norm_nonneg (pt t 0)
    simp only [pt_apply_zero, pt_apply_one] at hn
    nlinarith
  · have h1 := hR (pt 0 t) (by simpa using hta)
    have hn := norm_sq_eq (pt 0 t)
    have h0 := norm_nonneg (pt 0 t)
    simp only [pt_apply_zero, pt_apply_one] at hn
    nlinarith

lemma not_bounded_lt (i : Fin 2) (a : ℝ) : ¬ Bornology.IsBounded {z : E2 | z i < a} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set t := min a (-R) - 1 with ht
  have hta : t < a := by linarith [min_le_left a (-R)]
  have htR : t < -R := by linarith [min_le_right a (-R)]
  fin_cases i
  · have h1 := hR (pt t 0) (by simpa using hta)
    have hn := norm_sq_eq (pt t 0)
    have h0 := norm_nonneg (pt t 0)
    simp only [pt_apply_zero, pt_apply_one] at hn
    nlinarith
  · have h1 := hR (pt 0 t) (by simpa using hta)
    have hn := norm_sq_eq (pt 0 t)
    have h0 := norm_nonneg (pt 0 t)
    simp only [pt_apply_zero, pt_apply_one] at hn
    nlinarith

lemma inside_K_bound {x : E2} (hx : x ∈ inside K) : |x 1| ≤ 1 ∧ -1 ≤ x 0 ∧ x 0 ≤ 41 := by
  have key : ∀ (H : Set E2), IsPreconnected H → ¬ Bornology.IsBounded H → x ∈ H →
      (∀ z ∈ H, ¬ (|z 1| ≤ 1 ∧ -1 ≤ z 0 ∧ z 0 ≤ 41)) → False := by
    intro H hH hunb hxH hHK
    exact not_mem_inside_of hH (fun z hz hzK => hHK z hz (K_bound hzK)) hxH hunb hx
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hcon <;> push Not at hcon
  · exact key _ (isPreconnected_lt 1 (-1)) (not_bounded_lt 1 (-1)) hcon
      (fun z hz h => by rw [abs_le] at h; simp at hz; linarith [h.1.1])
  · exact key _ (isPreconnected_gt 1 1) (not_bounded_gt 1 1) hcon
      (fun z hz h => by rw [abs_le] at h; simp at hz; linarith [h.1.2])
  · exact key _ (isPreconnected_lt 0 (-1)) (not_bounded_lt 0 (-1)) hcon
      (fun z hz h => by simp at hz; linarith [h.2.1])
  · exact key _ (isPreconnected_gt 0 41) (not_bounded_gt 0 41) hcon
      (fun z hz h => by simp at hz; linarith [h.2.2])

lemma inRadius_le : inRadius (inside K) ≤ 1 := by
  unfold inRadius
  refine csSup_le ⟨0, pt 0 0, by simp⟩ ?_
  rintro r ⟨c, hc⟩
  by_contra hr
  push Not at hr
  set s := (1 + r) / 2 with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hsr : s < r := by rw [hs]; linarith
  by_cases h1 : 0 ≤ c 1
  · have hq : pt (c 0) (c 1 + s) ∈ ball c r := by
      rw [mem_ball]
      have h := dist_sq (pt (c 0) (c 1 + s)) c
      simp at h
      have h0 := dist_nonneg (x := pt (c 0) (c 1 + s)) (y := c)
      nlinarith
    have := (inside_K_bound (hc hq)).1
    rw [abs_le] at this
    simp at this
    linarith [this.2]
  · have hq : pt (c 0) (c 1 - s) ∈ ball c r := by
      rw [mem_ball]
      have h := dist_sq (pt (c 0) (c 1 - s)) c
      simp at h
      have h0 := dist_nonneg (x := pt (c 0) (c 1 - s)) (y := c)
      nlinarith
    have := (inside_K_bound (hc hq)).1
    rw [abs_le] at this
    simp at this
    push Not at h1
    linarith [this.1]

lemma outRadius_ge : 20 ≤ outRadius (inside K) := by
  unfold outRadius
  apply le_csInf
  · refine ⟨22, pt 20 0, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := inside_K_bound hx
    rw [mem_closedBall]
    have h := dist_sq x (pt 20 0)
    simp at h
    rw [abs_le] at h1
    have h0 := dist_nonneg (x := x) (y := pt 20 0)
    nlinarith
  · rintro R ⟨c, hc⟩
    have d1 := mem_closedBall.mp (hc (center_mem_inside 0 (Or.inl rfl)))
    have d2 := mem_closedBall.mp (hc (center_mem_inside 40 (Or.inr rfl)))
    have htri := dist_triangle (pt 0 0) c (pt 40 0)
    have e2 := dist_comm c (pt 40 0)
    have hd : dist (pt 0 0) (pt 40 0) = 40 := by
      apply (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1
      rw [dist_sq]
      norm_num
    linarith

theorem disproof_main : ¬ (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsConnected K → μH[1] K < ⊤ →
      (inside K).Nonempty →
      π ^ 2 * (outRadius (inside K) - inRadius (inside K)) ^ 2 ≤
        (μH[1] K).toReal ^ 2 - 4 * π * (volume (inside K)).toReal) := by
  intro h
  have hfin : μH[1] K < ⊤ := lt_of_le_of_lt K_H1 ENNReal.ofReal_lt_top
  have hmain := h K K_conn hfin ⟨pt 0 0, center_mem_inside 0 (Or.inl rfl)⟩
  have hL0 : 0 ≤ (μH[1] K).toReal := ENNReal.toReal_nonneg
  have hL : (μH[1] K).toReal ≤ 4 * π + 38 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) K_H1
  have hA : 0 ≤ (volume (inside K)).toReal := ENNReal.toReal_nonneg
  have hR : 19 ≤ outRadius (inside K) - inRadius (inside K) := by
    linarith [outRadius_ge, inRadius_le]
  have hpi := Real.pi_gt_three
  have hR2 : 361 ≤ (outRadius (inside K) - inRadius (inside K)) ^ 2 := by nlinarith
  have hL2 : (μH[1] K).toReal ^ 2 ≤ (4 * π + 38) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hpos : 0 < (15 * π - 38) * (23 * π + 38) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hR2 (sq_nonneg π), mul_nonneg Real.pi_pos.le hA]

end Sol100941

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100941.main) := by
  intro h
  exact Sol100941.disproof_main h
