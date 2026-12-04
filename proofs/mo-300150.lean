import OMAStatements.S_mo_300150

namespace OMA.S_mo_300150

/-- Shift identity for the difference of squared distances to two sites. -/
lemma mo300150_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b y v : E) :
    ‖(y + v) - b‖ ^ 2 - ‖(y + v) - a‖ ^ 2
      = (‖y - b‖ ^ 2 - ‖y - a‖ ^ 2) - 2 * inner ℝ (b - a) v := by
  have h1 : (y + v) - b = (y - b) + v := by abel
  have h2 : (y + v) - a = (y - a) + v := by abel
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
  simp only [inner_sub_left]
  ring

/-- The signed distance to the bisector moves by the projection of the shift. -/
lemma mo300150_F_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b y v : E) (hab : b - a ≠ 0) :
    (‖(y + v) - b‖ ^ 2 - ‖(y + v) - a‖ ^ 2) / (2 * ‖b - a‖)
      = (‖y - b‖ ^ 2 - ‖y - a‖ ^ 2) / (2 * ‖b - a‖) - inner ℝ (b - a) v / ‖b - a‖ := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 hab
  rw [mo300150_shift]
  field_simp

/-- Moving by `v` lowers the signed distance by at most `‖v‖` (Cauchy-Schwarz). -/
lemma mo300150_F_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b y v : E) (hab : b - a ≠ 0) :
    (‖y - b‖ ^ 2 - ‖y - a‖ ^ 2) / (2 * ‖b - a‖) - ‖v‖
      ≤ (‖(y + v) - b‖ ^ 2 - ‖(y + v) - a‖ ^ 2) / (2 * ‖b - a‖) := by
  rw [mo300150_F_shift a b y v hab]
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 hab
  have h1 : inner ℝ (b - a) v ≤ ‖b - a‖ * ‖v‖ := real_inner_le_norm _ _
  have h2 : inner ℝ (b - a) v / ‖b - a‖ ≤ ‖v‖ := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- Moving along `b - a` by `s` lowers the signed distance by exactly `s * ‖b - a‖`. -/
lemma mo300150_F_along {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b y : E) (s : ℝ) (hab : b - a ≠ 0) :
    (‖(y + s • (b - a)) - b‖ ^ 2 - ‖(y + s • (b - a)) - a‖ ^ 2) / (2 * ‖b - a‖)
      = (‖y - b‖ ^ 2 - ‖y - a‖ ^ 2) / (2 * ‖b - a‖) - s * ‖b - a‖ := by
  rw [mo300150_F_shift a b y _ hab, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 hab
  field_simp

/-- Membership in the cell, as nonnegativity of all signed distances. -/
lemma mo300150_mem_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → E) (i : ι)
    (hsep : ∀ j, j ≠ i → p j ≠ p i) (y : E) :
    y ∈ voronoiCell p i ↔
      ∀ j ∈ Finset.univ.erase i, 0 ≤ (‖y - p j‖ ^ 2 - ‖y - p i‖ ^ 2) / (2 * ‖p j - p i‖) := by
  constructor
  · intro h j _
    have h' : ∀ k, dist y (p i) ≤ dist y (p k) := h
    have hj : dist y (p i) ≤ dist y (p j) := h' j
    rw [dist_eq_norm, dist_eq_norm] at hj
    have h2 : ‖y - p i‖ ^ 2 ≤ ‖y - p j‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hj 2
    exact div_nonneg (by linarith) (by positivity)
  · intro h
    show ∀ k, dist y (p i) ≤ dist y (p k)
    intro j
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hji : j = i
    · rw [hji]
    · have hpos : 0 < 2 * ‖p j - p i‖ := by
        have : 0 < ‖p j - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hsep j hji))
        linarith
      have h1 := h j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      rw [le_div_iff₀ hpos, zero_mul] at h1
      have h2 : ‖y - p i‖ ^ 2 ≤ ‖y - p j‖ ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

end OMA.S_mo_300150

open OMA.S_mo_300150 in
theorem OMA.solution : type_of% @OMA.S_mo_300150.main := by
  intro E _ _ ι _ _ p i x hsep hx hne
  have hmem := mo300150_mem_iff p i hsep
  have hd : ∀ k ∈ Finset.univ.erase i, p k - p i ≠ 0 := fun k hk =>
    sub_ne_zero.2 (hsep k (Finset.ne_of_mem_erase hk))
  obtain ⟨j, hj, hrj⟩ := Finset.exists_mem_eq_inf' hne
    (fun j => (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖))
  set r := Finset.inf' (Finset.univ.erase i) hne
    (fun j => (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖)) with hr
  have hr_le : ∀ k ∈ Finset.univ.erase i,
      r ≤ (‖x - p k‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p k - p i‖) := fun k hk =>
    Finset.inf'_le _ hk
  have hr_nonneg : 0 ≤ r := (Finset.le_inf'_iff _ _).2 (fun k hk => (hmem x).1 hx k hk)
  have hd0 : p j - p i ≠ 0 := hd j hj
  have hnd : 0 < ‖p j - p i‖ := norm_pos_iff.2 hd0
  -- the foot of the perpendicular on the nearest bisector
  have hv : ‖(r / ‖p j - p i‖) • (p j - p i)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_nonneg hnd.le),
      div_mul_cancel₀ _ hnd.ne']
  have hy_mem : x + (r / ‖p j - p i‖) • (p j - p i) ∈ voronoiCell p i := by
    rw [hmem]
    intro k hk
    have h1 := mo300150_F_lower (p i) (p k) x ((r / ‖p j - p i‖) • (p j - p i)) (hd k hk)
    have h3 := hr_le k hk
    linarith
  have hFy : (‖(x + (r / ‖p j - p i‖) • (p j - p i)) - p j‖ ^ 2
      - ‖(x + (r / ‖p j - p i‖) • (p j - p i)) - p i‖ ^ 2) / (2 * ‖p j - p i‖) = 0 := by
    rw [mo300150_F_along (p i) (p j) x _ hd0, div_mul_cancel₀ _ hnd.ne', ← hrj]
    ring
  have hy_not_int : x + (r / ‖p j - p i‖) • (p j - p i) ∉ interior (voronoiCell p i) := by
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    have hs : 0 < ε / (2 * ‖p j - p i‖) := by positivity
    have hz : (x + (r / ‖p j - p i‖) • (p j - p i)) + (ε / (2 * ‖p j - p i‖)) • (p j - p i)
        ∈ voronoiCell p i := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, div_mul_eq_mul_div, mul_div_mul_right _ _ hnd.ne']
      linarith
    rw [hmem] at hz
    have h1 := hz j hj
    rw [mo300150_F_along (p i) (p j) _ _ hd0, hFy] at h1
    have h2 : 0 < ε / (2 * ‖p j - p i‖) * ‖p j - p i‖ := mul_pos hs hnd
    linarith
  have hy_front : x + (r / ‖p j - p i‖) • (p j - p i) ∈ frontier (voronoiCell p i) :=
    ⟨subset_closure hy_mem, hy_not_int⟩
  apply le_antisymm
  · -- upper bound: the foot is a frontier point at distance r
    have h1 := Metric.infDist_le_dist_of_mem (x := x) hy_front
    have h2 : dist x (x + (r / ‖p j - p i‖) • (p j - p i)) = r := by
      rw [dist_eq_norm]
      have : x - (x + (r / ‖p j - p i‖) • (p j - p i)) = -((r / ‖p j - p i‖) • (p j - p i)) := by
        abel
      rw [this, norm_neg, hv]
    linarith
  · -- lower bound: the open ball of radius r lies in the interior
    have hsub : Metric.ball x r ⊆ voronoiCell p i := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [hmem]
      intro k hk
      have h1 := mo300150_F_lower (p i) (p k) x (w - x) (hd k hk)
      have hw' : x + (w - x) = w := by abel
      rw [hw'] at h1
      have h3 := hr_le k hk
      linarith
    have hint : Metric.ball x r ⊆ interior (voronoiCell p i) :=
      interior_maximal hsub Metric.isOpen_ball
    refine (Metric.le_infDist ⟨_, hy_front⟩).2 (fun z hz => ?_)
    by_contra hlt0
    have hlt : dist x z < r := not_le.mp hlt0
    have hzb : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_comm]
      exact hlt
    exact hz.2 (hint hzb)
