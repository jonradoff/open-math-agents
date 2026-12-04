import OMAStatements.S_mo_363924

namespace OMA.S_mo_363924_pf

open Set Filter Topology OMA.S_mo_363924

lemma hd_neg (k : ℕ) (c x : ℝ) (h : x + c < 0) :
    HasDerivAt (fun z : ℝ => max 0 (z + c) ^ (k + 2)) (((k : ℝ) + 2) * max 0 (x + c) ^ (k + 1)) x := by
  have hm : max 0 (x + c) = 0 := max_eq_left h.le
  rw [hm, zero_pow (Nat.succ_ne_zero k), mul_zero]
  apply (hasDerivAt_const (x := x) (c := (0:ℝ))).congr_of_eventuallyEq
  have hI : Iio (-c) ∈ 𝓝 x := Iio_mem_nhds (by linarith)
  filter_upwards [hI] with z hz
  have hz' : z + c < 0 := by simp only [mem_Iio] at hz; linarith
  simp [max_eq_left hz'.le]

lemma hd_pos (k : ℕ) (c x : ℝ) (h : 0 < x + c) :
    HasDerivAt (fun z : ℝ => max 0 (z + c) ^ (k + 2)) (((k : ℝ) + 2) * max 0 (x + c) ^ (k + 1)) x := by
  have h1 : HasDerivAt (fun z : ℝ => (z + c) ^ (k + 2)) (((k : ℝ) + 2) * (x + c) ^ (k + 1)) x := by
    have := ((hasDerivAt_id' x).add_const c).pow (k + 2)
    refine this.congr_deriv ?_
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk]
    push_cast
    ring
  have h2 : (fun z : ℝ => max 0 (z + c) ^ (k + 2)) =ᶠ[𝓝 x] (fun z : ℝ => (z + c) ^ (k + 2)) := by
    have hI : Ioi (-c) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
    filter_upwards [hI] with z hz
    have hz' : 0 < z + c := by simp only [mem_Ioi] at hz; linarith
    rw [max_eq_right hz'.le]
  rw [max_eq_right h.le]
  exact h1.congr_of_eventuallyEq h2

lemma hd_zero (k : ℕ) (c x : ℝ) (h : x + c = 0) :
    HasDerivAt (fun z : ℝ => max 0 (z + c) ^ (k + 2)) (((k : ℝ) + 2) * max 0 (x + c) ^ (k + 1)) x := by
  have hm : max 0 (x + c) = 0 := by rw [h]; simp
  rw [hm, zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  apply HasDerivWithinAt.union
  · have h0 : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Iic x) x := hasDerivWithinAt_const x (Iic x) (0:ℝ)
    refine h0.congr_of_mem (fun z hz => ?_) (mem_Iic.2 le_rfl)
    have hz' : z + c ≤ 0 := by simp only [mem_Iic] at hz; linarith
    simp [max_eq_left hz']
  · have h1 : HasDerivAt (fun z : ℝ => (z + c) ^ (k + 2)) (((k : ℝ) + 2) * (x + c) ^ (k + 1)) x := by
      have := ((hasDerivAt_id' x).add_const c).pow (k + 2)
      refine this.congr_deriv ?_
      have hk : k + 2 - 1 = k + 1 := by omega
      rw [hk]
      push_cast
      ring
    rw [h, zero_pow (Nat.succ_ne_zero k), mul_zero] at h1
    refine h1.hasDerivWithinAt.congr_of_mem (fun z hz => ?_) (mem_Ici.2 le_rfl)
    have hz' : 0 ≤ z + c := by simp only [mem_Ici] at hz; linarith
    simp [max_eq_right hz']

lemma hd (k : ℕ) (c x : ℝ) :
    HasDerivAt (fun z : ℝ => max 0 (z + c) ^ (k + 2)) (((k : ℝ) + 2) * max 0 (x + c) ^ (k + 1)) x := by
  rcases lt_trichotomy (x + c) 0 with h | h | h
  · exact hd_neg k c x h
  · exact hd_zero k c x h
  · exact hd_pos k c x h

lemma du (ε x : ℝ) : HasDerivAt (u ε (1 / 4)) (max 0 (x + 1 / 4) ^ 2 / 4) x := by
  have h := ((hd 1 (1 / 4) x).div_const 12).const_add ε
  have e1 : u ε (1 / 4) = fun z : ℝ => ε + max 0 (z + 1 / 4) ^ (1 + 2) / 12 := by
    funext z; simp [u]
  rw [e1]
  refine h.congr_deriv ?_
  push_cast
  ring

lemma ddu (x : ℝ) : HasDerivAt (fun z : ℝ => max 0 (z + 1 / 4) ^ 2 / 4) (max 0 (x + 1 / 4) / 2) x := by
  have h := (hd 0 (1 / 4) x).div_const 4
  refine h.congr_deriv ?_
  push_cast
  ring

lemma deriv_u (ε : ℝ) : deriv (u ε (1 / 4)) = fun x => max 0 (x + 1 / 4) ^ 2 / 4 := by
  funext x; exact (du ε x).deriv

lemma deriv2_u (ε : ℝ) : deriv (deriv (u ε (1 / 4))) = fun x => max 0 (x + 1 / 4) / 2 := by
  rw [deriv_u]; funext x; exact (ddu x).deriv

lemma cd (ε : ℝ) : ContDiff ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) (u ε (1 / 4)) := by
  have e : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  rw [e, contDiff_succ_iff_deriv]
  refine ⟨fun x => (du ε x).differentiableAt, by simp, ?_⟩
  rw [deriv_u]
  have e1 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  rw [e1, contDiff_succ_iff_deriv]
  refine ⟨fun x => (ddu x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x : ℝ => max 0 (x + 1 / 4) ^ 2 / 4) = fun x => max 0 (x + 1 / 4) / 2 from
    funext fun x => (ddu x).deriv]
  rw [contDiff_zero]
  exact (continuous_const.max (continuous_id.add continuous_const)).div_const 2

end OMA.S_mo_363924_pf

open OMA.S_mo_363924 OMA.S_mo_363924_pf in
theorem OMA.solution : type_of% @OMA.S_mo_363924.main := by
  refine ⟨⟨1, 1, one_pos, le_rfl, fun M p x N _ => ?_⟩, fun K hK => ?_⟩
  · simp only [F]; constructor <;> linarith
  · have hK1 : 0 < K + 1 := by linarith
    have hε : 0 < 9 / (256 * (K + 1)) := by positivity
    refine ⟨9 / (256 * (K + 1)), hε, cd _, fun x _ => ?_, fun x => ?_, ?_⟩
    · simp only [u]
      have := le_max_left (0:ℝ) (x + 1 / 4)
      positivity
    · rw [deriv2_u, deriv_u]
      simp only [F]
      have hm : 0 ≤ max 0 (x + 1 / 4) := le_max_left _ _
      rw [abs_of_nonneg (by positivity),
        show max 0 (x + 1 / 4) ^ 2 / 4 = (max 0 (x + 1 / 4) / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
    · have h1 : max (0:ℝ) (1 / 2 + 1 / 4) = 3 / 4 := by rw [max_eq_right (by norm_num)]; norm_num
      have h2 : max (0:ℝ) (-1 / 2 + 1 / 4) = 0 := by rw [max_eq_left (by norm_num)]
      simp only [u, h1, h2]
      rw [lt_div_iff₀ (by positivity)]
      field_simp
      nlinarith
