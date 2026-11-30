import OMAStatements.S_mo_326903

namespace Sol326903

open OMA.S_mo_326903

/-- Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Number of subsets of `Fin n` of size less than `r` (a Hamming ball of radius `r - 1`). -/
def ballCard (n r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card < r)).card

/-! W2: Rankin's bound for `d > √2` -/

namespace W2

lemma inner_le {d : ℝ} {n : ℕ} {S : Finset (E n)} (hS : IsSphericalPacking n d S) (hd0 : 0 ≤ d)
    {x y : E n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : inner ℝ x y ≤ 1 - d ^ 2 / 2 := by
  have h1 := hS.1 x hx
  have h2 := hS.1 y hy
  have h3 := hS.2 x hx y hy hxy
  have h4 : d ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hd0 h3 2
  rw [norm_sub_sq_real, h1, h2] at h4
  linarith

lemma key {d : ℝ} {n : ℕ} {S : Finset (E n)} (hS : IsSphericalPacking n d S) (hd0 : 0 ≤ d) :
    0 ≤ (S.card : ℝ) * (1 + ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2)) := by
  have h0 : 0 ≤ ‖∑ x ∈ S, x‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
  have hrow : ∀ x ∈ S, inner ℝ x (∑ y ∈ S, y) ≤ 1 + ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2) := by
    intro x hx
    rw [inner_sum, ← Finset.add_sum_erase S _ hx]
    have hxx : inner ℝ x x = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hS.1 x hx]
      norm_num
    have hle : ∑ y ∈ S.erase x, inner ℝ x y ≤ ∑ y ∈ S.erase x, (1 - d ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro y hy
      exact inner_le hS hd0 hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul] at hle
    have hc : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩)]
      simp
    rw [hc] at hle
    linarith
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

end W2

lemma rankin {d : ℝ} (hd : Real.sqrt 2 < d) {n : ℕ} {S : Finset (E n)}
    (hS : IsSphericalPacking n d S) : S.card ≤ ⌊d ^ 2 / (d ^ 2 - 2)⌋₊ := by
  have hd0 : 0 ≤ d := le_trans (Real.sqrt_nonneg 2) hd.le
  have hd2 : 2 < d ^ 2 := Real.lt_sq_of_sqrt_lt hd
  have hk := W2.key hS hd0
  apply Nat.le_floor
  rw [le_div_iff₀ (by linarith)]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [h]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hN : (0 : ℝ) < S.card := by exact_mod_cast h
    have h1 : 0 ≤ 1 + ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2) := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith

/-! W4: binary codes on the sphere -/

namespace W4

/-- The `±1/√n` vector of a subset of `Fin n`. -/
noncomputable def vec (n : ℕ) (S : Finset (Fin n)) : E n :=
  WithLp.toLp 2 (fun j => if j ∈ S then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹)

lemma vec_apply (n : ℕ) (S : Finset (Fin n)) (j : Fin n) :
    vec n S j = if j ∈ S then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹ := rfl

lemma sq_inv_sqrt (n : ℕ) : ((Real.sqrt n)⁻¹) ^ 2 = 1 / (n : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]

lemma norm_vec {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) : ‖vec n S‖ = 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ j, (vec n S j) ^ 2 = 1 / (n : ℝ) := by
    intro j
    rw [vec_apply]
    split_ifs
    · exact sq_inv_sqrt n
    · rw [neg_sq]
      exact sq_inv_sqrt n
  have h : ‖vec n S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl (fun j _ => hpt j),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

lemma dist_vec_sq {n : ℕ} (S T : Finset (Fin n)) :
    dist (vec n S) (vec n T) ^ 2 = 4 * ((symmDiff S T).card : ℝ) / n := by
  have h2 := sq_inv_sqrt n
  have hpt : ∀ j, dist (vec n S j) (vec n T j) ^ 2 =
      (4 / (n : ℝ)) * (if j ∈ symmDiff S T then 1 else 0) := by
    intro j
    rw [Real.dist_eq, sq_abs, vec_apply, vec_apply]
    by_cases hS : j ∈ S
    · by_cases hT : j ∈ T
      · have hm : j ∉ symmDiff S T := by simp [Finset.mem_symmDiff, hS, hT]
        rw [if_pos hS, if_pos hT, if_neg hm]
        ring
      · have hm : j ∈ symmDiff S T := by simp [Finset.mem_symmDiff, hS, hT]
        rw [if_pos hS, if_neg hT, if_pos hm]
        linear_combination 4 * h2
    · by_cases hT : j ∈ T
      · have hm : j ∈ symmDiff S T := by simp [Finset.mem_symmDiff, hS, hT]
        rw [if_neg hS, if_pos hT, if_pos hm]
        linear_combination 4 * h2
      · have hm : j ∉ symmDiff S T := by simp [Finset.mem_symmDiff, hS, hT]
        rw [if_neg hS, if_neg hT, if_neg hm]
        ring
  rw [EuclideanSpace.dist_sq_eq, Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_univ_mem]
  ring

lemma le_dist {d : ℝ} {n r : ℕ} (hn : 1 ≤ n) (hr : d ^ 2 * n ≤ 4 * r) {S T : Finset (Fin n)}
    (h : r ≤ (symmDiff S T).card) : d ≤ dist (vec n S) (vec n T) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (r : ℝ) ≤ (symmDiff S T).card := by exact_mod_cast h
  have h1 : d ^ 2 ≤ dist (vec n S) (vec n T) ^ 2 := by
    rw [dist_vec_sq, le_div_iff₀ hnpos]
    linarith
  exact (abs_le_of_sq_le_sq' h1 dist_nonneg).2

lemma vec_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (vec n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (Real.sqrt n)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hnpos)
  intro S T h
  ext j
  have hj : vec n S j = vec n T j := by rw [h]
  rw [vec_apply, vec_apply] at hj
  constructor
  · intro hS
    by_contra hT
    rw [if_pos hS, if_neg hT] at hj
    linarith
  · intro hT
    by_contra hS
    rw [if_neg hS, if_pos hT] at hj
    linarith

end W4

lemma binary_embed {d : ℝ} {n r : ℕ} (hn : 1 ≤ n) (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → r ≤ (symmDiff S T).card) (hr : d ^ 2 * n ≤ 4 * r) :
    ∃ C : Finset (E n), IsSphericalPacking n d C ∧ C.card = F.card := by
  classical
  refine ⟨F.image (W4.vec n), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hx
    exact W4.norm_vec hn S
  · intro x hx y hy hxy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
    have hST : S ≠ T := fun h => hxy (h ▸ rfl)
    rw [← dist_eq_norm]
    exact W4.le_dist hn hr (hF S hS T hT hST)
  · exact Finset.card_image_of_injective F (W4.vec_injective hn)

/-! W5: the Gilbert–Varshamov greedy bound -/

namespace W5

lemma ball_card (n r : ℕ) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => (symmDiff X S).card < r)).card
      = ballCard n r := by
  unfold ballCard
  refine Finset.card_bij' (fun X _ => symmDiff X S) (fun U _ => symmDiff U S) ?_ ?_ ?_ ?_
  · intro X hX
    rw [Finset.mem_filter] at hX ⊢
    exact ⟨Finset.mem_univ _, hX.2⟩
  · intro U hU
    rw [Finset.mem_filter] at hU ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [symmDiff_symmDiff_cancel_right]
    exact hU.2
  · intro X _
    exact symmDiff_symmDiff_cancel_right S X
  · intro U _
    exact symmDiff_symmDiff_cancel_right S U

end W5

lemma gv (n : ℕ) {r : ℕ} (hr : 1 ≤ r) : ∃ F : Finset (Finset (Fin n)),
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → r ≤ (symmDiff S T).card) ∧ 2 ^ n ≤ F.card * ballCard n r := by
  classical
  let good : Finset (Finset (Fin n)) → Prop :=
    fun F => ∀ S ∈ F, ∀ T ∈ F, S ≠ T → r ≤ (symmDiff S T).card
  let G := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter good
  have hG : G.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro S hS
    exact absurd hS (Finset.notMem_empty S)
  obtain ⟨F, hFG, hmax⟩ := Finset.exists_max_image G Finset.card hG
  have hgood : good F := (Finset.mem_filter.mp hFG).2
  refine ⟨F, hgood, ?_⟩
  have cover : ∀ X : Finset (Fin n), ∃ S ∈ F, (symmDiff X S).card < r := by
    intro X
    by_cases hX : X ∈ F
    · refine ⟨X, hX, ?_⟩
      rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
      omega
    · by_contra hcon
      push Not at hcon
      have hins : insert X F ∈ G := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro S hS T hT hST
        rw [Finset.mem_insert] at hS hT
        rcases hS with hS | hS
        · rcases hT with hT | hT
          · exact absurd (hS.trans hT.symm) hST
          · rw [hS]
            exact hcon T hT
        · rcases hT with hT | hT
          · rw [hT, symmDiff_comm]
            exact hcon S hS
          · exact hgood S hS T hT hST
      have hle := hmax _ hins
      rw [Finset.card_insert_of_notMem hX] at hle
      omega
  have hsub : (Finset.univ : Finset (Finset (Fin n))) ⊆
      F.biUnion (fun S => (Finset.univ : Finset (Finset (Fin n))).filter
        (fun X => (symmDiff X S).card < r)) := by
    intro X _
    obtain ⟨S, hS, hXS⟩ := cover X
    rw [Finset.mem_biUnion]
    exact ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXS⟩⟩
  have h1 : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  calc 2 ^ n = (Finset.univ : Finset (Finset (Fin n))).card := h1.symm
    _ ≤ (F.biUnion (fun S => (Finset.univ : Finset (Finset (Fin n))).filter
          (fun X => (symmDiff X S).card < r))).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ F, ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun X => (symmDiff X S).card < r)).card := Finset.card_biUnion_le
    _ = ∑ S ∈ F, ballCard n r := by
        refine Finset.sum_congr rfl ?_
        intro S _
        exact W5.ball_card n r S
    _ = F.card * ballCard n r := by
        rw [Finset.sum_const, smul_eq_mul]

/-! W6: the binomial tail and the choice of `t` -/

namespace W6

lemma sum_univ_pow_card (n : ℕ) (t : ℝ) :
    ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))), t ^ U.card = (1 + t) ^ n := by
  have h := Finset.sum_pow_mul_eq_add_pow t (1 : ℝ) (Finset.univ : Finset (Fin n))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  simp only [one_pow, mul_one] at h
  rw [h, add_comm]

end W6

lemma ballCard_le (n r : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (ballCard n r : ℝ) * t ^ (r - 1) ≤ (1 + t) ^ n := by
  calc (ballCard n r : ℝ) * t ^ (r - 1)
      = ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card < r),
          t ^ (r - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card < r),
          t ^ U.card := by
        apply Finset.sum_le_sum
        intro U hU
        have hc : U.card < r := (Finset.mem_filter.mp hU).2
        exact pow_le_pow_of_le_one ht0.le ht1 (by omega)
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))), t ^ U.card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro U _ _
        positivity
    _ = (1 + t) ^ n := W6.sum_univ_pow_card n t

lemma exists_t {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1 / 2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 1 < 2 * t ^ ρ / (1 + t) := by
  have ht0 : 0 < (1 + 2 * ρ) / 2 := by linarith
  have ht1 : (1 + 2 * ρ) / 2 < 1 := by linarith
  refine ⟨(1 + 2 * ρ) / 2, ht0, ht1.le, ?_⟩
  set t : ℝ := (1 + 2 * ρ) / 2 with ht
  have hs : -1 ≤ 1 / t - 1 := by
    have : 0 < 1 / t := by positivity
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs h0 (by linarith : ρ ≤ 1)
  rw [add_sub_cancel] at hb
  have hpos : 0 < t ^ ρ := Real.rpow_pos_of_pos ht0 ρ
  have hinv : (1 / t) ^ ρ = (t ^ ρ)⁻¹ := by
    rw [one_div, Real.inv_rpow ht0.le]
  rw [hinv] at hb
  have h2 : t ≤ t ^ ρ * (t + ρ * (1 - t)) := by
    have hm := mul_le_mul_of_nonneg_left hb (le_of_lt (mul_pos ht0 hpos))
    have e1 : t * t ^ ρ * (t ^ ρ)⁻¹ = t := by
      field_simp
    have e2 : t * t ^ ρ * (1 + ρ * (1 / t - 1)) = t ^ ρ * (t + ρ * (1 - t)) := by
      field_simp
    linarith
  have hq : 0 < t + ρ * (1 - t) := by nlinarith
  have h3 : (1 + t) * (t + ρ * (1 - t)) < 2 * t := by
    rw [ht]
    nlinarith [mul_pos (pow_pos (by linarith : (0 : ℝ) < 1 - 2 * ρ) 2)
      (by linarith : (0 : ℝ) < 1 + ρ)]
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos hq hpos]

/-! Assembly -/

lemma part_a {d : ℝ} (hd0 : 0 < d) (hd : d < Real.sqrt 2) :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset (E n), IsSphericalPacking n d S ∧ c ^ n ≤ (S.card : ℝ) := by
  have hd2 : d ^ 2 < 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hρ0 : 0 ≤ d ^ 2 / 4 := by positivity
  have hρ1 : d ^ 2 / 4 < 1 / 2 := by linarith
  obtain ⟨t, ht0, ht1, hc⟩ := exists_t hρ0 hρ1
  refine ⟨2 * t ^ (d ^ 2 / 4) / (1 + t), hc, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈d ^ 2 * n / 4⌉₊ := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Nat.ceil_pos.2 (by positivity)
  obtain ⟨F, hF, hcount⟩ := gv n hr1
  have hr4 : d ^ 2 * n ≤ 4 * r := by
    have h := Nat.le_ceil (d ^ 2 * n / 4)
    rw [← hr] at h
    linarith
  obtain ⟨C, hC, hCc⟩ := binary_embed hn F hF hr4
  refine ⟨C, hC, ?_⟩
  have hA : (F.card : ℝ) ≤ C.card := by
    rw [hCc]
  have hball := ballCard_le n r ht0 ht1
  have hcount' : (2 : ℝ) ^ n ≤ F.card * ballCard n r := by exact_mod_cast hcount
  have hr_lt : ((r - 1 : ℕ) : ℝ) ≤ d ^ 2 / 4 * n := by
    have h1 : (⌈d ^ 2 * n / 4⌉₊ : ℝ) < d ^ 2 * n / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← hr] at h1
    rw [Nat.cast_sub hr1]
    push_cast
    nlinarith
  have htp : t ^ (d ^ 2 / 4 * n) ≤ t ^ (r - 1) := by
    rw [← Real.rpow_natCast t (r - 1)]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hr_lt
  have hcn : (2 * t ^ (d ^ 2 / 4) / (1 + t)) ^ n = 2 ^ n * t ^ (d ^ 2 / 4 * n) / (1 + t) ^ n := by
    rw [div_pow, mul_pow, Real.rpow_mul ht0.le, Real.rpow_natCast]
  rw [hcn, div_le_iff₀ (by positivity)]
  calc 2 ^ n * t ^ (d ^ 2 / 4 * n) ≤ 2 ^ n * t ^ (r - 1) :=
        mul_le_mul_of_nonneg_left htp (by positivity)
    _ ≤ (F.card * ballCard n r) * t ^ (r - 1) :=
        mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = F.card * (ballCard n r * t ^ (r - 1)) := by ring
    _ ≤ F.card * (1 + t) ^ n := mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _)
    _ ≤ C.card * (1 + t) ^ n := mul_le_mul_of_nonneg_right hA (by positivity)

/-! Part (b): the cross-polytope value `2 * n` at `d = √2` -/

namespace WB

open scoped RealInnerProductSpace

section Obtuse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a vanishing combination of pairwise obtuse vectors lying in an open half-space, every
coefficient is nonpositive. -/
lemma coeff_nonpos {T : Finset V} {z : V} (hz : ∀ x ∈ T, 0 < ⟪z, x⟫)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ⟪x, y⟫ ≤ 0) (g : T → ℝ)
    (hg : ∑ i, g i • (i : V) = 0) (i : T) : g i ≤ 0 := by
  classical
  by_contra hi
  push Not at hi
  set P := (Finset.univ : Finset T).filter (fun j => 0 < g j) with hP
  set N := (Finset.univ : Finset T).filter (fun j => ¬ 0 < g j) with hN
  set u : V := ∑ j ∈ P, g j • (j : V) with hu
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset T)
    (fun j => 0 < g j) (fun j => g j • (j : V))
  rw [hg] at hsplit
  have hneg : ∑ j ∈ N, g j • (j : V) = -u := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hsplit
  have huu : ⟪u, u⟫ ≤ 0 := by
    have e1 : ⟪u, u⟫ = -⟪u, -u⟫ := by rw [inner_neg_right, neg_neg]
    rw [e1, ← hneg, hu]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [neg_nonpos]
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    have ha' : ¬ 0 < g a := (Finset.mem_filter.mp ha).2
    have hb' : 0 < g b := (Finset.mem_filter.mp hb).2
    push Not at ha'
    have hab : (b : V) ≠ (a : V) := by
      intro h
      have : b = a := Subtype.ext h
      rw [this] at hb'
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos ha'
      (mul_nonpos_of_nonneg_of_nonpos hb'.le (hT b b.2 a a.2 hab))
  have hu0 : u = 0 := real_inner_self_nonpos.mp huu
  have hzu : ⟪z, u⟫ = ∑ j ∈ P, g j * ⟪z, (j : V)⟫ := by
    rw [hu, inner_sum]
    simp only [real_inner_smul_right]
  rw [hu0, inner_zero_right] at hzu
  have hpos : 0 < ∑ j ∈ P, g j * ⟪z, (j : V)⟫ := by
    apply Finset.sum_pos
    · intro j hj
      exact mul_pos (Finset.mem_filter.mp hj).2 (hz j j.2)
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  linarith

/-- Pairwise obtuse vectors in an open half-space are linearly independent. -/
lemma indep {T : Finset V} {z : V} (hz : ∀ x ∈ T, 0 < ⟪z, x⟫)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ⟪x, y⟫ ≤ 0) :
    LinearIndependent ℝ (fun x => x : T → V) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := coeff_nonpos hz hT g hg i
  have hg' : ∑ j, (-g) j • (j : V) = 0 := by
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  have h2 := coeff_nonpos hz hT (-g) hg' i
  simp only [Pi.neg_apply] at h2
  linarith

/-- Finitely many nonzero vectors: some vector has nonzero inner product with each of them. -/
lemma exists_z (S : Finset V) (hS : ∀ x ∈ S, x ≠ 0) : ∃ z : V, ∀ x ∈ S, ⟪z, x⟫ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert v S hv ih =>
    obtain ⟨z, hz⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    have hv0 : v ≠ 0 := hS v (Finset.mem_insert_self v S)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert v S).image (fun x => -⟪z, x⟫ / ⟪v, x⟫))
    refine ⟨z + t • v, fun x hx h0 => ?_⟩
    rw [inner_add_left, real_inner_smul_left] at h0
    by_cases hvx : ⟪v, x⟫ = 0
    · rw [hvx, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.mp hx with hxv | hxS
      · rw [hxv] at hvx
        exact hv0 (inner_self_eq_zero.mp hvx)
      · exact hz x hxS h0
    · apply ht
      refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
      field_simp
      linarith

end Obtuse

lemma inner_nonpos {n : ℕ} {S : Finset (E n)} (hS : IsSphericalPacking n (Real.sqrt 2) S)
    {x y : E n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ⟪x, y⟫ ≤ 0 := by
  have h := W2.inner_le hS (Real.sqrt_nonneg 2) hx hy hxy
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

lemma card_le {n : ℕ} {S : Finset (E n)} (hS : IsSphericalPacking n (Real.sqrt 2) S) :
    S.card ≤ 2 * n := by
  classical
  have hne : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h
    have h1 := hS.1 x hx
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨z, hz⟩ := exists_z S hne
  have hob : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ≤ 0 :=
    fun x hx y hy hxy => inner_nonpos hS hx hy hxy
  have hP : (S.filter (fun x => 0 < ⟪z, x⟫)).card ≤ n := by
    have hli := indep (T := S.filter (fun x => 0 < ⟪z, x⟫)) (z := z)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hxy => hob x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    have h := hli.finset_card_le_finrank
    rwa [finrank_euclideanSpace_fin] at h
  have hN : (S.filter (fun x => ¬ 0 < ⟪z, x⟫)).card ≤ n := by
    have hli := indep (T := S.filter (fun x => ¬ 0 < ⟪z, x⟫)) (z := -z)
      (fun x hx => by
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := hz x (Finset.mem_filter.mp hx).1
        push Not at h1
        rw [inner_neg_left]
        have h3 : ⟪z, x⟫ < 0 := lt_of_le_of_ne h1 h2
        linarith)
      (fun x hx y hy hxy => hob x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    have h := hli.finset_card_le_finrank
    rwa [finrank_euclideanSpace_fin] at h
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun x => 0 < ⟪z, x⟫)
  omega

lemma sqrt2_le {n : ℕ} {x y : E n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x, y⟫ ≤ 0) :
    Real.sqrt 2 ≤ ‖x - y‖ := by
  rw [Real.sqrt_le_left (norm_nonneg _), norm_sub_sq_real, hx, hy]
  linarith

/-- The sign `±1` attached to a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma cross (n : ℕ) :
    ∃ S : Finset (E n), IsSphericalPacking n (Real.sqrt 2) S ∧ S.card = 2 * n := by
  classical
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he_def
  have he : Orthonormal ℝ e := e.orthonormal
  set f : Fin n × Bool → E n := fun p => sgn p.2 • e p.1 with hf_def
  have hf1 : ∀ p, ‖f p‖ = 1 := by
    rintro ⟨i, b⟩
    rw [hf_def]
    simp only
    rw [norm_smul, he.1 i, mul_one]
    cases b <;> simp [sgn]
  have hinner : ∀ p q, p ≠ q → ⟪f p, f q⟫ ≤ 0 := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hpq
    rw [hf_def]
    simp only
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · have hbc : b ≠ c := fun hb => hpq (by rw [hij, hb])
      rw [hij, real_inner_self_eq_norm_sq, he.1 j]
      cases b <;> cases c <;> simp_all [sgn]
    · rw [he.2 hij]
      simp
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have h := hinner p q hne
    rw [hpq, real_inner_self_eq_norm_sq, hf1] at h
    norm_num at h
  refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact hf1 p
  · intro x hx y hy hxy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hxy (h ▸ rfl)
    exact sqrt2_le (hf1 p) (hf1 q) (hinner p q hpq)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring

end WB

lemma part_c {d : ℝ} (hd : Real.sqrt 2 < d) :
    ∃ C : ℝ, ∀ (n : ℕ) (S : Finset (E n)), IsSphericalPacking n d S → (S.card : ℝ) ≤ C :=
  ⟨⌊d ^ 2 / (d ^ 2 - 2)⌋₊, fun _ _ hS => by exact_mod_cast rankin hd hS⟩

end Sol326903

theorem OMA.solution : type_of% @OMA.S_mo_326903.main :=
  ⟨fun _ hd0 hd => Sol326903.part_a hd0 hd,
    fun n => ⟨Sol326903.WB.cross n, fun _ hS => Sol326903.WB.card_le hS⟩,
    fun _ hd => Sol326903.part_c hd⟩
