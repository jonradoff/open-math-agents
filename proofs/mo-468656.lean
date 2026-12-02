import OMAStatements.S_mo_468656

open Finset Real

namespace OMA.P468656

/-- Bounded differences under one swap, for sets inside the ground set `G`. -/
def BD (G : Finset ℕ) (f : Finset ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ T x y, T ⊆ G → x ∈ G → y ∈ G → x ∉ T → y ∉ T → |f (insert x T) - f (insert y T)| ≤ c

namespace CodexW33425

lemma chord (c l z : ℝ) (hc : 0 < c) (hz : |z| ≤ c) :
    exp (l * z) ≤ (c - z) / (2 * c) * exp (-(l * c)) +
      (c + z) / (2 * c) * exp (l * c) := by
  have hcn : c ≠ 0 := ne_of_gt hc
  have ha : 0 ≤ (c - z) / (2 * c) :=
    div_nonneg (sub_nonneg.mpr (abs_le.mp hz).2) (by positivity)
  have hb : 0 ≤ (c + z) / (2 * c) :=
    div_nonneg (by linarith [(abs_le.mp hz).1]) (by positivity)
  have hab : (c - z) / (2 * c) + (c + z) / (2 * c) = 1 := by
    field_simp
    <;> ring
  have he := convexOn_exp.2 (Set.mem_univ (-(l * c))) (Set.mem_univ (l * c))
    ha hb hab
  simp only [smul_eq_mul] at he
  have hid : (c - z) / (2 * c) * -(l * c) +
      (c + z) / (2 * c) * (l * c) = l * z := by
    field_simp
    <;> ring
  rw [hid] at he
  exact he

end CodexW33425

/-- Two-point Gaussian bound (convexity of exp, then cosh y ≤ exp (y^2/2)). -/
theorem two_point (p q A B c l : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) (hc : 0 ≤ c)
    (hAB : |A - B| ≤ c) :
    p * exp (l * B) + q * exp (l * A) ≤
      (p + q) * exp (l * ((p * B + q * A) / (p + q)) + l ^ 2 * c ^ 2 / 2) := by
  have hpqn : p + q ≠ 0 := ne_of_gt hpq
  by_cases hc0 : c = 0
  · have hsame : A = B := by
      have hz : |A - B| ≤ 0 := by simpa [hc0] using hAB
      have := abs_nonpos_iff.mp hz
      linarith
    subst A
    have hm : (p * B + q * B) / (p + q) = B := by
      field_simp
      <;> ring
    rw [hm, hc0]
    simp only [sq, mul_zero, zero_div, add_zero]
    exact le_of_eq (by ring)
  have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  let m := (p * B + q * A) / (p + q)
  have hm : (p + q) * m = p * B + q * A := by
    dsimp [m]
    exact mul_div_cancel₀ _ hpqn
  have hab := abs_le.mp hAB
  have hpl := mul_le_mul_of_nonneg_left hab.1 hp
  have hpu := mul_le_mul_of_nonneg_left hab.2 hp
  have hql := mul_le_mul_of_nonneg_left hab.1 hq
  have hqu := mul_le_mul_of_nonneg_left hab.2 hq
  have hx : |B - m| ≤ c := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hpq).mp
      nlinarith [mul_nonneg hp hc]
    · apply (mul_le_mul_iff_right₀ hpq).mp
      nlinarith [mul_nonneg hp hc]
  have hy : |A - m| ≤ c := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hpq).mp
      nlinarith [mul_nonneg hq hc]
    · apply (mul_le_mul_iff_right₀ hpq).mp
      nlinarith [mul_nonneg hq hc]
  have hzero : p * (B - m) + q * (A - m) = 0 := by nlinarith [hm]
  have ha : p * ((c - (B - m)) / (2 * c)) +
      q * ((c - (A - m)) / (2 * c)) = (p + q) / 2 := by
    field_simp
    nlinarith [hzero]
  have hb : p * ((c + (B - m)) / (2 * c)) +
      q * ((c + (A - m)) / (2 * c)) = (p + q) / 2 := by
    field_simp
    nlinarith [hzero]
  have hsum : p * exp (l * (B - m)) + q * exp (l * (A - m)) ≤
      (p + q) * exp (l ^ 2 * c ^ 2 / 2) := by
    calc
      _ ≤ p * ((c - (B - m)) / (2 * c) * exp (-(l * c)) +
            (c + (B - m)) / (2 * c) * exp (l * c)) +
          q * ((c - (A - m)) / (2 * c) * exp (-(l * c)) +
            (c + (A - m)) / (2 * c) * exp (l * c)) :=
        add_le_add (mul_le_mul_of_nonneg_left (CodexW33425.chord c l (B - m) hcp hx) hp)
          (mul_le_mul_of_nonneg_left (CodexW33425.chord c l (A - m) hcp hy) hq)
      _ = (p * ((c - (B - m)) / (2 * c)) + q * ((c - (A - m)) / (2 * c))) *
            exp (-(l * c)) +
          (p * ((c + (B - m)) / (2 * c)) + q * ((c + (A - m)) / (2 * c))) *
            exp (l * c) := by ring
      _ = (p + q) * cosh (l * c) := by rw [ha, hb, Real.cosh_eq]; ring
      _ ≤ (p + q) * exp ((l * c) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (l * c)) (le_of_lt hpq)
      _ = (p + q) * exp (l ^ 2 * c ^ 2 / 2) := by rw [mul_pow]
  have heB : exp (l * B) = exp (l * m) * exp (l * (B - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heA : exp (l * A) = exp (l * m) * exp (l * (A - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = exp (l * m) * (p * exp (l * (B - m)) + q * exp (l * (A - m))) := by
      rw [heB, heA]
      ring
    _ ≤ exp (l * m) * ((p + q) * exp (l ^ 2 * c ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos _))
    _ = (p + q) * exp (l * ((p * B + q * A) / (p + q)) + l ^ 2 * c ^ 2 / 2) := by
      rw [Real.exp_add]
      ring

/-- Double counting of pairs (T, x) with x outside T. -/
theorem double_count (G : Finset ℕ) (j : ℕ) (F : Finset ℕ → ℝ) :
    ∑ T ∈ G.powersetCard j, ∑ x ∈ G \ T, F (insert x T) =
      ((j : ℝ) + 1) * ∑ U ∈ G.powersetCard (j + 1), F U := by
  classical
  calc
    _ = ∑ U ∈ G.powersetCard (j + 1), ∑ x ∈ U, F U := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun a _ => ⟨insert a.2 a.1, a.2⟩)
        (fun a _ => ⟨a.1.erase a.2, a.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_sigma.mp ha with ⟨hT, hx⟩
        rcases Finset.mem_powersetCard.mp hT with ⟨hTG, hcard⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxT⟩
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset hxG hTG
        · simpa only [Finset.card_insert_of_notMem hxT] using congrArg (fun n => n + 1) hcard
        · exact Finset.mem_insert_self _ _
      · intro a ha
        rcases Finset.mem_sigma.mp ha with ⟨hU, hx⟩
        rcases Finset.mem_powersetCard.mp hU with ⟨hUG, hcard⟩
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · exact (Finset.erase_subset _ _).trans hUG
        · simp [Finset.card_erase_of_mem hx, hcard]
        · exact Finset.mem_sdiff.mpr ⟨hUG hx, by simp⟩
      · intro a ha
        have hx := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp ha).2).2
        simp [Finset.erase_insert hx]
      · intro a ha
        have hx := (Finset.mem_sigma.mp ha).2
        simp [Finset.insert_erase hx]
      · intro a ha
        rfl
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      have hcard := (Finset.mem_powersetCard.mp hU).2
      simp [hcard, nsmul_eq_mul, Nat.cast_add]

/-- The conditional means given `a ∈ S` and `a ∉ S` differ by at most `c`. -/
theorem coupling (G : Finset ℕ) (a : ℕ) (ha : a ∉ G) (j : ℕ) (hj : j + 1 ≤ G.card)
    (f : Finset ℕ → ℝ) (c : ℝ) (hf : BD (insert a G) f c) :
    |(∑ T ∈ G.powersetCard j, f (insert a T)) / (G.card.choose j : ℝ) -
      (∑ U ∈ G.powersetCard (j + 1), f U) / (G.card.choose (j + 1) : ℝ)| ≤ c := by
  classical
  let S1 : ℝ := ∑ T ∈ G.powersetCard j, f (insert a T)
  let S0 : ℝ := ∑ U ∈ G.powersetCard (j + 1), f U
  let N1 : ℝ := G.card.choose j
  let N0 : ℝ := G.card.choose (j + 1)
  let r : ℝ := (G.card - j : ℕ)
  let P : ℝ := ∑ T ∈ G.powersetCard j,
    ∑ x ∈ G \ T, (f (insert a T) - f (insert x T))
  have hj' : j ≤ G.card := by omega
  have hN1 : 0 < N1 := by
    dsimp [N1]
    exact_mod_cast Nat.choose_pos hj'
  have hN0 : 0 < N0 := by
    dsimp [N0]
    exact_mod_cast Nat.choose_pos hj
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast (show 0 < G.card - j by omega)
  have hcard : ∀ T ∈ G.powersetCard j, ((G \ T).card : ℝ) = r := by
    intro T hT
    obtain ⟨hsub, hsize⟩ := Finset.mem_powersetCard.mp hT
    rw [Finset.card_sdiff_of_subset hsub, hsize]
  have hterm : ∀ T ∈ G.powersetCard j, ∀ x ∈ G \ T,
      |f (insert a T) - f (insert x T)| ≤ c := by
    intro T hT x hx
    have hsub := (Finset.mem_powersetCard.mp hT).1
    obtain ⟨hxG, hxT⟩ := Finset.mem_sdiff.mp hx
    exact hf T a x (fun y hy => Finset.mem_insert_of_mem (hsub hy))
      (Finset.mem_insert_self a G) (Finset.mem_insert_of_mem hxG)
      (fun haT => ha (hsub haT)) hxT
  have hbound : |P| ≤ N1 * r * c := by
    calc
      |P| ≤ ∑ T ∈ G.powersetCard j,
          |∑ x ∈ G \ T, (f (insert a T) - f (insert x T))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ G.powersetCard j, ∑ x ∈ G \ T,
          |f (insert a T) - f (insert x T)| := by
        apply Finset.sum_le_sum
        intro T hT
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ G.powersetCard j, ∑ x ∈ G \ T, c := by
        apply Finset.sum_le_sum
        intro T hT
        apply Finset.sum_le_sum
        intro x hx
        exact hterm T hT x hx
      _ = ∑ T ∈ G.powersetCard j, r * c := by
        apply Finset.sum_congr rfl
        intro T hT
        simp only [Finset.sum_const, nsmul_eq_mul, hcard T hT]
      _ = N1 * r * c := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        dsimp [N1]
        ring
  have hP : P = r * S1 - ((j : ℝ) + 1) * S0 := by
    dsimp [P]
    simp only [Finset.sum_sub_distrib]
    rw [double_count]
    congr 1
    calc
      (∑ T ∈ G.powersetCard j, ∑ x ∈ G \ T, f (insert a T)) =
          ∑ T ∈ G.powersetCard j, r * f (insert a T) := by
        apply Finset.sum_congr rfl
        intro T hT
        simp only [Finset.sum_const, nsmul_eq_mul, hcard T hT]
      _ = r * S1 := by rw [Finset.mul_sum]
  have hbal : N0 * ((j : ℝ) + 1) = N1 * r := by
    dsimp [N0, N1, r]
    exact_mod_cast Nat.choose_succ_right_eq G.card j
  have hfirst : N1 * r * (S1 / N1) = r * S1 := by
    field_simp
  have hsecond : N1 * r * (S0 / N0) = ((j : ℝ) + 1) * S0 := by
    rw [← hbal]
    field_simp
  have hscale : N1 * r * (S1 / N1 - S0 / N0) = P := by
    rw [mul_sub, hfirst, hsecond, hP]
  change |S1 / N1 - S0 / N0| ≤ c
  apply (mul_le_mul_iff_right₀ (mul_pos hN1 hr)).mp
  calc
    N1 * r * |S1 / N1 - S0 / N0| = |P| := by
      rw [← hscale, abs_mul, abs_of_pos (mul_pos hN1 hr)]
    _ ≤ N1 * r * c := hbound

namespace CodexW9215

theorem split_sum (G : Finset ℕ) (a j : ℕ) (ha : a ∉ G)
    (F : Finset ℕ → ℝ) :
    (∑ S ∈ (insert a G).powersetCard (j + 1), F S) =
      (∑ S ∈ G.powersetCard (j + 1), F S) +
      (∑ T ∈ G.powersetCard j, F (insert a T)) := by
  rw [Finset.powersetCard_succ_insert ha]
  have hd : Disjoint (G.powersetCard (j + 1))
      ((G.powersetCard j).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro S hS hI
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hI
    exact ha ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self a T))
  rw [Finset.sum_union hd, Finset.sum_image]
  intro U hU V hV h
  have hu : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp hU).1 h)
  have hv : a ∉ V := fun h => ha ((Finset.mem_powersetCard.mp hV).1 h)
  simpa [hu, hv] using congrArg (fun S : Finset ℕ => S.erase a) h

theorem combine (p q u v E F n l c : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 ≤ c) (huv : |v / q - u / p| ≤ c)
    (hE : E ≤ p * exp (l * (u / p) + n * (l ^ 2 * c ^ 2 / 2)))
    (hF : F ≤ q * exp (l * (v / q) + n * (l ^ 2 * c ^ 2 / 2))) :
    E + F ≤ (p + q) *
      exp (l * ((u + v) / (p + q)) + (n + 1) * (l ^ 2 * c ^ 2 / 2)) := by
  have h := two_point p q (v / q) (u / p) c l hp.le hq.le (by linarith) hc huv
  have he : p * (u / p) + q * (v / q) = u + v := by
    field_simp
  rw [he] at h
  calc
    E + F ≤ p * exp (l * (u / p) + n * (l ^ 2 * c ^ 2 / 2)) +
        q * exp (l * (v / q) + n * (l ^ 2 * c ^ 2 / 2)) := add_le_add hE hF
    _ = (p * exp (l * (u / p)) + q * exp (l * (v / q))) *
        exp (n * (l ^ 2 * c ^ 2 / 2)) := by rw [exp_add, exp_add]; ring
    _ ≤ ((p + q) * exp (l * ((u + v) / (p + q)) + l ^ 2 * c ^ 2 / 2)) *
        exp (n * (l ^ 2 * c ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = (p + q) * exp (l * ((u + v) / (p + q)) +
        (n + 1) * (l ^ 2 * c ^ 2 / 2)) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring

end CodexW9215

/-- McDiarmid-type exponential moment bound for a uniform k-subset of `G`. -/
theorem slice_mgf (l c : ℝ) (hc : 0 ≤ c) (G : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ)
    (hk : k ≤ G.card) (hf : BD G f c) :
    ∑ s ∈ G.powersetCard k, exp (l * f s) ≤
      ((G.powersetCard k).card : ℝ) *
        exp (l * ((∑ s ∈ G.powersetCard k, f s) / ((G.powersetCard k).card : ℝ)) +
          (G.card : ℝ) * (l ^ 2 * c ^ 2 / 2)) := by
  classical
  induction G using Finset.induction_on generalizing k f with
  | empty =>
      have hk0 : k = 0 := by simpa using hk
      subst k
      simp
  | @insert a G ha ih =>
      have hK : 0 ≤ l ^ 2 * c ^ 2 / 2 := by positivity
      by_cases hz : k = 0
      · subst k
        simp only [Finset.powersetCard_zero, Finset.sum_singleton,
          Finset.card_singleton, Nat.cast_one, div_one, one_mul]
        apply exp_le_exp.mpr
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hK)
      by_cases ht : k = (insert a G).card
      · subst k
        simp only [Finset.powersetCard_self, Finset.sum_singleton,
          Finset.card_singleton, Nat.cast_one, div_one, one_mul]
        apply exp_le_exp.mpr
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hK)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hj : j + 1 ≤ G.card := by
        rw [Finset.card_insert_of_notMem ha] at hk ht
        omega
      have hf0 : BD G f c := by
        intro T x y hT hx hy hxt hyt
        exact hf T x y (hT.trans (Finset.subset_insert a G))
          (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxt hyt
      have hf1 : BD G (fun T => f (insert a T)) c := by
        intro T x y hT hx hy hxt hyt
        have hxa : x ≠ a := ne_of_mem_of_not_mem hx ha
        have hya : y ≠ a := ne_of_mem_of_not_mem hy ha
        have h := hf (insert a T) x y (Finset.insert_subset_insert a hT)
          (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
          (by simp [hxa, hxt]) (by simp [hya, hyt])
        simpa only [Finset.insert_comm a x, Finset.insert_comm a y] using h
      have h0 := ih (j + 1) f hj hf0
      have h1 := ih j (fun T => f (insert a T)) (by omega) hf1
      simp only [Finset.card_powersetCard] at h0 h1 ⊢
      rw [CodexW9215.split_sum G a j ha (fun S => exp (l * f S)),
        CodexW9215.split_sum G a j ha f,
        Finset.card_insert_of_notMem ha, Nat.choose_succ_succ', Nat.cast_add,
        Nat.cast_add, Nat.cast_one]
      rw [add_comm (G.card.choose j : ℝ) (G.card.choose (j + 1) : ℝ)]
      apply CodexW9215.combine _ _ _ _ _ _ _ _ _ _ _ hc
        (coupling G a ha j hj f c hf) h0 h1
      · exact_mod_cast Nat.choose_pos hj
      · exact_mod_cast Nat.choose_pos (show j ≤ G.card by omega)

/-- The map i ↦ (i + j) % n is injective on range n. -/
theorem window_card (n x j : ℕ) : ((range n).filter (fun i => (i + j) % n = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  have h1 : (a + j) % n = (b + j) % n := by rw [ha.2, hb.2]
  have h2 : a % n = b % n := Nat.ModEq.add_right_cancel' j h1
  rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2

/-- Filters agreeing outside `D` differ in size by at most `D.card`. -/
theorem filter_card_diff (S : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (D : Finset ℕ) (h : ∀ i ∈ S, i ∉ D → (p i ↔ q i)) :
    ((S.filter p).card : ℝ) ≤ (S.filter q).card + D.card := by
  have hsub : S.filter p ⊆ S.filter q ∪ D := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases hD : i ∈ D
    · exact Or.inr hD
    · exact Or.inl ⟨hi.1, (h i hi.1 hD).1 hi.2⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast this

/-- Adding one point changes a window-3 count by at most 3. -/
theorem step_bound (n : ℕ) (p : Finset ℕ → ℕ → Prop) [∀ s, DecidablePred (p s)]
    (hp : ∀ s x i, x ≠ i → x ≠ (i + 1) % n → x ≠ (i + 2) % n → (p (insert x s) i ↔ p s i))
    (s : Finset ℕ) (x : ℕ) :
    |(((range n).filter (p (insert x s))).card : ℝ) - ((range n).filter (p s)).card| ≤ 3 := by
  set D := (range n).filter (fun i => x = i ∨ x = (i + 1) % n ∨ x = (i + 2) % n) with hDdef
  have hD : (D.card : ℝ) ≤ 3 := by
    have h0 : ((range n).filter (fun i => (i + 0) % n = x)).card ≤ 1 := window_card n x 0
    have h1 := window_card n x 1
    have h2 := window_card n x 2
    have hsub : D ⊆ (range n).filter (fun i => (i + 0) % n = x) ∪
        ((range n).filter (fun i => (i + 1) % n = x) ∪ (range n).filter (fun i => (i + 2) % n = x)) := by
      intro i hi
      simp only [hDdef, Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      rcases hi with ⟨hi, h | h | h⟩
      · left; refine ⟨hi, ?_⟩; rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; exact h.symm
      · right; left; exact ⟨hi, h.symm⟩
      · right; right; exact ⟨hi, h.symm⟩
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add h0 ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))))
    exact_mod_cast this
  have hA := filter_card_diff (range n) (p (insert x s)) (p s) D (fun i hi hiD => by
    simp only [hDdef, Finset.mem_filter, not_and, not_or] at hiD
    obtain ⟨h1, h2, h3⟩ := hiD hi
    exact hp s x i h1 h2 h3)
  have hB := filter_card_diff (range n) (p s) (p (insert x s)) D (fun i hi hiD => by
    simp only [hDdef, Finset.mem_filter, not_and, not_or] at hiD
    obtain ⟨h1, h2, h3⟩ := hiD hi
    exact (hp s x i h1 h2 h3).symm)
  rw [abs_le]; constructor <;> linarith

theorem bd_pairs (n : ℕ) : BD (range n) (fun s => (OMA.S_mo_468656.pairs n s : ℝ)) 6 := by
  have key : ∀ s x, |(OMA.S_mo_468656.pairs n (insert x s) : ℝ) - OMA.S_mo_468656.pairs n s| ≤ 3 := by
    intro s x
    unfold OMA.S_mo_468656.pairs
    exact step_bound n (fun s i => i ∈ s ∧ (i + 1) % n ∈ s) (fun s x i h1 h2 h3 => by
      have e1 : i = x ↔ False := iff_false_intro (fun h => h1 h.symm)
      have e2 : (i + 1) % n = x ↔ False := iff_false_intro (fun h => h2 h.symm)
      simp only [Finset.mem_insert, e1, e2, false_or]) s x
  intro T x y _ _ _ _ _
  have h1 := key T x
  have h2 := key T y
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem bd_triples (n : ℕ) : BD (range n) (fun s => (OMA.S_mo_468656.triples n s : ℝ)) 6 := by
  have key : ∀ s x, |(OMA.S_mo_468656.triples n (insert x s) : ℝ) - OMA.S_mo_468656.triples n s| ≤ 3 := by
    intro s x
    unfold OMA.S_mo_468656.triples
    exact step_bound n (fun s i => i ∉ s ∧ (i + 1) % n ∈ s ∧ (i + 2) % n ∈ s) (fun s x i h1 h2 h3 => by
      have e1 : i = x ↔ False := iff_false_intro (fun h => h1 h.symm)
      have e2 : (i + 1) % n = x ↔ False := iff_false_intro (fun h => h2 h.symm)
      have e3 : (i + 2) % n = x ↔ False := iff_false_intro (fun h => h3 h.symm)
      simp only [Finset.mem_insert, e1, e2, e3, false_or]) s x
  intro T x y _ _ _ _ _
  have h1 := key T x
  have h2 := key T y
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Chernoff step with l = t / (36 n). -/
theorem tail_bound (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (f : Finset ℕ → ℕ)
    (hf : BD (range n) (fun s => (f s : ℝ)) 6) (t : ℝ) (ht : 0 ≤ t) :
    OMA.S_mo_468656.upperTail n k f t ≤ exp (-(1 / 72) * t ^ 2 / n) := by
  classical
  let Ω := (range n).powersetCard k
  let m : ℝ := (∑ s ∈ Ω, (f s : ℝ)) / (Ω.card : ℝ)
  let l : ℝ := t / (36 * (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hcard : 0 < (Ω.card : ℝ) := by
    have h : 0 < Ω.card := by
      simpa only [Ω, card_powersetCard, card_range] using Nat.choose_pos hk
    exact_mod_cast h
  have hl : 0 ≤ l := div_nonneg ht (by positivity)
  have hcount : ((Ω.filter fun s => m + t ≤ (f s : ℝ)).card : ℝ) ≤
      ∑ s ∈ Ω, exp (l * ((f s : ℝ) - m - t)) := by
    calc
      _ = ∑ s ∈ Ω, if m + t ≤ (f s : ℝ) then (1 : ℝ) else 0 := by
        simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        apply sum_le_sum
        intro s hs
        split_ifs with h
        · calc
            1 = exp 0 := Real.exp_zero.symm
            _ ≤ _ := Real.exp_le_exp.mpr (mul_nonneg hl (by linarith))
        · exact (Real.exp_pos _).le
  have hmgf : (∑ s ∈ Ω, exp (l * (f s : ℝ))) ≤
      (Ω.card : ℝ) * exp (l * m + (n : ℝ) * (l ^ 2 * (6 : ℝ) ^ 2 / 2)) := by
    simpa only [card_range] using
      (slice_mgf l 6 (by norm_num) (range n) k (fun s => (f s : ℝ))
        (by simpa only [card_range] using hk) hf)
  have he : -l * (m + t) + (l * m + (n : ℝ) * (l ^ 2 * (6 : ℝ) ^ 2 / 2)) =
      -(1 / 72) * t ^ 2 / n := by
    dsimp [l]
    field_simp
    <;> ring
  have hsum : (∑ s ∈ Ω, exp (l * ((f s : ℝ) - m - t))) ≤
      (Ω.card : ℝ) * exp (-(1 / 72) * t ^ 2 / n) := by
    calc
      _ = exp (-l * (m + t)) * (∑ s ∈ Ω, exp (l * (f s : ℝ))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro s hs
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ exp (-l * (m + t)) *
          ((Ω.card : ℝ) * exp (l * m + (n : ℝ) * (l ^ 2 * (6 : ℝ) ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = (Ω.card : ℝ) * exp (-(1 / 72) * t ^ 2 / n) := by
        rw [← mul_assoc, mul_comm (exp _) (Ω.card : ℝ), mul_assoc, ← Real.exp_add, he]
  change ((Ω.filter fun s => m + t ≤ (f s : ℝ)).card : ℝ) / (Ω.card : ℝ) ≤ _
  apply (div_le_iff₀ hcard).2
  simpa only [mul_comm] using hcount.trans hsum

end OMA.P468656

theorem OMA.solution : type_of% @OMA.S_mo_468656.main := by
  refine ⟨1 / 72, by norm_num, fun n k hn hk t ht => ⟨?_, ?_⟩⟩
  · exact OMA.P468656.tail_bound n k hn hk _ (OMA.P468656.bd_pairs n) t ht
  · exact OMA.P468656.tail_bound n k hn hk _ (OMA.P468656.bd_triples n) t ht
