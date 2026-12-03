import OMAStatements.S_mo_288894

open OMA.S_mo_288894 Finset

lemma toFinset_sum_le (l : List ℕ) (f : ℕ → ℕ) : ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  rw [Finset.sum_list_map_count]
  apply Finset.sum_le_sum
  intro m hm
  have hc : 0 < l.count m := List.count_pos_iff.mpr (List.mem_toFinset.mp hm)
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_left (f m) hc

lemma digits_ge (L p : ℕ) (h : 2 ^ L ≤ p) : L + 1 ≤ digits p := by
  unfold digits
  have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h
  omega

lemma big_bits (L : ℕ) (out : List ℕ) :
    ((primes out).filter (fun p => 2 ^ L ≤ p)).card * (L + 1) ≤ bits out := by
  have h1 : ((primes out).filter (fun p => 2 ^ L ≤ p)).card • (L + 1) ≤
      ∑ p ∈ (primes out).filter (fun p => 2 ^ L ≤ p), digits p :=
    Finset.card_nsmul_le_sum _ _ _ (fun p hp => digits_ge L p (Finset.mem_filter.mp hp).2)
  rw [smul_eq_mul] at h1
  have hsub : (primes out).filter (fun p => 2 ^ L ≤ p) ⊆ out.toFinset := by
    intro x hx
    simp only [primes, Finset.mem_filter] at hx
    exact hx.1.1
  have h2 : ∑ p ∈ (primes out).filter (fun p => 2 ^ L ≤ p), digits p ≤
      ∑ p ∈ out.toFinset, digits p := Finset.sum_le_sum_of_subset hsub
  have h3 := toFinset_sum_le out digits
  unfold bits
  omega

lemma small_card (L : ℕ) (S : Finset ℕ) : (S.filter (fun p => ¬ 2 ^ L ≤ p)).card ≤ 2 ^ L := by
  calc (S.filter (fun p => ¬ 2 ^ L ≤ p)).card ≤ (Finset.range (2 ^ L)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter] at hx
        exact Finset.mem_range.mpr (by omega)
    _ = 2 ^ L := Finset.card_range _

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  intro rate hrate
  rintro ⟨C, D, B, N, h⟩
  obtain ⟨n, hn, hK⟩ := hrate (D * B * (C * D * B * 2 ^ (C * D * B) + 2 ^ (C * D * B))) N
  obtain ⟨out, hbits, hlen, hP⟩ := h n hn
  generalize hL : C * D * B = L at hK
  have hXY : ((primes out).filter (fun p => 2 ^ L ≤ p)).card +
      ((primes out).filter (fun p => ¬ 2 ^ L ≤ p)).card = (primes out).card :=
    Finset.card_filter_add_card_filter_not _
  have hY := small_card L (primes out)
  have hX := big_bits L out
  generalize ((primes out).filter (fun p => 2 ^ L ≤ p)).card = X at hXY hX
  generalize ((primes out).filter (fun p => ¬ 2 ^ L ≤ p)).card = Y at hXY hY
  generalize (primes out).card = P at hXY hP
  have h1 : rate n ≤ D * (B * P) := le_trans hlen (Nat.mul_le_mul_left D hP)
  have h2 : X * (L + 1) ≤ L * (X + Y) := by
    calc X * (L + 1) ≤ C * rate n := hX.trans hbits
      _ ≤ C * (D * (B * P)) := Nat.mul_le_mul_left C h1
      _ = L * (X + Y) := by rw [hXY, ← hL]; ring
  have h3 : X ≤ L * Y := by nlinarith
  have h4 : L * Y ≤ L * 2 ^ L := Nat.mul_le_mul_left L hY
  have h5 : P ≤ L * 2 ^ L + 2 ^ L := by linarith
  have h6 : rate n ≤ D * B * (L * 2 ^ L + 2 ^ L) := by
    calc rate n ≤ D * (B * P) := h1
      _ = D * B * P := by ring
      _ ≤ D * B * (L * 2 ^ L + 2 ^ L) := Nat.mul_le_mul_left _ h5
  exact (not_lt.mpr h6) hK
