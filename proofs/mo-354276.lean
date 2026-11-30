import OMAStatements.S_mo_354276

-- Problem: No intermediate denominators growth for holonomic functions?
-- Upstream: formal-conjectures statements/mo-354276.lean:0 (declaration OMA.S_mo_354276.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAmo354276

open OMA.S_mo_354276 Filter Topology

/-- The witness `n! / 2^n`. -/
def w (n : ℕ) : ℚ := (n.factorial : ℚ) / 2 ^ n

/-- Legendre for `p = 2`: `v₂(n!) + s₂(n) = n`. -/
lemma legendre2 (n : ℕ) : padicValNat 2 n.factorial + (Nat.digits 2 n).sum = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have h2 := Nat.digit_sum_le 2 n
  simp only [Nat.add_one_sub_one, one_mul] at h
  omega

/-- The denominator of `n! / 2^n` is `2^{s₂(n)}`. -/
lemma den_w (n : ℕ) : (w n).den = 2 ^ (Nat.digits 2 n).sum := by
  have hL := legendre2 n
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := 2) (n := n.factorial)
  have hnd := pow_succ_padicValNat_not_dvd (p := 2) (Nat.factorial_ne_zero n)
  generalize padicValNat 2 n.factorial = v at hL hm hnd
  generalize (Nat.digits 2 n).sum = s at hL ⊢
  have hodd : ¬ 2 ∣ m := by
    rintro ⟨t, ht⟩
    apply hnd
    exact ⟨t, by rw [hm, ht]; ring⟩
  have hw : w n = (((m : ℤ) : ℚ) / (((2 : ℤ) ^ s : ℤ) : ℚ)) := by
    unfold w
    rw [hm, ← hL]
    push_cast
    rw [pow_add]
    have : (2 : ℚ) ^ v ≠ 0 := by positivity
    field_simp
  have hcop : Nat.Coprime ((m : ℤ).natAbs) (((2 : ℤ) ^ s : ℤ).natAbs) := by
    rw [Int.natAbs_natCast, Int.natAbs_pow]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
  have h := Rat.den_div_eq_of_coprime (by positivity : (0 : ℤ) < 2 ^ s) hcop
  rw [hw]
  exact_mod_cast h

/-- `s₂(n) ≤ ⌊log₂ n⌋ + 1`. -/
lemma dsum_le (n : ℕ) (hn : n ≠ 0) : (Nat.digits 2 n).sum ≤ Nat.log 2 n + 1 := by
  rw [← Nat.length_digits 2 n (by norm_num) hn]
  have : ∀ d ∈ Nat.digits 2 n, d ≤ 1 := fun d hd => by
    have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
    omega
  simpa using List.sum_le_card_nsmul _ 1 this

/-- `s₂(2^k - 1) = k`. -/
lemma dsum_mersenne (k : ℕ) : (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [h, Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
    have e1 : (2 * (2 ^ k - 1) + 1) % 2 = 1 := by omega
    have e2 : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
    rw [e1, e2, ih]
    ring

/-- The common denominator divides `2^{⌊log₂ n⌋ + 1}`. -/
lemma lcd_dvd (n : ℕ) : leastCommonDenom w n ∣ 2 ^ (Nat.log 2 n + 1) := by
  unfold leastCommonDenom
  apply Finset.lcm_dvd
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [den_w]
  apply pow_dvd_pow
  have := dsum_le i (by omega)
  have := Nat.log_mono_right (b := 2) hi.2
  omega

lemma lcd_pos (n : ℕ) : 0 < leastCommonDenom w n :=
  Nat.pos_of_dvd_of_pos (lcd_dvd n) (by positivity)

lemma lcd_le (n : ℕ) : leastCommonDenom w n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [leastCommonDenom]
  · have h1 := Nat.le_of_dvd (by positivity) (lcd_dvd n)
    have h2 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 h)
    rw [pow_succ] at h1
    omega

lemma den_le_lcd (n : ℕ) (hn : 1 ≤ n) : (w n).den ≤ leastCommonDenom w n := by
  apply Nat.le_of_dvd (lcd_pos n)
  unfold leastCommonDenom
  exact Finset.dvd_lcm (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)

lemma eventually_lt (c : ℝ) (hc : 1 < c) : ∃ N : ℕ, ∀ n ≥ N, (2 * (n : ℝ) + 1) < c ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hc
  have h' := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hcpos : 0 < c ^ n := by positivity
  rw [pow_one, div_lt_iff₀ hcpos] at h1
  linarith

lemma holo : IsHolonomic w := by
  refine ⟨1, fun _ => Polynomial.X + 1, fun _ => Polynomial.C 2, one_pos, ?_, ?_⟩
  · intro i n _
    simp
  · intro n _
    simp only [Fin.sum_univ_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, Fin.val_zero, add_zero, w, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp

theorem sol :
    ∃ a : ℕ → ℚ,
      IsHolonomic a ∧
      (∀ M : ℕ, ∃ n : ℕ, M < leastCommonDenom a n) ∧
      (∀ c : ℝ, 1 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (leastCommonDenom a n : ℝ) < c ^ n) := by
  refine ⟨w, holo, ?_, ?_⟩
  · intro M
    refine ⟨2 ^ (M + 1) - 1, ?_⟩
    have h1 : 2 ≤ 2 ^ (M + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := den_le_lcd (2 ^ (M + 1) - 1) (by omega)
    rw [den_w, dsum_mersenne] at h2
    have h3 : M < 2 ^ (M + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega
  · intro c hc
    obtain ⟨N, hN⟩ := eventually_lt c hc
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (leastCommonDenom w n : ℝ) ≤ 2 * n + 1 := by exact_mod_cast lcd_le n
    linarith [hN n hn]

end OMAmo354276

theorem OMA.solution : type_of% @OMA.S_mo_354276.main := by
  exact OMAmo354276.sol
