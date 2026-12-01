import OMAStatements.S_mo_308969

/-!
Proof sketch. Write `M_i = C(N+1,i)`, `L_i = innerIndex N k i`.
Upper bound: `C(M,L) ≤ 2^M`, so `logSum ≤ 2^(N+1) log 2`.
Lower bound: `log C(M,L) ≥ M log 2 - (2L-M)^2/M - log(M+1)` (max term of the binomial
expansion of `M^M = (L + (M-L))^M`, then `log x ≤ x - 1`), and
`2L_i - M_i = dlt N 0 i + 2 * sum_s dlt (N-k) (s+1) i` where `(n+1) dlt n s i = C(n+1,i-s) (n+1-2(i-s))`;
the second binomial moment gives `sum_i dlt^2 / M_i ≤ 2^(n+1)/(n+1)`.
-/

namespace Sol308969

open Finset Filter Topology OMA.S_mo_308969

/-- The shifted binomial coefficient `C(n, i - s)` (zero for `i < s`), as a real number. -/
noncomputable def g (n s i : ℕ) : ℝ := (shiftedChoose n i s : ℝ)

/-- The first difference `C(n, i - s) - C(n, i - s - 1)`. -/
noncomputable def dlt (n s i : ℕ) : ℝ := g n s i - g n (s + 1) i

/-! Part A: combinatorial facts (worker P3) -/

namespace P3

lemma g_zero (N i : ℕ) : g N 0 i = (N.choose i : ℝ) := by
  simp [g, shiftedChoose]

end P3

lemma choose_le_choose_add (a b k : ℕ) : a.choose b ≤ (a + k).choose (b + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a.choose b ≤ (a + k).choose (b + k) := ih
      _ ≤ (a + k).choose (b + k) + (a + k).choose (b + k + 1) := Nat.le_add_right _ _
      _ = (a + (k + 1)).choose (b + (k + 1)) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.choose_succ_succ']

lemma shifted_le (N k i : ℕ) (hk : k ≤ N) : shiftedChoose (N - k) i k ≤ N.choose i := by
  unfold shiftedChoose
  split_ifs with h
  · have h1 := choose_le_choose_add (N - k) (i - k) k
    rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel h] at h1
    exact h1
  · exact Nat.zero_le _

lemma inner_le (N k i : ℕ) : innerIndex N k i ≤ (N + 1).choose i := by
  unfold innerIndex
  rcases i with _ | j
  · have h0 : shiftedChoose (N - k) 0 1 = 0 := by simp [shiftedChoose]
    have e1 : (N + 1).choose 0 = N.choose 0 := by simp
    have h1 : N.choose 0 - shiftedChoose (N - k) 0 k ≤ N.choose 0 := Nat.sub_le _ _
    rw [h0, e1]
    omega
  · have h1 : N.choose (j + 1) - shiftedChoose (N - k) (j + 1) k ≤ N.choose (j + 1) :=
      Nat.sub_le _ _
    have h2 : shiftedChoose (N - k) (j + 1) 1 ≤ N.choose j := by
      unfold shiftedChoose
      rw [if_pos (by omega), Nat.add_sub_cancel]
      exact Nat.choose_le_choose j (Nat.sub_le N k)
    rw [Nat.choose_succ_succ']
    omega

lemma M_eq (N i : ℕ) : ((N + 1).choose i : ℝ) = g N 0 i + g N 1 i := by
  rw [P3.g_zero]
  rcases i with _ | j
  · simp [g, shiftedChoose]
  · simp only [g, shiftedChoose]
    rw [if_pos (by omega), Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    ring

lemma L_eq (N k i : ℕ) (hk : k ≤ N) :
    (innerIndex N k i : ℝ) = g N 0 i - g (N - k) k i + g (N - k) 1 i := by
  unfold innerIndex
  rw [Nat.cast_add, Nat.cast_sub (shifted_le N k i hk), P3.g_zero]
  simp only [g]

lemma D_eq (N k i : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    2 * (innerIndex N k i : ℝ) - ((N + 1).choose i : ℝ) =
      dlt N 0 i + 2 * ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i := by
  have hs : ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i = g (N - k) 1 i - g (N - k) k i := by
    have h := Finset.sum_range_sub' (fun s => g (N - k) (s + 1) i) (k - 1)
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    simp only [hk', zero_add] at h
    rw [← h]
    rfl
  rw [L_eq N k i hk, M_eq N i, hs]
  simp only [dlt]
  ring

lemma g_le (n s N i : ℕ) (h : n + s ≤ N) : g (n + 1) s i ≤ ((N + 1).choose i : ℝ) := by
  unfold g shiftedChoose
  split_ifs with hs
  · rw [Nat.cast_le]
    have h1 := choose_le_choose_add (n + 1) (i - s) s
    rw [Nat.sub_add_cancel hs] at h1
    exact le_trans h1 (Nat.choose_le_choose i (by omega))
  · exact_mod_cast Nat.zero_le _

/-! Part B: the second binomial moment (worker P2) -/

namespace P2

lemma g_lt (m s i : ℕ) (h : i < s) : g m s i = 0 := by
  unfold g shiftedChoose
  simp [Nat.not_le.mpr h]

lemma g_add (m s j : ℕ) : g m s (s + j) = (m.choose j : ℝ) := by
  unfold g shiftedChoose
  simp

lemma g_nonneg (m s i : ℕ) : 0 ≤ g m s i := by
  unfold g
  exact Nat.cast_nonneg _

end P2

lemma variance (m : ℕ) (x : ℝ) :
    ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (x - 2 * j) ^ 2 = 2 ^ m * ((x - m) ^ 2 + m) := by
  induction m generalizing x with
  | zero => simp
  | succ n ih =>
    have h := Finset.sum_choose_succ_mul (R := ℝ) (fun i _ => (x - 2 * (i : ℝ)) ^ 2) n
    rw [show n + 1 + 1 = n + 2 from rfl, h]
    have h2 : ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (x - 2 * ((i + 1 : ℕ) : ℝ)) ^ 2
        = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ((x - 2) - 2 * (i : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    rw [h2, ih x, ih (x - 2)]
    push_cast
    ring

lemma shifted_variance (m s R : ℕ) :
    ∑ i ∈ range R, g m s i * ((m : ℝ) + 2 * s - 2 * i) ^ 2 ≤ (m : ℝ) * 2 ^ m := by
  set F : ℕ → ℝ := fun i => g m s i * ((m : ℝ) + 2 * s - 2 * i) ^ 2 with hF
  have hnn : ∀ i, 0 ≤ F i := fun i => mul_nonneg (P2.g_nonneg m s i) (sq_nonneg _)
  have h1 : ∑ i ∈ range R, F i ≤ ∑ i ∈ range (s + (m + 1) + R), F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact hnn i
  have h2 : ∑ i ∈ range (s + (m + 1) + R), F i =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ((m : ℝ) - 2 * j) ^ 2 := by
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have ha : ∑ i ∈ range s, F i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [hF]
      rw [P2.g_lt m s i (Finset.mem_range.mp hi)]
      ring
    have hb : ∑ x ∈ range R, F (s + (m + 1) + x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp only [hF]
      rw [show s + (m + 1) + x = s + (m + 1 + x) by omega, P2.g_add,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hc : ∑ x ∈ range (m + 1), F (s + x) =
        ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ((m : ℝ) - 2 * j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [hF]
      rw [P2.g_add]
      push_cast
      ring
    rw [ha, hb, hc]
    ring
  calc ∑ i ∈ range R, F i ≤ _ := h1
    _ = _ := h2
    _ = (m : ℝ) * 2 ^ m := by
      rw [variance m m]
      ring

/-! Part C: first differences (worker P4) -/

namespace P4

lemma key (n j : ℕ) :
    ((n : ℝ) + 1) * ((n.choose (j + 1) : ℝ) - (n.choose j : ℝ)) =
      ((n + 1).choose (j + 1) : ℝ) * ((n : ℝ) - 1 - 2 * j) := by
  rcases le_or_gt j n with hj | hj
  · have h1 : ((n : ℝ) + 1) * (n.choose j : ℝ) = ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    have h2 : (n.choose (j + 1) : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose (j + 1) : ℝ) * ((n : ℝ) - j) := by
      have e := Nat.choose_mul_succ_eq n (j + 1)
      rw [show n + 1 - (j + 1) = n - j by omega] at e
      have e' : ((n.choose (j + 1) * (n + 1) : ℕ) : ℝ) =
          (((n + 1).choose (j + 1) * (n - j) : ℕ) : ℝ) := by rw [e]
      push_cast [Nat.cast_sub hj] at e'
      linarith
    linear_combination h2 - h1
  · have a : n.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have b : n.choose j = 0 := Nat.choose_eq_zero_of_lt hj
    have c : (n + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [a, b, c]

end P4

lemma dlt_identity (n s i : ℕ) :
    ((n : ℝ) + 1) * dlt n s i = g (n + 1) s i * ((n : ℝ) + 1 + 2 * s - 2 * i) := by
  unfold dlt g shiftedChoose
  rcases lt_trichotomy i s with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · subst h
    rw [if_pos (le_refl _), if_neg (by omega), if_pos (le_refl _)]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = s + j + 1 := ⟨i - s - 1, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [show s + j + 1 - s = j + 1 by omega, show s + j + 1 - (s + 1) = j by omega]
    have := P4.key n j
    push_cast
    linear_combination this

lemma dlt_sum (n s N : ℕ) (h : n + s ≤ N) :
    ∑ i ∈ range (N + 1), dlt n s i ^ 2 / ((N + 1).choose i : ℝ) ≤ 2 ^ (n + 1) / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hv := shifted_variance (n + 1) s (N + 1)
  push_cast at hv
  have step : ∀ i ∈ range (N + 1), dlt n s i ^ 2 / ((N + 1).choose i : ℝ) ≤
      g (n + 1) s i * ((n : ℝ) + 1 + 2 * s - 2 * i) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    intro i hi
    have hi' : i ≤ N + 1 := by
      rw [Finset.mem_range] at hi
      omega
    have hc : (0 : ℝ) < ((N + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
    have hg0 : (0 : ℝ) ≤ g (n + 1) s i := by
      unfold g
      positivity
    have hgc := g_le n s N i h
    have hd : dlt n s i = g (n + 1) s i * ((n : ℝ) + 1 + 2 * s - 2 * i) / ((n : ℝ) + 1) := by
      rw [eq_div_iff hn.ne', mul_comm]
      exact dlt_identity n s i
    have hq : g (n + 1) s i ^ 2 / ((N + 1).choose i : ℝ) ≤ g (n + 1) s i := by
      rw [div_le_iff₀ hc]
      nlinarith
    calc dlt n s i ^ 2 / ((N + 1).choose i : ℝ)
        = (g (n + 1) s i ^ 2 / ((N + 1).choose i : ℝ)) *
            (((n : ℝ) + 1 + 2 * s - 2 * i) ^ 2 / ((n : ℝ) + 1) ^ 2) := by
          rw [hd, div_pow, mul_pow]
          field_simp
      _ ≤ g (n + 1) s i * (((n : ℝ) + 1 + 2 * s - 2 * i) ^ 2 / ((n : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_right hq
          positivity
      _ = g (n + 1) s i * ((n : ℝ) + 1 + 2 * s - 2 * i) ^ 2 / ((n : ℝ) + 1) ^ 2 := by ring
  calc ∑ i ∈ range (N + 1), dlt n s i ^ 2 / ((N + 1).choose i : ℝ)
      ≤ ∑ i ∈ range (N + 1),
          g (n + 1) s i * ((n : ℝ) + 1 + 2 * s - 2 * i) ^ 2 / ((n : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum step
    _ = (∑ i ∈ range (N + 1), g (n + 1) s i * ((n : ℝ) + 1 + 2 * s - 2 * i) ^ 2) /
          ((n : ℝ) + 1) ^ 2 := by rw [Finset.sum_div]
    _ ≤ ((n : ℝ) + 1) * 2 ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
        apply div_le_div_of_nonneg_right hv
        positivity
    _ = 2 ^ (n + 1) / ((n : ℝ) + 1) := by
        field_simp

/-! Part D: entropy bounds for one binomial coefficient (worker P1) -/

namespace P1

lemma key_gen (C0 C1 L b e j : ℕ) (h1 : C1 * (j + 1) = C0 * (e + 1)) :
    C0 * L ^ j * b ^ (e + 1) * ((e + 1) * L) = C1 * L ^ (j + 1) * b ^ e * ((j + 1) * b) := by
  calc C0 * L ^ j * b ^ (e + 1) * ((e + 1) * L)
      = (C0 * (e + 1)) * L ^ (j + 1) * b ^ (e + 1) := by ring
    _ = (C1 * (j + 1)) * L ^ (j + 1) * b ^ (e + 1) := by rw [h1]
    _ = C1 * L ^ (j + 1) * b ^ e * ((j + 1) * b) := by ring

lemma key_a (M L j : ℕ) (hj : j < M) :
    M.choose j * L ^ j * (M - L) ^ (M - j) * ((M - j) * L) =
      M.choose (j + 1) * L ^ (j + 1) * (M - L) ^ (M - (j + 1)) * ((j + 1) * (M - L)) := by
  have he : M - j = (M - (j + 1)) + 1 := by omega
  have h1 := Nat.choose_succ_right_eq M j
  rw [he] at h1 ⊢
  exact P1.key_gen _ _ _ _ _ _ h1

lemma step_up (M L j : ℕ) (hL : L ≤ M) (hj : j < L) :
    M.choose j * L ^ j * (M - L) ^ (M - j) ≤
      M.choose (j + 1) * L ^ (j + 1) * (M - L) ^ (M - (j + 1)) := by
  have hk := P1.key_a M L j (by omega)
  have hle : (j + 1) * (M - L) ≤ (M - j) * L := by
    calc (j + 1) * (M - L) ≤ L * (M - j) := Nat.mul_le_mul (by omega) (by omega)
      _ = (M - j) * L := Nat.mul_comm _ _
  have hpos : 0 < (M - j) * L := Nat.mul_pos (by omega) (by omega)
  apply le_of_mul_le_mul_right _ hpos
  rw [hk]
  exact Nat.mul_le_mul_left _ hle

lemma step_down (M L j : ℕ) (hLj : L ≤ j) (hj : j < M) :
    M.choose (j + 1) * L ^ (j + 1) * (M - L) ^ (M - (j + 1)) ≤
      M.choose j * L ^ j * (M - L) ^ (M - j) := by
  have hk := P1.key_a M L j hj
  have hle : (M - j) * L ≤ (j + 1) * (M - L) := by
    calc (M - j) * L ≤ (M - L) * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (j + 1) * (M - L) := Nat.mul_comm _ _
  have hpos : 0 < (j + 1) * (M - L) := Nat.mul_pos (by omega) (by omega)
  apply le_of_mul_le_mul_right _ hpos
  rw [← hk]
  exact Nat.mul_le_mul_left _ hle

lemma pow_self_ne (n : ℕ) : ((n : ℝ)) ^ n ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · exact pow_ne_zero _ (by exact_mod_cast h.ne')

lemma ent (a m : ℝ) (ha : 0 ≤ a) (hm : 0 < m) :
    a * (Real.log 2 + Real.log a - Real.log m) ≤ a * (2 * a / m - 1) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hx : 0 < 2 * a / m := by positivity
    have h2a : (2 : ℝ) * a ≠ 0 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div h2a hm.ne', Real.log_mul two_ne_zero h.ne'] at h1
    exact mul_le_mul_of_nonneg_left h1 h.le

end P1

lemma max_term (M L j : ℕ) (hL : L ≤ M) (hj : j ≤ M) :
    M.choose j * L ^ j * (M - L) ^ (M - j) ≤ M.choose L * L ^ L * (M - L) ^ (M - L) := by
  have up : ∀ d, d ≤ L → M.choose (L - d) * L ^ (L - d) * (M - L) ^ (M - (L - d)) ≤
      M.choose L * L ^ L * (M - L) ^ (M - L) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have h1 := P1.step_up M L (L - (d + 1)) hL (by omega)
      have h2 : L - (d + 1) + 1 = L - d := by omega
      rw [h2] at h1
      exact le_trans h1 (ih (by omega))
  have down : ∀ i, L ≤ i → i ≤ M → M.choose i * L ^ i * (M - L) ^ (M - i) ≤
      M.choose L * L ^ L * (M - L) ^ (M - L) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      exact le_rfl
    | succ n hn ih =>
      intro hn1
      exact le_trans (P1.step_down M L n hn (by omega)) (ih (by omega))
  rcases le_or_gt j L with h | h
  · have := up (L - j) (by omega)
    rwa [Nat.sub_sub_self h] at this
  · exact down j h.le hj

lemma pow_le_choose (M L : ℕ) (hL : L ≤ M) :
    M ^ M ≤ (M + 1) * (M.choose L * L ^ L * (M - L) ^ (M - L)) := by
  have h : M ^ M = ∑ j ∈ range (M + 1), L ^ j * (M - L) ^ (M - j) * M.choose j := by
    have h0 := add_pow L (M - L) M
    simp only [Nat.cast_id] at h0
    rw [Nat.add_sub_of_le hL] at h0
    exact h0
  rw [h]
  calc ∑ j ∈ range (M + 1), L ^ j * (M - L) ^ (M - j) * M.choose j
      ≤ (range (M + 1)).card • (M.choose L * L ^ L * (M - L) ^ (M - L)) := by
        apply Finset.sum_le_card_nsmul
        intro j hj
        have hjM : j ≤ M := by
          rw [Finset.mem_range] at hj
          omega
        calc L ^ j * (M - L) ^ (M - j) * M.choose j
            = M.choose j * L ^ j * (M - L) ^ (M - j) := by ring
          _ ≤ M.choose L * L ^ L * (M - L) ^ (M - L) := max_term M L j hL hjM
    _ = (M + 1) * (M.choose L * L ^ L * (M - L) ^ (M - L)) := by
        rw [Finset.card_range, smul_eq_mul]

lemma log_choose_lower (M L : ℕ) (hL : L ≤ M) :
    (M : ℝ) * Real.log 2 - (2 * (L : ℝ) - M) ^ 2 / M - Real.log ((M : ℝ) + 1) ≤
      Real.log (M.choose L : ℝ) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have h0 : L = 0 := by omega
    subst h0
    simp
  · have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have hc : (0 : ℝ) < (M.choose L : ℝ) := by exact_mod_cast Nat.choose_pos hL
    have hR : ((M : ℝ)) ^ M ≤
        ((M : ℝ) + 1) * ((M.choose L : ℝ) * (L : ℝ) ^ L * ((M - L : ℕ) : ℝ) ^ (M - L)) := by
      have := pow_le_choose M L hL
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) hR
    have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have ha : (L : ℝ) ^ L ≠ 0 := P1.pow_self_ne L
    have hb : ((M - L : ℕ) : ℝ) ^ (M - L) ≠ 0 := P1.pow_self_ne (M - L)
    have hca : (M.choose L : ℝ) * (L : ℝ) ^ L ≠ 0 := mul_ne_zero hc.ne' ha
    have hcab : (M.choose L : ℝ) * (L : ℝ) ^ L * ((M - L : ℕ) : ℝ) ^ (M - L) ≠ 0 :=
      mul_ne_zero hca hb
    rw [Real.log_mul h1 hcab, Real.log_mul hca hb, Real.log_mul hc.ne' ha] at hlog
    simp only [Real.log_pow] at hlog
    rw [Nat.cast_sub hL] at hlog
    have hLM : (L : ℝ) ≤ M := by exact_mod_cast hL
    have eA := P1.ent (L : ℝ) (M : ℝ) (Nat.cast_nonneg L) hm
    have eB := P1.ent ((M : ℝ) - L) (M : ℝ) (by linarith) hm
    have hm0 : (M : ℝ) ≠ 0 := hm.ne'
    have hid : (L : ℝ) * (2 * L / M - 1) + ((M : ℝ) - L) * (2 * ((M : ℝ) - L) / M - 1) =
        (2 * (L : ℝ) - M) ^ 2 / M := by
      field_simp
      ring
    linarith

lemma log_choose_upper (M L : ℕ) : Real.log (M.choose L : ℝ) ≤ M * Real.log 2 := by
  rcases Nat.eq_zero_or_pos (M.choose L) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg (by norm_num))
  · have hc : (M.choose L : ℝ) ≤ 2 ^ M := by exact_mod_cast Nat.choose_le_two_pow M L
    calc Real.log (M.choose L : ℝ) ≤ Real.log (2 ^ M) :=
          Real.log_le_log (by exact_mod_cast h) hc
      _ = M * Real.log 2 := Real.log_pow 2 M

/-! Part E: summing over `i` (worker P5) -/

namespace P5

lemma sq_add_two_mul_le (a b : ℝ) : (a + 2 * b) ^ 2 ≤ 2 * a ^ 2 + 8 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b)]

end P5

lemma sumM (N : ℕ) : ∑ i ∈ range (N + 1), ((N + 1).choose i : ℝ) = 2 ^ (N + 1) - 1 := by
  have h := Nat.sum_range_choose (N + 1)
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  have h2 : ((∑ i ∈ range (N + 1), (N + 1).choose i : ℕ) : ℝ) + 1 = 2 ^ (N + 1) := by
    exact_mod_cast h
  push_cast at h2
  linarith

lemma sumLog (N : ℕ) :
    ∑ i ∈ range (N + 1), Real.log (((N + 1).choose i : ℝ) + 1) ≤
      ((N : ℝ) + 1) * ((N : ℝ) + 2) * Real.log 2 := by
  have hterm : ∀ i ∈ range (N + 1),
      Real.log (((N + 1).choose i : ℝ) + 1) ≤ ((N : ℝ) + 2) * Real.log 2 := by
    intro i _
    have h1 : ((N + 1).choose i : ℝ) ≤ 2 ^ (N + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (N + 1) i
    have h3 : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
    have h2 : ((N + 1).choose i : ℝ) + 1 ≤ 2 ^ (N + 2) := by
      calc ((N + 1).choose i : ℝ) + 1 ≤ 2 ^ (N + 1) + 2 ^ (N + 1) := by linarith
        _ = 2 ^ (N + 2) := by ring
    have hpos : (0 : ℝ) < ((N + 1).choose i : ℝ) + 1 := by positivity
    calc Real.log (((N + 1).choose i : ℝ) + 1) ≤ Real.log (2 ^ (N + 2)) :=
          Real.log_le_log hpos h2
      _ = ((N + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = ((N : ℝ) + 2) * Real.log 2 := by push_cast; ring
  calc ∑ i ∈ range (N + 1), Real.log (((N + 1).choose i : ℝ) + 1)
      ≤ ∑ i ∈ range (N + 1), ((N : ℝ) + 2) * Real.log 2 := Finset.sum_le_sum hterm
    _ = ((N : ℝ) + 1) * ((N : ℝ) + 2) * Real.log 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

lemma logSum_upper (N k : ℕ) : logSum N k ≤ 2 ^ (N + 1) * Real.log 2 := by
  unfold logSum
  calc ∑ i ∈ range (N + 1), Real.log (((N + 1).choose i).choose (innerIndex N k i) : ℝ)
      ≤ ∑ i ∈ range (N + 1), ((N + 1).choose i : ℝ) * Real.log 2 :=
        Finset.sum_le_sum (fun i _ => log_choose_upper _ _)
    _ = (2 ^ (N + 1) - 1) * Real.log 2 := by rw [← Finset.sum_mul, sumM]
    _ ≤ 2 ^ (N + 1) * Real.log 2 := by
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith

lemma sumD (N k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    ∑ i ∈ range (N + 1),
        (2 * (innerIndex N k i : ℝ) - ((N + 1).choose i : ℝ)) ^ 2 / ((N + 1).choose i : ℝ) ≤
      (2 + 8 * ((k : ℝ) - 1) ^ 2) * 2 ^ (N + 1) / ((N : ℝ) - k + 1) := by
  have hkR : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hden : (0 : ℝ) < (N : ℝ) - k + 1 := by linarith
  have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]
    simp
  have hNk : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := by
    rw [Nat.cast_sub hk]
  have hK : (0 : ℝ) ≤ 8 * ((k - 1 : ℕ) : ℝ) := by positivity
  have hterm : ∀ i ∈ range (N + 1),
      (2 * (innerIndex N k i : ℝ) - ((N + 1).choose i : ℝ)) ^ 2 / ((N + 1).choose i : ℝ) ≤
        2 * (dlt N 0 i ^ 2 / ((N + 1).choose i : ℝ)) +
          8 * ((k - 1 : ℕ) : ℝ) *
            ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) := by
    intro i _
    rw [D_eq N k i hk1 hk]
    have hc : (0 : ℝ) ≤ ((N + 1).choose i : ℝ) := Nat.cast_nonneg _
    have hB := sq_sum_le_card_mul_sum_sq (s := range (k - 1))
      (f := fun s => dlt (N - k) (s + 1) i)
    rw [Finset.card_range] at hB
    have h1 := P5.sq_add_two_mul_le (dlt N 0 i) (∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i)
    have key : (dlt N 0 i + 2 * ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i) ^ 2 ≤
        2 * dlt N 0 i ^ 2 +
          8 * ((k - 1 : ℕ) : ℝ) * ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i ^ 2 := by
      linarith
    calc (dlt N 0 i + 2 * ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i) ^ 2 /
          ((N + 1).choose i : ℝ)
        ≤ (2 * dlt N 0 i ^ 2 +
          8 * ((k - 1 : ℕ) : ℝ) * ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i ^ 2) /
            ((N + 1).choose i : ℝ) := div_le_div_of_nonneg_right key hc
      _ = 2 * (dlt N 0 i ^ 2 / ((N + 1).choose i : ℝ)) +
          8 * ((k - 1 : ℕ) : ℝ) *
            ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) := by
        rw [add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
  have hX : ∑ i ∈ range (N + 1), dlt N 0 i ^ 2 / ((N + 1).choose i : ℝ) ≤
      2 ^ (N + 1) / ((N : ℝ) - k + 1) := by
    have h := dlt_sum N 0 N (by omega)
    have h' : (2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1) ≤ 2 ^ (N + 1) / ((N : ℝ) - k + 1) :=
      div_le_div_of_nonneg_left (by positivity) hden (by linarith)
    linarith
  have hY : ∀ s ∈ range (k - 1),
      ∑ i ∈ range (N + 1), dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) ≤
        2 ^ (N + 1) / ((N : ℝ) - k + 1) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    have h := dlt_sum (N - k) (s + 1) N (by omega)
    rw [hNk] at h
    have hp : (2 : ℝ) ^ (N - k + 1) ≤ 2 ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h' : (2 : ℝ) ^ (N - k + 1) / ((N : ℝ) - k + 1) ≤ 2 ^ (N + 1) / ((N : ℝ) - k + 1) :=
      div_le_div_of_nonneg_right hp hden.le
    linarith
  have hswap : ∑ i ∈ range (N + 1), ∑ s ∈ range (k - 1),
        dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) =
      ∑ s ∈ range (k - 1), ∑ i ∈ range (N + 1),
        dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) := Finset.sum_comm
  have hS2 : ∑ i ∈ range (N + 1), ∑ s ∈ range (k - 1),
        dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * (2 ^ (N + 1) / ((N : ℝ) - k + 1)) := by
    rw [hswap]
    calc ∑ s ∈ range (k - 1), ∑ i ∈ range (N + 1),
          dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ)
        ≤ ∑ s ∈ range (k - 1), (2 : ℝ) ^ (N + 1) / ((N : ℝ) - k + 1) :=
          Finset.sum_le_sum hY
      _ = ((k - 1 : ℕ) : ℝ) * (2 ^ (N + 1) / ((N : ℝ) - k + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑ i ∈ range (N + 1),
        (2 * (innerIndex N k i : ℝ) - ((N + 1).choose i : ℝ)) ^ 2 / ((N + 1).choose i : ℝ)
      ≤ ∑ i ∈ range (N + 1), (2 * (dlt N 0 i ^ 2 / ((N + 1).choose i : ℝ)) +
          8 * ((k - 1 : ℕ) : ℝ) *
            ∑ s ∈ range (k - 1), dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ i ∈ range (N + 1), dlt N 0 i ^ 2 / ((N + 1).choose i : ℝ) +
          8 * ((k - 1 : ℕ) : ℝ) * ∑ i ∈ range (N + 1), ∑ s ∈ range (k - 1),
            dlt (N - k) (s + 1) i ^ 2 / ((N + 1).choose i : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (2 ^ (N + 1) / ((N : ℝ) - k + 1)) +
          8 * ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (2 ^ (N + 1) / ((N : ℝ) - k + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
          (mul_le_mul_of_nonneg_left hS2 hK)
    _ = (2 + 8 * ((k : ℝ) - 1) ^ 2) * 2 ^ (N + 1) / ((N : ℝ) - k + 1) := by
        rw [hk1R]
        ring

lemma logSum_lower (N k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    2 ^ (N + 1) * Real.log 2 - Real.log 2
        - (2 + 8 * ((k : ℝ) - 1) ^ 2) * 2 ^ (N + 1) / ((N : ℝ) - k + 1)
        - ((N : ℝ) + 1) * ((N : ℝ) + 2) * Real.log 2 ≤ logSum N k := by
  have hterm : ∀ i ∈ range (N + 1),
      ((N + 1).choose i : ℝ) * Real.log 2
        - (2 * (innerIndex N k i : ℝ) - ((N + 1).choose i : ℝ)) ^ 2 / ((N + 1).choose i : ℝ)
        - Real.log (((N + 1).choose i : ℝ) + 1)
      ≤ Real.log (((N + 1).choose i).choose (innerIndex N k i) : ℝ) :=
    fun i _ => log_choose_lower _ _ (inner_le N k i)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sumM] at hsum
  have h1 := sumD N k hk1 hk
  have h2 := sumLog N
  unfold logSum
  linarith

/-! Part F: the limit (lead) -/

lemma main_proof : ∀ k : ℕ, 0 < k →
    Tendsto (fun N : ℕ ↦ logSum N k / ((2 : ℝ) ^ (N + 1) * Real.log 2))
      atTop (𝓝 1) := by
  intro k hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 2 + 8 * ((k : ℝ) - 1) ^ 2 with hc
  -- the three error terms
  have t1 : Tendsto (fun N : ℕ ↦ 1 / (2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)
    refine h.inv_tendsto_atTop.congr' (Eventually.of_forall fun N ↦ ?_)
    simp [one_div]
  have hlin : Tendsto (fun N : ℕ ↦ ((N : ℝ) - k + 1) * Real.log 2) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (1 - (k : ℝ))
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.atTop_mul_const hl2
    refine h2.congr' (Eventually.of_forall fun N ↦ ?_)
    simp only
    ring
  have t2 : Tendsto (fun N : ℕ ↦ c / (((N : ℝ) - k + 1) * Real.log 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin
  have t3 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * ((N : ℝ) + 2) / (2 : ℝ) ^ (N + 1))
      atTop (𝓝 0) := by
    have a2 := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)
    have a1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).comp
      (tendsto_add_atTop_nat 1)
    have h := a2.add a1
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun N ↦ ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  have hlow : Tendsto (fun N : ℕ ↦ 1 - 1 / (2 : ℝ) ^ (N + 1)
      - c / (((N : ℝ) - k + 1) * Real.log 2)
      - ((N : ℝ) + 1) * ((N : ℝ) + 2) / (2 : ℝ) ^ (N + 1)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub t1).sub t2 |>.sub t3
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with N hN
    have hpos : (0 : ℝ) < (N : ℝ) - k + 1 := by
      have : (k : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hden : (0 : ℝ) < (2 : ℝ) ^ (N + 1) * Real.log 2 := by positivity
    have hL := logSum_lower N k hk hN
    rw [le_div_iff₀ hden]
    have e : (1 - 1 / (2 : ℝ) ^ (N + 1) - c / (((N : ℝ) - k + 1) * Real.log 2)
        - ((N : ℝ) + 1) * ((N : ℝ) + 2) / (2 : ℝ) ^ (N + 1)) * ((2 : ℝ) ^ (N + 1) * Real.log 2)
        = 2 ^ (N + 1) * Real.log 2 - Real.log 2
          - c * 2 ^ (N + 1) / ((N : ℝ) - k + 1)
          - ((N : ℝ) + 1) * ((N : ℝ) + 2) * Real.log 2 := by
      field_simp
    rw [e]
    exact hL
  · refine Eventually.of_forall fun N ↦ ?_
    have hden : (0 : ℝ) < (2 : ℝ) ^ (N + 1) * Real.log 2 := by positivity
    rw [div_le_one hden]
    exact logSum_upper N k

end Sol308969

open Sol308969 in
theorem OMA.solution : type_of% @OMA.S_mo_308969.main := main_proof
