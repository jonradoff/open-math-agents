import OMAStatements.S_mo_362791

open Finset

namespace Sol362791

open OMA.S_mo_362791

/-- Length of the band `(n/(n+1), (n+1)/(n+2)]` of values of `a/s`. For `n = 0` it is `1/2`. -/
noncomputable def w (n : ℕ) : ℝ := 1 / (((n:ℝ)+1)*((n:ℝ)+2))

/-- All numerators `a < s` (not necessarily coprime to `s`) in the band. -/
def allCount (n s : ℕ) : ℕ := ((Finset.range s).filter (inBand n s)).card

/-- Error budget after `j` complete diagonals. -/
noncomputable def E (j : ℕ) : ℝ := ((j:ℝ)+1) * (1 + Real.log ((j:ℝ)+1)) + ((j:ℝ) + 2)

/-! ## W1: grouping numerators by their gcd with `s` -/

namespace W1

theorem inBand_mul (n g s a : ℕ) (hg : 0 < g) :
    inBand n (g * s) (g * a) ↔ inBand n s a := by
  unfold inBand
  have e0 : g * s - g * a = g * (s - a) := (Nat.mul_sub g s a).symm
  have e1 : n * (g * (s - a)) = g * (n * (s - a)) := by ring
  have e2 : (n + 1) * (g * (s - a)) = g * ((n + 1) * (s - a)) := by ring
  rw [e0, e1, e2, mul_lt_mul_iff_right₀ hg, mul_le_mul_iff_right₀ hg]

theorem rowCount_div (n s g : ℕ) (hg : g ∣ s) (hs : 0 < s) :
    rowCount n (s / g) =
      (((range s).filter (inBand n s)).filter (fun a => s.gcd a = g)).card := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg hs
  obtain ⟨x, rfl⟩ := hg
  rw [Nat.mul_div_cancel_left x hg0]
  unfold rowCount numerators
  apply Finset.card_bij (fun k _ => g * k)
  · intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    refine ⟨⟨by gcongr, (inBand_mul n g x a hg0).2 h3⟩, ?_⟩
    rw [Nat.gcd_mul_left, h2.gcd_eq_one, mul_one]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hg0 h
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    have hdvd : g ∣ b := by rw [← hb3]; exact Nat.gcd_dvd_right _ _
    obtain ⟨q, rfl⟩ := hdvd
    refine ⟨q, ?_, rfl⟩
    simp only [mem_filter, mem_range]
    refine ⟨⟨(mul_lt_mul_iff_right₀ hg0).1 hb1, ?_⟩, (inBand_mul n g x q hg0).1 hb2⟩
    rwa [Nat.gcd_mul_left, mul_eq_left₀ hg0.ne'] at hb3

end W1

theorem sum_rowCount_divisors (n s : ℕ) (hs : 0 < s) :
    ∑ d ∈ s.divisors, rowCount n d = allCount n s := by
  rw [← Nat.sum_div_divisors s (rowCount n)]
  unfold allCount
  rw [card_eq_sum_card_fiberwise (f := fun a => s.gcd a) (t := s.divisors)
    (fun x _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left s x, hs.ne'⟩)]
  exact sum_congr rfl fun g hg => W1.rowCount_div n s g (Nat.dvd_of_mem_divisors hg) hs

/-! ## W2: counting integers in the band -/

namespace W2

theorem mem_iff (n s a : ℕ) :
    (a < s ∧ inBand n s a) ↔ (n*s/(n+1) < a ∧ a ≤ (n+1)*s/(n+2)) := by
  unfold inBand
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.le_div_iff_mul_le (by omega)]
  constructor
  · rintro ⟨has, h1, h2⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = a + t := ⟨s - a, by omega⟩
    rw [Nat.add_sub_cancel_left] at h1 h2
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have has : a < s := by
      by_contra hc
      push Not at hc
      nlinarith
    obtain ⟨t, rfl⟩ : ∃ t, s = a + t := ⟨s - a, by omega⟩
    refine ⟨has, ?_, ?_⟩ <;> rw [Nat.add_sub_cancel_left] <;> nlinarith

theorem div_le (n s : ℕ) : n*s/(n+1) ≤ (n+1)*s/(n+2) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h := Nat.div_mul_le_self (n*s) (n+1)
  have hL : n*s/(n+1) ≤ s := by
    have h3 : n*s/(n+1) ≤ (n+1)*s/(n+1) := Nat.div_le_div_right (by nlinarith)
    rwa [Nat.mul_div_cancel_left s (by omega)] at h3
  nlinarith

theorem real_bound (n s : ℕ) :
    |((((n+1)*s/(n+2) : ℕ) : ℝ) - ((n*s/(n+1) : ℕ) : ℝ)) - w n * (s : ℝ)| ≤ 1 := by
  have hA := Nat.div_add_mod (n*s) (n+1)
  have hB := Nat.div_add_mod ((n+1)*s) (n+2)
  have hr1 := Nat.mod_lt (n*s) (show n+1 > 0 by omega)
  have hr2 := Nat.mod_lt ((n+1)*s) (show n+2 > 0 by omega)
  generalize n*s/(n+1) = q1 at *
  generalize (n+1)*s/(n+2) = q2 at *
  generalize n*s % (n+1) = r1 at *
  generalize (n+1)*s % (n+2) = r2 at *
  have hA' : ((n:ℝ)+1) * q1 + r1 = n * s := by exact_mod_cast hA
  have hB' : ((n:ℝ)+2) * q2 + r2 = (n+1) * s := by exact_mod_cast hB
  have hr1' : (r1:ℝ) < n + 1 := by exact_mod_cast hr1
  have hr2' : (r2:ℝ) < n + 2 := by exact_mod_cast hr2
  have h1 : (0:ℝ) < n+1 := by positivity
  have h2 : (0:ℝ) < n+2 := by positivity
  have eq1 : (q1:ℝ) = (n*s - r1)/(n+1) := by
    rw [eq_div_iff h1.ne']; linarith
  have eq2 : (q2:ℝ) = ((n+1)*s - r2)/(n+2) := by
    rw [eq_div_iff h2.ne']; linarith
  have key : ((q2:ℝ) - q1) - w n * s = r1/(n+1) - r2/(n+2) := by
    rw [eq1, eq2]
    unfold w
    field_simp
    ring
  rw [key, abs_sub_le_iff]
  have e1 : (r1:ℝ)/(n+1) < 1 := by rw [div_lt_one h1]; exact hr1'
  have e2 : (r2:ℝ)/(n+2) < 1 := by rw [div_lt_one h2]; exact hr2'
  have e3 : 0 ≤ (r1:ℝ)/(n+1) := by positivity
  have e4 : 0 ≤ (r2:ℝ)/(n+2) := by positivity
  constructor <;> linarith

end W2

theorem allCount_abs (n s : ℕ) : |(allCount n s : ℝ) - w n * (s : ℝ)| ≤ 1 := by
  have hset : (Finset.range s).filter (inBand n s) =
      Finset.Ioc (n*s/(n+1)) ((n+1)*s/(n+2)) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact W2.mem_iff n s a
  have hle : n*s/(n+1) ≤ (n+1)*s/(n+2) := W2.div_le n s
  have hcount : (allCount n s : ℝ) =
      (((n+1)*s/(n+2) : ℕ) : ℝ) - ((n*s/(n+1) : ℕ) : ℝ) := by
    unfold allCount
    rw [hset, Nat.card_Ioc, Nat.cast_sub hle]
  rw [hcount]
  exact W2.real_bound n s

/-! ## W4: divisor-sum bound, totient-sum lower bound, `cumulative` as a totient sum -/

namespace W4

theorem sum_Ioc_id_two (M : ℕ) : (∑ n ∈ Ioc 0 M, n) * 2 = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), add_mul, ih]
    ring

theorem sum_totient_mul_div (M : ℕ) :
    ∑ d ∈ Ioc 0 M, d.totient * (M / d) = ∑ n ∈ Ioc 0 M, n := by
  let f : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
  have hf : ∀ d, f d = d.totient := fun _ => rfl
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum f M
  simp only [ArithmeticFunction.coe_mul_zeta_apply, hf, Nat.sum_totient, Nat.cast_id] at h
  exact h.symm

end W4

theorem sum_card_divisors_le (M : ℕ) :
    ∑ s ∈ Ioc 0 M, (s.divisors.card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have h1 : ∑ s ∈ Ioc 0 M, (s.divisors.card : ℝ) = ∑ s ∈ Ioc 0 M, ((M / s : ℕ) : ℝ) := by
    have := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div M
    simp only [ArithmeticFunction.sigma_zero_apply] at this
    exact_mod_cast this
  have h2 : ∑ s ∈ Ioc 0 M, ((M / s : ℕ) : ℝ) ≤ ∑ s ∈ Ioc 0 M, ((M : ℝ) / (s : ℝ)) :=
    Finset.sum_le_sum fun s _ => Nat.cast_div_le
  have h3 : ∑ s ∈ Ioc 0 M, ((M : ℝ) / (s : ℝ)) = (M : ℝ) * ((harmonic M : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
    have hI : Finset.Icc 1 M = Finset.Ioc 0 M := by ext; simp; omega
    rw [hI]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  have h4 : ((harmonic M : ℚ) : ℝ) ≤ 1 + Real.log M := harmonic_le_one_add_log M
  rw [h1]
  calc _ ≤ _ := h2
    _ = _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg M)

theorem sum_totient_lower (M : ℕ) : M ^ 2 ≤ 12 * ∑ s ∈ Ioc 0 M, s.totient := by
  set S := ∑ s ∈ Ioc 0 M, s.totient with hS
  have hT := W4.sum_totient_mul_div M
  have hG := W4.sum_Ioc_id_two M
  rw [← hT] at hG
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc 0 M) (fun d => 3 * d ≤ M)] at hG
  have hA : ∑ d ∈ (Ioc 0 M).filter (fun d => 3 * d ≤ M), d.totient * (M / d) ≤ (M / 3) * M := by
    have hc : ((Ioc 0 M).filter (fun d => 3 * d ≤ M)).card ≤ M / 3 := by
      calc ((Ioc 0 M).filter (fun d => 3 * d ≤ M)).card ≤ (Ioc 0 (M / 3)).card := by
            apply Finset.card_le_card
            intro d hd
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
            simp only [Finset.mem_Ioc]
            omega
        _ = M / 3 := by simp
    have hle : ∀ d ∈ (Ioc 0 M).filter (fun d => 3 * d ≤ M), d.totient * (M / d) ≤ M := by
      intro d _
      calc d.totient * (M / d) ≤ d * (M / d) := Nat.mul_le_mul_right _ (Nat.totient_le d)
        _ ≤ M := Nat.mul_div_le M d
    calc _ ≤ ((Ioc 0 M).filter (fun d => 3 * d ≤ M)).card • M := Finset.sum_le_card_nsmul _ _ _ hle
      _ = ((Ioc 0 M).filter (fun d => 3 * d ≤ M)).card * M := by rw [smul_eq_mul]
      _ ≤ (M / 3) * M := Nat.mul_le_mul_right _ hc
  have hB : ∑ d ∈ (Ioc 0 M).filter (fun d => ¬ 3 * d ≤ M), d.totient * (M / d) ≤ 2 * S := by
    calc _ ≤ ∑ d ∈ (Ioc 0 M).filter (fun d => ¬ 3 * d ≤ M), 2 * d.totient := by
          apply Finset.sum_le_sum
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
          have h2 : M / d ≤ 2 := by
            rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
            omega
          calc d.totient * (M / d) ≤ d.totient * 2 := Nat.mul_le_mul_left _ h2
            _ = 2 * d.totient := by ring
      _ = 2 * ∑ d ∈ (Ioc 0 M).filter (fun d => ¬ 3 * d ≤ M), d.totient := by rw [Finset.mul_sum]
      _ ≤ 2 * S := by
          apply Nat.mul_le_mul_left
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : (M / 3) * 3 ≤ M := Nat.div_mul_le_self M 3
  have h4 : (M / 3) * M * 3 ≤ M * M := by
    calc (M / 3) * M * 3 = (M / 3) * 3 * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right _ h3
  nlinarith

theorem cumulative_eq (j : ℕ) : cumulative j + 1 = ∑ s ∈ Ioc 0 (j+1), s.totient := by
  induction j with
  | zero => simp [cumulative]
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ← ih]
    simp only [cumulative, Finset.sum_range_succ]
    ring

/-! ## W3: Möbius inversion, per diagonal and summed -/

namespace W3

theorem divsum (n m : ℕ) (hm : 0 < m) :
    ∑ i ∈ m.divisors, ((rowCount n i : ℝ) - w n * (i.totient : ℝ)) =
      (allCount n m : ℝ) - w n * (m : ℝ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ i ∈ m.divisors, (rowCount n i : ℝ)) = (allCount n m : ℝ) := by
    rw [← Nat.cast_sum, sum_rowCount_divisors n m hm]
  have h2 : (∑ i ∈ m.divisors, (i.totient : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Nat.sum_totient m
  rw [h1, h2]

theorem shift_le (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (j : ℕ) :
    ∑ i ∈ range j, a (i+2) ≤ ∑ s ∈ Ioc 0 (j+1), a s := by
  induction j with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Finset.sum_nonneg (fun s _ => ha s)
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_Ioc_succ_top (by omega : 0 ≤ j+1)]
    linarith [ih]

end W3

theorem rowCount_err (n s : ℕ) (hs : 0 < s) :
    |(rowCount n s : ℝ) - w n * (s.totient : ℝ)| ≤ (s.divisors.card : ℝ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun i => (rowCount n i : ℝ) - w n * (i.totient : ℝ))
    (g := fun m => (allCount n m : ℝ) - w n * (m : ℝ))).1 (fun m hm => W3.divsum n m hm) s hs
  rw [← key, Nat.sum_divisorsAntidiagonal (fun a b =>
    ((ArithmeticFunction.moebius a : ℤ) : ℝ) * ((allCount n b : ℝ) - w n * (b : ℝ)))]
  calc _ ≤ ∑ i ∈ s.divisors, |((ArithmeticFunction.moebius i : ℤ) : ℝ) *
          ((allCount n (s / i) : ℝ) - w n * ((s / i : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s.divisors, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul]
        have h1 : |((ArithmeticFunction.moebius x : ℤ) : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 := allCount_abs n (s / x)
        calc _ ≤ (1:ℝ) * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (s.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem prefixSum_err (n j : ℕ) :
    |(∑ i ∈ Finset.range j, (rowCount n (i+2) : ℝ)) - w n * (cumulative j : ℝ)|
      ≤ ((j:ℝ)+1) * (1 + Real.log ((j:ℝ)+1)) := by
  have hc : (cumulative j : ℝ) = ∑ i ∈ range j, ((i+2).totient : ℝ) := by
    unfold cumulative
    push_cast
    rfl
  rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range j, |(rowCount n (i+2) : ℝ) - w n * ((i+2).totient : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range j, ((i+2).divisors.card : ℝ) :=
        Finset.sum_le_sum (fun i _ => rowCount_err n (i+2) (by omega))
    _ ≤ ∑ s ∈ Ioc 0 (j+1), (s.divisors.card : ℝ) :=
        W3.shift_le (fun s => (s.divisors.card : ℝ)) (fun s => Nat.cast_nonneg _) j
    _ ≤ _ := by
        have := sum_card_divisors_le (j+1)
        push_cast at this
        exact this

/-! ## W5: complete diagonals and the last, incomplete one -/

theorem self_le_cumulative (j : ℕ) : j ≤ cumulative j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h : 0 < (j+2).totient := Nat.totient_pos.2 (by omega)
    unfold cumulative at ih ⊢
    rw [Finset.sum_range_succ]
    omega

theorem completed_tendsto : Filter.Tendsto completed Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun J => ⟨cumulative J, fun k hk => ?_⟩
  unfold completed
  exact Nat.le_findGreatest (le_trans (self_le_cumulative J) hk) hk

theorem prefixCount_decomp (n k : ℕ) :
    ∃ p : ℕ, p ≤ completed k + 2 ∧
      prefixCount n k = (∑ i ∈ Finset.range (completed k), rowCount n (i+2)) + p := by
  refine ⟨((((numerators (completed k + 2)).sort (· ≤ ·)).take
    (k - cumulative (completed k))).filter
      (fun a ↦ decide (inBand n (completed k + 2) a))).length, ?_, rfl⟩
  calc _ ≤ (((numerators (completed k + 2)).sort (· ≤ ·)).take
          (k - cumulative (completed k))).length := List.length_filter_le _ _
    _ ≤ ((numerators (completed k + 2)).sort (· ≤ ·)).length := List.length_take_le' _ _
    _ = (numerators (completed k + 2)).card := Finset.length_sort _
    _ ≤ (Finset.range (completed k + 2)).card := Finset.card_filter_le _ _
    _ = completed k + 2 := Finset.card_range _

/-! ## W6: the error is small against the main term -/

namespace W6

theorem lower (j : ℕ) : ((j:ℝ)+1)^2 ≤ 12*((cumulative j : ℝ) + 1) := by
  have h := sum_totient_lower (j+1)
  rw [← cumulative_eq j] at h
  exact_mod_cast h

theorem g_tendsto :
    Filter.Tendsto (fun y : ℝ => 24 * (3 / y + Real.log y / y)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun y : ℝ => 3 / y) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h2 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have := (h1.add h2).const_mul 24
  simpa using this

theorem bound (j : ℕ) (hj : 4 ≤ j) :
    E j / (cumulative j : ℝ) ≤ 24 * (3 / ((j:ℝ)+1) + Real.log ((j:ℝ)+1) / ((j:ℝ)+1)) := by
  have hL := lower j
  have hE : E j = ((j:ℝ)+1) * (1 + Real.log ((j:ℝ)+1)) + (((j:ℝ)+1) + 1) := by
    unfold E; ring
  rw [hE]
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hx5' : 5 ≤ (j:ℝ)+1 := by linarith
  generalize ((j:ℝ)+1) = x at hL hx5' ⊢
  have hx5 : 5 ≤ x := hx5'
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hC : x^2/24 ≤ (cumulative j : ℝ) := by nlinarith
  have hCpos : 0 < (cumulative j:ℝ) := by nlinarith
  rw [div_le_iff₀ hCpos]
  have hx0 : x ≠ 0 := by positivity
  have hu : 24 * (3 / x + Real.log x / x) = 24 * (3 + Real.log x) / x := by
    field_simp
  rw [hu]
  calc x * (1 + Real.log x) + (x + 1) ≤ x * (3 + Real.log x) := by nlinarith
    _ = 24 * (3 + Real.log x) / x * (x^2/24) := by field_simp
    _ ≤ 24 * (3 + Real.log x) / x * (cumulative j : ℝ) := by
      apply mul_le_mul_of_nonneg_left hC
      apply div_nonneg <;> linarith

end W6

theorem E_div_cumulative_tendsto :
    Filter.Tendsto (fun j : ℕ => E j / (cumulative j : ℝ)) Filter.atTop (nhds 0) := by
  have hx : Filter.Tendsto (fun j : ℕ => (j:ℝ)+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hu := W6.g_tendsto.comp hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with j
    apply div_nonneg
    · unfold E
      have : 0 ≤ Real.log ((j:ℝ)+1) :=
        Real.log_nonneg (by linarith [show (0:ℝ) ≤ j from Nat.cast_nonneg j])
      positivity
    · positivity
  · rw [Filter.eventually_atTop]
    exact ⟨4, fun j hj => W6.bound j hj⟩

/-! ## Lead: assembly -/

theorem prefix_div_tendsto (n : ℕ) :
    Filter.Tendsto (fun k : ℕ => (prefixCount n k : ℝ) / (cumulative (completed k) : ℝ))
      Filter.atTop (nhds (w n)) := by
  have hE := E_div_cumulative_tendsto.comp completed_tendsto
  have hev : ∀ᶠ k in Filter.atTop, 1 ≤ completed k :=
    completed_tendsto.eventually (Filter.eventually_ge_atTop 1)
  have hb : ∀ᶠ k in Filter.atTop,
      ‖(prefixCount n k : ℝ) / (cumulative (completed k) : ℝ) - w n‖ ≤
        E (completed k) / (cumulative (completed k) : ℝ) := by
    filter_upwards [hev] with k hk
    obtain ⟨p, hp, hpeq⟩ := prefixCount_decomp n k
    have herr := prefixSum_err n (completed k)
    have hCpos : (0:ℝ) < (cumulative (completed k) : ℝ) := by
      have h1 := self_le_cumulative (completed k)
      have h2 : (1:ℝ) ≤ (cumulative (completed k) : ℝ) := by exact_mod_cast hk.trans h1
      linarith
    have hP : (prefixCount n k : ℝ) =
        (∑ i ∈ Finset.range (completed k), (rowCount n (i+2) : ℝ)) + (p : ℝ) := by
      rw [hpeq]
      push_cast
      ring
    have hpR : (p:ℝ) ≤ (completed k : ℝ) + 2 := by exact_mod_cast hp
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
    have key : |(prefixCount n k : ℝ) - w n * (cumulative (completed k) : ℝ)| ≤
        E (completed k) := by
      rw [hP]
      unfold E
      have hsplit : (∑ i ∈ Finset.range (completed k), (rowCount n (i+2) : ℝ)) + (p:ℝ)
            - w n * (cumulative (completed k) : ℝ)
          = ((∑ i ∈ Finset.range (completed k), (rowCount n (i+2) : ℝ))
            - w n * (cumulative (completed k) : ℝ)) + (p:ℝ) := by ring
      rw [hsplit]
      have htri := abs_add_le ((∑ i ∈ Finset.range (completed k), (rowCount n (i+2) : ℝ))
            - w n * (cumulative (completed k) : ℝ)) (p:ℝ)
      rw [abs_of_nonneg hp0] at htri
      linarith
    have hrw : (prefixCount n k : ℝ) / (cumulative (completed k) : ℝ) - w n =
        ((prefixCount n k : ℝ) - w n * (cumulative (completed k) : ℝ)) /
          (cumulative (completed k) : ℝ) := by
      field_simp
    rw [Real.norm_eq_abs, hrw, abs_div, abs_of_pos hCpos]
    exact div_le_div_of_nonneg_right key hCpos.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => norm_nonneg _) ?_ hE
  filter_upwards [hb] with k hk
  exact hk

end Sol362791


open OMA.S_mo_362791 Sol362791 in
theorem OMA.solution : type_of% @OMA.S_mo_362791.main := by
  intro n
  have h1 := prefix_div_tendsto n
  have h0 := prefix_div_tendsto 0
  have hw0 : w 0 ≠ 0 := by unfold w; norm_num
  have hq := h1.div h0 hw0
  have hval : w n / w 0 = 2 / (((n:ℝ)+1)*((n:ℝ)+2)) := by
    unfold w
    have h1 : ((n:ℝ)+1) ≠ 0 := by positivity
    have h2 : ((n:ℝ)+2) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hval] at hq
  refine hq.congr' ?_
  have hev : ∀ᶠ k in Filter.atTop, 1 ≤ completed k :=
    completed_tendsto.eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [hev] with k hk
  have hC : (cumulative (completed k) : ℝ) ≠ 0 := by
    have := self_le_cumulative (completed k)
    have : (1:ℝ) ≤ (cumulative (completed k) : ℝ) := by exact_mod_cast hk.trans this
    linarith
  exact div_div_div_cancel_right₀ hC _ _
