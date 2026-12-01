import OMAStatements.S_mo_119611

namespace OMA.Sol119611

open scoped ArithmeticFunction.sigma

/-- `allBelow p n` is `p 0 && ... && p (n - 1)` (copied from CertCheck). -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- Sum of the divisors of `n` among `1, ..., k`, by structural recursion on `k`. -/
def sigAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigAux n k + (if n % (k + 1) = 0 then k + 1 else 0)

theorem sigAux_eq (n k : ℕ) :
    sigAux n k = ∑ d ∈ Finset.range k, if d + 1 ∣ n then d + 1 else 0 := by
  induction k with
  | zero => simp [sigAux]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [sigAux]
    congr 1
    by_cases h : k + 1 ∣ n
    · rw [if_pos h, if_pos (Nat.mod_eq_zero_of_dvd h)]
    · rw [if_neg h, if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h'))]

theorem sigma_eq_sigAux (n : ℕ) : σ 1 n = sigAux n n := by
  rw [ArithmeticFunction.sigma_one_apply, sigAux_eq, Nat.divisors, Finset.sum_filter,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_comm 1 k])

theorem key : allBelow (fun n => decide (0 < n →
    (sigAux (sigAux n n - n) (sigAux n n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)))) 301
    = true := by
  decide +kernel

end OMA.Sol119611

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n h0 h300
  have h := of_decide_eq_true ((OMA.Sol119611.allBelow_iff _ 301).1 OMA.Sol119611.key n (by omega))
  rw [OMA.Sol119611.sigma_eq_sigAux n, OMA.Sol119611.sigma_eq_sigAux]
  exact h h0
