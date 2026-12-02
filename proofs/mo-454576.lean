import OMAStatements.S_mo_454576

namespace OMA.S_mo_454576.Pf

open Finset

theorem two_choose (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
  rcases n with _ | k
  · simp
  · have h := Nat.add_one_mul_choose_eq k 1
    rw [Nat.choose_one_right] at h
    have h' : (((k + 1).choose 2 : ℕ) : ℤ) * 2 = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      exact_mod_cast h.symm
    rw [h']
    push_cast
    ring

/-- `j ↦ C(j,2) + C(m-j,2)` takes each value at most at `j` and `m - j`. -/
theorem f_inj {m j j' : ℕ} (hj : j ≤ m) (hj' : j' ≤ m)
    (h : j.choose 2 + (m - j).choose 2 = j'.choose 2 + (m - j').choose 2) :
    j = j' ∨ j + j' = m := by
  have h2 : ((j.choose 2 : ℕ) : ℤ) * 2 + (((m - j).choose 2 : ℕ) : ℤ) * 2 =
      ((j'.choose 2 : ℕ) : ℤ) * 2 + (((m - j').choose 2 : ℕ) : ℤ) * 2 := by
    have h3 := congrArg (fun x : ℕ => ((x : ℤ) * 2)) h
    simp only [Nat.cast_add, add_mul] at h3
    exact h3
  rw [two_choose, two_choose, two_choose, two_choose, Nat.cast_sub hj, Nat.cast_sub hj'] at h2
  have h3 : 2 * (((j : ℤ) - j') * ((j : ℤ) + j' - m)) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
  rcases mul_eq_zero.mp h4 with h5 | h5
  · left
    omega
  · right
    omega

theorem card_len (m j : ℕ) :
    (univ.filter (fun s : Finset (Fin m) => s.card = j)).card = m.choose j := by
  have h := Finset.univ_filter_card_eq (α := Fin m) j
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem filter_card_le (m P N : ℕ) :
    (univ.filter (fun s : Finset (Fin m) =>
      P + s.card.choose 2 + (m - s.card).choose 2 = N)).card ≤ 2 * m.choose (m / 2) := by
  by_cases hne : (univ.filter (fun s : Finset (Fin m) =>
      P + s.card.choose 2 + (m - s.card).choose 2 = N)).Nonempty
  · obtain ⟨s0, hs0⟩ := hne
    rw [mem_filter] at hs0
    have hs0c : s0.card ≤ m := by
      have := Finset.card_le_univ s0
      rwa [Fintype.card_fin] at this
    have hsub : univ.filter (fun s : Finset (Fin m) =>
        P + s.card.choose 2 + (m - s.card).choose 2 = N) ⊆
        (univ.filter (fun s : Finset (Fin m) => s.card = s0.card)) ∪
          (univ.filter (fun s : Finset (Fin m) => s.card = m - s0.card)) := by
      intro s hs
      rw [mem_filter] at hs
      rw [mem_union, mem_filter, mem_filter]
      have hsc : s.card ≤ m := by
        have := Finset.card_le_univ s
        rwa [Fintype.card_fin] at this
      have hfeq := f_inj hsc hs0c (by omega)
      rcases hfeq with h | h
      · left
        exact ⟨mem_univ _, h⟩
      · right
        exact ⟨mem_univ _, by omega⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ = m.choose s0.card + m.choose (m - s0.card) := by rw [card_len, card_len]
      _ ≤ 2 * m.choose (m / 2) := by
        have h1 := Nat.choose_le_middle s0.card m
        have h2 := Nat.choose_le_middle (m - s0.card) m
        omega
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

theorem main_proof : type_of% @OMA.S_mo_454576.main := by
  intro n L N
  unfold assignmentCount
  apply Finset.sum_le_sum
  intro m _
  apply Nat.mul_le_mul_left
  calc ∑ w : Fin (n - m) → Fin L,
        (univ.filter (fun s : Finset (Fin m) =>
          otherPairs w + s.card.choose 2 + (m - s.card).choose 2 = N)).card
      ≤ ∑ _w : Fin (n - m) → Fin L, 2 * m.choose (m / 2) :=
        Finset.sum_le_sum (fun w _ => filter_card_le m (otherPairs w) N)
    _ = L ^ (n - m) * (2 * m.choose (m / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

end OMA.S_mo_454576.Pf

theorem OMA.solution : type_of% @OMA.S_mo_454576.main := OMA.S_mo_454576.Pf.main_proof
