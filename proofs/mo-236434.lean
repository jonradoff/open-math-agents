import OMAStatements.S_mo_236434

open scoped BigOperators

namespace OMA.P_mo_236434

open OMA.S_mo_236434

lemma countAt_eq_sum {P n : ℕ} (x : Fin n → Fin P) (p : Fin P) :
    countAt x p = ∑ i, if x i = p then 1 else 0 := by
  unfold countAt
  rw [Finset.card_filter]

lemma countAt_append {P m k : ℕ} (y : Fin m → Fin P) (z : Fin k → Fin P) (p : Fin P) :
    countAt (Fin.append y z) p = countAt y p + countAt z p := by
  simp only [countAt_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma countAt_cons {P n : ℕ} (a : Fin P) (t : Fin n → Fin P) (p : Fin P) :
    countAt (Fin.cons a t : Fin (n + 1) → Fin P) p = (if a = p then 1 else 0) + countAt t p := by
  simp only [countAt_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma sum_countAt {P n : ℕ} (x : Fin n → Fin P) : ∑ p, countAt x p = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma countAt_le {P n : ℕ} (x : Fin n → Fin P) (p : Fin P) : countAt x p ≤ n := by
  unfold countAt
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma fiber_card_mul {P : ℕ} : ∀ (n : ℕ) (h : Fin P → ℕ), ∑ p, h p = n →
    (Finset.univ.filter fun y : Fin n → Fin P => ∀ p, countAt y p = h p).card *
      ∏ p, (h p).factorial = n.factorial := by
  intro n
  induction n with
  | zero =>
    intro h hs
    have h0 : ∀ p, h p = 0 := fun p => by
      have := Finset.single_le_sum (fun p _ => Nat.zero_le (h p)) (Finset.mem_univ p)
      omega
    have hU : (Finset.univ.filter fun y : Fin 0 → Fin P => ∀ p, countAt y p = h p) =
        Finset.univ := by
      ext y
      simp [countAt, h0]
    rw [hU]
    simp [h0]
  | succ n ih =>
    intro h hs
    classical
    have key : ∀ a : Fin P, (Finset.univ.filter fun y : Fin (n + 1) → Fin P =>
        (∀ p, countAt y p = h p) ∧ y 0 = a).card * ∏ p, (h p).factorial =
          n.factorial * h a := by
      intro a
      by_cases ha : h a = 0
      · rw [ha, mul_zero]
        have hE : (Finset.univ.filter fun y : Fin (n + 1) → Fin P =>
            (∀ p, countAt y p = h p) ∧ y 0 = a) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hy hy0
          have h1 := hy a
          rw [← Fin.cons_self_tail y, countAt_cons, hy0] at h1
          simp at h1
          omega
        rw [hE]
        simp
      · set h' : Fin P → ℕ := fun p => if p = a then h p - 1 else h p with hh'
        have hs' : ∑ p, h' p = n := by
          have e1 := Finset.add_sum_erase Finset.univ h (Finset.mem_univ a)
          have e2 := Finset.add_sum_erase Finset.univ h' (Finset.mem_univ a)
          have e3 : ∑ p ∈ Finset.univ.erase a, h' p = ∑ p ∈ Finset.univ.erase a, h p := by
            refine Finset.sum_congr rfl fun p hp => ?_
            simp [hh', Finset.ne_of_mem_erase hp]
          have e4 : h' a = h a - 1 := by simp [hh']
          omega
        have hcard : (Finset.univ.filter fun y : Fin (n + 1) → Fin P =>
            (∀ p, countAt y p = h p) ∧ y 0 = a).card =
              (Finset.univ.filter fun t : Fin n → Fin P => ∀ p, countAt t p = h' p).card := by
          refine Finset.card_nbij' (fun y => Fin.tail y) (fun t => Fin.cons a t) ?_ ?_ ?_ ?_
          · intro y hy
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
            obtain ⟨hy, hy0⟩ := hy
            intro p
            have h1 := hy p
            rw [← Fin.cons_self_tail y, countAt_cons, hy0] at h1
            simp only [hh']
            split_ifs with hpa
            · subst hpa
              simp at h1
              omega
            · rw [if_neg (Ne.symm hpa)] at h1
              omega
          · intro t ht
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
            refine ⟨fun p => ?_, Fin.cons_zero _ _⟩
            rw [countAt_cons, ht p]
            simp only [hh']
            split_ifs with h1 h2 h2
            · subst h1
              omega
            · exact absurd h1.symm h2
            · exact absurd h2 (Ne.symm h1)
            · simp
          · intro y hy
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
            simp only
            rw [← hy.2]
            exact Fin.cons_self_tail y
          · intro t _
            simp only [Fin.tail_cons]
        have hprod : ∏ p, (h p).factorial = h a * ∏ p, (h' p).factorial := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ (fun p => (h' p).factorial) (Finset.mem_univ a)]
          have e3 : ∏ p ∈ Finset.univ.erase a, (h' p).factorial =
              ∏ p ∈ Finset.univ.erase a, (h p).factorial := by
            refine Finset.prod_congr rfl fun p hp => ?_
            simp [hh', Finset.ne_of_mem_erase hp]
          rw [e3]
          have e4 : h' a = h a - 1 := by simp [hh']
          rw [e4, ← mul_assoc]
          congr 1
          obtain ⟨c, hc⟩ : ∃ c, h a = c + 1 := ⟨h a - 1, by omega⟩
          rw [hc, Nat.add_sub_cancel, Nat.factorial_succ]
        rw [hcard, hprod, mul_left_comm, ih h' hs', mul_comm]
    have hsplit : (Finset.univ.filter fun y : Fin (n + 1) → Fin P => ∀ p, countAt y p = h p).card
        = ∑ a, (Finset.univ.filter fun y : Fin (n + 1) → Fin P =>
          (∀ p, countAt y p = h p) ∧ y 0 = a).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (n + 1) → Fin P => y 0)
        (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.filter_filter]
    rw [hsplit, Finset.sum_mul, Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, hs,
      Nat.factorial_succ, mul_comm]

lemma fiber_card {P n : ℕ} (h : Fin P → ℕ) (hs : ∑ p, h p = n) :
    (Finset.univ.filter fun y : Fin n → Fin P => ∀ p, countAt y p = h p).card =
      n.factorial / ∏ p, (h p).factorial := by
  rw [← fiber_card_mul n h hs,
    Nat.mul_div_cancel _ (Finset.prod_pos fun p _ => Nat.factorial_pos _)]

lemma jointCount_eq {P m k : ℕ} (last top : Fin k → Fin P) :
    jointCount (m := m) last top = (by
      classical
      exact (Finset.univ.filter fun y : Fin m → Fin P =>
        HasTop (m := m) (fun p => countAt y p + countAt last p) top).card) := by
  classical
  unfold jointCount
  refine Finset.card_nbij' (fun x i => x (Fin.castAdd k i)) (fun y => Fin.append y last)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    have hx : Fin.append (fun i => x (Fin.castAdd k i)) last = x := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right, h1 j]
    have hc : (fun p => countAt (fun i => x (Fin.castAdd k i)) p + countAt last p) =
        countAt x := by
      funext p
      rw [← countAt_append, hx]
    rw [hc]
    exact h2
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    refine ⟨fun j => Fin.append_right _ _ _, ?_⟩
    have hc : countAt (Fin.append y last) = fun p => countAt y p + countAt last p :=
      funext (countAt_append y last)
    rw [hc]
    exact hy
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right, hx.1 j]
  · intro y _
    funext i
    simp only [Fin.append_left]

lemma card_eq_sum_hist {P m k : ℕ} (last top : Fin k → Fin P) :
    (by
      classical
      exact (Finset.univ.filter fun y : Fin m → Fin P =>
        HasTop (m := m) (fun p => countAt y p + countAt last p) top).card) =
      ∑ h ∈ possibleHistograms m last top,
        (Finset.univ.filter fun y : Fin m → Fin P => ∀ p, countAt y p = (h p).val).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun y : Fin m → Fin P => fun p =>
      (⟨countAt y p, Nat.lt_succ_of_le (countAt_le y p)⟩ : Fin (m + 1)))
    (t := possibleHistograms m last top) ?_]
  · refine Finset.sum_congr rfl fun h hh => ?_
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hy⟩ p
      rw [← hy]
    · intro hy
      have hyh : (fun p => (⟨countAt y p, Nat.lt_succ_of_le (countAt_le y p)⟩ : Fin (m + 1))) =
          h := by
        funext p
        exact Fin.ext (hy p)
      refine ⟨?_, hyh⟩
      have hm := (Finset.mem_filter.1 hh).2.2
      have hc : (fun p => countAt y p + countAt last p) =
          (fun p => (h p).val + countAt last p) := by
        funext p
        rw [hy p]
      rw [hc]
      exact hm
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp only [possibleHistograms, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨sum_countAt y, hy⟩

end OMA.P_mo_236434

open OMA.P_mo_236434 in
theorem OMA.solution : type_of% @OMA.S_mo_236434.main := by
  intro P m k hP last top
  congr 1
  rw [jointCount_eq, card_eq_sum_hist, Nat.cast_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hs : ∑ p, (h p).val = m := by
    classical
    simp only [OMA.S_mo_236434.possibleHistograms, Finset.mem_filter, Finset.mem_univ,
      true_and] at hh
    exact hh.1
  rw [fiber_card (fun p => (h p).val) hs]
