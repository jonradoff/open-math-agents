import OMAStatements.S_mo_459435

open OMA.S_mo_459435

namespace MO459435Pf

lemma unitChip_apply {n : ℕ} (v z : V n) : unitChip v z = if z = v then 1 else 0 := rfl

lemma unitChip_symm {n : ℕ} (a b : V n) : unitChip a b = unitChip b a := by
  simp only [unitChip_apply, eq_comm]

lemma flow_apply {n : ℕ} (O : Finset (V n × V n)) (a : C n) (z : V n) :
    flow O a z = ∑ e ∈ O, (a e.1 - a e.2) * (unitChip e.2 z - unitChip e.1 z) := by
  unfold flow
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

lemma move_apply {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n))) (v : V n)
    (r : Finset (V n) → V n) (z : V n) :
    move O L v r z = flow O (unitChip v) z
      + ∑ e ∈ L, (if v ∈ e then unitChip (r e) z - unitChip v z else 0) := by
  unfold move
  simp only [Pi.add_apply, Finset.sum_apply, ite_apply, Pi.sub_apply, Pi.zero_apply]

lemma sum_unitChip {n : ℕ} (v : V n) : ∑ z, unitChip v z = 1 := by
  simp [unitChip_apply]

lemma sum_mul_unitChip {n : ℕ} (a : C n) (v : V n) : ∑ z, a z * unitChip v z = a v := by
  simp [unitChip_apply]

lemma flow_sub {n : ℕ} (O : Finset (V n × V n)) (a b : C n) (z : V n) :
    flow O (a - b) z = flow O a z - flow O b z := by
  simp only [flow_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma flow_add {n : ℕ} (O : Finset (V n × V n)) (a b : C n) (z : V n) :
    flow O (a + b) z = flow O a z + flow O b z := by
  simp only [flow_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma sum_flow {n : ℕ} (O : Finset (V n × V n)) (a : C n) : ∑ z, flow O a z = 0 := by
  simp_rw [flow_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_unitChip, sum_unitChip, sub_self, mul_zero]

lemma sum_move {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n))) (v : V n)
    (r : Finset (V n) → V n) : ∑ z, move O L v r z = 0 := by
  simp_rw [move_apply]
  rw [Finset.sum_add_distrib, sum_flow, zero_add, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hv : v ∈ e
  · simp only [hv, if_true]
    rw [Finset.sum_sub_distrib, sum_unitChip, sum_unitChip, sub_self]
  · simp [hv]

lemma pair_flow {n : ℕ} (O : Finset (V n × V n)) (a b : C n) :
    ∑ z, a z * flow O b z = -∑ e ∈ O, (a e.1 - a e.2) * (b e.1 - b e.2) := by
  simp_rw [flow_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h : ∀ z, a z * ((b e.1 - b e.2) * (unitChip e.2 z - unitChip e.1 z))
      = (b e.1 - b e.2) * (a z * unitChip e.2 z) - (b e.1 - b e.2) * (a z * unitChip e.1 z) := by
    intro z; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_unitChip,
    sum_mul_unitChip]
  ring

lemma flow_nonneg_at {n : ℕ} (O : Finset (V n × V n)) (m : C n) (hm : ∀ z, 0 ≤ m z) (x : V n)
    (hx : m x = 0) : 0 ≤ flow O m x := by
  rw [flow_apply]
  apply Finset.sum_nonneg
  intro e _
  rw [unitChip_apply, unitChip_apply]
  by_cases h1 : x = e.2 <;> by_cases h2 : x = e.1
  · rw [if_pos h1, if_pos h2]; simp
  · rw [if_pos h1, if_neg h2, ← h1, hx]; simpa using hm e.1
  · rw [if_neg h1, if_pos h2, ← h2, hx]; simpa using hm e.2
  · rw [if_neg h1, if_neg h2]; simp

lemma move_neg_at {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n))) (x : V n)
    (r : Finset (V n) → V n) (hr : Valid L x r) (e0 : Finset (V n)) (he0 : e0 ∈ L)
    (hx : x ∈ e0) : move O L x r x < 0 := by
  rw [move_apply]
  have h1 : flow O (unitChip x) x ≤ 0 := by
    rw [flow_apply]
    apply Finset.sum_nonpos
    intro e _
    rw [unitChip_symm e.2 x, unitChip_symm e.1 x]
    nlinarith [sq_nonneg (unitChip x e.1 - unitChip x e.2)]
  have hle : ∀ e ∈ L, (if x ∈ e then unitChip (r e) x - unitChip x x else 0) ≤ 0 := by
    intro e he
    by_cases hxe : x ∈ e
    · rw [if_pos hxe, unitChip_apply, unitChip_apply, if_neg (fun h => (hr e he hxe).2 h.symm)]
      simp
    · rw [if_neg hxe]
  have hlt : (if x ∈ e0 then unitChip (r e0) x - unitChip x x else 0) < 0 := by
    rw [if_pos hx, unitChip_apply, unitChip_apply, if_neg (fun h => (hr e0 he0 hx).2 h.symm)]
    simp
  have h2 := Finset.sum_lt_sum (s := L)
    (f := fun e => if x ∈ e then unitChip (r e) x - unitChip x x else 0)
    (g := fun _ => (0 : ℤ)) hle ⟨e0, he0, hlt⟩
  simp only [Finset.sum_const_zero] at h2
  linarith

noncomputable def baseChoice {n : ℕ} (v : V n) (e : Finset (V n)) : V n :=
  if h : (e.erase v).Nonempty then h.choose else v

lemma baseChoice_spec {n : ℕ} (v : V n) (e : Finset (V n)) (h : (e.erase v).Nonempty) :
    baseChoice v e ∈ e ∧ baseChoice v e ≠ v := by
  unfold baseChoice
  rw [dif_pos h]
  have hc := h.choose_spec
  rw [Finset.mem_erase] at hc
  exact ⟨hc.2, hc.1⟩

noncomputable def pick {n : ℕ} (v : V n) (e0 : Finset (V n)) (w : V n) (e : Finset (V n)) :
    V n :=
  if e = e0 then w else baseChoice v e

lemma pick_valid {n : ℕ} (L : Finset (Finset (V n))) (hL : ∀ e ∈ L, 3 ≤ e.card) (v : V n)
    (e0 : Finset (V n)) (w : V n) (hw : w ∈ e0 ∧ w ≠ v) : Valid L v (pick v e0 w) := by
  intro e he hve
  unfold pick
  by_cases hee : e = e0
  · rw [if_pos hee]; subst hee; exact hw
  · rw [if_neg hee]
    apply baseChoice_spec
    rw [← Finset.card_pos, Finset.card_erase_of_mem hve]
    have := hL e he
    omega

lemma move_pick_diff {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n))) (v : V n)
    (e0 : Finset (V n)) (he0 : e0 ∈ L) (hv : v ∈ e0) (p q : V n) (z : V n) :
    move O L v (pick v e0 p) z - move O L v (pick v e0 q) z = unitChip p z - unitChip q z := by
  rw [move_apply, move_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem e0 he0]
  · simp only [pick, if_pos hv, if_true]
    ring
  · intro e _ hne
    simp [pick, hne]

lemma no_two {n : ℕ} (O : Finset (V n × V n)) (p q : V n) (hpq : p ≠ q) (d : C n)
    (hdp : d p = d q) (h : ∀ z, unitChip p z - unitChip q z = flow O d z) : False := by
  have h1 : ∑ z, d z * flow O d z = 0 := by
    simp_rw [← h, mul_sub]
    rw [Finset.sum_sub_distrib, sum_mul_unitChip, sum_mul_unitChip, hdp, sub_self]
  rw [pair_flow] at h1
  have h2 : ∀ e ∈ O, (d e.1 - d e.2) * (d e.1 - d e.2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_self_nonneg _)).1 (neg_eq_zero.1 h1)
  have h3 : ∀ z, flow O d z = 0 := by
    intro z
    rw [flow_apply]
    apply Finset.sum_eq_zero
    intro e he
    rw [mul_self_eq_zero.1 (h2 e he), zero_mul]
  have h4 := h p
  rw [h3 p] at h4
  simp [unitChip_apply, hpq] at h4

theorem key {n : ℕ} (O : Finset (V n × V n)) (L : Finset (Finset (V n)))
    (hL : ∀ e ∈ L, 3 ≤ e.card) (s : C n) (h : Force O L s) :
    ∑ z, s z = 0 →
      ∃ m : C n, (∀ z, 0 ≤ m z) ∧ (∀ e ∈ L, ∀ u ∈ e, m u = 0) ∧ s = -(flow O m) := by
  induction h with
  | stop c hc =>
    intro hsum
    refine ⟨0, fun _ => le_rfl, fun _ _ _ _ => rfl, ?_⟩
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hc z)).1 hsum
    funext z
    rw [hc0 z (Finset.mem_univ z), Pi.neg_apply, flow_apply]
    simp
  | step c v h ih =>
    intro hsum
    have hsum' : ∀ r, ∑ z, (c + move O L v r) z = 0 := by
      intro r
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, sum_move, add_zero]
    by_cases hv : ∃ e ∈ L, v ∈ e
    · exfalso
      obtain ⟨e0, he0, hve0⟩ := hv
      have hcard : 1 < (e0.erase v).card := by
        rw [Finset.card_erase_of_mem hve0]
        have := hL e0 he0
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hcard
      have hp' := Finset.mem_erase.1 hp
      have hq' := Finset.mem_erase.1 hq
      obtain ⟨m1, _, hz1, he1⟩ :=
        ih (pick v e0 p) (pick_valid L hL v e0 p ⟨hp'.2, hp'.1⟩) (hsum' _)
      obtain ⟨m2, _, hz2, he2⟩ :=
        ih (pick v e0 q) (pick_valid L hL v e0 q ⟨hq'.2, hq'.1⟩) (hsum' _)
      have hd : ∀ z, unitChip p z - unitChip q z = flow O (m2 - m1) z := by
        intro z
        have a1 := congrFun he1 z
        have a2 := congrFun he2 z
        simp only [Pi.add_apply, Pi.neg_apply] at a1 a2
        rw [← move_pick_diff O L v e0 he0 hve0 p q z, flow_sub]
        linarith
      have hdp : (m2 - m1) p = (m2 - m1) q := by
        simp only [Pi.sub_apply, hz1 e0 he0 p hp'.2, hz2 e0 he0 p hp'.2, hz1 e0 he0 q hq'.2,
          hz2 e0 he0 q hq'.2]
      exact no_two O p q hpq (m2 - m1) hdp hd
    · push Not at hv
      have hval : Valid L v (fun _ => v) := fun e he hve => absurd hve (hv e he)
      obtain ⟨m, hm, hz, he⟩ := ih (fun _ => v) hval (hsum' _)
      refine ⟨m + unitChip v, ?_, ?_, ?_⟩
      · intro z
        rw [Pi.add_apply, unitChip_apply]
        have := hm z
        split_ifs <;> omega
      · intro e he' u hu
        have huv : u ≠ v := fun h => hv e he' (h ▸ hu)
        rw [Pi.add_apply, hz e he' u hu, unitChip_apply, if_neg huv]
        rfl
      · funext z
        have a1 := congrFun he z
        simp only [Pi.add_apply, Pi.neg_apply] at a1
        rw [move_apply] at a1
        have hzero : ∑ e ∈ L, (if v ∈ e then unitChip ((fun _ => v) e) z - unitChip v z else 0)
            = 0 := Finset.sum_eq_zero (fun e he' => if_neg (hv e he'))
        rw [hzero] at a1
        rw [Pi.neg_apply, flow_add]
        linarith

theorem solo_force_empty {n : ℕ} (O : Finset (V n × V n)) (c : C n) (h : Solo O ∅ c) :
    Force O ∅ c := by
  induction h with
  | stop c hc => exact Force.stop c hc
  | step c v r _ _ ih =>
    apply Force.step c v
    intro r' _
    have hm : move O ∅ v r' = move O ∅ v r := by simp [move]
    rw [hm]
    exact ih

end MO459435Pf

open MO459435Pf in
theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  intro n O L _ hL
  constructor
  · rintro ⟨c, hs, hf⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact hf (solo_force_empty O c hs)
  · rintro ⟨e0, he0⟩
    have hcard := hL e0 he0
    obtain ⟨x, hx⟩ : e0.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨w, hw⟩ : (e0.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
      omega
    have hw' := Finset.mem_erase.1 hw
    have hr := pick_valid L hL x e0 w ⟨hw'.2, hw'.1⟩
    refine ⟨-(move O L x (pick x e0 w)), ?_, ?_⟩
    · apply Solo.step _ x _ hr
      apply Solo.stop
      intro z
      simp
    · intro hF
      have hsum : ∑ z, (-(move O L x (pick x e0 w))) z = 0 := by
        simp only [Pi.neg_apply, Finset.sum_neg_distrib, sum_move, neg_zero]
      obtain ⟨m, hm, hz, hc⟩ := key O L hL _ hF hsum
      have h1 := congrFun hc x
      simp only [Pi.neg_apply, neg_inj] at h1
      have h2 := move_neg_at O L x _ hr e0 he0 hx
      have h3 := flow_nonneg_at O m hm x (hz e0 he0 x hx)
      linarith
