import OMAStatements.S_mo_406469

namespace OMA.S_mo_406469.Pf

open OMA.S_mo_406469
open scoped BigOperators

theorem position_zero {n : ℕ} (w : Fin n → Fin 4) : position w 0 = 0 := by
  simp [position]

theorem position_cons_succ {r : ℕ} (j : Fin 4) (w : Fin r → Fin 4) (s : ℕ) :
    position (Fin.cons j w : Fin (r + 1) → Fin 4) (s + 1) = displacement j + position w s := by
  simp only [position, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ]
  simp

theorem position_succ {n : ℕ} (w : Fin n → Fin 4) (t : ℕ) (h : t < n) :
    position w (t + 1) = displacement (w ⟨t, h⟩) + position w t := by
  unfold position
  have e : (Finset.univ.filter fun j : Fin n => j.val < t + 1) =
      insert ⟨t, h⟩ (Finset.univ.filter fun j : Fin n => j.val < t) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [e, Finset.sum_insert]
  simp

theorem displacement_injective : Function.Injective displacement := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [displacement]

/-- Positions of a walk started at `p`. -/
def gpos {r : ℕ} (p : Point) (w : Fin r → Fin 4) (s : ℕ) : Point := p + position w s

/-- Points visited before time `s + 1`: the old set `V` and the positions at times `1, ..., s`. -/
def gvis {r : ℕ} (p : Point) (V : Finset Point) (w : Fin r → Fin 4) (s : ℕ) : Finset Point :=
  V ∪ (Finset.range s).image (fun u => gpos p w (u + 1))

def gvalid {r : ℕ} (p : Point) (V : Finset Point) (w : Fin r → Fin 4) : Prop :=
  ∀ s < r, gpos p w (s + 1) ∉ gvis p V w s

def gweight {r : ℕ} (kinetic : Bool) (p : Point) (V : Finset Point) (w : Fin r → Fin 4) : ℚ :=
  ∏ s ∈ Finset.range r, stepWeight kinetic (options (gpos p w s) (gvis p V w s))

def gmarb {r : ℕ} (N t : ℕ) (p : Point) (M : Finset Point) (w : Fin r → Fin 4) : Finset Point :=
  M ∪ ((Finset.range r).filter (fun s => N ∣ t + s + 1)).image (fun s => gpos p w (s + 1))

theorem gpos_cons_zero {r : ℕ} (p : Point) (j : Fin 4) (w : Fin r → Fin 4) :
    gpos p (Fin.cons j w : Fin (r + 1) → Fin 4) 0 = p := by
  simp [gpos, position_zero]

theorem gpos_cons_succ {r : ℕ} (p : Point) (j : Fin 4) (w : Fin r → Fin 4) (s : ℕ) :
    gpos p (Fin.cons j w : Fin (r + 1) → Fin 4) (s + 1) = gpos (p + displacement j) w s := by
  simp [gpos, position_cons_succ, add_assoc]

theorem gpos_zero {r : ℕ} (p : Point) (w : Fin r → Fin 4) : gpos p w 0 = p := by
  simp [gpos, position_zero]

theorem gvis_zero {r : ℕ} (p : Point) (V : Finset Point) (w : Fin r → Fin 4) :
    gvis p V w 0 = V := by
  simp [gvis]

theorem gvis_cons_succ {r : ℕ} (p : Point) (V : Finset Point) (j : Fin 4) (w : Fin r → Fin 4)
    (s : ℕ) :
    gvis p V (Fin.cons j w : Fin (r + 1) → Fin 4) (s + 1) =
      gvis (p + displacement j) (insert (p + displacement j) V) w s := by
  ext x
  simp only [gvis, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    gpos_cons_succ]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl (Or.inr h)
    · cases u with
      | zero => exact Or.inl (Or.inl (gpos_zero _ _))
      | succ u => exact Or.inr ⟨u, by omega, rfl⟩
  · rintro ((rfl | h) | ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨0, by omega, gpos_zero _ _⟩
    · exact Or.inl h
    · exact Or.inr ⟨u + 1, by omega, rfl⟩

theorem gvalid_cons {r : ℕ} (p : Point) (V : Finset Point) (j : Fin 4) (w : Fin r → Fin 4) :
    gvalid p V (Fin.cons j w : Fin (r + 1) → Fin 4) ↔
      (p + displacement j ∉ V ∧ gvalid (p + displacement j) (insert (p + displacement j) V) w) := by
  unfold gvalid
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by omega)
      rwa [gpos_cons_succ, gvis_zero, gpos_zero] at h0
    · intro s hs
      have h1 := h (s + 1) (by omega)
      rwa [gpos_cons_succ, gvis_cons_succ] at h1
  · rintro ⟨h0, h⟩ s hs
    cases s with
    | zero =>
      rw [gpos_cons_succ, gvis_zero, gpos_zero]
      exact h0
    | succ s =>
      rw [gpos_cons_succ, gvis_cons_succ]
      exact h s (by omega)

theorem gweight_cons {r : ℕ} (kinetic : Bool) (p : Point) (V : Finset Point) (j : Fin 4)
    (w : Fin r → Fin 4) :
    gweight kinetic p V (Fin.cons j w : Fin (r + 1) → Fin 4) =
      stepWeight kinetic (options p V) *
        gweight kinetic (p + displacement j) (insert (p + displacement j) V) w := by
  unfold gweight
  rw [Finset.prod_range_succ', mul_comm]
  simp only [gpos_cons_succ, gvis_cons_succ, gpos_cons_zero, gvis_zero]

theorem gmarb_cons {r : ℕ} (N t : ℕ) (p : Point) (M : Finset Point) (j : Fin 4)
    (w : Fin r → Fin 4) :
    gmarb N t p M (Fin.cons j w : Fin (r + 1) → Fin 4) =
      gmarb N (t + 1) (p + displacement j)
        (if N ∣ t + 1 then insert (p + displacement j) M else M) w := by
  have e : ∀ s : ℕ, t + (s + 1) + 1 = t + 1 + s + 1 := by
    intro s
    omega
  have h : ∀ x : Point,
      (∃ s, (s < r + 1 ∧ N ∣ t + s + 1) ∧
        gpos p (Fin.cons j w : Fin (r + 1) → Fin 4) (s + 1) = x) ↔
      ((N ∣ t + 1 ∧ p + displacement j = x) ∨
        ∃ s, (s < r ∧ N ∣ t + 1 + s + 1) ∧
          gpos (p + displacement j) w (s + 1) = x) := by
    intro x
    constructor
    · rintro ⟨s, ⟨hs, hd⟩, hx⟩
      cases s with
      | zero =>
        left
        constructor
        · simpa only [Nat.add_zero] using hd
        · simpa only [gpos_cons_succ, gpos_zero] using hx
      | succ s =>
        right
        refine ⟨s, ⟨by omega, ?_⟩, ?_⟩
        · simpa only [Nat.succ_eq_add_one, e] using hd
        · simpa only [Nat.succ_eq_add_one, gpos_cons_succ] using hx
    · rintro (⟨hd, hx⟩ | ⟨s, ⟨hs, hd⟩, hx⟩)
      · refine ⟨0, ⟨by omega, ?_⟩, ?_⟩
        · simpa only [Nat.add_zero] using hd
        · simpa only [gpos_cons_succ, gpos_zero] using hx
      · refine ⟨s + 1, ⟨by omega, ?_⟩, ?_⟩
        · simpa only [e] using hd
        · simpa only [gpos_cons_succ] using hx
  ext x
  simp only [gmarb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  rw [h]
  by_cases hn : N ∣ t + 1
  · simp only [hn, if_true, true_and, Finset.mem_insert]
    tauto
  · simp only [hn, if_false, false_and, false_or]

theorem sum_options (p : Point) (V : Finset Point) (G : Point → ℚ) :
    ∑ v ∈ options p V, G v =
      ∑ j : Fin 4, (if p + displacement j ∈ V then 0 else G (p + displacement j)) := by
  unfold options
  rw [Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : p + displacement j ∈ V <;> simp [h]
  · intro a _ b _ hab
    exact displacement_injective (add_left_cancel hab)

theorem sum_cons {r : ℕ} (F : (Fin (r + 1) → Fin 4) → ℚ) :
    ∑ w, F w = ∑ j : Fin 4, ∑ w : Fin r → Fin 4, F (Fin.cons j w) := by
  rw [← (Fin.consEquiv (fun _ => Fin 4)).sum_comp, Fintype.sum_prod_type]
  rfl

open Classical in
theorem gen (N : ℕ) (kinetic : Bool) : ∀ (r t : ℕ) (p : Point) (V M : Finset Point),
    (totals N kinetic r t p V M).1 =
        ∑ w : Fin r → Fin 4, (if gvalid p V w then gweight kinetic p V w else 0) ∧
    (totals N kinetic r t p V M).2 =
        ∑ w : Fin r → Fin 4,
          (if gvalid p V w then gweight kinetic p V w * (longestLine (gmarb N t p M w) : ℚ)
            else 0) := by
  intro r
  induction r with
  | zero =>
    intro t p V M
    simp [totals, gvalid, gweight, gmarb]
  | succ r ih =>
    intro t p V M
    constructor
    · rw [sum_cons]
      simp only [totals, Prod.fst_sum, sum_options]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p + displacement j ∈ V
      · simp only [hj, if_true]
        symm
        apply Finset.sum_eq_zero
        intro w _
        rw [if_neg]
        rw [gvalid_cons]
        tauto
      · simp only [hj, if_false]
        rw [(ih _ _ _ _).1, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [gweight_cons]
        by_cases hw : gvalid (p + displacement j) (insert (p + displacement j) V) w
        · rw [if_pos hw, if_pos ((gvalid_cons _ _ _ _).2 ⟨hj, hw⟩)]
        · rw [if_neg hw, if_neg (fun h => hw ((gvalid_cons _ _ _ _).1 h).2), mul_zero]
    · rw [sum_cons]
      simp only [totals, Prod.snd_sum, sum_options]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p + displacement j ∈ V
      · simp only [hj, if_true]
        symm
        apply Finset.sum_eq_zero
        intro w _
        rw [if_neg]
        rw [gvalid_cons]
        tauto
      · simp only [hj, if_false]
        rw [(ih _ _ _ _).2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [gweight_cons, gmarb_cons]
        by_cases hw : gvalid (p + displacement j) (insert (p + displacement j) V) w
        · rw [if_pos hw, if_pos ((gvalid_cons _ _ _ _).2 ⟨hj, hw⟩), mul_assoc]
        · rw [if_neg hw, if_neg (fun h => hw ((gvalid_cons _ _ _ _).1 h).2), mul_zero]

theorem gpos_origin {n : ℕ} (w : Fin n → Fin 4) (s : ℕ) : gpos ((0, 0) : Point) w s = position w s := by
  simp [gpos]

theorem gvis_origin {n : ℕ} (w : Fin n → Fin 4) (s : ℕ) :
    gvis ((0, 0) : Point) {((0, 0) : Point)} w s = seen w s := by
  ext x
  simp only [gvis, seen, gpos_origin, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨0, by omega, (position_zero w).trans rfl⟩
    · exact ⟨u + 1, by omega, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    cases u with
    | zero =>
      left
      exact (position_zero w).trans rfl
    | succ u => exact Or.inr ⟨u, by omega, rfl⟩

theorem gvalid_origin_iff {n : ℕ} (w : Fin n → Fin 4) :
    gvalid ((0, 0) : Point) {((0, 0) : Point)} w ↔
      Function.Injective fun t : Fin (n + 1) => position w t.val := by
  simp only [gvalid, gpos_origin, gvis_origin]
  constructor
  · intro h a b hab
    have hlt : ∀ i j : Fin (n + 1), i.val < j.val →
        position w i.val ≠ position w j.val := by
      intro i j hij heq
      obtain ⟨s, hs⟩ : ∃ s, j.val = s + 1 := ⟨j.val - 1, by omega⟩
      apply h s (by omega)
      unfold seen
      apply Finset.mem_image.mpr
      refine ⟨i.val, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · simpa only [hs] using heq
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab' | hba'
    · exact hlt a b hab' hab
    · exact hlt b a hba' hab.symm
  · intro hinj s hs hmem
    unfold seen at hmem
    obtain ⟨u, hu, hpos⟩ := Finset.mem_image.mp hmem
    have hu' := Finset.mem_range.mp hu
    have heq : (⟨u, by omega⟩ : Fin (n + 1)) = ⟨s + 1, by omega⟩ := hinj hpos
    have hv := congrArg Fin.val heq
    change u = s + 1 at hv
    omega

theorem gweight_origin {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4) :
    gweight kinetic ((0, 0) : Point) {((0, 0) : Point)} w = walkWeight kinetic w := by
  simp only [gweight, walkWeight, gpos_origin, gvis_origin]

theorem gmarb_origin (N K : ℕ) (hN : 0 < N) (w : Fin (N * K) → Fin 4) :
    gmarb N 0 ((0, 0) : Point) ∅ w = marbleSet w N K := by
  classical
  ext x
  simp only [gmarb, Finset.empty_union, marbleSet, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, Nat.zero_add, gpos_origin]
  constructor
  · rintro ⟨s, ⟨hs, m, hm⟩, hx⟩
    have hmpos : 0 < m := by
      by_contra h
      have hz : m = 0 := by omega
      simp [hz] at hm
    have hmle : m ≤ K := by nlinarith
    refine ⟨m - 1, by omega, ?_⟩
    have hindex : (m - 1 + 1) * N = s + 1 := by
      rw [Nat.sub_add_cancel hmpos]
      exact (Nat.mul_comm m N).trans hm.symm
    simpa only [hindex] using hx
  · rintro ⟨j, hj, hx⟩
    have hp : 0 < (j + 1) * N := Nat.mul_pos (by omega) hN
    have hle : (j + 1) * N ≤ N * K := by nlinarith
    refine ⟨(j + 1) * N - 1, ⟨by omega, ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel hp]
      exact ⟨j + 1, Nat.mul_comm (j + 1) N⟩
    · simpa only [Nat.sub_add_cancel hp] using hx

theorem walkWeight_pos {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4)
    (hw : Function.Injective fun t : Fin (n + 1) => position w t.val) :
    0 < walkWeight kinetic w := by
  unfold walkWeight
  apply Finset.prod_pos
  intro t ht
  have htn : t < n := Finset.mem_range.mp ht
  have hm : position w (t + 1) ∈ options (position w t) (seen w t) := by
    apply Finset.mem_sdiff.mpr
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨w ⟨t, htn⟩, Finset.mem_univ _, ?_⟩
      rw [position_succ w t htn, add_comm]
    · intro hs
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hs
      have hut : u < t + 1 := Finset.mem_range.mp hu
      have heq : (⟨u, by omega⟩ : Fin (n + 1)) = ⟨t + 1, by omega⟩ :=
        hw he
      have hv := congrArg Fin.val heq
      simp only [Fin.val_mk] at hv
      omega
  cases kinetic with
  | false => norm_num [stepWeight]
  | true =>
      simp only [stepWeight, Bool.true_eq, ↓reduceIte]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hm⟩))

theorem straight_injective (n : ℕ) :
    Function.Injective fun t : Fin (n + 1) => position (fun _ : Fin n => (0 : Fin 4)) t.val := by
  have hp : ∀ t : ℕ, t ≤ n →
      position (fun _ : Fin n => (0 : Fin 4)) t = ((t : ℤ), 0) := by
    intro t
    induction t with
    | zero =>
        intro ht
        exact position_zero (fun _ : Fin n => (0 : Fin 4))
    | succ t ih =>
        intro ht
        rw [position_succ _ t (by omega), ih (by omega)]
        simp [displacement, Nat.cast_add, Nat.cast_one, add_comm]
  intro a b hab
  change position (fun _ : Fin n => (0 : Fin 4)) a.val =
    position (fun _ : Fin n => (0 : Fin 4)) b.val at hab
  rw [hp a.val (Nat.le_of_lt_succ a.isLt), hp b.val (Nat.le_of_lt_succ b.isLt)] at hab
  apply Fin.ext
  have hh := congrArg Prod.fst hab
  change (a.val : ℤ) = (b.val : ℤ) at hh
  exact_mod_cast hh

end OMA.S_mo_406469.Pf

open OMA.S_mo_406469 OMA.S_mo_406469.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_406469.main := by
  intro N K hN hK kinetic
  dsimp only
  classical
  obtain ⟨h1, h2⟩ := gen N kinetic (N * K) 0 ((0, 0) : Point) {((0, 0) : Point)} ∅
  have hW1 : ∑ w ∈ completedWalks (N * K), walkWeight kinetic w =
      ∑ w : Fin (N * K) → Fin 4, (if gvalid ((0, 0) : Point) {((0, 0) : Point)} w then
        gweight kinetic ((0, 0) : Point) {((0, 0) : Point)} w else 0) := by
    unfold completedWalks
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [gweight_origin]
    by_cases hw : Function.Injective fun t : Fin (N * K + 1) => position w t.val
    · rw [if_pos hw, if_pos ((gvalid_origin_iff w).2 hw)]
    · rw [if_neg hw, if_neg (fun h => hw ((gvalid_origin_iff w).1 h))]
  have hW2 : ∑ w ∈ completedWalks (N * K),
        walkWeight kinetic w * (longestLine (marbleSet w N K) : ℚ) =
      ∑ w : Fin (N * K) → Fin 4, (if gvalid ((0, 0) : Point) {((0, 0) : Point)} w then
        gweight kinetic ((0, 0) : Point) {((0, 0) : Point)} w *
          (longestLine (gmarb N 0 ((0, 0) : Point) ∅ w) : ℚ) else 0) := by
    unfold completedWalks
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [gweight_origin, gmarb_origin N K hN w]
    by_cases hw : Function.Injective fun t : Fin (N * K + 1) => position w t.val
    · rw [if_pos hw, if_pos ((gvalid_origin_iff w).2 hw)]
    · rw [if_neg hw, if_neg (fun h => hw ((gvalid_origin_iff w).1 h))]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, ← hW1]
    apply Finset.sum_pos
    · intro w hw
      apply walkWeight_pos
      simpa [completedWalks] using hw
    · exact ⟨fun _ => 0, by simpa [completedWalks] using straight_injective (N * K)⟩
  · rw [h1, hW1]
  · rw [h2, hW2]
