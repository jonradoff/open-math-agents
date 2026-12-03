import OMAStatements.S_mo_430763

namespace OMA.MalcevMo430763

open OMA.S_mo_430763

/-! Malcev's monoid with generators a b c d x y u v and relations
ax = by, cx = dy, au = bv, realised as a monoid of maps on words
(left action on normal forms of the rewriting system by -> ax, dy -> cx, bv -> au). -/

inductive L : Type
  | a | b | c | d | x | y | u | v
  deriving DecidableEq

open L

/-- put one letter in front of a word, rewriting the junction if needed -/
def push (g : L) (w : List L) : List L :=
  match g, w with
  | b, y :: t => a :: x :: t
  | b, v :: t => a :: u :: t
  | d, y :: t => c :: x :: t
  | g, w => g :: w

/-- left inverse of `push g` -/
def pop (g : L) (w : List L) : List L :=
  match g, w with
  | b, a :: x :: t => y :: t
  | b, a :: u :: t => v :: t
  | d, c :: x :: t => y :: t
  | _, _ :: t => t
  | _, [] => []

theorem pop_push (g : L) (w : List L) : pop g (push g w) = w := by
  cases g <;> rcases w with _ | ⟨h, t⟩ <;> (try cases h) <;> rfl

theorem push_inj (g : L) : Function.Injective (push g) :=
  Function.LeftInverse.injective (pop_push g)

theorem push_length (g : L) (w : List L) : (push g w).length = w.length + 1 := by
  cases g <;> rcases w with _ | ⟨h, t⟩ <;> (try cases h) <;> rfl

theorem push_nil (g : L) : push g [] = [g] := by
  cases g <;> rfl

/-- the action of a word on words -/
def A (s : List L) (z : List L) : List L := s.foldr push z

theorem A_nil (z : List L) : A [] z = z := rfl

theorem A_cons (g : L) (s z : List L) : A (g :: s) z = push g (A s z) := rfl

theorem A_append (s t z : List L) : A (s ++ t) z = A s (A t z) := by
  simp [A, List.foldr_append]

theorem push_A (g : L) (n z : List L) : push g (A n z) = A (push g n) z := by
  cases g <;> rcases n with _ | ⟨h, t⟩ <;> (try cases h) <;> rfl

theorem A_nf (s z : List L) : A (A s []) z = A s z := by
  induction s generalizing z with
  | nil => rfl
  | cons g s ih => rw [A_cons, A_cons, ← push_A, ih]

theorem A_length (s z : List L) : (A s z).length = s.length + z.length := by
  induction s with
  | nil => simp [A_nil]
  | cons g s ih => rw [A_cons, push_length, ih]; simp; omega

theorem A_inj (s : List L) : Function.Injective (A s) := by
  induction s with
  | nil => intro p q h; exact h
  | cons g s ih => intro p q h; exact ih (push_inj g h)

/-- append one letter at the end, rewriting the junction if needed -/
def J (h : L) : List L → List L
  | [] => [h]
  | [g] => push g [h]
  | g :: k :: w => g :: J h (k :: w)

theorem push_J (g h : L) (w : List L) : push g (J h w) = J h (push g w) := by
  rcases w with _ | ⟨k, _ | ⟨k', t⟩⟩
  · cases g <;> rfl
  · cases g <;> cases k <;> cases h <;> rfl
  · cases g <;> cases k <;> rfl

theorem A_J (h : L) (s : List L) : A s [h] = J h (A s []) := by
  induction s with
  | nil => rfl
  | cons g s ih => rw [A_cons, A_cons, ih, push_J]

theorem J_length (h : L) : ∀ w : List L, (J h w).length = w.length + 1
  | [] => rfl
  | [g] => by simp [J, push_length]
  | g :: k :: w => by simp [J, J_length h (k :: w)]

/-- recover the last letter before `J` -/
def rec2 (h : L) (w : List L) : L :=
  match h, w with
  | y, [a, x] => b
  | v, [a, u] => b
  | y, [c, x] => d
  | _, p :: _ => p
  | _, [] => a

theorem rec2_push (g h : L) : rec2 h (push g [h]) = g := by
  cases g <;> cases h <;> rfl

theorem J_len_eq (h : L) {w w' : List L} (e : J h w = J h w') : w.length = w'.length := by
  have := congrArg List.length e
  rw [J_length, J_length] at this
  omega

theorem J_inj (h : L) : ∀ w w' : List L, J h w = J h w' → w = w'
  | [], [], _ => rfl
  | [], [_], e => absurd (J_len_eq h e) (by simp)
  | [], _ :: _ :: _, e => absurd (J_len_eq h e) (by simp)
  | [_], [], e => absurd (J_len_eq h e) (by simp)
  | [g], [g'], e => by
      have e1 : rec2 h (push g [h]) = rec2 h (push g' [h]) := congrArg (rec2 h) e
      rw [rec2_push, rec2_push] at e1
      rw [e1]
  | [_], _ :: _ :: _, e => absurd (J_len_eq h e) (by simp)
  | _ :: _ :: _, [], e => absurd (J_len_eq h e) (by simp)
  | _ :: _ :: _, [_], e => absurd (J_len_eq h e) (by simp)
  | g :: k :: w, g' :: k' :: w', e => by
      simp only [J, List.cons.injEq] at e
      rw [e.1, J_inj h (k :: w) (k' :: w') e.2]

theorem A_rc1 (q r : List L) (h : L) (e : A (q ++ [h]) = A (r ++ [h])) : A q = A r := by
  have e1 := congrFun e []
  rw [A_append, A_append] at e1
  have e2 : A [h] [] = [h] := push_nil h
  rw [e2, A_J, A_J] at e1
  have e3 := J_inj h _ _ e1
  funext z
  rw [← A_nf q z, ← A_nf r z, e3]

theorem A_rc (p : List L) : ∀ q r : List L, A (q ++ p) = A (r ++ p) → A q = A r := by
  induction p with
  | nil => intro q r e; simpa using e
  | cons h p ih =>
    intro q r e
    apply A_rc1 q r h
    apply ih
    simpa [List.append_assoc] using e

/-- the monoid: maps of the form `A s` -/
def S : Submonoid (Function.End (List L)) where
  carrier := {f | ∃ s : List L, f = A s}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s ++ t, funext fun z => (A_append s t z).symm⟩

abbrev MM : Type := S

instance : IsCancelMul MM where
  mul_left_cancel m := by
    intro n n' e
    obtain ⟨s, hs⟩ := m.2
    apply Subtype.ext
    funext z
    have e1 := congrFun (congrArg Subtype.val e) z
    change m.1 (n.1 z) = m.1 (n'.1 z) at e1
    rw [hs] at e1
    exact A_inj s e1
  mul_right_cancel m := by
    intro n n' e
    obtain ⟨p, hp⟩ := m.2
    obtain ⟨q, hq⟩ := n.2
    obtain ⟨r, hr⟩ := n'.2
    apply Subtype.ext
    have e1 : n.1 * m.1 = n'.1 * m.1 := congrArg Subtype.val e
    rw [hp, hq, hr] at e1
    rw [hq, hr]
    apply A_rc p q r
    funext z
    rw [A_append, A_append]
    exact congrFun e1 z

def gen (g : L) : MM := ⟨A [g], [g], rfl⟩

theorem rel1 : gen a * gen x = gen b * gen y := by
  apply Subtype.ext; funext z; rfl

theorem rel2 : gen c * gen x = gen d * gen y := by
  apply Subtype.ext; funext z; rfl

theorem rel3 : gen a * gen u = gen b * gen v := by
  apply Subtype.ext; funext z; rfl

theorem cu_ne_dv : gen c * gen u ≠ gen d * gen v := by
  intro e
  have e1 := congrFun (congrArg Subtype.val e) []
  change [c, u] = [d, v] at e1
  exact absurd e1 (by decide)

def len (m : MM) : ℕ := (m.1 []).length

theorem len_one : len 1 = 0 := rfl

theorem len_mul (m n : MM) : len (m * n) = len m + len n := by
  obtain ⟨s, hs⟩ := m.2
  obtain ⟨t, ht⟩ := n.2
  show (m.1 (n.1 [])).length = (m.1 []).length + (n.1 []).length
  rw [hs, ht, A_length, A_length, A_length]
  simp

theorem len_zero (m : MM) (h : len m = 0) : m = 1 := by
  obtain ⟨s, hs⟩ := m.2
  have h1 : s.length = 0 := by
    have h2 := h
    unfold len at h2
    rw [hs, A_length] at h2
    simpa using h2
  rw [List.length_eq_zero_iff] at h1
  apply Subtype.ext
  rw [hs, h1]
  rfl

/-! The augmentation-ideal argument, for any monoid. -/

section Alg

variable {G : Type} [Monoid G]

theorem aug_left (r p : MonoidAlgebra ℤ G) (hp : p ∈ augIdeal G) : r * p ∈ augIdeal G := by
  simp only [augIdeal, Set.mem_ofPred_eq, map_mul] at hp ⊢
  rw [hp, mul_zero]

theorem aug_one_sub (m : G) : (1 - MonoidAlgebra.of ℤ G m) ∈ augIdeal G := by
  simp only [augIdeal, Set.mem_ofPred_eq, map_sub, map_one, MonoidAlgebra.lift_of]
  simp

theorem idealPow_left (n : ℕ) (r z : MonoidAlgebra ℤ G) (hz : z ∈ idealPow (augIdeal G) n) :
    r * z ∈ idealPow (augIdeal G) n := by
  cases n with
  | zero => exact AddSubgroup.mem_top _
  | succ n =>
    unfold idealPow at hz ⊢
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hw
      exact AddSubgroup.subset_closure ⟨r * p, aug_left r p hp, q, hq, by rw [mul_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add w1 w2 _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg w _ h => rw [mul_neg]; exact neg_mem h

theorem idealPow_right (n : ℕ) : ∀ (r z : MonoidAlgebra ℤ G), z ∈ idealPow (augIdeal G) n →
    z * r ∈ idealPow (augIdeal G) n := by
  induction n with
  | zero => intro r z _; exact AddSubgroup.mem_top _
  | succ n ih =>
    intro r z hz
    unfold idealPow at hz ⊢
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hw
      exact AddSubgroup.subset_closure ⟨p, hp, q * r, ih r q hq, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add w1 w2 _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | neg w _ h => rw [neg_mul]; exact neg_mem h

theorem pow_mem_idealPow (p : MonoidAlgebra ℤ G) (hp : p ∈ augIdeal G) :
    ∀ n : ℕ, p ^ n ∈ idealPow (augIdeal G) n
  | 0 => AddSubgroup.mem_top _
  | n + 1 => by
    rw [pow_succ']
    unfold idealPow
    exact AddSubgroup.subset_closure ⟨p, hp, p ^ n, pow_mem_idealPow p hp n, rfl⟩

/-- congruence modulo `I^n` -/
noncomputable def rc (G : Type) [Monoid G] (n : ℕ) : RingCon (MonoidAlgebra ℤ G) where
  r p q := p - q ∈ idealPow (augIdeal G) n
  iseqv := ⟨fun p => by simp, fun {p q} h => by simpa [neg_sub] using neg_mem h,
    fun {p q r} h1 h2 => by simpa using add_mem h1 h2⟩
  mul' := by
    intro p q r s h1 h2
    have e : p * r - q * s = (p - q) * r + q * (r - s) := by noncomm_ring
    show p * r - q * s ∈ idealPow (augIdeal G) n
    rw [e]
    exact add_mem (idealPow_right n r _ h1) (idealPow_left n q _ h2)
  add' := by
    intro p q r s h1 h2
    have e : p + r - (q + s) = (p - q) + (r - s) := by abel
    show p + r - (q + s) ∈ idealPow (augIdeal G) n
    rw [e]
    exact add_mem h1 h2

theorem unit_of (n : ℕ) (m : G) :
    IsUnit (((MonoidAlgebra.of ℤ G m : MonoidAlgebra ℤ G)) : (rc G n).Quotient) := by
  have hnil : IsNilpotent
      (((1 - MonoidAlgebra.of ℤ G m : MonoidAlgebra ℤ G)) : (rc G n).Quotient) := by
    refine ⟨n, ?_⟩
    rw [← RingCon.coe_pow, ← RingCon.coe_zero, RingCon.eq]
    show (1 - MonoidAlgebra.of ℤ G m) ^ n - 0 ∈ idealPow (augIdeal G) n
    rw [sub_zero]
    exact pow_mem_idealPow _ (aug_one_sub m) n
  have h2 := hnil.isUnit_one_sub
  rw [RingCon.coe_sub, RingCon.coe_one, sub_sub_cancel] at h2
  exact h2

theorem grp {Q : Type*} [Monoid Q] {A B C D X Y U V : Q} (hB : IsUnit B) (hX : IsUnit X)
    (h1 : A * X = B * Y) (h2 : C * X = D * Y) (h3 : A * U = B * V) : C * U = D * V := by
  obtain ⟨B, rfl⟩ := hB
  obtain ⟨X, rfl⟩ := hX
  have hY : Y = ↑B⁻¹ * (A * ↑X) := by rw [h1, Units.inv_mul_cancel_left]
  have hC : C = D * ↑B⁻¹ * A := by
    have h4 : C * ↑X = D * ↑B⁻¹ * A * ↑X := by rw [h2, hY]; simp only [mul_assoc]
    exact (Units.mul_left_inj X).mp h4
  have hV : V = ↑B⁻¹ * (A * U) := by rw [h3, Units.inv_mul_cancel_left]
  rw [hC, hV]
  simp only [mul_assoc]

theorem key (a b c d x y u v : G) (h1 : a * x = b * y) (h2 : c * x = d * y)
    (h3 : a * u = b * v) (n : ℕ) :
    MonoidAlgebra.of ℤ G (c * u) - MonoidAlgebra.of ℤ G (d * v) ∈ idealPow (augIdeal G) n := by
  have e : ((MonoidAlgebra.of ℤ G (c * u) : MonoidAlgebra ℤ G) : (rc G n).Quotient) =
      ((MonoidAlgebra.of ℤ G (d * v) : MonoidAlgebra ℤ G) : (rc G n).Quotient) := by
    rw [map_mul, map_mul, RingCon.coe_mul, RingCon.coe_mul]
    refine grp (A := ((MonoidAlgebra.of ℤ G a : MonoidAlgebra ℤ G) : (rc G n).Quotient))
      (Y := ((MonoidAlgebra.of ℤ G y : MonoidAlgebra ℤ G) : (rc G n).Quotient))
      (unit_of n b) (unit_of n x) ?_ ?_ ?_
    · rw [← RingCon.coe_mul, ← RingCon.coe_mul, ← map_mul, ← map_mul, h1]
    · rw [← RingCon.coe_mul, ← RingCon.coe_mul, ← map_mul, ← map_mul, h2]
    · rw [← RingCon.coe_mul, ← RingCon.coe_mul, ← map_mul, ← map_mul, h3]
  exact (RingCon.eq _).mp e

end Alg

end OMA.MalcevMo430763

open OMA.MalcevMo430763 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro h
  have hne : MonoidAlgebra.of ℤ MM (gen L.c * gen L.u) - MonoidAlgebra.of ℤ MM (gen L.d * gen L.v) ≠ 0 :=
    sub_ne_zero.mpr (fun e => cu_ne_dv (MonoidAlgebra.of_injective e))
  exact hne (h MM len len_one len_mul len_zero _
    (fun n _ => key (gen L.a) (gen L.b) (gen L.c) (gen L.d) (gen L.x) (gen L.y) (gen L.u) (gen L.v)
      rel1 rel2 rel3 n))
