import OMAStatements.S_mo_358902

namespace Sol358902
open OMA.S_mo_358902

/-- X1: a graph with no odd closed walk is 2-colourable (Mathlib: `two_colorable_iff_forall_loop_even`). -/
def X1 : Prop := ∀ (V : Type) (G : SimpleGraph V),
  (∀ (u : V) (w : G.Walk u u), Even w.length) → G.Colorable 2

/-- X2 (the parity functional): summing a walk's chain over the pairs `e x < e y`, mod 2, gives its length. -/
def X2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : V → ℕ),
  Function.Injective e → ∀ (u v : V) (w : G.Walk u v),
    (∑ x, ∑ y, if e x < e y then ((walkChain w x y : ℤ) : ZMod 2) else 0) = (w.length : ZMod 2)

theorem edgeChain_antisymm {V : Type} [DecidableEq V] (a b x y : V) :
    edgeChain a b x y = - edgeChain a b y x := by
  unfold edgeChain
  split_ifs <;> first | omega | (exfalso; tauto)

theorem walkChain_isOneChain {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), IsOneChain G (walkChain w)
  | _, _, .nil => ⟨fun _ _ _ => by simp [walkChain], fun _ _ => by simp [walkChain]⟩
  | _, _, .cons (u := a) (v := b) h w => by
    obtain ⟨ih1, ih2⟩ := walkChain_isOneChain w
    refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
    · have h1 : ¬ (x = a ∧ y = b) := by rintro ⟨rfl, rfl⟩; exact hxy h
      have h2 : ¬ (x = b ∧ y = a) := by rintro ⟨rfl, rfl⟩; exact hxy h.symm
      simp only [walkChain, edgeChain, if_neg h1, if_neg h2, ih1 x y hxy]
      ring
    · simp only [walkChain]
      rw [ih2 x y, edgeChain_antisymm a b x y]
      ring

theorem sum_edgeChain {V : Type} [Fintype V] [DecidableEq V] (a b z : V) :
    ∑ x : V, edgeChain a b x z = (if z = b then 1 else 0) - (if z = a then 1 else 0) := by
  simp only [edgeChain, Finset.sum_sub_distrib, ite_and]
  simp

theorem bdry1_walkChain {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (z : V),
      bdry1 (walkChain w) z = (if z = v then 1 else 0) - (if z = u then 1 else 0)
  | _, _, .nil, z => by simp [bdry1, walkChain]
  | _, _, .cons (u := a) (v := b) h w, z => by
    have ih := bdry1_walkChain w z
    simp only [bdry1, walkChain, Finset.sum_add_distrib] at ih ⊢
    rw [sum_edgeChain, ih]
    ring

/-- The conditional route: `main`'s statement, verbatim, from X1 and X2. -/
theorem route (hX1 : X1) (hX2 : X2) :
    ∀ (V F : Type) [Fintype V] [DecidableEq V] [Fintype F]
      (G : SimpleGraph V) (faceBase : F → V)
      (faceCycle : ∀ f : F, G.Walk (faceBase f) (faceBase f)),
      (∀ f : F, (faceCycle f).IsCycle) →
      (∀ c : V → V → ℤ, IsOneChain G c → (∀ v, bdry1 c v = 0) →
        ∃ α : F → ℤ, ∀ u v, c u v = ∑ f : F, α f * walkChain (faceCycle f) u v) →
      (G.Colorable 2 ↔ ∀ f : F, Even (faceCycle f).length) := by
  intro V F _ _ _ G faceBase faceCycle _hcyc hH1
  constructor
  · intro hcol f
    obtain ⟨c⟩ := hcol
    let c' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
    exact (c'.even_length_iff_congr (faceCycle f)).mpr Iff.rfl
  · intro hev
    apply hX1 V G
    intro u w
    obtain ⟨α, hα⟩ := hH1 (walkChain w) (walkChain_isOneChain w)
      (fun z => by rw [bdry1_walkChain]; simp)
    let e : V → ℕ := fun x => ((Fintype.equivFin V x : Fin _) : ℕ)
    have he : Function.Injective e := fun x y h => (Fintype.equivFin V).injective (Fin.ext h)
    have hf : ∀ f, (∑ x, ∑ y, if e x < e y then ((walkChain (faceCycle f) x y : ℤ) : ZMod 2) else 0) = 0 := by
      intro f
      rw [hX2 V G e he _ _ (faceCycle f)]
      exact ZMod.natCast_eq_zero_iff_even.mpr (hev f)
    have hlin : (∑ x, ∑ y, if e x < e y then
          ((∑ f, α f * walkChain (faceCycle f) x y : ℤ) : ZMod 2) else 0)
        = ∑ f, (α f : ZMod 2) *
            ∑ x, ∑ y, if e x < e y then ((walkChain (faceCycle f) x y : ℤ) : ZMod 2) else 0 := by
      symm
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> simp
    have hw : (w.length : ZMod 2) = 0 := by
      rw [← hX2 V G e he u u w]
      simp_rw [hα]
      rw [hlin]
      simp [hf]
    exact ZMod.natCast_eq_zero_iff_even.mp hw


-- Step e: proofs of X1 and X2.

theorem X1_holds : X1 := fun _ _ h => SimpleGraph.two_colorable_iff_forall_loop_even.mpr h

theorem sum_edge_par {V : Type} [Fintype V] [DecidableEq V] (e : V → ℕ) (he : Function.Injective e)
    (a b : V) (hab : a ≠ b) :
    (∑ x, ∑ y, if e x < e y then ((edgeChain a b x y : ℤ) : ZMod 2) else 0) = 1 := by
  rw [Fintype.sum_eq_add a b hab]
  · have hA : (∑ y, if e a < e y then ((edgeChain a b a y : ℤ) : ZMod 2) else 0)
        = if e a < e b then 1 else 0 := by
      rw [Fintype.sum_eq_single b]
      · simp [edgeChain, hab]
      · intro y hy
        simp [edgeChain, hy, hab]
    have hB : (∑ y, if e b < e y then ((edgeChain a b b y : ℤ) : ZMod 2) else 0)
        = if e b < e a then -1 else 0 := by
      rw [Fintype.sum_eq_single a]
      · simp [edgeChain, hab, Ne.symm hab]
      · intro y hy
        simp [edgeChain, hy, Ne.symm hab]
    rw [hA, hB]
    have hne : e a ≠ e b := fun h => hab (he h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, lt_asymm h]
    · simp [h, lt_asymm h]
  · rintro x ⟨hxa, hxb⟩
    apply Finset.sum_eq_zero
    intro y _
    simp [edgeChain, hxa, hxb]

theorem X2_aux {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (e : V → ℕ)
    (he : Function.Injective e) :
    ∀ {u v : V} (w : G.Walk u v),
      (∑ x, ∑ y, if e x < e y then ((walkChain w x y : ℤ) : ZMod 2) else 0) = (w.length : ZMod 2)
  | _, _, .nil => by simp [walkChain]
  | _, _, .cons (u := a) (v := b) h p => by
    have ih := X2_aux e he p
    have hsplit : (∑ x, ∑ y, if e x < e y then
          ((walkChain (SimpleGraph.Walk.cons h p) x y : ℤ) : ZMod 2) else 0)
        = (∑ x, ∑ y, if e x < e y then ((edgeChain a b x y : ℤ) : ZMod 2) else 0)
          + (∑ x, ∑ y, if e x < e y then ((walkChain p x y : ℤ) : ZMod 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [walkChain]
      split_ifs <;> push_cast <;> ring
    rw [hsplit, ih, sum_edge_par e he a b h.ne, SimpleGraph.Walk.length_cons]
    push_cast
    ring

theorem X2_holds : X2 := fun _ _ _ _ e he _ _ w => X2_aux e he w

/-- T, unconditionally. -/
theorem main_solved :
    ∀ (V F : Type) [Fintype V] [DecidableEq V] [Fintype F]
      (G : SimpleGraph V) (faceBase : F → V)
      (faceCycle : ∀ f : F, G.Walk (faceBase f) (faceBase f)),
      (∀ f : F, (faceCycle f).IsCycle) →
      (∀ c : V → V → ℤ, IsOneChain G c → (∀ v, bdry1 c v = 0) →
        ∃ α : F → ℤ, ∀ u v, c u v = ∑ f : F, α f * walkChain (faceCycle f) u v) →
      (G.Colorable 2 ↔ ∀ f : F, Even (faceCycle f).length) :=
  route X1_holds X2_holds

end Sol358902

theorem OMA.solution : type_of% @OMA.S_mo_358902.main := Sol358902.main_solved
