import OMAStatements.S_mo_98269

namespace OMA.MO98269

open OMA.S_mo_98269

/-! Part one of the answer: for `n ≤ 1` the free group on `Fin n` is commutative, so Milnor's
relators are all trivial and Milnor's group is the free group itself. -/

/-- For `n ≤ 1`, every element of `FreeGroup (Fin n)` commutes with every generator. -/
theorem commute_of_le_one {n : ℕ} (hn : n ≤ 1) (i : Fin n) (h : FreeGroup (Fin n)) :
    Commute h (FreeGroup.of i) := by
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  induction h using FreeGroup.induction_on with
  | C1 => exact Commute.one_left _
  | of x =>
    have hx : x = i := Subsingleton.elim x i
    subst hx
    exact Commute.refl _
  | inv_of x hx => exact hx.inv_left
  | mul x y hx hy => exact hx.mul_left hy

/-- For `n ≤ 1`, the normal closure of Milnor's relators is trivial. -/
theorem relators_trivial {n : ℕ} (hn : n ≤ 1) :
    Subgroup.normalClosure (milnorRelators n) = ⊥ := by
  rw [eq_bot_iff]
  apply Subgroup.normalClosure_le_normal
  rintro r ⟨i, h, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot]
  have hc : h * FreeGroup.of i = FreeGroup.of i * h := (commute_of_le_one hn i h).eq
  have hconj : h * FreeGroup.of i * h⁻¹ = FreeGroup.of i := by
    rw [hc, mul_inv_cancel_right]
  rw [hconj]
  group

/-- For `n ≤ 1`, Milnor's group of the trivial link is free. -/
theorem free_of_le_one {n : ℕ} (hn : n ≤ 1) : IsFreeGroup (MilnorTrivial n) :=
  IsFreeGroup.ofMulEquiv
    ((QuotientGroup.quotientMulEquivOfEq (relators_trivial hn)).trans
      QuotientGroup.quotientBot).symm

/-! Part two: for `n ≥ 2` Milnor's group is not free. We count homomorphisms into finite
groups. A homomorphism out of Milnor's group is determined by the images of the meridians. -/

/-- Reading a homomorphism out of Milnor's group on the meridians. -/
def res (n : ℕ) (H : Type) [Group H] (φ : MilnorTrivial n →* H) : Fin n → H :=
  fun i => φ (QuotientGroup.mk (FreeGroup.of i))

theorem res_injective (n : ℕ) (H : Type) [Group H] : Function.Injective (res n H) := by
  intro φ ψ hφψ
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro a
  exact congr_fun hφψ a

/-- In a commutative group every commutator is trivial. -/
theorem comm_commutator {H : Type} [CommGroup H] (a b : H) : a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]

/-- Into a commutative group, every assignment of the meridians extends. -/
theorem res_surjective_of_comm (n : ℕ) (H : Type) [CommGroup H] :
    Function.Surjective (res n H) := by
  intro f
  refine ⟨QuotientGroup.lift _ (FreeGroup.lift f) ?_, ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro r ⟨i, h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    exact comm_commutator _ _
  · funext i
    simp only [res, QuotientGroup.lift_mk, FreeGroup.lift_apply_of]

/-- An assignment of the meridians in `S₃` that kills no Milnor relator: two transpositions
that do not commute with each other's conjugates. -/
def bad (n : ℕ) : Fin n → Equiv.Perm (Fin 3) :=
  fun i => if i.val = 0 then Equiv.swap 0 1 else if i.val = 1 then Equiv.swap 1 2 else 1

theorem bad_not_in_range (n : ℕ) (hn : 2 ≤ n) (φ : MilnorTrivial n →* Equiv.Perm (Fin 3)) :
    res n _ φ ≠ bad n := by
  intro hφ
  have hr : FreeGroup.of (⟨0, by omega⟩ : Fin n) *
      (FreeGroup.of (⟨1, by omega⟩ : Fin n) * FreeGroup.of (⟨0, by omega⟩ : Fin n) *
        (FreeGroup.of (⟨1, by omega⟩ : Fin n))⁻¹) *
      (FreeGroup.of (⟨0, by omega⟩ : Fin n))⁻¹ *
      (FreeGroup.of (⟨1, by omega⟩ : Fin n) * FreeGroup.of (⟨0, by omega⟩ : Fin n) *
        (FreeGroup.of (⟨1, by omega⟩ : Fin n))⁻¹)⁻¹ ∈
      Subgroup.normalClosure (milnorRelators n) :=
    Subgroup.subset_normalClosure ⟨⟨0, by omega⟩, FreeGroup.of ⟨1, by omega⟩, rfl⟩
  have h1 := congrArg φ ((QuotientGroup.eq_one_iff _).2 hr)
  rw [map_one] at h1
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv] at h1
  have e0 : φ (QuotientGroup.mk (FreeGroup.of (⟨0, by omega⟩ : Fin n))) = Equiv.swap 0 1 := by
    have := congr_fun hφ ⟨0, by omega⟩
    simpa [res, bad] using this
  have e1 : φ (QuotientGroup.mk (FreeGroup.of (⟨1, by omega⟩ : Fin n))) = Equiv.swap 1 2 := by
    have := congr_fun hφ ⟨1, by omega⟩
    simpa [res, bad] using this
  rw [e0, e1] at h1
  revert h1
  decide

/-- For `n ≥ 2`, Milnor's group of the trivial link is not free. -/
theorem not_free {n : ℕ} (hn : 2 ≤ n) : ¬ IsFreeGroup (MilnorTrivial n) := by
  intro hfree
  obtain ⟨X, ⟨b⟩⟩ := hfree.nonempty_basis
  -- Homomorphisms into the group of order two pin down the size of the basis.
  have eC2 : (X → Multiplicative (ZMod 2)) ≃ (Fin n → Multiplicative (ZMod 2)) :=
    b.lift.trans (Equiv.ofBijective (res n _)
      ⟨res_injective n _, res_surjective_of_comm n _⟩)
  have hcard : Nat.card (X → Multiplicative (ZMod 2)) =
      Nat.card (Fin n → Multiplicative (ZMod 2)) := Nat.card_congr eC2
  have hXfin : Finite X := by
    by_contra hX
    rw [not_finite_iff_infinite] at hX
    rw [Nat.card_eq_zero_of_infinite, Nat.card_fun, Nat.card_fin] at hcard
    have h2 : 1 < Nat.card (Multiplicative (ZMod 2)) := Finite.one_lt_card
    have hpos : 0 < Nat.card (Multiplicative (ZMod 2)) ^ n := Nat.pow_pos (by omega)
    omega
  have hXcard : Nat.card X = n := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin] at hcard
    have h2 : 1 < Nat.card (Multiplicative (ZMod 2)) := Finite.one_lt_card
    exact Nat.pow_right_injective h2 hcard
  have eX : X ≃ Fin n := (Finite.equivFin X).trans (finCongr hXcard)
  -- Then homomorphisms into `S₃` would correspond to all assignments of the meridians.
  have hbij : Function.Bijective (res n (Equiv.Perm (Fin 3))) := by
    apply (res_injective n _).bijective_of_nat_card_le
    exact (Nat.card_congr ((Equiv.arrowCongr eX (Equiv.refl _)).symm.trans b.lift)).le
  obtain ⟨φ, hφ⟩ := hbij.2 (bad n)
  exact bad_not_in_range n hn φ hφ

end OMA.MO98269

theorem OMA.solution : type_of% @OMA.S_mo_98269.main := by
  refine ⟨fun n => inferInstance, fun n => ⟨fun h => ?_, fun h => OMA.MO98269.free_of_le_one h⟩⟩
  by_contra hn
  exact OMA.MO98269.not_free (by omega) h
