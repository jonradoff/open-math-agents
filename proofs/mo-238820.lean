import OMAStatements.S_mo_238820

namespace OMA.P_mo_238820

open OMA.S_mo_238820

abbrev KK : Type := AlgebraicClosure (ZMod 2)

lemma torsion (u : KKˣ) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  have hx : IsIntegral (ZMod 2) (u : KK) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ZMod 2) (u : KK)).isIntegral
  have : FiniteDimensional (ZMod 2) (IntermediateField.adjoin (ZMod 2) ({(u : KK)} : Set KK)) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : Finite (IntermediateField.adjoin (ZMod 2) ({(u : KK)} : Set KK)) :=
    Module.finite_of_finite (ZMod 2)
  let y : IntermediateField.adjoin (ZMod 2) ({(u : KK)} : Set KK) :=
    ⟨(u : KK), IntermediateField.mem_adjoin_simple_self _ _⟩
  have hy : y ≠ 0 := by
    intro h
    apply u.ne_zero
    have := congrArg Subtype.val h
    simpa [y] using this
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (Units.mk0 y hy))
  refine ⟨m, hm, ?_⟩
  ext
  have := congrArg (fun z : (IntermediateField.adjoin (ZMod 2) ({(u : KK)} : Set KK))ˣ =>
    ((z : IntermediateField.adjoin (ZMod 2) ({(u : KK)} : Set KK)) : KK)) hpow
  simpa [y] using this

lemma tprod_zero (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Additive KKˣ) :
    PiTensorProduct.tprod ℤ f = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨m, hm, hum⟩ := torsion (Additive.toMul (f i1))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul (f i0) : KKˣ) : KK) hm
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hz
    exact (Additive.toMul (f i0)).ne_zero hz.symm
  let w : Additive KKˣ := Additive.ofMul (Units.mk0 z hz0)
  let g := Function.update f i0 w
  have h1 : (m : ℤ) • w = f i0 := by
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    ext
    simp [w, hz]
  have hf : f = Function.update g i0 ((m : ℤ) • w) := by
    rw [h1]; simp [g]
  have hg : Function.update g i0 w = g := by simp [g]
  have hg1 : g i1 = f i1 := by simp [g, hne]
  rw [hf, MultilinearMap.map_update_smul, hg]
  have key : (m : ℤ) • PiTensorProduct.tprod ℤ g =
      PiTensorProduct.tprod ℤ (Function.update g i1 ((m : ℤ) • g i1)) := by
    rw [MultilinearMap.map_update_smul, Function.update_eq_self]
  rw [key]
  apply MultilinearMap.map_coord_zero _ i1
  rw [Function.update_self, hg1, natCast_zsmul]
  apply Additive.toMul.injective
  rw [toMul_nsmul, hum]
  rfl

end OMA.P_mo_238820

open OMA.S_mo_238820 OMA.P_mo_238820 in
theorem OMA.solution : type_of% @OMA.S_mo_238820.main := by
  refine ⟨KK, inferInstance, inferInstance, ?_⟩
  intro n hn
  have hT : ∀ x : TensorPower KK n, x = 0 := by
    intro x
    refine PiTensorProduct.induction_on x ?_ ?_
    · intro r f
      rw [tprod_zero n hn f, smul_zero]
    · intro x y hx hy
      rw [hx, hy, add_zero]
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [hT x, hT y]
