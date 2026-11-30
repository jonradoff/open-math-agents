import OMAStatements.S_mo_95652

/-!
# mo-95652: the curve y^2 + y = x^3 over the algebraic closure of F_2

Let `A = F[X]` with `F` of characteristic two, `K = Frac A` and `R = A[Y]/(Y^2 + Y - X^3)`, the
affine coordinate ring. The polynomial is irreducible over `K` (Gauss), so `L = K[Y]/(Y^2 + Y - X^3)`
is a field and `R` embeds in it. Its derivative is `2Y + 1 = 1`, so `L/K` is separable and the
discriminant of the power basis `1, Y` is `-1`. Mathlib's discriminant bound then puts every element
of `L` integral over `A` into `A[Y]`, so `R` is the integral closure of the Dedekind domain `A` in
`L`, hence Dedekind. Every `x` has some `y` with `y^2 + y = x^3` (algebraically closed field), and all
these points are nonsingular since `2y + 1 = 1`. So there are infinitely many points, and Mathlib's
injection of the points into the class group makes the class group infinite.
-/

open Polynomial

namespace OMA.Sol95652

variable (F : Type) [Field F] [CharP F 2]

noncomputable abbrev W : WeierstrassCurve.Affine F := ⟨0, 0, 1, 0, 0⟩

abbrev K : Type := RatFunc F

noncomputable abbrev g : (K F)[X] := (W F).polynomial.map (algebraMap F[X] (K F))

theorem g_monic : (g F).Monic := (W F).monic_polynomial.map _

theorem g_irred : Irreducible (g F) :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (W F).monic_polynomial).mp
    (W F).irreducible_polynomial

instance : Fact (Irreducible (g F)) := ⟨g_irred F⟩

abbrev L : Type := AdjoinRoot (g F)

theorem two_F : (2 : F) = 0 := CharTwo.two_eq_zero

theorem deriv_W : derivative (W F).polynomial = 1 := by
  have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  simp only [WeierstrassCurve.Affine.polynomial]
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_C,
    derivative_X, zero_mul, zero_add, mul_one, sub_zero, map_zero, map_one]
  simp [h2]

theorem deriv_g : derivative (g F) = 1 := by
  rw [derivative_map, deriv_W, Polynomial.map_one]

theorem aeval_root_W : aeval (AdjoinRoot.root (g F)) (W F).polynomial = 0 := by
  rw [← aeval_map_algebraMap (K F), AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

noncomputable def phi : (W F).CoordinateRing →ₐ[F[X]] L F :=
  AdjoinRoot.liftAlgHom (W F).polynomial (Algebra.ofId F[X] (L F)) (AdjoinRoot.root (g F))
    (by rw [← aeval_root_W F, aeval_def]; rfl)

noncomputable instance : Algebra (W F).CoordinateRing (L F) := (phi F).toRingHom.toAlgebra

instance : IsScalarTower F[X] (W F).CoordinateRing (L F) :=
  IsScalarTower.of_algebraMap_eq fun x => ((phi F).commutes x).symm

theorem phi_mk (P : F[X][X]) :
    phi F (AdjoinRoot.mk _ P) = AdjoinRoot.mk (g F) (P.map (algebraMap F[X] (K F))) := by
  rw [phi, AdjoinRoot.liftAlgHom_mk, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap]
  rfl

theorem phi_injective : Function.Injective (phi F) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [phi_mk, AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (g_monic F),
    ← map_modByMonic _ (W F).monic_polynomial] at hy
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (W F).monic_polynomial]
  exact Polynomial.map_injective _ (IsFractionRing.injective F[X] (K F))
    (by rw [hy, Polynomial.map_zero])

instance : Module.Finite F[X] (W F).CoordinateRing :=
  Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis (W F))

instance : Algebra.IsIntegral F[X] (W F).CoordinateRing := Algebra.IsIntegral.of_finite _ _

noncomputable abbrev pb : PowerBasis (K F) (L F) := AdjoinRoot.powerBasis (g_monic F).ne_zero

instance : FiniteDimensional (K F) (L F) := (pb F).finite

theorem minpoly_root : minpoly (K F) (AdjoinRoot.root (g F)) = g F := by
  rw [AdjoinRoot.minpoly_root (g_monic F).ne_zero, (g_monic F).leadingCoeff, inv_one, C_1,
    mul_one]

instance : Algebra.IsSeparable (K F) (L F) := by
  have hsep : IsSeparable (K F) (AdjoinRoot.root (g F)) := by
    rw [IsSeparable, minpoly_root, separable_def, deriv_g]
    exact isCoprime_one_right
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (K F) (L F)).mpr hsep
  exact ⟨fun x => IntermediateField.isSeparable_of_mem_isSeparable (K F) (L F)
    (L := IntermediateField.adjoin (K F) {AdjoinRoot.root (g F)})
    (by rw [IntermediateField.adjoin_root_eq_top]; trivial)⟩

theorem pb_dim : (pb F).dim = 2 := by
  rw [AdjoinRoot.powerBasis_dim, (W F).monic_polynomial.natDegree_map,
    WeierstrassCurve.Affine.natDegree_polynomial]

theorem discr_pb : Algebra.discr (K F) (pb F).basis = -1 := by
  rw [Algebra.discr_powerBasis_eq_norm, PowerBasis.finrank (pb F), pb_dim, AdjoinRoot.powerBasis_gen, minpoly_root,
    deriv_g, map_one, map_one]
  norm_num

instance : IsIntegralClosure (W F).CoordinateRing F[X] (L F) where
  algebraMap_injective := phi_injective F
  isIntegral_iff := by
    intro x
    constructor
    · intro hx
      have hint : IsIntegral F[X] (pb F).gen := by
        have : (pb F).gen = algebraMap (W F).CoordinateRing (L F)
            (AdjoinRoot.root (W F).polynomial) := by
          rw [AdjoinRoot.powerBasis_gen]
          exact (AdjoinRoot.liftAlgHom_root _ _ _ _).symm
        rw [this]
        exact (Algebra.IsIntegral.isIntegral _).algebraMap
      have h := Algebra.discr_mul_isIntegral_mem_adjoin (K F) hint hx
      rw [discr_pb, neg_one_smul] at h
      have h' := neg_mem h
      rw [neg_neg] at h'
      have hle : Algebra.adjoin F[X] {(pb F).gen} ≤ (phi F).range := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, AdjoinRoot.powerBasis_gen]
        exact ⟨AdjoinRoot.root (W F).polynomial, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
      obtain ⟨y, hy⟩ := hle h'
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      exact (Algebra.IsIntegral.isIntegral y).algebraMap

theorem dedekind : IsDedekindDomain (W F).CoordinateRing :=
  IsIntegralClosure.isDedekindDomain F[X] (K F) (L F) (W F).CoordinateRing

theorem infinite_points [IsAlgClosed F] : Infinite (W F).Point := by
  have hy : ∀ x : F, ∃ y : F, y ^ 2 + y = x ^ 3 := fun x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + X - C (x ^ 3) : F[X]) (by
      rw [degree_sub_C (by rw [degree_add_eq_left_of_degree_lt] <;> simp), degree_add_eq_left_of_degree_lt]
      <;> simp)
    exact ⟨y, by simpa [sub_eq_zero] using hy⟩
  choose y hy using hy
  have hns : ∀ x, (W F).Nonsingular x (y x) := fun x => by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inr ?_⟩
    · simpa using hy x
    · simp [two_F]
  exact Infinite.of_injective (fun x => WeierstrassCurve.Affine.Point.some x (y x) (hns x))
    (fun a b h => (WeierstrassCurve.Affine.Point.some.inj h).1)

theorem infinite_class [IsAlgClosed F] : Infinite (ClassGroup (W F).CoordinateRing) := by
  classical
  have := infinite_points F
  exact Infinite.of_injective
    (fun P => Additive.toMul (WeierstrassCurve.Affine.Point.toClass P))
    (Additive.toMul.injective.comp WeierstrassCurve.Affine.Point.toClass_injective)

end OMA.Sol95652

theorem OMA.solution : type_of% @OMA.S_mo_95652.main :=
  ⟨OMA.Sol95652.dedekind (AlgebraicClosure (ZMod 2)),
    OMA.Sol95652.infinite_class (AlgebraicClosure (ZMod 2))⟩
