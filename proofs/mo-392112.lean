import OMAStatements.S_mo_392112

-- Problem: Ascent for projective modules
-- Upstream: formal-conjectures statements/mo-392112.lean:0 (declaration OMA.S_mo_392112.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.MO392112

open Polynomial

abbrev L : Type := Localization.Away (2 : ℤ)

noncomputable def φ : ℤ[X] →+* L :=
  Polynomial.eval₂RingHom (algebraMap ℤ L) (IsLocalization.Away.invSelf (2 : ℤ))

noncomputable instance algPL : Algebra ℤ[X] L := φ.toAlgebra

abbrev C : Type := ℤ[X] × L

lemma flat_transfer {M : Type} [AddCommMonoid M] (i j : Module ℤ M)
    (h : @Module.Flat ℤ M _ _ i) : @Module.Flat ℤ M _ _ j := by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact h

lemma proj_transfer {M : Type} [AddCommMonoid M] (i j : Module ℤ M)
    (h : @Module.Projective ℤ _ M _ i) : @Module.Projective ℤ _ M _ j := by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact h

lemma two_mul_inv : (2 : L) * IsLocalization.Away.invSelf (2 : ℤ) = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := L) (2 : ℤ)
  simpa using h

lemma phi_surj : Function.Surjective φ := by
  intro z
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (2 : ℤ) z
  refine ⟨Polynomial.C a * Polynomial.X ^ n, ?_⟩
  simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  rw [← h]
  have hu := two_mul_inv
  simp only [map_ofNat]
  calc z * 2 ^ n * IsLocalization.Away.invSelf (2 : ℤ) ^ n
      = z * (2 * IsLocalization.Away.invSelf (2 : ℤ)) ^ n := by ring
    _ = z := by rw [hu, one_pow, mul_one]

instance finPL : Module.Finite ℤ[X] L :=
  Module.Finite.of_surjective (Algebra.linearMap ℤ[X] L) phi_surj

lemma fp : Module.FinitePresentation ℤ[X] C := Module.finitePresentation_of_finite _ _

lemma projP0 : Module.Projective ℤ ℤ[X] :=
  Module.Projective.of_basis (Polynomial.basisMonomials ℤ)

lemma projP (j : Module ℤ ℤ[X]) : @Module.Projective ℤ _ ℤ[X] _ j :=
  proj_transfer _ j projP0

instance projP' : Module.Projective ℤ ℤ[X] := projP _

instance flatL : Module.Flat ℤ L :=
  flat_transfer _ _ (IsLocalization.flat L (Submonoid.powers (2 : ℤ)))

lemma flatC (j : Module ℤ C) : @Module.Flat ℤ C _ _ j := by
  have hP : Module.IsTorsionFree ℤ ℤ[X] := inferInstance
  have hL : Module.IsTorsionFree ℤ L := inferInstance
  let i : Module ℤ C := Prod.instModule
  have hC : Module.IsTorsionFree ℤ C := Prod.moduleIsTorsionFree
  exact flat_transfer i j (inferInstanceAs (Module.Flat ℤ C))

lemma inj2 : Function.Injective (algebraMap ℤ[X] C) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  simpa using h1

lemma int_eq_zero_of_dvd (n : ℤ) (h : ∀ k : ℕ, (2 : ℤ) ^ k ∣ n) : n = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h n.natAbs)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

lemma hom_to_int_zero (g : L →+ ℤ) (z : L) : g z = 0 := by
  apply int_eq_zero_of_dvd
  intro k
  set w : L := z * IsLocalization.Away.invSelf (2 : ℤ) ^ k with hw
  have hz : ((2 : ℤ) ^ k) • w = z := by
    rw [zsmul_eq_mul, hw]
    push_cast
    calc (2 : L) ^ k * (z * IsLocalization.Away.invSelf (2 : ℤ) ^ k)
        = z * (2 * IsLocalization.Away.invSelf (2 : ℤ)) ^ k := by ring
      _ = z := by rw [two_mul_inv, one_pow, mul_one]
  refine ⟨g w, ?_⟩
  rw [← hz, map_zsmul, smul_eq_mul]

lemma L_nontrivial : (1 : L) ≠ 0 := by
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have hinj : Function.Injective (algebraMap ℤ L) :=
    IsLocalization.injective L (M := Submonoid.powers (2 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors h2)
  intro h
  have h' : algebraMap ℤ L 1 = algebraMap ℤ L 0 := by simpa using h
  exact one_ne_zero (hinj h')

lemma not_proj (j : Module ℤ C) : ¬ @Module.Projective ℤ _ C _ j := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  have h0 : s ((0 : ℤ[X]), (1 : L)) = 0 := by
    ext c
    let g : L →+ ℤ := ((Finsupp.lapply c : (C →₀ ℤ) →ₗ[ℤ] ℤ).toAddMonoidHom.comp
      s.toAddMonoidHom).comp (AddMonoidHom.inr ℤ[X] L)
    exact hom_to_int_zero g 1
  have h1 := hs ((0 : ℤ[X]), (1 : L))
  rw [h0, map_zero] at h1
  have h2 := congrArg Prod.snd h1
  exact L_nontrivial (by simpa using h2.symm)

end OMA.MO392112

theorem OMA.solution : type_of% @OMA.S_mo_392112.main := by
  intro h
  exact OMA.MO392112.not_proj _ (@h ℤ (Polynomial ℤ) OMA.MO392112.C _ _ _ _ _ _
    (IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)) (RingHom.injective_int _)
    OMA.MO392112.inj2 (OMA.MO392112.projP _) OMA.MO392112.fp (OMA.MO392112.flatC _))
