import OMAStatements.S_mo_286954

namespace OMA.S_mo_286954

open AlgebraicGeometry CategoryTheory

universe u

/-- At a closed point of a scheme locally of finite type over a field, the composite
`k → O_{Z,z} → κ(z)` is a finite ring map (Jacobson property of `Spec k`). -/
lemma key_finite {k : Type u} [Field k] (Z : Scheme.{u}) (base : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType base] (z : Z) (hz : z ∈ closedPoints Z) :
    (Spec.preimage (Z.fromSpecStalk z ≫ base) ≫ Z.residue z).hom.Finite := by
  have h1 : IsClosedImmersion (Z.fromSpecResidueField z) :=
    isClosed_singleton_iff_isClosedImmersion.mp hz
  have h2 : LocallyOfFiniteType (Z.fromSpecResidueField z ≫ base) := inferInstance
  have h3 : IsFinite (Z.fromSpecResidueField z ≫ base) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr h2
  have h4 : Z.fromSpecResidueField z ≫ base =
      Spec.map (Spec.preimage (Z.fromSpecStalk z ≫ base) ≫ Z.residue z) := by
    rw [Spec.map_comp, Spec.map_preimage, Scheme.fromSpecResidueField, Category.assoc]
  rw [h4] at h3
  exact (IsFinite.SpecMap_iff _).mp h3

/-- Over an algebraically closed field the residue field at a closed point is the field itself. -/
lemma key_surj {k : Type u} [Field k] [IsAlgClosed k] (Z : Scheme.{u})
    (base : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType base] (z : Z) (hz : z ∈ closedPoints Z) :
    Function.Surjective (Spec.preimage (Z.fromSpecStalk z ≫ base) ≫ Z.residue z).hom :=
  (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (RingHom.IsIntegral.of_finite (key_finite Z base z hz))).2

/-- The scalars of a closed model hit every residue class of every stalk. -/
lemma scalars_residue_surj {k : Type u} [Field k] [IsAlgClosed k] {X : LocallyRingedSpace.{u}}
    (M : ClosedModel k X) (x : X) :
    Function.Surjective ((IsLocalRing.residue (X.presheaf.stalk x)).comp (M.scalars x).hom) := by
  have := M.locallyFiniteType
  have := M.stalkIso x
  intro b
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨b', rfl⟩ : ∃ b', (M.inclusion.stalkMap x).hom b' = b :=
    ⟨(inv (M.inclusion.stalkMap x)).hom b, by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]⟩
  have hz : M.inclusion.base x ∈ closedPoints M.ambient := M.image ▸ Set.mem_range_self x
  obtain ⟨c, hc⟩ := key_surj M.ambient M.base (M.inclusion.base x) hz
    ((M.ambient.residue _).hom b')
  refine ⟨c, ?_⟩
  have hc' : IsLocalRing.residue _
      ((Spec.preimage (M.ambient.fromSpecStalk (M.inclusion.base x) ≫ M.base)).hom c) =
      IsLocalRing.residue _ b' := by
    exact hc
  simp only [RingHom.comp_apply, ClosedModel.scalars, CommRingCat.hom_comp]
  rw [← IsLocalRing.ResidueField.map_residue (M.inclusion.stalkMap x).hom b',
    ← IsLocalRing.ResidueField.map_residue (M.inclusion.stalkMap x).hom, hc']

end OMA.S_mo_286954

theorem OMA.solution : type_of% @OMA.S_mo_286954.main := by
  intro k _ _ X Y MX MY f overK x
  constructor
  intro a ha
  by_contra hna
  have hsurj : Function.Surjective
      ((IsLocalRing.residue (X.presheaf.stalk x)).comp (f.hom.stalkMap x).hom) := by
    intro b
    obtain ⟨c, hc⟩ := OMA.S_mo_286954.scalars_residue_surj MX x b
    refine ⟨(MY.scalars (f.hom.base x)).hom c, ?_⟩
    rw [← overK x] at hc
    simpa using hc
  have hker := RingHom.ker_isMaximal_of_surjective _ hsurj
  have heq := IsLocalRing.eq_maximalIdeal hker
  have ha' : a ∈ RingHom.ker
      ((IsLocalRing.residue (X.presheaf.stalk x)).comp (f.hom.stalkMap x).hom) := by
    rw [heq]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hna
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at ha'
  exact ((IsLocalRing.mem_maximalIdeal _).mp ha') ha
