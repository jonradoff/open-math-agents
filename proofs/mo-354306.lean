import OMAStatements.S_mo_354306

-- Problem: Tensor-indecomposable modules
-- Upstream: formal-conjectures statements/mo-354306.lean:0 (declaration OMA.S_mo_354306.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_354306.Sol

open OMA.S_mo_354306

/-- The quiver on one vertex with no arrows (every arrow type is empty). -/
instance emptyQuiver : Quiver.{0} (Fin 1) := ⟨fun _ _ => Empty⟩

/-- Every path in the empty quiver has length zero. -/
lemma path_length (i j : Fin 1) (p : Quiver.Path i j) : p.length = 0 := by
  cases p with
  | nil => rfl
  | cons _ e => exact Empty.elim e

/-- There is exactly one path in the empty quiver on one vertex. -/
lemma paths_eq (x y : Paths 1) : x = y := by
  obtain ⟨i, j, p⟩ := x
  obtain ⟨i', j', p'⟩ := y
  cases p with
  | nil =>
    cases p' with
    | nil =>
      obtain rfl : i = i' := Subsingleton.elim _ _
      rfl
    | cons _ e => exact Empty.elim e
  | cons _ e => exact Empty.elim e

/-- `K` is the path algebra of the one-vertex quiver with no arrows. -/
lemma presented_one (K : Type) [Field K] : presented K K 1 := by
  have p0 : Paths 1 := ⟨0, 0, Quiver.Path.nil⟩
  refine ⟨Finsupp.lapply p0, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Finsupp.single p0 x, by simp⟩
  · intro i j k p r
    simp only [Finsupp.lapply_apply]
    rw [paths_eq ⟨i, j, p⟩ p0, paths_eq ⟨j, k, r⟩ p0, paths_eq ⟨i, k, p.comp r⟩ p0]
    simp
  · intro i j k l p r hjk
    exact absurd (Subsingleton.elim j k) hjk
  · intro c hc p _
    rw [paths_eq p p0]
    simpa using hc

/-- The regular bimodule `K` is `K ⊗_K K`. -/
lemma tensor_one (K : Type) [Field K] : tensorForm K K K (fun a b z w => w = a * z * b) := by
  refine ⟨ModuleCat.of K K, ModuleCat.of K K, Algebra.ofId K _,
    (Algebra.ofId K _).comp (AlgEquiv.toOpposite K K).symm.toAlgHom,
    TensorProduct.lid K K, ?_⟩
  intro a b x y
  simp
  ring

end OMA.S_mo_354306.Sol

open OMA.S_mo_354306.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_354306.main := by
  intro H
  refine (H ℚ ℚ 1 Nat.one_pos (fun i j => ?_) (fun i p => path_length i i p)
    (presented_one ℚ)).1 (tensor_one ℚ)
  obtain rfl : i = j := Subsingleton.elim _ _
  exact Relation.EqvGen.refl i
