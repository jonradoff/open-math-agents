import OMAStatements.S_mo_449623

namespace OMA.MO449623

open OMA.S_mo_449623

universe u

/-- Pairs of words whose inclusion fails in some space. -/
def Bad : Type :=
  {p : List Bool × List Bool //
    ∃ (Y : Type u) (s : TopologicalSpace Y), ¬ @IncludedOn Y s p.1 p.2}

/-- A chosen space witnessing the failure for a bad pair. -/
noncomputable def wit (p : Bad.{u}) : Σ Y : Type u, TopologicalSpace Y :=
  ⟨Classical.choose p.2, Classical.choose (Classical.choose_spec p.2)⟩

theorem wit_spec (p : Bad.{u}) :
    ¬ @IncludedOn (wit p).1 (wit p).2 p.1.1 p.1.2 :=
  Classical.choose_spec (Classical.choose_spec p.2)

/-- Word actions commute with restriction to a summand of a disjoint sum. -/
theorem preimage_wordAction {ι : Type} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)]
    (i : ι) (w : List Bool) (A : Set (Σ j, Z j)) :
    Sigma.mk i ⁻¹' wordAction w A = wordAction w (Sigma.mk i ⁻¹' A) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      show Sigma.mk i ⁻¹' closure (wordAction w A) = closure (wordAction w (Sigma.mk i ⁻¹' A))
      rw [isOpenMap_sigmaMk.preimage_closure_eq_closure_preimage continuous_sigmaMk, ih]
    | true =>
      show Sigma.mk i ⁻¹' (wordAction w A)ᶜ = (wordAction w (Sigma.mk i ⁻¹' A))ᶜ
      rw [Set.preimage_compl, ih]

/-- The disjoint sum of one counterexample space per bad pair has exactly the universal inclusions. -/
theorem main_aux :
    ∃ (X : Type u) (t : TopologicalSpace X), ∀ v w : List Bool,
      (∀ (Y : Type u) (s : TopologicalSpace Y), @IncludedOn Y s v w) ↔
        @IncludedOn X t v w := by
  let Z : Bad.{u} → Type u := fun p => (wit p).1
  let tZ : ∀ p, TopologicalSpace (Z p) := fun p => (wit p).2
  refine ⟨Σ p, Z p, inferInstance, ?_⟩
  intro v w
  constructor
  · intro h
    exact h _ _
  · intro hX
    by_contra hne
    have hbad : ∃ (Y : Type u) (s : TopologicalSpace Y),
        ¬ @IncludedOn Y s v w := by
      simpa only [not_forall] using hne
    let p : Bad.{u} := ⟨(v, w), hbad⟩
    apply wit_spec p
    intro B
    have h1 := Set.preimage_mono (f := Sigma.mk p) (hX (Sigma.mk p '' B))
    rw [preimage_wordAction, preimage_wordAction,
      Set.preimage_image_eq _ sigma_mk_injective] at h1
    exact h1

end OMA.MO449623

theorem OMA.solution : type_of% @OMA.S_mo_449623.main := by
  exact OMA.MO449623.main_aux
