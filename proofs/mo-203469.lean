import OMAStatements.S_mo_203469

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hg _ _
  by_contra H
  push Not at H
  apply hg
  constructor
  intro X u v huv
  -- lift `u` along `f` after an epi `e1`
  obtain ⟨P1, e1, a1, he1, h1⟩ := H X u
  -- lift `e1 ≫ v` along `f` after an epi `e2`
  obtain ⟨P2, e2, a2, he2, h2⟩ := H P1 (e1 ≫ v)
  -- the two lifts agree after `e2`, because `f ≫ g` is monic
  have key : e2 ≫ a1 = a2 := by
    rw [← cancel_mono (f ≫ g)]
    have h1' := congrArg (fun t => e2 ≫ t ≫ g) h1
    have h2' := congrArg (fun t => t ≫ g) h2
    simp only [Category.assoc] at h1' h2' ⊢
    rw [← h1', huv, h2']
  -- hence `u` and `v` agree after the epi `e2 ≫ e1`
  have he : Epi (e2 ≫ e1) := @epi_comp _ _ _ _ _ e2 he2 e1 he1
  apply (cancel_epi (e2 ≫ e1)).1
  rw [Category.assoc, Category.assoc, h1, h2, ← Category.assoc, key]
