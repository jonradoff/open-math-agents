import OMAStatements.S_mo_460930

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  have z : (ofTypeFunctor Multiset).obj PEmpty := (0 : Multiset PEmpty)
  have x : G.obj PEmpty := e.inv.app PEmpty z
  exact PEmpty.elim (G.ε.app PEmpty x)
