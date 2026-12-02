import OMAStatements.S_mo_348763

open CategoryTheory Opposite

namespace OMA.P348763

abbrev M2 := Multiplicative (ZMod 2)
abbrev C2 := SingleObj M2

def tw (h : M2) : ZMod 2 := Multiplicative.toAdd h

theorem tw_one : tw 1 = 0 := rfl

theorem tw_mul (a b : M2) : tw (a * b) = tw a + tw b := rfl

def Zf : (C2 × C2)ᵒᵖ ⥤ Type where
  obj _ := ZMod 2
  map {x y} h := TypeCat.ofHom (fun z : ZMod 2 =>
    z + tw (show M2 from h.unop.1) + tw (show M2 from h.unop.2))
  map_id := by
    intro x
    ext z
    show z + tw 1 + tw 1 = z
    rw [tw_one]
    ring
  map_comp := by
    intro x y w h1 h2
    ext z
    show z + tw ((show M2 from h1.unop.1) * (show M2 from h2.unop.1)) +
        tw ((show M2 from h1.unop.2) * (show M2 from h2.unop.2)) =
      (z + tw (show M2 from h1.unop.1) + tw (show M2 from h1.unop.2)) +
        tw (show M2 from h2.unop.1) + tw (show M2 from h2.unop.2)
    rw [tw_mul, tw_mul]
    ring

end OMA.P348763

open OMA.P348763 in
theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨C2, C2, inferInstance, inferInstance, Zf, ?_⟩
  intro X Y hE
  obtain ⟨e, hinj, hnat⟩ := hE
  let s : C2 := SingleObj.star M2
  let σ : s ⟶ s := (Multiplicative.ofAdd (1 : ZMod 2) : M2)
  have h1 : e s s ((0 : ZMod 2) + 1 + 1) =
      (X.map σ.op (e s s (0 : ZMod 2)).1, Y.map σ.op (e s s (0 : ZMod 2)).2) :=
    hnat σ σ (0 : ZMod 2)
  have h11 : (0 : ZMod 2) + 1 + 1 = 0 := by decide
  have h2 : e s s (1 : ZMod 2) =
      (X.map σ.op (e s s (0 : ZMod 2)).1, Y.map (𝟙 s).op (e s s (0 : ZMod 2)).2) :=
    hnat σ (𝟙 s) (0 : ZMod 2)
  have key : ∀ y : Y.obj (op s), Y.map (𝟙 s).op y = y := fun y =>
    Functor.map_id_apply Y (op s) y
  have hc : e s s ((0 : ZMod 2) + 1 + 1) = e s s (0 : ZMod 2) := congrArg (e s s) h11
  have h1' := hc.symm.trans h1
  have hfst : X.map σ.op (e s s (0 : ZMod 2)).1 = (e s s (0 : ZMod 2)).1 :=
    (congrArg Prod.fst h1').symm
  have h3 : e s s (1 : ZMod 2) = e s s (0 : ZMod 2) :=
    h2.trans (Prod.ext hfst (key _))
  have h4 : (1 : ZMod 2) = 0 := hinj s s h3
  exact absurd h4 (by decide)
