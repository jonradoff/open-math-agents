import OMAStatements.S_mo_66675

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory

namespace OMA.Sol66675

/-- Sets with an antisymmetric (not necessarily reflexive) binary relation. -/
structure RS : Type 1 where
  carrier : Type
  rel : carrier → carrier → Prop
  anti : ∀ a b, rel a b → rel b a → a = b

/-- Relation-preserving maps. -/
structure RS.Hom (X Y : RS) : Type where
  toFun : X.carrier → Y.carrier
  map_rel : ∀ a b, X.rel a b → Y.rel (toFun a) (toFun b)

instance : LargeCategory RS where
  Hom := RS.Hom
  id X := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun _ _ h => g.map_rel _ _ (f.map_rel _ _ h)⟩

theorem RS.Hom.ext' {X Y : RS} {f g : RS.Hom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  subst h
  rfl

theorem RS.hom_ext {X Y : RS} {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g :=
  RS.Hom.ext' h

/-- The product of two objects: componentwise relation. -/
def RS.prod (X Y : RS) : RS where
  carrier := X.carrier × Y.carrier
  rel a b := X.rel a.1 b.1 ∧ Y.rel a.2 b.2
  anti a b h h' := Prod.ext (X.anti _ _ h.1 h'.1) (Y.anti _ _ h.2 h'.2)

/-- The terminal object: one point with a loop. -/
def RS.one : RS where
  carrier := PUnit
  rel _ _ := True
  anti _ _ _ _ := rfl

def RS.pfst (X Y : RS) : RS.prod X Y ⟶ X := ⟨Prod.fst, fun _ _ h => h.1⟩
def RS.psnd (X Y : RS) : RS.prod X Y ⟶ Y := ⟨Prod.snd, fun _ _ h => h.2⟩

def RS.plift {T X Y : RS} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ RS.prod X Y :=
  ⟨fun z => (f.toFun z, g.toFun z), fun a b h => ⟨f.map_rel a b h, g.map_rel a b h⟩⟩

def RS.prodCone (X Y : RS) : LimitCone (pair X Y) where
  cone := BinaryFan.mk (RS.pfst X Y) (RS.psnd X Y)
  isLimit := BinaryFan.IsLimit.mk _ (fun f g => RS.plift f g) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m hf hg => by
      subst hf hg
      rfl)

def RS.termCone : LimitCone (Functor.empty.{0} RS) where
  cone := asEmptyCone RS.one
  isLimit := IsTerminal.ofUniqueHom (fun X => (⟨fun _ => PUnit.unit, fun _ _ _ => trivial⟩ : X ⟶ RS.one))
    (fun X m => RS.hom_ext (funext fun _ => rfl))

instance : CartesianMonoidalCategory RS :=
  CartesianMonoidalCategory.ofChosenFiniteProducts RS.termCone RS.prodCone

/-- The forgetful functor to types. -/
abbrev RS.forget : RS ⥤ Type where
  obj X := X.carrier
  map f := TypeCat.ofHom f.toFun

instance : RS.forget.Faithful where
  map_injective h := RS.hom_ext (funext fun x => types_congr_hom h x)

/-- The discrete (empty relation) structure on a type. -/
def RS.disc : Type ⥤ RS where
  obj A := ⟨A, fun _ _ => False, fun _ _ h _ => h.elim⟩
  map f := ⟨f, fun _ _ h => h.elim⟩

def RS.adj : RS.disc ⊣ RS.forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X =>
        { toFun := fun f => TypeCat.ofHom f.toFun
          invFun := fun g => ⟨fun a => g a, fun _ _ h => h.elim⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

instance : PreservesFiniteProducts RS.forget := by
  have : PreservesLimitsOfSize.{0, 0} RS.forget := RS.adj.rightAdjoint_preservesLimits
  infer_instance

theorem RS.Grel_anti (a b : ℤ) (h : (a = 0 ∧ b = 0) ∨ (1 ≤ a ∧ a < b))
    (h' : (b = 0 ∧ a = 0) ∨ (1 ≤ b ∧ b < a)) : a = b := by
  omega

theorem RS.Gmul_rel (a1 a2 b1 b2 : ℤ) (h1 : (a1 = 0 ∧ b1 = 0) ∨ (1 ≤ a1 ∧ a1 < b1))
    (h2 : (a2 = 0 ∧ b2 = 0) ∨ (1 ≤ a2 ∧ a2 < b2)) :
    (a1 + a2 = 0 ∧ b1 + b2 = 0) ∨ (1 ≤ a1 + a2 ∧ a1 + a2 < b1 + b2) := by
  omega

theorem RS.int_aux {u v : ℤ} (h : u + v = 0) : u = -v := by
  omega

/-- The relation on the integers: `0 R 0`, and `x R y` for `1 ≤ x < y`. -/
abbrev RS.G : RS where
  carrier := ℤ
  rel x y := (x = 0 ∧ y = 0) ∨ (1 ≤ x ∧ x < y)
  anti a b h h' := RS.Grel_anti a b h h'

def RS.Gone : 𝟙_ RS ⟶ RS.G := ⟨fun _ => (0 : ℤ), fun _ _ _ => Or.inl ⟨rfl, rfl⟩⟩

def RS.Gmul : RS.G ⊗ RS.G ⟶ RS.G :=
  ⟨fun p => (p.1 : ℤ) + (p.2 : ℤ), fun a b h => RS.Gmul_rel a.1 a.2 b.1 b.2 h.1 h.2⟩

instance : MonObj RS.G where
  one := RS.Gone
  mul := RS.Gmul
  one_mul := RS.hom_ext (funext fun p => by
    change (0 : ℤ) + p.2 = p.2
    simp)
  mul_one := RS.hom_ext (funext fun p => by
    change p.1 + (0 : ℤ) = p.1
    simp)
  mul_assoc := RS.hom_ext (funext fun p => by
    change (p.1.1 + p.1.2) + p.2 = p.1.1 + (p.1.2 + p.2)
    ring)

theorem RS.mu_apply (a b : ℤ) :
    letI : RS.forget.Monoidal := Functor.Monoidal.ofChosenFiniteProducts RS.forget
    (Functor.LaxMonoidal.μ RS.forget RS.G RS.G (a, b) : ℤ × ℤ) = (a, b) := by
  letI : RS.forget.Monoidal := Functor.Monoidal.ofChosenFiniteProducts RS.forget
  have h1 := types_congr_hom (Functor.Monoidal.μ_fst RS.forget RS.G RS.G) (a, b)
  have h2 := types_congr_hom (Functor.Monoidal.μ_snd RS.forget RS.G RS.G) (a, b)
  exact Prod.ext h1 h2

theorem RS.key (inv : RS.forget.obj RS.G ⟶ RS.forget.obj RS.G) :
    letI : RS.forget.Monoidal := Functor.Monoidal.ofChosenFiniteProducts RS.forget
    letI : MonObj (RS.forget.obj RS.G) := RS.forget.monObjObj RS.G
    OMA.S_mo_66675.IsGroupInverse (RS.forget.obj RS.G) inv ↔ ∀ x : ℤ, inv x = -x := by
  have hmul : ∀ (f g : RS.forget.obj RS.G ⟶ RS.forget.obj RS.G) (x : ℤ),
      (letI : RS.forget.Monoidal := Functor.Monoidal.ofChosenFiniteProducts RS.forget
       letI : MonObj (RS.forget.obj RS.G) := RS.forget.monObjObj RS.G
       (lift f g ≫ MonObj.mul) x) = (f x : ℤ) + (g x : ℤ) := by
    intro f g x
    have hm := RS.mu_apply (f x) (g x)
    show (letI : RS.forget.Monoidal := Functor.Monoidal.ofChosenFiniteProducts RS.forget
      RS.Gmul.toFun (Functor.LaxMonoidal.μ RS.forget RS.G RS.G (f x, g x))) = (f x : ℤ) + (g x : ℤ)
    rw [hm]
    rfl
  constructor
  · rintro ⟨h1, -⟩ x
    have h := types_congr_hom h1 x
    have h' : (letI : RS.forget.Monoidal := Functor.Monoidal.ofChosenFiniteProducts RS.forget
       letI : MonObj (RS.forget.obj RS.G) := RS.forget.monObjObj RS.G
       (lift inv (𝟙 _) ≫ MonObj.mul) x) = (0 : ℤ) := h
    rw [hmul] at h'
    exact RS.int_aux h'
  · intro h
    constructor
    · apply ConcreteCategory.hom_ext
      intro x
      have := hmul inv (𝟙 _) x
      have h3 : (inv x : ℤ) = -x := h x
      refine this.trans ?_
      show (inv x : ℤ) + x = 0
      rw [h3]
      exact neg_add_cancel x
    · apply ConcreteCategory.hom_ext
      intro x
      have := hmul (𝟙 _) inv x
      have h3 : (inv x : ℤ) = -x := h x
      refine this.trans ?_
      show (x : ℤ) + inv x = 0
      rw [h3]
      exact add_neg_cancel x

theorem RS.hD : OMA.S_mo_66675.IsDVirtualGroupObject RS.forget RS.G :=
  ⟨TypeCat.ofHom (fun x : ℤ => -x), (RS.key _).2 fun _ => rfl⟩

/-- The swap of `-1` and `-2`, an endomorphism of `G`. -/
def RS.sw : RS.G ⟶ RS.G :=
  ⟨fun x => if x = -1 then -2 else if x = -2 then -1 else x, fun (a b : ℤ) h => by
    change (a = 0 ∧ b = 0) ∨ (1 ≤ a ∧ a < b) at h
    change ((if a = -1 then -2 else if a = -2 then -1 else a) = 0 ∧
        (if b = -1 then -2 else if b = -2 then -1 else b) = 0) ∨
      (1 ≤ (if a = -1 then -2 else if a = -2 then -1 else a) ∧
        (if a = -1 then -2 else if a = -2 then -1 else a) <
          (if b = -1 then -2 else if b = -2 then -1 else b))
    split_ifs <;> omega⟩

end OMA.Sol66675

open OMA.Sol66675 in
theorem OMA.solution : type_of% @OMA.S_mo_66675.main := by
  intro h
  obtain ⟨F, α, i, hi⟩ := h RS Type RS.forget RS.G RS.hD
  have hinv := (RS.key _).1 hi
  have hinj : ∀ y z, α.hom.app RS.G y = α.hom.app RS.G z → y = z := by
    intro y z hyz
    have hy := types_congr_hom (α.hom_inv_id_app RS.G) y
    have hz := types_congr_hom (α.hom_inv_id_app RS.G) z
    simp only [types_comp_apply, types_id_apply] at hy hz
    rw [← hy, ← hz, hyz]
  have hnat : ∀ y, α.hom.app RS.G ((F.map RS.sw).toFun y) = RS.sw.toFun (α.hom.app RS.G y) := by
    intro y
    have := types_congr_hom (α.hom.naturality RS.sw) y
    exact this
  have hp : α.hom.app RS.G (i.toFun 1) = -1 := hinv 1
  have hq : α.hom.app RS.G (i.toFun 2) = -2 := hinv 2
  have hpq : (F.obj RS.G).rel (i.toFun 1) (i.toFun 2) := i.map_rel 1 2 (Or.inr ⟨le_refl _, by norm_num⟩)
  have hsp : (F.map RS.sw).toFun (i.toFun 1) = i.toFun 2 := by
    apply hinj
    rw [hnat, hp, hq]
    rfl
  have hsq : (F.map RS.sw).toFun (i.toFun 2) = i.toFun 1 := by
    apply hinj
    rw [hnat, hp, hq]
    rfl
  have hqp : (F.obj RS.G).rel (i.toFun 2) (i.toFun 1) := by
    have := (F.map RS.sw).map_rel _ _ hpq
    rwa [hsp, hsq] at this
  have heq := (F.obj RS.G).anti _ _ hpq hqp
  rw [heq] at hp
  rw [hp] at hq
  norm_num at hq
