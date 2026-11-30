import OMAStatements.S_mo_355624

-- Problem: Comparing zeroth Hochschild homology and cohomology for algebras
-- Upstream: formal-conjectures statements/mo-355624.lean:0 (declaration OMA.S_mo_355624.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)

/-!
# mo-355624: the centre can be bigger than the cocentre

Counterexample: the tensor algebra of the rational space V of dimension four, cut at degree
three, A = Q + V + V (x) V (dimension 21), with product
(a, v, M)(b, w, N) = (ab, aw + bv, aN + bM + v (x) w).
Its commutators are (0, 0, v (x) w - w (x) v), so the span of commutators contains every
antisymmetric array and A modulo commutators has dimension at most 15 (the scalar, the vector
and the symmetric part of the array survive). Every element with zero degree one part is
central, so the centre has dimension at least 21 - 4 = 17 > 15.
-/

namespace OMA.MO355624

/-- The tensor algebra of the rational space of dimension four, cut at degree three:
triples (s, v, m) with s a scalar, v a vector of length four and m a four by four array. -/
def TA : Type := ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ)

instance : AddCommGroup TA :=
  inferInstanceAs (AddCommGroup (ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ)))

instance : Module ℚ TA :=
  inferInstanceAs (Module ℚ (ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ)))

instance : FiniteDimensional ℚ TA :=
  inferInstanceAs (FiniteDimensional ℚ (ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ)))

def TA.mk (a : ℚ) (v : Fin 4 → ℚ) (m : Fin 4 → Fin 4 → ℚ) : TA := (a, v, m)
def TA.s (x : TA) : ℚ := Prod.fst x
def TA.v (x : TA) : Fin 4 → ℚ := (Prod.snd x).1
def TA.m (x : TA) : Fin 4 → Fin 4 → ℚ := (Prod.snd x).2

theorem TA.ext {x y : TA} (h1 : x.s = y.s) (h2 : ∀ i, x.v i = y.v i)
    (h3 : ∀ i j, x.m i j = y.m i j) : x = y :=
  Prod.ext h1 (Prod.ext (funext h2) (funext fun i => funext (h3 i)))

instance : Mul TA :=
  ⟨fun x y => TA.mk (x.s * y.s) (fun i => x.s * y.v i + y.s * x.v i)
    (fun i j => x.s * y.m i j + y.s * x.m i j + x.v i * y.v j)⟩

instance : One TA := ⟨TA.mk 1 0 0⟩

@[simp] theorem s_mk (a : ℚ) (v : Fin 4 → ℚ) (m : Fin 4 → Fin 4 → ℚ) : (TA.mk a v m).s = a := rfl
@[simp] theorem v_mk (a : ℚ) (v : Fin 4 → ℚ) (m : Fin 4 → Fin 4 → ℚ) (i : Fin 4) :
    (TA.mk a v m).v i = v i := rfl
@[simp] theorem m_mk (a : ℚ) (v : Fin 4 → ℚ) (m : Fin 4 → Fin 4 → ℚ) (i j : Fin 4) :
    (TA.mk a v m).m i j = m i j := rfl

@[simp] theorem mul_s (x y : TA) : (x * y).s = x.s * y.s := rfl
@[simp] theorem mul_v (x y : TA) (i : Fin 4) : (x * y).v i = x.s * y.v i + y.s * x.v i := rfl
@[simp] theorem mul_m (x y : TA) (i j : Fin 4) :
    (x * y).m i j = x.s * y.m i j + y.s * x.m i j + x.v i * y.v j := rfl

@[simp] theorem one_s : (1 : TA).s = 1 := rfl
@[simp] theorem one_v (i : Fin 4) : (1 : TA).v i = 0 := rfl
@[simp] theorem one_m (i j : Fin 4) : (1 : TA).m i j = 0 := rfl

@[simp] theorem zero_s : (0 : TA).s = 0 := rfl
@[simp] theorem zero_v (i : Fin 4) : (0 : TA).v i = 0 := rfl
@[simp] theorem zero_m (i j : Fin 4) : (0 : TA).m i j = 0 := rfl

@[simp] theorem add_s (x y : TA) : (x + y).s = x.s + y.s := rfl
@[simp] theorem add_v (x y : TA) (i : Fin 4) : (x + y).v i = x.v i + y.v i := rfl
@[simp] theorem add_m (x y : TA) (i j : Fin 4) : (x + y).m i j = x.m i j + y.m i j := rfl

@[simp] theorem sub_s (x y : TA) : (x - y).s = x.s - y.s := rfl
@[simp] theorem sub_v (x y : TA) (i : Fin 4) : (x - y).v i = x.v i - y.v i := rfl
@[simp] theorem sub_m (x y : TA) (i j : Fin 4) : (x - y).m i j = x.m i j - y.m i j := rfl

@[simp] theorem smul_s (c : ℚ) (x : TA) : (c • x).s = c * x.s := rfl
@[simp] theorem smul_v (c : ℚ) (x : TA) (i : Fin 4) : (c • x).v i = c * x.v i := rfl
@[simp] theorem smul_m (c : ℚ) (x : TA) (i j : Fin 4) : (c • x).m i j = c * x.m i j := rfl

theorem ta_left_distrib (x y z : TA) : x * (y + z) = x * y + x * z := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, add_s]; ring
  · simp only [mul_v, add_v, add_s]; ring
  · simp only [mul_m, add_m, add_v, add_s]; ring

theorem ta_right_distrib (x y z : TA) : (x + y) * z = x * z + y * z := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, add_s]; ring
  · simp only [mul_v, add_v, add_s]; ring
  · simp only [mul_m, add_m, add_v, add_s]; ring

theorem ta_zero_mul (x : TA) : 0 * x = 0 := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, zero_s]; ring
  · simp only [mul_v, zero_v, zero_s]; ring
  · simp only [mul_m, zero_m, zero_v, zero_s]; ring

theorem ta_mul_zero (x : TA) : x * 0 = 0 := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, zero_s]; ring
  · simp only [mul_v, zero_v, zero_s]; ring
  · simp only [mul_m, zero_m, zero_v, zero_s]; ring

theorem ta_mul_assoc (x y z : TA) : x * y * z = x * (y * z) := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s]; ring
  · simp only [mul_v, mul_s]; ring
  · simp only [mul_m, mul_v, mul_s]; ring

theorem ta_one_mul (x : TA) : 1 * x = x := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, one_s]; ring
  · simp only [mul_v, one_v, one_s]; ring
  · simp only [mul_m, one_m, one_v, one_s]; ring

theorem ta_mul_one (x : TA) : x * 1 = x := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, one_s]; ring
  · simp only [mul_v, one_v, one_s]; ring
  · simp only [mul_m, one_m, one_v, one_s]; ring

instance : Ring TA :=
  { (inferInstance : AddCommGroup TA) with
    mul := (· * ·)
    one := 1
    left_distrib := ta_left_distrib
    right_distrib := ta_right_distrib
    zero_mul := ta_zero_mul
    mul_zero := ta_mul_zero
    mul_assoc := ta_mul_assoc
    one_mul := ta_one_mul
    mul_one := ta_mul_one }

theorem ta_smul_mul (c : ℚ) (x y : TA) : c • x * y = c • (x * y) := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, smul_s]; ring
  · simp only [mul_v, smul_v, smul_s]; ring
  · simp only [mul_m, smul_m, smul_v, smul_s]; ring

theorem ta_mul_smul (c : ℚ) (x y : TA) : x * c • y = c • (x * y) := by
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s, smul_s]; ring
  · simp only [mul_v, smul_v, smul_s]; ring
  · simp only [mul_m, smul_m, smul_v, smul_s]; ring

instance : Algebra ℚ TA := Algebra.ofModule ta_smul_mul ta_mul_smul

theorem finrank_TA : Module.finrank ℚ TA = 21 := by
  show Module.finrank ℚ (ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ)) = 21
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
  simp

/-- Elements with no degree one part are central. -/
theorem central_of_v_zero (x : TA) (hx : ∀ i, x.v i = 0) : x ∈ Subalgebra.center ℚ TA := by
  rw [Subalgebra.mem_center_iff]
  intro y
  refine TA.ext ?_ (fun i => ?_) (fun i j => ?_)
  · simp only [mul_s]; ring
  · simp only [mul_v, hx]; ring
  · simp only [mul_m, hx]; ring

/-- The degree one part, as a linear map. -/
def vpart : TA →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x := x.v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem center_ge : 17 ≤ Module.finrank ℚ (Subalgebra.center ℚ TA) := by
  rw [← Subalgebra.finrank_toSubmodule]
  have h1 : LinearMap.ker vpart ≤ Subalgebra.toSubmodule (Subalgebra.center ℚ TA) :=
    fun x hx => central_of_v_zero x (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker vpart
  have h4 : Module.finrank ℚ (LinearMap.range vpart) ≤ 4 :=
    (Submodule.finrank_le _).trans (by simp)
  rw [finrank_TA] at h3
  omega

/-- Index set of the upper triangle, diagonal included: ten pairs. -/
abbrev UT : Type := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

theorem card_UT : Fintype.card UT = 10 := by decide

/-- Scalar part, degree one part, and the symmetric part of the degree two part. -/
def symPart : TA →ₗ[ℚ] ℚ × (Fin 4 → ℚ) × (UT → ℚ) where
  toFun x := (x.s, x.v, fun p => x.m p.1.1 p.1.2 + x.m p.1.2 p.1.1)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun p => ?_))
    show (x + y).m p.1.1 p.1.2 + (x + y).m p.1.2 p.1.1 =
      (x.m p.1.1 p.1.2 + x.m p.1.2 p.1.1) + (y.m p.1.1 p.1.2 + y.m p.1.2 p.1.1)
    simp only [add_m]; ring
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun p => ?_))
    show (c • x).m p.1.1 p.1.2 + (c • x).m p.1.2 p.1.1 =
      c * (x.m p.1.1 p.1.2 + x.m p.1.2 p.1.1)
    simp only [smul_m]; ring

/-- Basis vector of degree one. -/
def E (i : Fin 4) : TA := TA.mk 0 (fun k => if k = i then 1 else 0) 0

theorem ker_le_span :
    LinearMap.ker symPart ≤ Submodule.span ℚ {x : TA | ∃ a b : TA, x = a * b - b * a} := by
  intro x hx
  have hx' : symPart x = 0 := LinearMap.mem_ker.mp hx
  have hs : x.s = 0 := congrArg Prod.fst hx'
  have hv : ∀ i, x.v i = 0 := fun i => congrFun (congrArg (fun z => z.2.1) hx') i
  have hm : ∀ i j, x.m i j + x.m j i = 0 := by
    intro i j
    rcases le_total i j with h | h
    · exact congrFun (congrArg (fun z => z.2.2) hx') ⟨(i, j), h⟩
    · have := congrFun (congrArg (fun z => z.2.2) hx') ⟨(j, i), h⟩
      change x.m j i + x.m i j = 0 at this
      linarith
  let R : Fin 4 → TA := fun i => TA.mk 0 (fun l => x.m i l / 2) 0
  have key : x = (E 0 * R 0 - R 0 * E 0) + (E 1 * R 1 - R 1 * E 1) +
      (E 2 * R 2 - R 2 * E 2) + (E 3 * R 3 - R 3 * E 3) := by
    refine TA.ext ?_ (fun k => ?_) (fun k l => ?_)
    · simp [E, R, hs]
    · simp [E, R, hv]
    · simp only [add_m, sub_m, mul_m, E, R, s_mk, v_mk, m_mk]
      have h00 := hm 0 0
      have h01 := hm 0 1
      have h02 := hm 0 2
      have h03 := hm 0 3
      have h11 := hm 1 1
      have h12 := hm 1 2
      have h13 := hm 1 3
      have h22 := hm 2 2
      have h23 := hm 2 3
      have h33 := hm 3 3
      fin_cases k <;> fin_cases l <;> simp <;> linarith
  rw [key]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.subset_span ⟨E 0, R 0, rfl⟩
  · exact Submodule.subset_span ⟨E 1, R 1, rfl⟩
  · exact Submodule.subset_span ⟨E 2, R 2, rfl⟩
  · exact Submodule.subset_span ⟨E 3, R 3, rfl⟩

theorem cocentre_le :
    Module.finrank ℚ (TA ⧸ Submodule.span ℚ {x : TA | ∃ a b : TA, x = a * b - b * a}) ≤ 15 := by
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℚ {x : TA | ∃ a b : TA, x = a * b - b * a})
  have h2 := Submodule.finrank_mono ker_le_span
  have h3 := LinearMap.finrank_range_add_finrank_ker symPart
  have h4 : Module.finrank ℚ (LinearMap.range symPart) ≤ 15 := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, card_UT]
    simp
  omega

end OMA.MO355624

theorem OMA.solution : type_of% @OMA.S_mo_355624.main := by
  intro h
  exact absurd ((OMA.MO355624.center_ge.trans (h ℚ OMA.MO355624.TA)).trans
    OMA.MO355624.cocentre_le) (by norm_num)
