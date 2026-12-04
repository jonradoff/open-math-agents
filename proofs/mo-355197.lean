import OMAStatements.S_mo_355197

/-!
Proof for mo-355197: an antisymmetric linear map `α` of `sl(2, ℂ)` (`⁅α X, Y⁆ + ⁅X, α Y⁆ = 0`)
is zero.

Direct calculation with the basis `E = e₀₁`, `F = e₁₀`, `H = e₀₀ - e₁₁` (as trace-zero matrices).
The three conditions for the pairs `(H, E)`, `(H, F)`, `(E, F)`, read entry by entry together
with `tr = 0`, force `α E = 0` and `α F = 0`. Then for any `Y` the conditions for `(E, Y)` and
`(F, Y)` say that `α Y` commutes with `E` and `F`; a trace-zero `2 × 2` matrix commuting with
both is zero.
-/

namespace OMA.S_mo_355197.Pf

open LieAlgebra.SpecialLinear

abbrev SL2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

lemma tr2 (Z : SL2) : (Z : M2) 0 0 + (Z : M2) 1 1 = 0 := by
  have h : Matrix.trace (Z : M2) = 0 := Z.2
  rwa [Matrix.trace_fin_two] at h

noncomputable def eE : SL2 := single (0 : Fin 2) 1 (by decide) (1 : ℂ)
noncomputable def eF : SL2 := single (1 : Fin 2) 0 (by decide) (1 : ℂ)

lemma eE_val : ((eE : SL2) : M2) = Matrix.single 0 1 1 := rfl
lemma eF_val : ((eF : SL2) : M2) = Matrix.single 1 0 1 := rfl

noncomputable def eH : SL2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

lemma eH_val : ((eH : SL2) : M2) = Matrix.single 0 0 1 - Matrix.single 1 1 1 := rfl

lemma entries (A B C D : SL2) (h : ⁅A, B⁆ + ⁅C, D⁆ = 0) (i j : Fin 2) :
    ((A : M2) * B - B * A + ((C : M2) * D - D * C)) i j = 0 := by
  have h' : ((⁅A, B⁆ + ⁅C, D⁆ : SL2) : M2) = 0 := by rw [h]; rfl
  have h'' : ((A : M2) * B - B * A + ((C : M2) * D - D * C)) = 0 := h'
  rw [h'']
  rfl

lemma kill (α : SL2 →ₗ[ℂ] SL2) (hα : IsAntisymmetric α) : α = 0 := by
  have tb := tr2 (α eE)
  have tc := tr2 (α eF)
  have h1 := entries _ _ _ _ (hα eH eE)
  have h2 := entries _ _ _ _ (hα eH eF)
  have h3 := entries _ _ _ _ (hα eE eF)
  have h1a := h1 0 1
  have h1b := h1 1 0
  have h2a := h2 0 1
  have h2b := h2 1 0
  have h3a := h3 0 0
  have h3b := h3 1 0
  have h3c := h3 0 1
  simp [Matrix.mul_apply, eE_val, eF_val, eH_val, Matrix.single_apply]
    at h1a h1b h2a h2b h3a h3b h3c
  have hb : (α eE : M2) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (tb - h3b) / 2
    · linear_combination (h1a + h2b) / 4 + h3a / 2
    · linear_combination -h1b / 2
    · linear_combination (tb + h3b) / 2
  have hc : (α eF : M2) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (tc - h3c) / 2
    · linear_combination h2a
    · linear_combination h3a / 2 - (h1a + h2b) / 4
    · linear_combination (tc + h3c) / 2
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rw [LinearMap.zero_apply]
  show (α Y : M2) = 0
  have tz := tr2 (α Y)
  have k1 := entries _ _ _ _ (hα eE Y)
  have k2 := entries _ _ _ _ (hα eF Y)
  have k1a := k1 0 0
  have k1b := k1 0 1
  have k2a := k2 0 0
  simp [Matrix.mul_apply, eE_val, eF_val, Matrix.single_apply, hb, hc]
    at k1a k1b k2a
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (tz - k1b) / 2
  · linear_combination k2a
  · linear_combination k1a
  · linear_combination (tz + k1b) / 2

end OMA.S_mo_355197.Pf

theorem OMA.solution : type_of% @OMA.S_mo_355197.main := by
  intro α hα
  exact OMA.S_mo_355197.Pf.kill α hα
