import OMAStatements.S_mo_171442

/-!
Proof for mo-171442. For monotone continuous b, Psi lies above its tangent line at s:
Psi r - Psi s = integral of b from s to r, which is at least b s * (r - s) in both orders of r and s.
Hence b s * r - Psi r is at most b s * s - Psi s for every r, so the supremum PsiStar (b s) is
attained at r = s and equals s * b s - Psi s.
-/

namespace OMA.S_mo_171442.Pf

open intervalIntegral Set

/-- Tangent-line bound: b s * r - Psi b r is at most its value at r = s. -/
theorem key (b : ℝ → ℝ) (hc : Continuous b) (hm : Monotone b) (s r : ℝ) :
    b s * r - Psi b r ≤ b s * s - Psi b s := by
  have hdiff : Psi b r - Psi b s = ∫ u in s..r, b u := by
    unfold Psi
    exact integral_interval_sub_left (hc.intervalIntegrable 0 r) (hc.intervalIntegrable 0 s)
  rcases le_total s r with hsr | hrs
  · have h1 : ∫ _ in s..r, b s ≤ ∫ u in s..r, b u :=
      integral_mono_on hsr intervalIntegrable_const (hc.intervalIntegrable s r)
        (fun x hx => hm hx.1)
    rw [integral_const, smul_eq_mul] at h1
    nlinarith
  · have h1 : ∫ u in r..s, b u ≤ ∫ _ in r..s, b s :=
      integral_mono_on hrs (hc.intervalIntegrable r s) intervalIntegrable_const
        (fun x hx => hm hx.2)
    rw [integral_const, smul_eq_mul] at h1
    rw [integral_symm] at hdiff
    nlinarith

end OMA.S_mo_171442.Pf

theorem OMA.solution : type_of% @OMA.S_mo_171442.main := by
  intro b hc hm _ s
  have hbdd : BddAbove (Set.range fun r : ℝ => b s * r - OMA.S_mo_171442.Psi b r) :=
    ⟨b s * s - OMA.S_mo_171442.Psi b s, by
      rintro _ ⟨r, rfl⟩
      exact OMA.S_mo_171442.Pf.key b hc hm s r⟩
  have hsup : OMA.S_mo_171442.PsiStar b (b s) = b s * s - OMA.S_mo_171442.Psi b s := by
    unfold OMA.S_mo_171442.PsiStar
    apply le_antisymm
    · exact ciSup_le fun r => OMA.S_mo_171442.Pf.key b hc hm s r
    · exact le_ciSup hbdd s
  rw [hsup]
  ring
