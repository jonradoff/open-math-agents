import OMAStatements.S_mo_375073

open Set Filter Topology

namespace OMA.P375073

lemma star_mul_self_of_norm (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
  have := Complex.conj_mul' z
  rw [starRingEnd_apply] at this
  rw [this, h]
  simp

lemma re_eq_zero_of_add_star {c : ℂ} (h : star c + c = 0) : c.re = 0 := by
  have := congrArg Complex.re h
  simp at this
  linarith

end OMA.P375073

open OMA.P375073 in
theorem OMA.solution : type_of% @OMA.S_mo_375073.main := by
  intro a ha α hd hn hk
  set I : Set ℝ := Set.Ioo (-a) a with hI
  set T : ℝ → ℂ := deriv α with hT
  have hIo : IsOpen I := isOpen_Ioo
  have hIc : IsPreconnected I := isPreconnected_Ioo
  have h0 : (0:ℝ) ∈ I := ⟨by linarith, ha⟩
  have hneg : ∀ s ∈ I, -s ∈ I := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hTd : ∀ s ∈ I, HasDerivAt T (deriv T s) s := fun s hs => (hd s hs).2.hasDerivAt
  have hαd : ∀ s ∈ I, HasDerivAt α (T s) s := fun s hs => (hd s hs).1.hasDerivAt
  have hunit : ∀ s ∈ I, star (T s) * T s = 1 := fun s hs => star_mul_self_of_norm _ (hn s hs)
  have hunit' : ∀ s ∈ I, T s * star (T s) = 1 := fun s hs => by
    rw [mul_comm]; exact hunit s hs
  set c : ℝ → ℂ := fun s => star (T s) * deriv T s with hc
  have hcre : ∀ s ∈ I, (c s).re = 0 := by
    intro s hs
    have h1 : HasDerivAt (fun r => star (T r) * T r)
        (star (deriv T s) * T s + star (T s) * deriv T s) s :=
      (hTd s hs).star.mul (hTd s hs)
    have h2 : HasDerivAt (fun r => star (T r) * T r) 0 s := by
      have hev : (fun r => star (T r) * T r) =ᶠ[𝓝 s] fun _ => (1:ℂ) :=
        Filter.eventually_of_mem (hIo.mem_nhds hs) (fun r hr => hunit r hr)
      exact (hasDerivAt_const s (1:ℂ)).congr_of_eventuallyEq hev
    have h3 := h1.unique h2
    apply re_eq_zero_of_add_star
    simp only [hc, star_mul, star_star]
    exact h3
  have hcI : ∀ s ∈ I, c s = (S_mo_375073.signedCurvature α s : ℂ) * Complex.I := by
    intro s hs
    apply Complex.ext
    · simp [hcre s hs]
    · simp [S_mo_375073.signedCurvature, hc, hT]
  have hceven : ∀ s ∈ I, c s = c (-s) := by
    intro s hs
    rw [hcI s hs, hcI (-s) (hneg s hs), hk s hs]
  have hT' : ∀ s ∈ I, deriv T s = T s * c s := by
    intro s hs
    have := hunit s hs
    calc deriv T s = (star (T s) * T s) * deriv T s := by rw [this, one_mul]
      _ = T s * c s := by simp only [hc]; ring
  have hTneg : ∀ s ∈ I, HasDerivAt (fun r => T (-r)) (-(deriv T (-s))) s := by
    intro s hs
    have := (hTd (-s) (hneg s hs)).scomp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using this
  set V : ℝ → ℂ := fun r => T r * T (-r) with hV
  have hVd : ∀ s ∈ I, HasDerivAt V 0 s := by
    intro s hs
    have h1 := (hTd s hs).mul (hTneg s hs)
    have h2 : deriv T s * T (-s) + T s * -deriv T (-s) = 0 := by
      rw [hT' s hs, hT' (-s) (hneg s hs), ← hceven s hs]
      ring
    rw [h2] at h1
    exact h1
  have hVconst : ∀ s ∈ I, V s = T 0 ^ 2 := by
    intro s hs
    have := hIo.is_const_of_deriv_eq_zero hIc
      (fun r hr => (hVd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hVd r hr).deriv) hs h0
    rw [this]
    simp [hV, sq]
  set β : ℝ → ℂ := fun r => α 0 - T 0 ^ 2 * star (α (-r) - α 0) with hβ
  have hαneg : ∀ s ∈ I, HasDerivAt (fun r => α (-r)) (-(T (-s))) s := by
    intro s hs
    have := (hαd (-s) (hneg s hs)).scomp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using this
  have hβd : ∀ s ∈ I, HasDerivAt β (T s) s := by
    intro s hs
    have h1 := (((hαneg s hs).sub_const (α 0)).star.const_mul (T 0 ^ 2)).const_sub (α 0)
    have h2 : -(T 0 ^ 2 * star (-T (-s))) = T s := by
      have hv := hVconst s hs
      simp only [hV] at hv
      rw [star_neg, mul_neg, neg_neg, ← hv]
      calc T s * T (-s) * star (T (-s)) = T s * (T (-s) * star (T (-s))) := by ring
        _ = T s := by rw [hunit' (-s) (hneg s hs), mul_one]
    have h1' : HasDerivAt β (-(T 0 ^ 2 * star (-T (-s)))) s := by
      simpa [hβ] using h1
    rw [h2] at h1'
    exact h1'
  have heq : Set.EqOn α β I := by
    refine hIo.eqOn_of_deriv_eq hIc
      (fun r hr => (hαd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hβd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hαd r hr).deriv, (hβd r hr).deriv]) h0 ?_
    simp [hβ]
  have key : ∀ s ∈ I, S_mo_375073.normalReflection α (α (-s)) = α s := by
    intro s hs
    rw [heq hs]
    simp [S_mo_375073.normalReflection, hβ, hT]
  ext z
  constructor
  · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨-s, hneg s hs, ?_⟩
    have := key (-s) (hneg s hs)
    rw [neg_neg] at this
    exact this.symm
  · rintro ⟨s, hs, rfl⟩
    exact ⟨α (-s), ⟨-s, hneg s hs, rfl⟩, key s hs⟩
