import OMAStatements.S_mo_311221

open OMA.S_mo_311221

namespace OMA.P311221

/-- The flat metric on the plane. -/
noncomputable def gg : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

/-- The rotation-invariant potential `f = ρ^2 + 54 ρ` with `ρ = y0^2 + y1^2`. -/
noncomputable def ff : (Fin 2 → ℝ) → ℝ := fun y =>
  (y 0 * y 0 + y 1 * y 1) * (y 0 * y 0 + y 1 * y 1) + 54 * (y 0 * y 0 + y 1 * y 1)

/-- The Hamiltonian written out: `ρ^2 + 54ρ + 4(ρ+27)σ + 2(ρ+27)τ + 4σ^2`. -/
noncomputable def Hf : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun p =>
  (p.1 0 * p.1 0 + p.1 1 * p.1 1) * (p.1 0 * p.1 0 + p.1 1 * p.1 1)
    + 54 * (p.1 0 * p.1 0 + p.1 1 * p.1 1)
    + 4 * ((p.1 0 * p.1 0 + p.1 1 * p.1 1) + 27) * (p.1 0 * p.2 0 + p.1 1 * p.2 1)
    + 2 * ((p.1 0 * p.1 0 + p.1 1 * p.1 1) + 27) * (p.2 0 * p.2 0 + p.2 1 * p.2 1)
    + 4 * ((p.1 0 * p.2 0 + p.1 1 * p.2 1) * (p.1 0 * p.2 0 + p.1 1 * p.2 1))

/-- The orbit: uniform rotation with angular speed 96. -/
noncomputable def xo (s : ℝ) : Fin 2 → ℝ :=
  ![3 * Real.cos (96 * s), 3 * Real.sin (96 * s)]

noncomputable def vo (s : ℝ) : Fin 2 → ℝ :=
  ![-2 * Real.cos (96 * s) - 2 * Real.sin (96 * s), 2 * Real.cos (96 * s) - 2 * Real.sin (96 * s)]

noncomputable def dxo (s : ℝ) : Fin 2 → ℝ :=
  ![-288 * Real.sin (96 * s), 288 * Real.cos (96 * s)]

noncomputable def dvo (s : ℝ) : Fin 2 → ℝ :=
  ![192 * Real.sin (96 * s) - 192 * Real.cos (96 * s),
    -192 * Real.sin (96 * s) - 192 * Real.cos (96 * s)]

lemma coord_hasFDerivAt (i : Fin 2) (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ => z i)
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ) y :=
  hasFDerivAt_apply i y

lemma christoffel_gg (x : Fin 2 → ℝ) (k i j : Fin 2) : christoffel gg x k i j = 0 := by
  show (1 / 2 : ℝ) * ∑ l : Fin 2, (gg x)⁻¹ k l *
    (fderiv ℝ (fun y => gg y j l) x (Pi.single i 1) +
     fderiv ℝ (fun y => gg y i l) x (Pi.single j 1) -
     fderiv ℝ (fun y => gg y i j) x (Pi.single l 1)) = 0
  simp [gg]

lemma pd_ff (j : Fin 2) (y : Fin 2 → ℝ) :
    fderiv ℝ ff y (Pi.single j 1) = 4 * y j * (y 0 * y 0 + y 1 * y 1 + 27) := by
  have h0 := coord_hasFDerivAt 0 y
  have h1 := coord_hasFDerivAt 1 y
  have hr := (h0.mul h0).add (h1.mul h1)
  have h : HasFDerivAt ff _ y := (hr.mul hr).add (hr.const_mul 54)
  rw [h.fderiv]
  fin_cases j <;> simp <;> ring

lemma pd2_ff (i j : Fin 2) (y : Fin 2 → ℝ) :
    fderiv ℝ (fun z => fderiv ℝ ff z (Pi.single j 1)) y (Pi.single i 1) =
      4 * (if i = j then 1 else 0) * (y 0 * y 0 + y 1 * y 1 + 27) + 8 * y i * y j := by
  have e : (fun z => fderiv ℝ ff z (Pi.single j 1)) =
      fun z : Fin 2 → ℝ => 4 * z j * (z 0 * z 0 + z 1 * z 1 + 27) := funext (pd_ff j)
  rw [e]
  have h0 := coord_hasFDerivAt 0 y
  have h1 := coord_hasFDerivAt 1 y
  have hj := coord_hasFDerivAt j y
  have hr := ((h0.mul h0).add (h1.mul h1)).add_const 27
  have h : HasFDerivAt (fun y : Fin 2 → ℝ => 4 * y j * (y 0 * y 0 + y 1 * y 1 + 27)) _ y :=
    (hj.const_mul 4).mul hr
  rw [h.fderiv]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma tH_eq : taylorHam2 gg ff = Hf := by
  funext p
  show ff p.1 + (∑ i : Fin 2, fderiv ℝ ff p.1 (Pi.single i 1) * p.2 i) + (1 / 2 : ℝ) *
      (∑ i : Fin 2, ∑ j : Fin 2,
        (fderiv ℝ (fun z => fderiv ℝ ff z (Pi.single j 1)) p.1 (Pi.single i 1) -
          ∑ k : Fin 2, christoffel gg p.1 k i j * fderiv ℝ ff p.1 (Pi.single k 1)) * p.2 i * p.2 j)
      = Hf p
  simp only [christoffel_gg, zero_mul, Finset.sum_const_zero, sub_zero, Fin.sum_univ_two]
  simp only [pd2_ff]
  simp only [pd_ff, Hf, ff]
  simp
  ring

lemma omegaG_gg (x v dx dv δx δv : Fin 2 → ℝ) :
    omegaG gg x v dx dv δx δv = dx 0 * δv 0 - dv 0 * δx 0 + (dx 1 * δv 1 - dv 1 * δx 1) := by
  show (∑ i : Fin 2, ∑ j : Fin 2, gg x i j * (dx i * δv j - dv j * δx i)) +
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        fderiv ℝ (fun y => gg y i j) x (Pi.single k 1) * v j * (dx i * δx k - dx k * δx i)) = _
  simp [gg, Fin.sum_univ_two, Matrix.one_apply]
  ring

lemma Hf_deriv (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (δx δv : Fin 2 → ℝ) :
    fderiv ℝ Hf q (δx, δv) =
      (2 * (q.1 0 * q.1 0 + q.1 1 * q.1 1) + 54) * (2 * q.1 0 * δx 0 + 2 * q.1 1 * δx 1)
      + 4 * (2 * q.1 0 * δx 0 + 2 * q.1 1 * δx 1) * (q.1 0 * q.2 0 + q.1 1 * q.2 1)
      + 4 * ((q.1 0 * q.1 0 + q.1 1 * q.1 1) + 27)
          * (δx 0 * q.2 0 + q.1 0 * δv 0 + δx 1 * q.2 1 + q.1 1 * δv 1)
      + 2 * (2 * q.1 0 * δx 0 + 2 * q.1 1 * δx 1) * (q.2 0 * q.2 0 + q.2 1 * q.2 1)
      + 2 * ((q.1 0 * q.1 0 + q.1 1 * q.1 1) + 27) * (2 * q.2 0 * δv 0 + 2 * q.2 1 * δv 1)
      + 8 * (q.1 0 * q.2 0 + q.1 1 * q.2 1)
          * (δx 0 * q.2 0 + q.1 0 * δv 0 + δx 1 * q.2 1 + q.1 1 * δv 1) := by
  have a0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)) q :=
    (coord_hasFDerivAt 0 q.1).comp q hasFDerivAt_fst
  have a1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 1)
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)) q :=
    (coord_hasFDerivAt 1 q.1).comp q hasFDerivAt_fst
  have b0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)) q :=
    (coord_hasFDerivAt 0 q.2).comp q hasFDerivAt_snd
  have b1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 1)
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)) q :=
    (coord_hasFDerivAt 1 q.2).comp q hasFDerivAt_snd
  have hr := (a0.mul a0).add (a1.mul a1)
  have hs := (a0.mul b0).add (a1.mul b1)
  have ht := (b0.mul b0).add (b1.mul b1)
  have h : HasFDerivAt Hf _ q :=
    ((((hr.mul hr).add (hr.const_mul 54)).add (((hr.add_const 27).const_mul 4).mul hs)).add
      (((hr.add_const 27).const_mul 2).mul ht)).add ((hs.mul hs).const_mul 4)
  rw [h.fderiv]
  simp
  ring

lemma ham_eq (t : ℝ) (δx δv : Fin 2 → ℝ) :
    omegaG gg (xo t) (vo t) (dxo t) (dvo t) δx δv =
      fderiv ℝ (taylorHam2 gg ff) (xo t, vo t) (δx, δv) := by
  rw [omegaG_gg, tH_eq, Hf_deriv]
  have hcs := Real.sin_sq_add_cos_sq (96 * t)
  simp only [xo, vo, dxo, dvo, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination
    (-84 * δx 0 * Real.cos (96 * t) - 24 * δx 0 * Real.sin (96 * t)
      + 24 * δx 1 * Real.cos (96 * t) - 84 * δx 1 * Real.sin (96 * t)
      + 108 * δv 0 * Real.cos (96 * t) + 72 * δv 0 * Real.sin (96 * t)
      - 72 * δv 1 * Real.cos (96 * t) + 108 * δv 1 * Real.sin (96 * t)) * hcs

lemma lin96 (t : ℝ) : HasDerivAt (fun s : ℝ => 96 * s) 96 t := by
  simpa using (hasDerivAt_id' t).const_mul (96 : ℝ)

lemma deriv_x (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => xo s i) (dxo t i) t := by
  fin_cases i
  · have h := ((lin96 t).cos).const_mul (3 : ℝ)
    simp only [xo, dxo]
    simp
    exact h.congr_deriv (by ring)
  · have h := ((lin96 t).sin).const_mul (3 : ℝ)
    simp only [xo, dxo]
    simp
    exact h.congr_deriv (by ring)

lemma deriv_v (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => vo s i) (dvo t i) t := by
  fin_cases i
  · have h := (((lin96 t).cos).const_mul (-2 : ℝ)).fun_sub (((lin96 t).sin).const_mul (2 : ℝ))
    simp only [vo, dvo, Matrix.cons_val_zero, Fin.zero_eta]
    exact h.congr_deriv (by ring)
  · have h := (((lin96 t).cos).const_mul (2 : ℝ)).fun_sub (((lin96 t).sin).const_mul (2 : ℝ))
    simp only [vo, dvo, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    exact h.congr_deriv (by ring)

lemma ff_smooth : ContDiffOn ℝ ⊤ ff Set.univ := by
  apply ContDiff.contDiffOn
  unfold ff
  fun_prop

lemma metric_ok : IsSmoothRiemannianMetric Set.univ gg := by
  refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun x _ => ⟨by simp [gg], ?_⟩⟩
  intro v hv
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv
    funext k
    fin_cases k
    · simpa using hc.1
    · simpa using hc.2
  simp [gg, Fin.sum_univ_two, Matrix.one_apply]
  rcases hv' with h | h
  · have := mul_self_pos.mpr h
    nlinarith [mul_self_nonneg (v 1)]
  · have := mul_self_pos.mpr h
    nlinarith [mul_self_nonneg (v 0)]

lemma periodic (t : ℝ) : xo (t + Real.pi / 48) = xo t ∧ vo (t + Real.pi / 48) = vo t := by
  have e : 96 * (t + Real.pi / 48) = 96 * t + 2 * Real.pi := by ring
  refine ⟨?_, ?_⟩
  · simp only [xo, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [vo, e, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma nontrivial : (xo 0, vo 0) ≠ (xo (Real.pi / 96), vo (Real.pi / 96)) := by
  intro h
  have h1 := congrArg (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 0) h
  have e : (96 : ℝ) * (Real.pi / 96) = Real.pi := by ring
  simp [xo, e] at h1
  norm_num at h1

end OMA.P311221

open OMA.P311221 in
theorem OMA.solution : type_of% @OMA.S_mo_311221.main := by
  refine ⟨2, Set.univ, gg, ff, xo, vo, dxo, dvo, Real.pi / 48, by norm_num, metric_ok,
    ff_smooth, by positivity, fun _ => Set.mem_univ _, fun t i => ⟨deriv_x t i, deriv_v t i⟩,
    ham_eq, periodic, ⟨0, Real.pi / 96, nontrivial⟩⟩
