import OMAStatements.S_mo_510131

theorem OMA.solution : type_of% @OMA.S_mo_510131.main := by
  intro f
  refine ⟨by simp [f], ?_, ?_, ?_⟩
  · -- f is a polynomial map, hence smooth
    have : ContDiff ℝ 1 f := by
      simp only [f]
      fun_prop
    exact this.contDiffOn
  · -- the derivative in the second variable is t ≠ 0
    intro t x ht _
    have hd : HasDerivAt (fun y : ℝ => f (t, y)) t x := by
      simp only [f]
      simpa using ((hasDerivAt_id x).add_const 1).const_mul t
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 t ht.ne'), ?_⟩
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  · -- no continuous solution branch through (0, 0)
    rintro ⟨ε, hε, u, hu, hu0, hsol⟩
    have hneg : ∀ t ∈ Set.Ioo (0 : ℝ) ε, u t = -1 := by
      intro t ht
      have h := hsol t ⟨ht.1.le, ht.2⟩
      simp only [f] at h
      have ht0 : t ≠ 0 := ht.1.ne'
      have : u t + 1 = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' ht0
        · exact h'
      linarith
    -- continuity of u at 0 within [0, ε) forces u 0 = -1
    have hcont : ContinuousWithinAt u (Set.Ioo (0 : ℝ) ε) 0 :=
      (hu 0 ⟨le_refl 0, hε⟩).mono Set.Ioo_subset_Ico_self
    have hlim : Filter.Tendsto u (nhdsWithin 0 (Set.Ioo (0 : ℝ) ε)) (nhds (-1)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hneg t ht).symm
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) ε)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hε.ne]
      exact ⟨le_refl 0, hε.le⟩
    have := tendsto_nhds_unique hcont.tendsto hlim
    rw [hu0] at this
    norm_num at this
