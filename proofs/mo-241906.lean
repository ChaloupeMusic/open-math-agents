import OMAStatements.S_mo_241906

open MeasureTheory Filter Topology ENNReal ProbabilityTheory OMA.S_mo_241906

private lemma surfaceMeasure_two : surfaceMeasure 2 = μH[1] := by
  have h1 : ((2:ℕ):ℝ) - 1 = 1 := by norm_num
  have hG : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  unfold surfaceMeasure
  rw [h1, hG, ← Real.sqrt_eq_rpow, Real.rpow_one]
  have hs := Real.sqrt_pos.2 Real.pi_pos
  have : Real.sqrt Real.pi / (Real.sqrt Real.pi / 2) / 2 = 1 := by
    field_simp
  rw [this, ENNReal.ofReal_one, one_smul]

private lemma gaussDensity_two (x : (EuclideanSpace ℝ (Fin 2))) :
    gaussDensity 2 x = (2 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2) := by
  unfold gaussDensity
  congr 1
  rw [show (-((2:ℕ):ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- The closed half-plane. -/
private def halfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 + x 1 ≤ 0}

private lemma cont0 : Continuous (fun x : (EuclideanSpace ℝ (Fin 2)) => x 0 + x 1) := by fun_prop

private lemma halfPlane_convex : Convex ℝ halfPlane := by
  apply convex_halfSpace_le
  exact ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩

private lemma halfPlane_closed : IsClosed halfPlane :=
  isClosed_le cont0 continuous_const

private lemma halfPlane_interior : (interior halfPlane).Nonempty := by
  refine ⟨!₂[-1, -1], ?_⟩
  have hsub : {x : (EuclideanSpace ℝ (Fin 2)) | x 0 + x 1 < 0} ⊆ halfPlane := fun x (hx : x 0 + x 1 < 0) => (le_of_lt hx : x 0 + x 1 ≤ 0)
  apply interior_maximal hsub (isOpen_lt cont0 continuous_const)
  simp only [Set.mem_ofPred_eq]
  norm_num

/-- Unit vector directing the boundary line. -/
private noncomputable def uvec : (EuclideanSpace ℝ (Fin 2)) := !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

private lemma norm_uvec : ‖uvec‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [uvec, Real.norm_eq_abs, sq_abs]
  simp
  norm_num

private lemma isometry_line : Isometry (fun t : ℝ => t • uvec) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, norm_uvec, mul_one]

private lemma line_subset : {x : (EuclideanSpace ℝ (Fin 2)) | x 0 + x 1 = 0} ⊆ Set.range (fun t : ℝ => t • uvec) := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  refine ⟨Real.sqrt 2 * x 0, ?_⟩
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp [uvec]; field_simp
  · simp [uvec]; field_simp; linarith

private lemma gaussDensity_meas (n : ℕ) : Measurable fun x => ENNReal.ofReal (gaussDensity n x) := by
  have : Continuous (gaussDensity n) := by unfold gaussDensity; fun_prop
  exact this.measurable.ennreal_ofReal

private lemma line_integral :
    ∫⁻ x in Set.range (fun t : ℝ => t • uvec), ENNReal.ofReal (gaussDensity 2 x) ∂μH[1]
      = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [← isometry_line.map_hausdorffMeasure (Or.inl zero_le_one)]
  rw [lintegral_map (gaussDensity_meas 2) isometry_line.continuous.measurable]
  rw [hausdorffMeasure_real]
  have hpt : ∀ t : ℝ, ENNReal.ofReal (gaussDensity 2 (t • uvec)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
    intro t
    rw [← ENNReal.ofReal_mul (by positivity), gaussDensity_two, norm_smul, norm_uvec, mul_one,
      gaussianPDFReal]
    congr 1
    have h2 : (0:ℝ) < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt h2.le
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs, sq_abs]
    rw [← mul_assoc, ← mul_inv, hsq]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop)]
  have := lintegral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  rw [this, mul_one]

/-- The unit normal to the boundary line. -/
private noncomputable def wvec : (EuclideanSpace ℝ (Fin 2)) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]

private lemma norm_wvec : ‖wvec‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [wvec, Real.norm_eq_abs, sq_abs]
  simp
  norm_num

private lemma orth : Orthonormal ℝ ![wvec, uvec] := by
  rw [orthonormal_iff_ite]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [wvec, uvec, PiLp.inner_apply, Fin.sum_univ_two] 
  · exact Or.inl (by simpa [wvec] using norm_wvec)
  · exact Or.inl (by simpa [uvec] using norm_uvec)

/-- The orthonormal basis `(wvec, uvec)` of the plane. -/
private noncomputable def rotB : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (basisOfOrthonormalOfCardEqFinrank orth (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orth)

private lemma rotB_apply (i : Fin 2) : rotB i = ![wvec, uvec] i := by
  simp [rotB, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma strip_measure (δ : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) {y | (y 0 + y 1) / Real.sqrt 2 ∈ Set.Ioc 0 δ} =
      gaussianReal 0 1 (Set.Ioc 0 δ) := by
  have hmeas : MeasurableSet {y : (EuclideanSpace ℝ (Fin 2)) | (y 0 + y 1) / Real.sqrt 2 ∈ Set.Ioc 0 δ} :=
    measurableSet_Ioc.preimage (by fun_prop)
  rw [stdGaussian_eq_map_pi_orthonormalBasis rotB, Measure.map_apply (by fun_prop) hmeas]
  have hpre : (fun x : Fin 2 → ℝ => ∑ i, x i • rotB i) ⁻¹'
      {y : (EuclideanSpace ℝ (Fin 2)) | (y 0 + y 1) / Real.sqrt 2 ∈ Set.Ioc 0 δ} = Function.eval 0 ⁻¹' Set.Ioc 0 δ := by
    ext x
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : ((∑ i, x i • rotB i) 0 + (∑ i, x i • rotB i) 1) / Real.sqrt 2 = x 0 := by
      simp [Fin.sum_univ_two, rotB_apply, wvec, uvec]
      field_simp
      have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination (-x 0) * h2'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.eval]
    rw [this]
  rw [hpre, (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).measure_preimage
    measurableSet_Ioc.nullMeasurableSet]

private lemma gaussian_Ioc_lower (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-δ ^ 2 / 2) * δ) ≤
      gaussianReal 0 1 (Set.Ioc 0 δ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-δ ^ 2 / 2) := by positivity
  calc ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-δ ^ 2 / 2) * δ)
        = ∫⁻ _ in Set.Ioc 0 δ,
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-δ ^ 2 / 2)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hc]
    _ ≤ ∫⁻ x in Set.Ioc 0 δ, gaussianPDF 0 1 x := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro x hx
          rw [gaussianPDF]
          apply ENNReal.ofReal_le_ofReal
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
          have : Real.exp (-δ ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
            Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2])
          exact mul_le_mul_of_nonneg_left this (by positivity)

private lemma strip_subset (ε : ℝ) :
    {y : (EuclideanSpace ℝ (Fin 2)) | (y 0 + y 1) / Real.sqrt 2 ∈ Set.Ioc 0 (Real.sqrt 2 * ε)} ⊆
      lpNbhd ⊤ halfPlane ε \ halfPlane := by
  intro y hy
  have hs : 0 < Real.sqrt 2 := by positivity
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := hy
  have h1' : 0 < y 0 + y 1 := by
    have := mul_pos h1 hs
    rwa [div_mul_cancel₀ _ hs.ne'] at this
  have h2' : y 0 + y 1 ≤ 2 * ε := by
    rw [div_le_iff₀ hs] at h2
    nlinarith
  refine ⟨⟨y - !₂[(y 0 + y 1) / 2, (y 0 + y 1) / 2], ?_, ?_⟩, ?_⟩
  · show (y - _) 0 + (y - _) 1 ≤ 0
    simp
    linarith
  · unfold lpDist
    rw [PiLp.norm_eq_ciSup]
    apply ciSup_le
    intro i
    fin_cases i <;> simp <;> rw [abs_of_pos h1'] <;> linarith
  · intro hA
    exact absurd (hA : y 0 + y 1 ≤ 0) (not_le.2 h1')

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241906.main) := by
  intro h
  have hA := h 2 (by norm_num) ⊤ le_top halfPlane halfPlane_convex halfPlane_closed
    halfPlane_interior
  rw [surfaceMeasure_two] at hA
  set c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ with hc0
  have hc0pos : 0 < c0 := by positivity
  have hL : (∫⁻ x in frontier halfPlane, ENNReal.ofReal (gaussDensity 2 x) ∂μH[1]) ≤
      ENNReal.ofReal c0 := by
    rw [hc0, ← line_integral]
    apply lintegral_mono_set
    exact (frontier_le_subset_eq cont0 continuous_const).trans line_subset
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ENNReal.ofReal (6 / 5 * c0) ≤
      stdGaussian (EuclideanSpace ℝ (Fin 2)) (lpNbhd ⊤ halfPlane ε \ halfPlane) / ENNReal.ofReal ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 10 by norm_num)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hε0)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (6 / 5 * c0 * ε)
        ≤ ENNReal.ofReal (c0 * Real.exp (-(Real.sqrt 2 * ε) ^ 2 / 2) * (Real.sqrt 2 * ε)) := by
          apply ENNReal.ofReal_le_ofReal
          have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hexp : 1 - ε ^ 2 ≤ Real.exp (-(Real.sqrt 2 * ε) ^ 2 / 2) := by
            have := Real.add_one_le_exp (-(Real.sqrt 2 * ε) ^ 2 / 2)
            rw [mul_pow, hsq] at this ⊢
            linarith
          have hs2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
          have hE : (99 / 100 : ℝ) ≤ Real.exp (-(Real.sqrt 2 * ε) ^ 2 / 2) := by nlinarith
          have hk : 6 / 5 ≤ Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * ε) ^ 2 / 2) := by
            nlinarith [mul_le_mul hs2 hE (by norm_num) (by positivity)]
          have := mul_le_mul_of_nonneg_left hk (le_of_lt (mul_pos hc0pos hε0))
          nlinarith [this]
      _ ≤ gaussianReal 0 1 (Set.Ioc 0 (Real.sqrt 2 * ε)) :=
          gaussian_Ioc_lower _ (by positivity)
      _ = stdGaussian (EuclideanSpace ℝ (Fin 2)) {y | (y 0 + y 1) / Real.sqrt 2 ∈ Set.Ioc 0 (Real.sqrt 2 * ε)} :=
          (strip_measure _).symm
      _ ≤ _ := measure_mono (strip_subset ε)
  have h3 := (ge_of_tendsto hA hev).trans hL
  rw [ENNReal.ofReal_le_ofReal_iff hc0pos.le] at h3
  linarith
