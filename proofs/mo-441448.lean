import OMAStatements.S_mo_441448


open MeasureTheory ProbabilityTheory Filter Topology Metric

/-- The closed balls of radius `r - r / (n + 2)` exhaust the open ball of radius `r`. -/
lemma iUnion_closedBall_eq_ball (x r : ℝ) (hr : 0 < r) :
    (⋃ n : ℕ, closedBall x (r - r / ((n : ℝ) + 2))) = ball x r := by
  ext y
  simp only [Set.mem_iUnion, mem_closedBall, mem_ball]
  constructor
  · rintro ⟨n, hn⟩
    have : 0 < r / ((n : ℝ) + 2) := by positivity
    linarith
  · intro hy
    have hd : 0 < r - dist y x := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x))
    refine ⟨n, ?_⟩
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have : r / ((n : ℝ) + 2) ≤ r - dist y x := by
      rw [div_le_iff₀ h2]
      rw [div_lt_iff₀ hd] at hn
      nlinarith
    linarith

lemma monotone_closedBall_seq (x r : ℝ) (hr : 0 < r) :
    Monotone (fun n : ℕ => closedBall x (r - r / ((n : ℝ) + 2))) := by
  intro m n hmn
  apply closedBall_subset_closedBall
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have : r / ((n : ℝ) + 2) ≤ r / ((m : ℝ) + 2) := div_le_div_of_nonneg_left hr.le hm hmn'
  linarith

/-- Passing from closed balls to open balls in a ratio of finite measures. -/
lemma tendsto_ball_of_closedBall (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x L : ℝ) (hpos : ∀ r, 0 < r → 0 < μ (closedBall x r))
    (h : Tendsto (fun r => (ν (closedBall x r)).toReal / (μ (closedBall x r)).toReal)
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => (ν (ball x r)).toReal / (μ (ball x r)).toReal) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨ε₀, hε₀, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (h (δ / 2) hδ2)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  set s : ℕ → ℝ := fun n => r - r / ((n : ℝ) + 2) with hs
  have hs_pos : ∀ n, 0 < s n := by
    intro n
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have : r / ((n : ℝ) + 2) < r := by
      rw [div_lt_iff₀ h2]; nlinarith
    simp only [hs]; linarith
  have hs_lt : ∀ n, s n < ε₀ := by
    intro n
    have : 0 < r / ((n : ℝ) + 2) := by positivity
    simp only [hs]; linarith
  have hmono := monotone_closedBall_seq x r hr0
  have hU := iUnion_closedBall_eq_ball x r hr0
  have hν := tendsto_measure_iUnion_atTop (μ := ν) hmono
  have hμ := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at hν hμ
  have hν' := (ENNReal.tendsto_toReal (measure_ne_top ν (ball x r))).comp hν
  have hμ' := (ENNReal.tendsto_toReal (measure_ne_top μ (ball x r))).comp hμ
  have hμpos : (μ (ball x r)).toReal ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.toReal_pos _ (measure_ne_top μ _)
    apply ne_of_gt
    calc 0 < μ (closedBall x (r / 2)) := hpos _ (by positivity)
      _ ≤ μ (ball x r) := measure_mono (closedBall_subset_ball (by linarith))
  have hlim := hν'.div hμ' hμpos
  have hmem : (ν (ball x r)).toReal / (μ (ball x r)).toReal ∈ closedBall L (δ / 2) := by
    apply isClosed_closedBall.mem_of_tendsto hlim
    refine Eventually.of_forall fun n => ?_
    rw [mem_closedBall]
    exact (hball ⟨hs_pos n, hs_lt n⟩).le
  rw [mem_closedBall] at hmem
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := by
  intro Ω _ P _ X Y hX hY C hC
  set μ : Measure ℝ := P.map X with hμdef
  set κ := condDistrib Y X P with hκ
  set f : ℝ → ENNReal := fun x => κ x C with hfdef
  have hf : Measurable f := κ.measurable_coe hC
  set ν : Measure ℝ := μ.withDensity f with hνdef
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hνdef, withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ a in Set.univ, f a ∂μ ≤ ∫⁻ _ in Set.univ, 1 ∂μ := by
          apply lintegral_mono
          intro a
          exact prob_le_one
      _ < ⊤ := by simp
  have hν : ∀ B, MeasurableSet B → ν B = P ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ B}) := by
    intro B hB
    rw [hνdef, withDensity_apply _ hB, hfdef, hμdef, ← Measure.compProd_apply_prod hB hC, hκ,
      compProd_map_condDistrib hY.aemeasurable, Measure.map_apply (hX.prodMk hY) (hB.prod hC)]
    congr 1
    ext ω
    simp [and_comm]
  have hμ : ∀ B, MeasurableSet B → μ B = P {ω | X ω ∈ B} := fun B hB =>
    Measure.map_apply hX hB
  have h1 := Besicovitch.ae_tendsto_rnDeriv ν μ
  have h2 := Besicovitch.ae_tendsto_rnDeriv μ μ
  have h3 := Measure.rnDeriv_withDensity μ hf
  have h4 := Measure.rnDeriv_self μ
  have h5 := Measure.rnDeriv_lt_top ν μ
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  rw [hx4] at hx2
  have hpos : ∀ r, 0 < r → 0 < μ (closedBall x r) := by
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) / μ (closedBall x r) ∈ Set.Ioi (1 / 2) :=
      hx2 (Ioi_mem_nhds (by norm_num))
    intro r hr
    obtain ⟨r', hr'1, hr'2⟩ := (hev.and (Ioo_mem_nhdsGT hr)).exists
    have hne : μ (closedBall x r') ≠ 0 := by
      intro h0
      rw [h0, ENNReal.zero_div] at hr'1
      simp at hr'1
    calc 0 < μ (closedBall x r') := pos_iff_ne_zero.2 hne
      _ ≤ μ (closedBall x r) := measure_mono (closedBall_subset_closedBall hr'2.2.le)
  have hcl : Tendsto (fun r => (ν (closedBall x r)).toReal / (μ (closedBall x r)).toReal)
      (𝓝[>] 0) (𝓝 (κ x C).toReal) := by
    have := (ENNReal.tendsto_toReal hx5.ne).comp hx1
    rw [hx3] at this
    refine this.congr fun r => ?_
    simp [ENNReal.toReal_div]
  have hop := tendsto_ball_of_closedBall μ ν x _ hpos hcl
  refine hop.congr fun r => ?_
  rw [hν _ measurableSet_ball, hμ _ measurableSet_ball]
  rfl
