import OMAStatements.S_mo_393914

namespace OMA.P_mo_393914

open OMA.S_mo_393914 Topology TopologicalSpace Filter

/-- The weighted function `n ↦ n * f n`. -/
noncomputable def wt (f : Cc ℕ) : Cc ℕ :=
  ⟨⟨fun n => (n : ℂ) * f n, continuous_of_discreteTopology⟩,
    HasCompactSupport.intro f.hasCompactSupport (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])⟩

lemma wt_apply (f : Cc ℕ) (n : ℕ) : wt f n = (n : ℂ) * f n := rfl

/-- The weighted sup-norm map, as a complex linear map. -/
noncomputable def L : Cc ℕ →ₗ[ℂ] (BoundedContinuousFunction ℕ ℂ) where
  toFun f := (wt f).toBoundedContinuousFunction
  map_add' f g := by ext n; simp [wt_apply, mul_add]
  map_smul' c f := by ext n; simp [wt_apply]; ring

lemma L_apply (f : Cc ℕ) (n : ℕ) : L f n = (n : ℂ) * f n := rfl

/-- The witness topology. -/
noncomputable def t0 : TopologicalSpace (Cc ℕ) := induced L inferInstance

lemma finalTop_le : finalTop ℕ ≤ t0 := by
  refine iSup_le fun K => ?_
  rw [← continuous_iff_coinduced_le]
  unfold t0
  refine continuous_induced_rng.2 ?_
  obtain ⟨N, hN⟩ := K.2.finite_of_discrete.bddAbove
  let w : BoundedContinuousFunction ℕ ℂ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ((min n N : ℕ) : ℂ)) N (fun n => by simp)
  have key : ∀ f : CK ℕ K.1, L f.1 = w * f.1.toBoundedContinuousFunction := by
    intro f
    ext n
    simp only [L_apply, BoundedContinuousFunction.coe_mul, Pi.mul_apply, w,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
    by_cases hn : n ∈ K.1
    · rw [min_eq_left (hN hn)]
    · have : f.1 n = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (f.2 h))
      simp [this]
  have hc : Continuous (fun f : CK ℕ K.1 => w * f.1.toBoundedContinuousFunction) :=
    continuous_const.mul continuous_induced_dom
  exact hc.congr (fun f => (key f).symm)

lemma limTop_le : limTop ℕ ≤ t0 :=
  sInf_le ⟨finalTop_le, topologicalAddGroup_induced L, continuousSMul_induced L,
    LocallyConvexSpace.induced (L.restrictScalars ℝ)⟩

/-- The point mass at `m`. -/
noncomputable def δ (m : ℕ) : Cc ℕ :=
  ⟨⟨fun n => if n = m then 1 else 0, continuous_of_discreteTopology⟩,
    HasCompactSupport.intro (isCompact_singleton (x := m)) (fun x hx => by
      simp only [Set.mem_singleton_iff] at hx; simp [hx])⟩

lemma δ_apply (m n : ℕ) : δ m n = if n = m then 1 else 0 := rfl

lemma tendsto_δ : Tendsto (fun m => (δ m : C(ℕ, ℂ))) atTop (𝓝 0) := by
  rw [ContinuousMap.tendsto_compactOpen_iff_forall]
  intro K hK
  obtain ⟨N, hN⟩ := hK.finite_of_discrete.bddAbove
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_gt_atTop N] with m hm
  ext ⟨x, hx⟩
  have : x ≠ m := by have := hN hx; omega
  simp [ContinuousMap.restrict_apply, δ_apply, this]

lemma not_open : ¬ IsOpen[coTop ℕ] {f : Cc ℕ | ‖L f‖ < 1} := by
  intro h
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 h
  have h0 : ((0 : Cc ℕ) : C(ℕ, ℂ)) ∈ V := by
    have : (0 : Cc ℕ) ∈ (fun f : Cc ℕ => (f : C(ℕ, ℂ))) ⁻¹' V := by rw [hVU]; simp
    exact this
  have hV0 : V ∈ 𝓝 (0 : C(ℕ, ℂ)) := hV.mem_nhds (by
    have e : ((0 : Cc ℕ) : C(ℕ, ℂ)) = 0 := by ext; rfl
    rw [← e]; exact h0)
  obtain ⟨m, hmV, hm⟩ := ((tendsto_δ.eventually_mem hV0).and (eventually_ge_atTop 1)).exists
  have hmU : δ m ∈ (fun f : Cc ℕ => (f : C(ℕ, ℂ))) ⁻¹' V := hmV
  rw [hVU] at hmU
  have h1 : ‖L (δ m) m‖ ≤ ‖L (δ m)‖ := BoundedContinuousFunction.norm_coe_le_norm _ m
  have h2 : ‖L (δ m) m‖ = m := by simp [L_apply, δ_apply]
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : ‖L (δ m)‖ < 1 := hmU
  linarith

end OMA.P_mo_393914

open OMA.P_mo_393914 Topology TopologicalSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393914.main) := by
  intro h
  have hEq := h ℕ
  have hU : IsOpen[t0] {f : OMA.S_mo_393914.Cc ℕ | ‖L f‖ < 1} := by
    unfold t0; exact
    isOpen_induced_iff.2 ⟨Metric.ball 0 1, Metric.isOpen_ball, by ext f; simp⟩
  have hU' := limTop_le _ hU
  rw [hEq] at hU'
  exact not_open hU'
