import OMAStatements.S_mo_144892

open MeasureTheory OMA.S_mo_144892

lemma dirac_regular {Y : Type*} [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (x : Y) : (Measure.dirac x).Regular := by
  have hc : (Measure.dirac x) ({x}ᶜ : Set Y) = 0 := by
    rw [Measure.dirac_apply' x isClosed_singleton.isOpen_compl.measurableSet]
    simp
  have ho : (Measure.dirac x).OuterRegular := by
    refine ⟨fun S _ r hr => ?_⟩
    by_cases hx : x ∈ S
    · refine ⟨Set.univ, Set.subset_univ _, isOpen_univ, ?_⟩
      rwa [Measure.dirac_apply_of_mem (Set.mem_univ x), ← Measure.dirac_apply_of_mem hx]
    · refine ⟨{x}ᶜ, fun y hy h => hx (h ▸ hy), isClosed_singleton.isOpen_compl, ?_⟩
      rw [hc]
      exact lt_of_le_of_lt bot_le hr
  refine Measure.Regular.mk ?_
  intro U hU r hr
  by_cases hx : x ∈ U
  · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
    rwa [Measure.dirac_apply_of_mem (Set.mem_singleton x), ← Measure.dirac_apply_of_mem hx]
  · exfalso
    have : (Measure.dirac x) U = 0 := by
      rw [Measure.dirac_apply' x hU.measurableSet]
      simp [hx]
    rw [this] at hr
    exact (ENNReal.not_lt_zero hr)

/-- A compact `G_δ` subset of `A → Bool` only depends on countably many coordinates. -/
lemma countable_support {A : Type} (K : Set (A → Bool)) (hK : IsCompact K) (hG : IsGδ K) :
    ∃ S : Set A, S.Countable ∧ ∀ x ∈ K, ∀ y : A → Bool, (∀ i ∈ S, y i = x i) → y ∈ K := by
  classical
  -- Every open set containing `K` contains a cylinder over finitely many coordinates around `K`.
  have key : ∀ t : Set (A → Bool), IsOpen t → K ⊆ t →
      ∃ F : Finset A, ∀ x ∈ K, ∀ y : A → Bool, (∀ i ∈ F, y i = x i) → y ∈ t := by
    intro t ht hKt
    have hI : ∀ x ∈ t, ∃ I : Finset A, ∀ y : A → Bool, (∀ i ∈ I, y i = x i) → y ∈ t := by
      intro x hx
      obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp ht x hx
      refine ⟨I, fun y hy => hIu fun i hi => ?_⟩
      rw [hy i hi]
      exact (hu i hi).2
    choose! I hI using hI
    obtain ⟨s, hs, hcov⟩ := hK.elim_nhds_subcover
      (fun x => ((I x : Set A).pi fun i => ({x i} : Set Bool))) (fun x _ => by
        refine IsOpen.mem_nhds (isOpen_set_pi (Finset.finite_toSet _)
          (fun _ _ => isOpen_discrete _)) ?_
        intro i _
        rfl)
    refine ⟨s.biUnion I, fun x hx y hy => ?_⟩
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hcov hx)
    refine hI z (hKt (hs z hzs)) y fun i hi => ?_
    rw [hy i (Finset.mem_biUnion.mpr ⟨z, hzs, hi⟩)]
    exact hxz i hi
  obtain ⟨f, hfo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hsub : ∀ n, (⋂ m, f m) ⊆ f n := fun n => Set.iInter_subset f n
  choose F hF using fun n => key (f n) (hfo n) (hsub n)
  refine ⟨⋃ n, (F n : Set A), Set.countable_iUnion fun n => (F n).finite_toSet.countable,
    fun x hx y hy => Set.mem_iInter.mpr fun n => hF n x hx y fun i hi => ?_⟩
  exact hy i (Set.mem_iUnion.mpr ⟨n, hi⟩)

/-- The Dirac measure at a point of `Bool` is uniformly regular. -/
lemma unifRegular_bool (b : Bool) : UnifRegular (Measure.dirac b) := by
  refine ⟨Set.univ, Set.countable_univ, fun K _ => ⟨K.toFinite.isCompact,
    (isOpen_discrete K).isGδ⟩, fun U _ => le_antisymm ?_ ?_⟩
  · exact le_iSup₂_of_le U (Set.mem_univ U) (le_iSup_of_le subset_rfl le_rfl)
  · exact iSup₂_le fun K _ => iSup_le fun h => measure_mono h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144892.main) := by
  intro h
  let _ : MeasurableSpace (ℝ → Bool) := borel (ℝ → Bool)
  have : BorelSpace (ℝ → Bool) := ⟨rfl⟩
  set x₀ : ℝ → Bool := fun _ => false with hx₀
  have hprod : IsProductMeasure (fun _ : ℝ => Measure.dirac false) (Measure.dirac x₀) := by
    intro F B hB
    have hmeas : MeasurableSet ((F : Set ℝ).pi B) :=
      (isOpen_set_pi F.finite_toSet fun a _ => isOpen_discrete (B a)).measurableSet
    rw [Measure.dirac_apply' x₀ hmeas]
    by_cases hmem : x₀ ∈ (F : Set ℝ).pi B
    · rw [Set.indicator_of_mem hmem]
      symm
      refine Finset.prod_eq_one fun a ha => ?_
      rw [Measure.dirac_apply_of_mem (hmem a ha)]
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hmem
      obtain ⟨a, ha, hna⟩ := hmem
      symm
      refine Finset.prod_eq_zero ha ?_
      rw [Measure.dirac_apply' false (hB a ha)]
      exact Set.indicator_of_notMem hna _
  have hU := h ℝ (fun _ => Bool) (fun _ => Measure.dirac false)
    (fun _ => ⟨inferInstance, dirac_regular false, unifRegular_bool false⟩)
    (Measure.dirac x₀) inferInstance (dirac_regular x₀) hprod
  obtain ⟨𝒜, h𝒜c, h𝒜K, h𝒜⟩ := hU
  choose! S hSc hS using fun K (hK : K ∈ 𝒜) => countable_support K (h𝒜K K hK).1 (h𝒜K K hK).2
  have hSU : (⋃ K ∈ 𝒜, S K).Countable := h𝒜c.biUnion fun K hK => hSc K hK
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α ∉ ⋃ K ∈ 𝒜, S K := by
    by_contra hne
    exact not_countable (Set.countable_univ_iff.mp
      (hSU.mono fun a _ => not_not.mp fun ha => hne ⟨a, ha⟩))
  set U : Set (ℝ → Bool) := {y | y α = false} with hUdef
  have hUo : IsOpen U :=
    (continuous_apply (A := fun _ : ℝ => Bool) α).isOpen_preimage {false} (isOpen_discrete _)
  have hval := h𝒜 U hUo
  rw [Measure.dirac_apply_of_mem (show x₀ ∈ U from rfl)] at hval
  have hzero : ∀ K ∈ 𝒜, K ⊆ U → Measure.dirac x₀ K = 0 := by
    intro K hK hKU
    have hx : x₀ ∉ K := by
      intro hx
      have hy := hS K hK x₀ hx (Function.update x₀ α true) fun i hi => by
        have hiα : i ≠ α := fun e => hα (Set.mem_biUnion hK (e ▸ hi))
        exact Function.update_of_ne hiα _ _
      have := hKU hy
      simp [hUdef] at this
    rw [Measure.dirac_apply' x₀ (h𝒜K K hK).1.isClosed.measurableSet]
    exact Set.indicator_of_notMem hx _
  have : (⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U), Measure.dirac x₀ K) = 0 :=
    le_antisymm (iSup₂_le fun K hK => iSup_le fun hKU => (hzero K hK hKU).le) bot_le
  rw [this] at hval
  exact one_ne_zero hval
