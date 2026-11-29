import OMAStatements.S_mo_491817

open MeasureTheory CompactlySupported

namespace OMA.P491817

open MeasureTheory CompactlySupported CompactlySupportedContinuousMap

lemma real_aux (a K : ℝ) (hK : 0 ≤ K) (h : ∀ ε > 0, a ≤ ε * K) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  have h1 := h (a / (K + 1)) (by positivity)
  have h2 : a / (K + 1) * K < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

lemma exists_bump (K : Set X) (hK : IsCompact K) :
    ∃ ρ : C_c(X, ℝ), (∀ x, 0 ≤ ρ x) ∧ ∀ x ∈ K, ρ x = 1 := by
  obtain ⟨f, hf1, -, hfc, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  exact ⟨⟨f, hfc⟩, fun x => (hf01 x).1, fun x hx => hf1 hx⟩

lemma exists_bound (w : C_c(X, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |w x| ≤ C := by
  obtain ⟨C, hC⟩ := w.continuous.bounded_above_of_compact_support w.hasCompactSupport
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

variable (B : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ)
  (hpos : ∀ u v : C_c(X, ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → 0 ≤ B u v)
  (hloc : ∀ u v : C_c(X, ℝ), Disjoint (tsupport u) (tsupport v) → B u v = 0)

include hpos in
lemma abs_le_of_dom (f w a b : C_c(X, ℝ)) (hf : ∀ x, |f x| ≤ a x) (hw : ∀ x, |w x| ≤ b x) :
    |B f w| ≤ B a b := by
  have h1 := hpos (a + f) (b + w) (fun x => by simp; linarith [neg_abs_le (f x), hf x])
    (fun x => by simp; linarith [neg_abs_le (w x), hw x])
  have h2 := hpos (a - f) (b - w) (fun x => by simp; linarith [le_abs_self (f x), hf x])
    (fun x => by simp; linarith [le_abs_self (w x), hw x])
  have h3 := hpos (a + f) (b - w) (fun x => by simp; linarith [neg_abs_le (f x), hf x])
    (fun x => by simp; linarith [le_abs_self (w x), hw x])
  have h4 := hpos (a - f) (b + w) (fun x => by simp; linarith [le_abs_self (f x), hf x])
    (fun x => by simp; linarith [neg_abs_le (w x), hw x])
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith

include hpos hloc in
lemma eq_zero_of_vanish (u w : C_c(X, ℝ)) (hu : ∀ x ∈ tsupport w, u x = 0) : B u w = 0 := by
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_bump (tsupport u) u.hasCompactSupport
  obtain ⟨σ, hσ0, hσ1⟩ := exists_bump (tsupport w) w.hasCompactSupport
  obtain ⟨C, hC0, hC⟩ := exists_bound w
  have key : ∀ ε > 0, |B u w| ≤ ε * (C * B ρ σ) := by
    intro ε hε
    set c : C_c(X, ℝ) := (u ⊓ (ε • ρ)) ⊔ (-(ε • ρ)) with hc
    have hcx : ∀ x, c x = max (min (u x) (ε * ρ x)) (-(ε * ρ x)) := fun x => by
      simp [hc]
    have hcabs : ∀ x, |c x| ≤ (ε • ρ) x := by
      intro x
      rw [hcx, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, abs_le]
      have := mul_nonneg hε.le (hρ0 x)
      constructor
      · exact le_max_right _ _
      · exact max_le (min_le_right _ _) (by linarith)
    have hwabs : ∀ x, |w x| ≤ (C • σ) x := by
      intro x
      rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ tsupport w
      · rw [hσ1 x hx, mul_one]; exact hC x
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact mul_nonneg hC0 (hσ0 x)
    have hsub : B (u - c) w = 0 := by
      apply hloc
      have hS : tsupport (u - c) ⊆ {x | ε ≤ |u x|} := by
        apply closure_minimal _ (isClosed_le continuous_const (continuous_abs.comp u.continuous))
        intro x hx
        simp only [Function.mem_support, CompactlySupportedContinuousMap.sub_apply] at hx
        have hux : u x ≠ 0 := by
          intro h0
          apply hx
          rw [hcx, h0]
          have := mul_nonneg hε.le (hρ0 x)
          simp [min_eq_left this, max_eq_left (by linarith : -(ε * ρ x) ≤ 0)]
        have hρx : ρ x = 1 := hρ1 x (subset_tsupport _ (Function.mem_support.mpr hux))
        by_contra hlt
        have hlt' : |u x| < ε := not_le.mp hlt
        apply hx
        rw [hcx, hρx, mul_one]
        rw [abs_lt] at hlt'
        rw [min_eq_left hlt'.2.le, max_eq_left hlt'.1.le, sub_self]
      refine Set.disjoint_left.mpr fun x hx hxw => ?_
      have h1 : ε ≤ |u x| := hS hx
      rw [hu x hxw, abs_zero] at h1
      linarith
    have hcw := abs_le_of_dom B hpos c w (ε • ρ) (C • σ) hcabs hwabs
    have : B u w = B c w := by
      have := hsub
      rw [map_sub, LinearMap.sub_apply] at this
      linarith
    rw [this]
    calc |B c w| ≤ B (ε • ρ) (C • σ) := hcw
      _ = ε * (C * B ρ σ) := by simp [map_smul, smul_eq_mul]; ring
  have hK : 0 ≤ C * B ρ σ := mul_nonneg hC0 (hpos ρ σ hρ0 hσ0)
  have := real_aux _ _ hK key
  exact abs_nonpos_iff.mp this

include hpos hloc in
lemma mono_of_le_on (a b v : C_c(X, ℝ)) (hv : ∀ x, 0 ≤ v x) (hab : ∀ x ∈ tsupport v, a x ≤ b x) :
    B a v ≤ B b v := by
  have h0 := eq_zero_of_vanish B hpos hloc ((b - a) - ((b - a) ⊔ 0)) v (fun x hx => by
    have := hab x hx
    simp only [CompactlySupportedContinuousMap.sub_apply, CompactlySupportedContinuousMap.sup_apply,
      CompactlySupportedContinuousMap.zero_apply]
    rw [max_eq_left (by linarith)]
    ring)
  have h1 := hpos ((b - a) ⊔ 0) v (fun x => by simp) hv
  simp only [map_sub, LinearMap.sub_apply] at h0
  linarith

include hpos hloc in
lemma indep (ρ ρ' w : C_c(X, ℝ)) (h : ∀ x ∈ tsupport w, ρ x = ρ' x) : B ρ w = B ρ' w := by
  have := eq_zero_of_vanish B hpos hloc (ρ - ρ') w (fun x hx => by simp [h x hx])
  rw [map_sub, LinearMap.sub_apply] at this
  linarith

omit [T2Space X] [LocallyCompactSpace X] in
lemma tsupport_subset_of {f : X → ℝ} {S : Set X} (hS : IsClosed S)
    (h : ∀ x, f x ≠ 0 → x ∈ S) : tsupport f ⊆ S :=
  closure_minimal (fun x hx => h x hx) hS

include hpos hloc in
lemma core_le (u v ρ : C_c(X, ℝ)) (hv : ∀ x, 0 ≤ v x) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ1 : ∀ x ∈ tsupport v, ρ x = 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    B u v - B ρ (u * v) ≤ 2 * δ * B ρ v := by
  obtain ⟨M, hM0, hM⟩ := exists_bound u
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * M + 2) / δ)
  have hnδ : 2 * M + 2 ≤ n * δ := by rwa [div_le_iff₀ hδ] at hn
  set c : ℕ → ℝ := fun j => -M - 1 + j * δ with hc
  set g : ℕ → ℝ → ℝ := fun j t => min 1 (max 0 ((t - c j) / δ)) with hg
  have hgc : ∀ j, Continuous (g j) := fun j => by
    simp only [hg]
    fun_prop
  have hgmono : ∀ j t, g (j + 1) t ≤ g j t := by
    intro j t
    simp only [hg, hc]
    apply min_le_min_left
    apply max_le_max_left
    apply div_le_div_of_nonneg_right _ hδ.le
    push_cast
    linarith
  have hg_lo : ∀ j t, t ≤ c j → g j t = 0 := by
    intro j t ht
    simp only [hg]
    rw [max_eq_left, min_eq_right zero_le_one]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hg_hi : ∀ j t, c j + δ ≤ t → g j t = 1 := by
    intro j t ht
    simp only [hg]
    rw [min_eq_left]
    apply le_max_of_le_right
    rw [le_div_iff₀ hδ]
    linarith
  have hc1 : ∀ j, c (j + 1) = c j + δ := fun j => by
    simp only [hc]
    push_cast
    ring
  have hg0 : ∀ x, g 0 (u x) = 1 := by
    intro x
    have := abs_le.mp (hM x)
    apply hg_hi
    simp only [hc]
    push_cast
    linarith
  have hgn : ∀ x, g n (u x) = 0 := by
    intro x
    have := abs_le.mp (hM x)
    apply hg_lo
    simp only [hc]
    linarith
  let w : ℕ → C_c(X, ℝ) := fun j =>
    ⟨⟨fun x => v x * (g j (u x) - g (j + 1) (u x)), by
        have := hgc j
        have := hgc (j + 1)
        fun_prop⟩,
      v.hasCompactSupport.mul_right⟩
  have hw : ∀ j x, w j x = v x * (g j (u x) - g (j + 1) (u x)) := fun j x => rfl
  have hw0 : ∀ j x, 0 ≤ w j x := fun j x => by
    rw [hw]
    exact mul_nonneg (hv x) (sub_nonneg.mpr (hgmono j _))
  have hwsupp : ∀ j, tsupport (w j) ⊆
      tsupport v ∩ ({x | c j ≤ u x} ∩ {x | u x ≤ c j + 2 * δ}) := by
    intro j
    apply tsupport_subset_of ((isClosed_tsupport _).inter
      ((isClosed_le continuous_const u.continuous).inter
        (isClosed_le u.continuous continuous_const)))
    intro x hx
    rw [hw] at hx
    refine ⟨subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hx)), ?_, ?_⟩
    · by_contra h
      have h' : u x ≤ c j := le_of_lt (not_le.mp h)
      apply hx
      rw [hg_lo j _ h', hg_lo (j + 1) _ (by rw [hc1]; linarith)]
      ring
    · by_contra h
      have h' : c j + 2 * δ ≤ u x := le_of_lt (not_le.mp h)
      apply hx
      rw [hg_hi j _ (by linarith), hg_hi (j + 1) _ (by rw [hc1]; linarith)]
      ring
  have hsum : ∑ j ∈ Finset.range n, w j = v := by
    ext x
    rw [CompactlySupportedContinuousMap.sum_apply]
    simp only [hw]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => g j (u x)), hg0, hgn]
    ring
  have hterm : ∀ j, B u (w j) - B ρ (u * w j) ≤ 2 * δ * B ρ (w j) := by
    intro j
    have hρw : ∀ x ∈ tsupport (w j), ρ x = 1 := fun x hx => hρ1 x (hwsupp j hx).1
    have h1 : B u (w j) ≤ B ((c j + 2 * δ) • ρ) (w j) :=
      mono_of_le_on B hpos hloc _ _ _ (hw0 j) (fun x hx => by
        rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, hρw x hx, mul_one]
        exact (hwsupp j hx).2.2)
    have h2 : 0 ≤ B ρ (u * w j - c j • w j) := hpos _ _ hρ0 (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, CompactlySupportedContinuousMap.mul_apply,
        CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, ← sub_mul]
      by_cases hx : w j x = 0
      · rw [hx, mul_zero]
      · exact mul_nonneg (sub_nonneg.mpr (hwsupp j (subset_tsupport _ hx)).2.1) (hw0 j x))
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    nlinarith
  calc B u v - B ρ (u * v)
      = B u (∑ j ∈ Finset.range n, w j) - B ρ (u * ∑ j ∈ Finset.range n, w j) := by rw [hsum]
    _ = ∑ j ∈ Finset.range n, (B u (w j) - B ρ (u * w j)) := by
        rw [Finset.mul_sum, map_sum, map_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ j ∈ Finset.range n, 2 * δ * B ρ (w j) := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * δ * B ρ v := by rw [← Finset.mul_sum, ← map_sum, hsum]

include hpos hloc in
lemma core_eq (u v ρ : C_c(X, ℝ)) (hv : ∀ x, 0 ≤ v x) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ1 : ∀ x ∈ tsupport v, ρ x = 1) : B u v = B ρ (u * v) := by
  have hK := hpos ρ v hρ0 hv
  have key : ∀ δ > 0, |B u v - B ρ (u * v)| ≤ δ * (2 * B ρ v) := by
    intro δ hδ
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    have h1 := core_le B hpos hloc u v ρ hv hρ0 hρ1 _ hδ' (min_le_right _ _)
    have h2 := core_le B hpos hloc (-u) v ρ hv hρ0 hρ1 _ hδ' (min_le_right _ _)
    have hnm : -u * v = -(u * v) := by
      ext x
      simp
    rw [map_neg, LinearMap.neg_apply, hnm, map_neg] at h2
    have h3 : min δ 1 * B ρ v ≤ δ * B ρ v := mul_le_mul_of_nonneg_right (min_le_left _ _) hK
    rw [abs_le]
    constructor <;> nlinarith
  have := real_aux _ _ (by linarith) key
  have := abs_nonpos_iff.mp this
  linarith

variable [MeasurableSpace X] [BorelSpace X]

include hpos hloc in
theorem general : ∃ μ : Measure X, μ.Regular ∧
    ∀ u v : C_c(X, ℝ), B u v = ∫ x, u x * v x ∂μ := by
  choose ρf hρf0 hρf1 using fun w : C_c(X, ℝ) => exists_bump (tsupport w) w.hasCompactSupport
  let Φ : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => B (ρf w) w
      map_add' := by
        intro w w'
        obtain ⟨κ, -, hκ1⟩ := exists_bump (tsupport w ∪ tsupport w')
          (w.hasCompactSupport.isCompact.union w'.hasCompactSupport.isCompact)
        have hsub : tsupport (w + w') ⊆ tsupport w ∪ tsupport w' := by
          apply tsupport_subset_of ((isClosed_tsupport _).union (isClosed_tsupport _))
          intro x hx
          by_contra h
          simp only [Set.mem_union, not_or] at h
          apply hx
          rw [CompactlySupportedContinuousMap.add_apply, image_eq_zero_of_notMem_tsupport h.1,
            image_eq_zero_of_notMem_tsupport h.2, add_zero]
        show B (ρf (w + w')) (w + w') = B (ρf w) w + B (ρf w') w'
        rw [indep B hpos hloc (ρf (w + w')) κ (w + w')
            (fun x hx => by rw [hρf1 _ x hx, hκ1 x (hsub hx)]), map_add,
          indep B hpos hloc κ (ρf w) w (fun x hx => by rw [hρf1 _ x hx, hκ1 x (Or.inl hx)]),
          indep B hpos hloc κ (ρf w') w' (fun x hx => by rw [hρf1 _ x hx, hκ1 x (Or.inr hx)])]
      map_smul' := by
        intro r w
        have hsub : tsupport (r • w) ⊆ tsupport w := by
          apply tsupport_subset_of (isClosed_tsupport _)
          intro x hx
          by_contra h
          apply hx
          rw [CompactlySupportedContinuousMap.smul_apply, image_eq_zero_of_notMem_tsupport h,
            smul_zero]
        show B (ρf (r • w)) (r • w) = r • B (ρf w) w
        rw [indep B hpos hloc (ρf (r • w)) (ρf w) (r • w)
            (fun x hx => by rw [hρf1 _ x hx, hρf1 w x (hsub hx)]), map_smul] }
  have hΦ : ∀ w, Φ w = B (ρf w) w := fun w => rfl
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Φ (fun w hw => by
    rw [hΦ]
    exact hpos _ _ (hρf0 w) (fun x => hw x))
  have hΛ : ∀ w, Λ w = Φ w := fun w => rfl
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun u v => ?_⟩
  have hposcase : ∀ v : C_c(X, ℝ), (∀ x, 0 ≤ v x) → B u v = Φ (u * v) := by
    intro v hv
    obtain ⟨ρ, hρ0, hρ1⟩ := exists_bump (tsupport v) v.hasCompactSupport
    have hsub : tsupport (u * v) ⊆ tsupport v := by
      apply tsupport_subset_of (isClosed_tsupport _)
      intro x hx
      by_contra h
      apply hx
      rw [CompactlySupportedContinuousMap.mul_apply, image_eq_zero_of_notMem_tsupport h,
        mul_zero]
    rw [core_eq B hpos hloc u v ρ hv hρ0 hρ1, hΦ]
    exact indep B hpos hloc ρ (ρf (u * v)) (u * v)
      (fun x hx => by rw [hρ1 x (hsub hx), hρf1 _ x hx])
  have hdec : v = v ⊔ 0 - (-v) ⊔ 0 := by
    ext x
    simp only [CompactlySupportedContinuousMap.sub_apply, CompactlySupportedContinuousMap.sup_apply,
      CompactlySupportedContinuousMap.neg_apply, CompactlySupportedContinuousMap.zero_apply]
    rcases le_total (v x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hBv : B u v = Φ (u * v) := by
    conv_lhs => rw [hdec]
    rw [map_sub, hposcase _ (fun x => by simp), hposcase _ (fun x => by simp), ← map_sub,
      ← mul_sub, ← hdec]
  rw [hBv, ← hΛ, ← RealRMK.integral_rieszMeasure Λ (u * v)]
  simp only [CompactlySupportedContinuousMap.mul_apply]

end OMA.P491817

theorem OMA.solution : type_of% @OMA.S_mo_491817.main := by
  intro N Ω hΩ B hpos hloc
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  exact OMA.P491817.general B hpos hloc
