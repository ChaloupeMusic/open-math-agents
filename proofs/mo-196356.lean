import OMAStatements.S_mo_196356

open MeasureTheory

namespace OMA

open OMA.S_mo_196356

lemma young_mo196356 (ψ : ℝ → ℝ) (x y : ℝ) (hy : conj ψ y ≠ ⊤) :
    x * y ≤ ψ x + (conj ψ y).toReal := by
  have h : ((x * y - ψ x : ℝ) : EReal) ≤ conj ψ y :=
    le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) x
  have hbot : conj ψ y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h
  rw [← EReal.coe_toReal hy hbot, EReal.coe_le_coe_iff] at h
  linarith

lemma pair_mo196356 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ) (X Y : Ω → ℝ) (c d : ℝ)
    (hc : Admissible μ (fun x => (ψ x : EReal)) X c) (hd : Admissible μ (conj ψ) Y d) :
    ∫ ω, X ω * Y ω ∂μ ≤ 2 * c * d := by
  obtain ⟨hc0, -, hcint, hcle⟩ := hc
  obtain ⟨hd0, hdfin, hdint, hdle⟩ := hd
  simp only [EReal.toReal_coe] at hcint hcle
  have hcd : 0 < c * d := mul_pos hc0 hd0
  have hg : Integrable (fun ω => c * d * (ψ (X ω / c) + (conj ψ (Y ω / d)).toReal)) μ :=
    (hcint.add hdint).const_mul _
  have hle : ∀ᵐ ω ∂μ, X ω * Y ω ≤ c * d * (ψ (X ω / c) + (conj ψ (Y ω / d)).toReal) := by
    filter_upwards [hdfin] with ω hω
    have hy := young_mo196356 ψ (X ω / c) (Y ω / d) hω
    have heq : X ω * Y ω = c * d * (X ω / c * (Y ω / d)) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hy hcd.le
  by_cases hint : Integrable (fun ω => X ω * Y ω) μ
  · calc ∫ ω, X ω * Y ω ∂μ
        ≤ ∫ ω, c * d * (ψ (X ω / c) + (conj ψ (Y ω / d)).toReal) ∂μ :=
          integral_mono_ae hint hg hle
      _ = c * d * (∫ ω, ψ (X ω / c) ∂μ + ∫ ω, (conj ψ (Y ω / d)).toReal ∂μ) := by
          rw [integral_const_mul, integral_add hcint hdint]
      _ ≤ c * d * 2 := by
          apply mul_le_mul_of_nonneg_left _ hcd.le
          linarith
      _ = 2 * c * d := by ring
  · rw [integral_undef hint]
    positivity

lemma inf_mo196356 (A B : Set ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hA0 : ∀ a ∈ A, 0 < a) (hB0 : ∀ b ∈ B, 0 < b) (m : ℝ)
    (h : ∀ a ∈ A, ∀ b ∈ B, m ≤ 2 * a * b) : m ≤ 2 * sInf A * sInf B := by
  have hA' : 0 ≤ sInf A := Real.sInf_nonneg fun a ha => (hA0 a ha).le
  have hB' : 0 ≤ sInf B := Real.sInf_nonneg fun b hb => (hB0 b hb).le
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ 2 * sInf A * sInf B := by positivity
    linarith
  -- for every `b ∈ B`, `m / (2 b) ≤ sInf A`
  have h1 : ∀ b ∈ B, m ≤ 2 * sInf A * b := by
    intro b hb
    have hb0 := hB0 b hb
    have : m / (2 * b) ≤ sInf A := by
      apply le_csInf hA
      intro a ha
      rw [div_le_iff₀ (by positivity)]
      linarith [h a ha b hb]
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  obtain ⟨b0, hb0⟩ := hB
  have hApos : 0 < sInf A := by
    by_contra hc
    have : sInf A = 0 := le_antisymm (not_lt.mp hc) hA'
    have := h1 b0 hb0
    simp_all
    linarith
  have : m / (2 * sInf A) ≤ sInf B := by
    apply le_csInf ⟨b0, hb0⟩
    intro b hb
    rw [div_le_iff₀ (by positivity)]
    linarith [h1 b hb]
  rw [div_le_iff₀ (by positivity)] at this
  linarith

end OMA

open OMA.S_mo_196356 in
theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ _ _ _ X Y _ _ hXfin hYfin
  unfold orliczNorm
  apply inf_mo196356 _ _ hXfin hYfin (fun a ha => ha.1) (fun b hb => hb.1)
  intro a ha b hb
  exact pair_mo196356 μ ψ X Y a b ha hb
