import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1_H1_R1

-- Step Arxiv.2607.27197.maxwell_conjecture.variants.three_equal_magnitudes.R1.H1.R1.H1: hypothesis H1 of reduction Arxiv.2607.27197.maxwell_conjecture.variants.three_equal_magnitudes.R1.H1.R1
-- Credit: @Raimo33

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1_H1_R1.H1 := by
  intro q u w hw hq heq p ⟨hnz, h1, h2⟩
  simp [Fin.forall_fin_succ, Fin.sum_univ_three, heq 1 0, heq 2 0] at hnz h1 h2
  have pos : ∀ d : ℝ, 0 ≤ d → ¬ d = 0 → 0 < √d ^ 3 := fun d h h' =>
    pow_pos (Real.sqrt_pos.2 (h.lt_of_ne' h')) 3
  have s0 := pos _ (by positivity) hnz.1
  have s1 := pos _ (by positivity) hnz.2.1
  have s2 := pos _ (by positivity) hnz.2.2
  have hQ := hq 0
  generalize √(p.1 ^ 2 + p.2 ^ 2) ^ 3 = a at *
  generalize √((p.1 - 1) ^ 2 + p.2 ^ 2) ^ 3 = b at *
  generalize √((p.1 - u) ^ 2 + (p.2 - w) ^ 2) ^ 3 = c at *
  generalize q 0 = Q at *
  have hS : 0 < b * c + a * c + a * b := by positivity
  refine ⟨b * c / (b * c + a * c + a * b), a * c / (b * c + a * c + a * b),
    a * b / (b * c + a * c + a * b), by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp
  · field_simp at h1 ⊢
    apply mul_left_cancel₀ hQ
    linear_combination h1
  · field_simp at h2 ⊢
    apply mul_left_cancel₀ hQ
    linear_combination h2
