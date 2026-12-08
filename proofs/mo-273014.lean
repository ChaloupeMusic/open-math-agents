import OMAStatements.S_mo_273014

open OMA.S_mo_273014 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨_, rfl, by rw [Real.volume_Ioo]; norm_num, fun u ⟨h1, h2⟩ => ?_⟩
  have h : 0 < 1 - u ^ 2 := by nlinarith
  have e := Real.sq_sqrt h.le
  have p := Real.sqrt_pos.2 h
  have r : ∀ t, radialSq u t = 1 / 64 - √(1 - u ^ 2) * t / 4 + t ^ 2 := fun t => by
    unfold radialSq; linear_combination t ^ 2 * e
  refine ⟨√(1 - u ^ 2) / 4, by positivity, ?_, fun t ⟨a, b⟩ => ?_⟩
  · rw [r]; nlinarith
  · rw [r]; constructor <;> nlinarith [sq_nonneg (t - √(1 - u ^ 2) / 8), mul_pos a (sub_pos.2 b)]
