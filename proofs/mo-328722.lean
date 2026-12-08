import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab _
  have hba : 0 < b - a := by linarith
  have E_pos : 0 < Real.exp (-a) - Real.exp (-b) := sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg hab))
  have pull (x : ℝ) (f : ℝ → ℝ) :
      (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * f y := by
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have key_int (C : ℝ) :
      (∫ y in Ioo a b, Real.exp (-y) * (1 + lam * C * Real.exp y)) =
        (Real.exp (-a) - Real.exp (-b)) + lam * C * (b - a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    have hpt (y : ℝ) : Real.exp (-y) * (1 + lam * C * Real.exp y) = Real.exp (-y) + lam * C := by
      rw [Real.exp_neg]; field_simp
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_comp_neg (fun y => Real.exp y), integral_exp]
    simp
    ring
  constructor
  · rintro ⟨f, -, hf⟩ hlam
    set C := ∫ y in Ioo a b, Real.exp (-y) * f y with hC
    have hCeq : C = ∫ y in Ioo a b, Real.exp (-y) * (1 + lam * C * Real.exp y) := by
      rw [hC]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [pull] at hx
      rw [show f x = 1 + lam * C * Real.exp x by linarith]
    rw [key_int] at hCeq
    have hl : lam * (b - a) = 1 := by rw [hlam]; field_simp
    linarith [show lam * C * (b - a) = C by linear_combination C * hl]
  · intro hlam
    have hne : 1 - lam * (b - a) ≠ 0 := fun h0 => hlam (by field_simp; linarith)
    obtain ⟨C, hC⟩ : ∃ C, Real.exp (-a) - Real.exp (-b) + lam * C * (b - a) = C :=
      ⟨(Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a)), by field_simp; ring⟩
    refine ⟨fun x => 1 + lam * C * Real.exp x, MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (1 + |lam * C| * Real.exp b) (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_),
      Filter.Eventually.of_forall fun x => ?_⟩
    · rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_one, abs_mul, Real.abs_exp]
      gcongr
      exact hx.2.le
    · simp only
      rw [pull, key_int, hC]
      ring
