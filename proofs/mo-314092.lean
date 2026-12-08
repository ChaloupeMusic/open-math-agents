import OMAStatements.S_mo_314092
import Mathlib
open OMA.S_mo_314092 Set
private noncomputable def a (x : ℝ) := Real.exp (Real.exp x - x)
private theorem lb (x : ℝ) : 1 ≤ a x := Real.one_le_exp (by linarith [Real.add_one_le_exp x])
private theorem coord (f : ℝ → ℝ) (h : ContDiff ℝ 1 f) (t : ℝ) (ht : 0 ≤ t) (hz : f 0 = 0) (hb : ∀ s ∈ Icc 0 t, |deriv f s| ≤ 1) : |f t| ≤ t := by
  simpa [hz, abs_of_nonneg ht] using Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1) (fun z _ => h.differentiable one_ne_zero z) hb (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314092.main) := by
  intro H
  have hc : CompleteWarp a := by
    intro R _
    refine ⟨R, ?_⟩
    intro x y t ht hx hy sx sy h
    constructor
    · exact (coord x sx t ht.1 hx fun s hs => (sq_le_one_iff_abs_le_one _).1 (by nlinarith [h s hs, sq_nonneg (a (x s) * deriv y s)])).trans ht.2
    · exact (coord y sy t ht.1 hy fun s hs => (sq_le_one_iff_abs_le_one _).1 (by nlinarith [h s hs, sq_nonneg (deriv x s), mul_nonneg (sub_nonneg.2 (lb (x s))) (sq_nonneg (deriv y s)), lb (x s), sq_nonneg (a (x s) * deriv y s)])).trans ht.2
  let u : ℝ × ℝ → ℝ := fun p => Real.exp p.1
  have hs : ContDiff ℝ ⊤ a := by unfold a; fun_prop
  have hu : ContDiff ℝ ⊤ u := by dsimp [u]; fun_prop
  have hl (x y : ℝ) : (u (x,y))^2 ≤ lap a u x y := by
    simp [lap, u, Real.deriv_exp]
    have ha : HasDerivAt a (a x * (Real.exp x - 1)) x := ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).exp
    change Real.exp x ^ 2 ≤ deriv (a * Real.exp) x / a x
    rw [(ha.mul (Real.hasDerivAt_exp x)).deriv, le_div_iff₀ (by linarith [lb x] : 0 < a x)]
    exact le_of_eq (by ring)
  simpa [u] using H a hs (fun x => by linarith [lb x]) hc u hu (fun p => (Real.exp_pos _).le) hl (0,0)
