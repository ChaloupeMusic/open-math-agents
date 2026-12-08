import OMAStatements.S_mo_359733
import Mathlib

open OMA.S_mo_359733 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  have hm : ∀ a b : T, a * b = if a = .one then b else a := by decide
  have dc (z : MonoidAlgebra K T) :
      z = single .one (z.coeff .one) + single .x (z.coeff .x) + single .y (z.coeff .y) := by
    apply MonoidAlgebra.coeff_injective
    ext t
    cases t <;> simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  have p2 (a : MonoidAlgebra K T) :
      (of K T .x - of K T .y) * a * (of K T .x - of K T .y) = 0 := by
    rw [dc a]
    simp [of_apply, mul_add, add_mul, mul_sub, sub_mul, single_mul_single, hm]
  have p3 : of K T .x - of K T .y ≠ 0 := fun h => by
    have := congrArg (fun w : MonoidAlgebra K T => w.coeff .x) h
    simp [of_apply, MonoidAlgebra.coeff_single] at this
  refine ⟨?_, p2, p3, fun h => ?_⟩
  · refine le_antisymm (fun z hz => ?_) bot_le
    rw [Subalgebra.mem_center_iff] at hz
    have h1 := hz (single .x 1)
    have h2 := hz (single .y 1)
    rw [dc z] at h1 h2
    simp [mul_add, add_mul, single_mul_single, hm] at h1 h2
    have e1 := congrArg (fun w : MonoidAlgebra K T => w.coeff .x) h1
    have e2 := congrArg (fun w : MonoidAlgebra K T => w.coeff .y) h2
    simp [MonoidAlgebra.coeff_single] at e1 e2
    rw [dc z, e1, e2]
    exact ⟨_, by simp; rfl⟩
  · obtain ⟨b, hb⟩ := h (of K T .x - of K T .y)
    exact p3 (hb.trans (p2 b))
