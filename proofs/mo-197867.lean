import OMAStatements.S_mo_197867

namespace OMA.S_mo_197867

private theorem ls (p q : Site) (h : p ≠ q) :
    4 ≤ ((2*(p.1-q.1) + (p.2-q.2) : ℤ) : ℝ)^2 + 3 * ((p.2-q.2 : ℤ) : ℝ)^2 := by
  have key : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → 4 ≤ (2*a+b)^2 + 3*b^2 := fun a b h => by
    have : 0 < a^2 + a*b + b^2 := by
      rcases h with h | h
      · have : 0 < a^2 := by positivity
        nlinarith [sq_nonneg (a+2*b)]
      · have : 0 < b^2 := by positivity
        nlinarith [sq_nonneg (2*a+b)]
    linarith
  exact_mod_cast key _ _ (by by_contra hh; push Not at hh; exact h (Prod.ext (by omega) (by omega)))

private theorem ss (p q : Site) (h : p.2 < 0 ↔ q.2 < 0) :
    sqDist (center p) (center q) =
      ((2*(p.1-q.1) + (p.2-q.2) : ℤ) : ℝ)^2 + 3 * ((p.2-q.2 : ℤ) : ℝ)^2 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have base :
      sqDist (triangular p) (triangular q) =
        ((2*(p.1-q.1) + (p.2-q.2) : ℤ) : ℝ)^2 + 3 * ((p.2-q.2 : ℤ) : ℝ)^2 := by
    simp only [sqDist, triangular, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination (((p.2 : ℝ) - (q.2 : ℝ))^2) * hs
  by_cases hp : p.2 < 0
  · rw [← base]
    simp [center, hp, h.mp hp, sqDist]
  · simpa [center, hp, show ¬ q.2 < 0 from fun ht => hp (h.mpr ht)] using base

private theorem cross (p q : Site) (hp : p.2 < 0) (hq : 0 ≤ q.2) :
    4 < sqDist (center p) (center q) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr : (p.2 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (lt_of_lt_of_le hp hq)
  have hv : Real.sqrt 3 * (q.2 : ℝ) - Real.sqrt 3 * (p.2 : ℝ) > 0 := by
    linarith [mul_lt_mul_of_pos_left hr hs]
  simp only [sqDist, center, if_pos hp, if_neg (not_lt.mpr hq), triangular]
  nlinarith [mul_pos hv (show 0 < Real.sqrt 3 * (q.2 : ℝ) -
      Real.sqrt 3 * (p.2 : ℝ) + 4 by linarith), sq_nonneg (Real.sqrt 3 * (p.1 : ℝ) - Real.sqrt 3 * (q.1 : ℝ))]

private theorem sep (p q : Site) (hne : p ≠ q) :
    4 ≤ sqDist (center p) (center q) := by
  by_cases hp : p.2 < 0 <;> by_cases hq : q.2 < 0
  · rw [ss p q (iff_of_true hp hq)]; exact ls p q hne
  · exact (cross p q hp (not_lt.mp hq)).le
  · rw [show sqDist (center p) (center q) = sqDist (center q) (center p) by unfold sqDist; ring]
    exact (cross q p hq (not_lt.mp hp)).le
  · rw [ss p q (iff_of_false hp hq)]; exact ls p q hne

end OMA.S_mo_197867

open OMA.S_mo_197867 in
theorem OMA.solution : type_of% @OMA.S_mo_197867.main := by
  refine ⟨?_, ?_, cross, ?_⟩
  · intro p q h
    by_contra hne
    have hs := sep p q hne
    rw [h] at hs
    norm_num [sqDist] at hs
  · intro p q h
    rw [Set.disjoint_left]
    intro x hx hy
    have hsep := sep p q h
    change sqDist x (center p) < 1 at hx
    change sqDist x (center q) < 1 at hy
    unfold sqDist at *
    nlinarith [sq_nonneg (2*x.1 - (center p).1 - (center q).1),
      sq_nonneg (2*x.2 - (center p).2 - (center q).2)]
  · intro p hp d hd
    simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [ss] <;> first
      | omega
      | (push_cast; ring)
