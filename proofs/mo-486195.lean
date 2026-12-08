import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have red : ∀ z : R, z * z = 0 → z = 0 := fun z hz => by
    rw [← h z, show z ^ 3 = z * z * z by noncomm_ring, hz, zero_mul]
  have sqc : ∀ z : R, Commute (z ^ 2) y := fun z => by
    have he : z ^ 2 * z ^ 2 = z ^ 2 := by rw [show z ^ 2 * z ^ 2 = z ^ 3 * z by noncomm_ring, h z, sq]
    have k : (1 - z ^ 2) * z ^ 2 = 0 := by rw [sub_mul, one_mul, he, sub_self]
    have k' : z ^ 2 * (1 - z ^ 2) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have h1 := red (z ^ 2 * y * (1 - z ^ 2)) (by
      rw [show z ^ 2 * y * (1 - z ^ 2) * (z ^ 2 * y * (1 - z ^ 2)) = z ^ 2 * y * ((1 - z ^ 2) * z ^ 2) * y * (1 - z ^ 2) by noncomm_ring, k]; simp)
    have h2 := red ((1 - z ^ 2) * y * z ^ 2) (by
      rw [show (1 - z ^ 2) * y * z ^ 2 * ((1 - z ^ 2) * y * z ^ 2) = (1 - z ^ 2) * y * (z ^ 2 * (1 - z ^ 2)) * y * z ^ 2 by noncomm_ring, k']; simp)
    simp only [sub_mul, mul_sub, one_mul, mul_one, sub_eq_zero] at h1 h2
    exact h1.trans h2.symm
  have e : 3 * x = -(3 * x ^ 2) := by
    calc 3 * x = (x + 1) ^ 3 - (x + 1) - 3 * x ^ 2 - (x ^ 3 - x) := by noncomm_ring
      _ = -(3 * x ^ 2) := by rw [h (x + 1), h x]; noncomm_ring
  have := (e ▸ ((Commute.ofNat_left 3 y).mul_left (sqc x)).neg_left : Commute (3 * x) y).sub_left
    (show Commute (2 * x) y by
      rw [show 2 * x = (x + 1) ^ 2 - x ^ 2 - 1 by noncomm_ring]
      exact ((sqc _).sub_left (sqc x)).sub_left (Commute.one_left y))
  rwa [show 3 * x - 2 * x = x by noncomm_ring] at this
