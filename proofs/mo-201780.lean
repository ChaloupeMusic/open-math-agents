import OMAStatements.S_mo_201780
import Mathlib

open OMA.S_mo_201780 in
theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  have hg (x : ℝ) : g x ≤ 0 ↔ x ≤ 0 := by
    unfold g
    constructor <;> intro h <;> nlinarith [sq_nonneg (x-4), mul_nonneg (neg_nonneg.2 h) (sq_nonneg (x-4))]
  have p0 : penalized 0 = 0 := by simp [penalized, g]
  have E1 (x : ℝ) : GlobalMin (fun t => -t) feasible x ↔ x = 0 := by
    constructor
    · rintro ⟨⟨h1, h2⟩, hm⟩
      have := hm 0 ⟨by norm_num, (hg 0).2 le_rfl⟩
      simp only at this
      linarith [(hg x).1 h2]
    · rintro rfl
      exact ⟨⟨by norm_num, (hg 0).2 le_rfl⟩, fun y hy => by simp only; linarith [(hg y).1 hy.2]⟩
  have E2 (x : ℝ) : GlobalMin penalized (fun t => -1 ≤ t) x ↔ x = 0 := by
    constructor
    · rintro ⟨h1, hm⟩
      have := hm 0 (by norm_num)
      rw [p0] at this
      unfold penalized g at this
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith [le_max_left 0 (x * ((x - 4)^2 + 6))]
      · nlinarith [le_max_right 0 (x * ((x - 4)^2 + 6)), sq_nonneg (x-4), mul_nonneg h.le (sq_nonneg (x-4))]
    · rintro rfl
      refine ⟨by norm_num, fun y _ => ?_⟩
      rw [p0]
      unfold penalized g
      rcases le_total y 0 with h | h
      · nlinarith [le_max_left 0 (y * ((y - 4)^2 + 6))]
      · nlinarith [le_max_right 0 (y * ((y - 4)^2 + 6)), sq_nonneg (y-4), mul_nonneg h (sq_nonneg (y-4))]
  refine ⟨fun x ⟨⟨h1, h2⟩, ε, hε, hl⟩ => ?_, fun x => (E1 x).trans (E2 x).symm, 3, by norm_num, fun h => absurd ((E2 3).1 h) (by norm_num), 1, one_pos, fun y hy hne habs => ?_⟩
  · have h0 := (hg x).1 h2
    have : x = 0 := by
      by_contra hne
      have := hl (min 0 (x+ε/2)) ⟨le_min (by linarith) (by linarith), (hg _).2 (min_le_left _ _)⟩
        (abs_lt.2 ⟨by linarith [lt_min (lt_of_le_of_ne h0 hne) (by linarith : x < x+ε/2)], by linarith [min_le_right 0 (x+ε/2)]⟩)
      simp only at this
      linarith [lt_min (lt_of_le_of_ne h0 hne) (by linarith : x < x+ε/2)]
    exact (E1 x).2 this
  · obtain ⟨ha, hb⟩ := abs_lt.mp habs
    have hg' : 0 < g y := by unfold g; exact mul_pos (by linarith) (by nlinarith [sq_nonneg (y-4)])
    have hsq : 0 < (y - 3)^2 := by positivity
    unfold penalized at *
    rw [max_eq_right hg'.le]
    unfold g at *
    norm_num
    nlinarith [mul_pos hsq (by linarith : (0:ℝ) < y - 2)]
