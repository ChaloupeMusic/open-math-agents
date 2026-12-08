import OMAStatements.S_mo_364174
import Mathlib

open OMA.S_mo_364174

theorem OMA.solution : type_of% @OMA.S_mo_364174.main := by
  classical
  intro n k p ⟨hp, hu⟩ hsep
  obtain ⟨m, -, hm⟩ := Finset.univ.exists_min_image (fun z : Fin (k + 3) × Fin (n + 3) => (p z.1 z.2) ^ 2) Finset.univ_nonempty
  let t := (p m.1 m.2) ^ 2 / 2
  have ht : 0 < t := half_pos (sq_pos_of_pos (hp ..))
  have htj (i j) : t < (p i j) ^ 2 := lt_of_lt_of_le (half_lt_self (sq_pos_of_pos (hp ..))) (hm (i, j) (Finset.mem_univ _))
  let A (i) (j) := √((p i j) ^ 2 - t)
  have hA (i j) : (A i j) ^ 2 = (p i j) ^ 2 - t := Real.sq_sqrt (by linarith [htj i j])
  have hAp (i j) : 0 < A i j := Real.sqrt_pos.2 (sub_pos.2 (htj i j))
  let D := 1 - (n + 3 : ℕ) * t
  have hsum (i) : ∑ j, (A i j) ^ 2 = D := by simp [hA, Finset.sum_sub_distrib, hu, D]
  have hD : 0 < D := hsum 0 ▸ Finset.sum_pos (fun j _ => sq_pos_of_pos (hAp 0 j)) Finset.univ_nonempty
  have hD1 : D < 1 := sub_lt_self _ (mul_pos (by positivity) ht)
  have hr := Real.sq_sqrt hD.le
  refine ⟨fun i j => A i j / √D, ⟨fun i j => div_pos (hAp i j) (Real.sqrt_pos.2 hD),
      fun i => by simp [div_pow, hr, ← Finset.sum_div, hsum, div_self hD.ne']⟩,
    (Finset.lt_inf'_iff ..).2 fun z hz => ?_⟩
  have hle : sqDist (p z.1) (p z.2) ≤ ∑ j, (A z.1 j - A z.2 j) ^ 2 := Finset.sum_le_sum fun j _ => by
    have h1 := htj z.1 j
    have h2 := htj z.2 j
    have hn : t ≤ p z.1 j * p z.2 j :=
      (lt_of_pow_lt_pow_left₀ 2 (mul_pos (hp _ _) (hp _ _)).le (by nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)])).le
    have key : A z.1 j * A z.2 j ≤ p z.1 j * p z.2 j - t := by
      simp only [A]
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [mul_nonneg ht.le (sq_nonneg (p z.1 j - p z.2 j))]⟩
    nlinarith [hA z.1 j, hA z.2 j]
  change separation p < sqDist _ _
  simp only [sqDist, ← sub_div, div_pow, hr, ← Finset.sum_div]
  exact (lt_div_iff₀ hD).2 ((mul_lt_of_lt_one_right hsep hD1).trans_le ((Finset.inf'_le _ hz).trans hle))
