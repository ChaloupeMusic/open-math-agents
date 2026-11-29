import OMAStatements.S_mo_365696

open OMA.S_mo_365696

open scoped ENNReal

namespace OMA.P_mo_365696

/-- The counterexample `T (x₁, x₂) = (x₁ - x₂, x₁ + (6/5) x₂)`. -/
noncomputable def T0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' !![1, -1; 1, 6/5]

lemma T0_zero (x : Fin 2 → ℝ) : T0 x 0 = x 0 - x 1 := by
  simp [T0, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma T0_one (x : Fin 2 → ℝ) : T0 x 1 = x 0 + 6/5 * x 1 := by
  simp [T0, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma lp_one (y : Fin 2 → ℝ) : lpNorm 1 y = |y 0| + |y 1| := by
  rw [lpNorm, PiLp.norm_eq_of_L1]
  simp [Fin.sum_univ_two]

lemma lp_top_ge (x : Fin 2 → ℝ) (i : Fin 2) : |x i| ≤ lpNorm ∞ x := by
  have := PiLp.norm_apply_le (WithLp.toLp ∞ x : PiLp ∞ (fun _ : Fin 2 => ℝ)) i
  simpa [lpNorm] using this

lemma lp_two_sq (y : Fin 2 → ℝ) : lpNorm 2 y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [lpNorm, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two]

lemma lp_three (y : Fin 2 → ℝ) : lpNorm 3 y = (|y 0| ^ 3 + |y 1| ^ 3) ^ (1 / (3 : ℝ)) := by
  have h3 : (0 : ℝ) < (3 : ℝ≥0∞).toReal := by norm_num
  rw [lpNorm, PiLp.norm_eq_sum h3]
  have : (3 : ℝ≥0∞).toReal = ((3 : ℕ) : ℝ) := by norm_num
  rw [this]
  simp only [Real.rpow_natCast, Fin.sum_univ_two, Real.norm_eq_abs]
  norm_num

lemma lp_threehalves (x : Fin 2 → ℝ) : lpNorm (ENNReal.ofReal (3 / 2)) x
    = (|x 0| ^ (3 / 2 : ℝ) + |x 1| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have h3 : (0 : ℝ) < (ENNReal.ofReal (3 / 2)).toReal := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [lpNorm, PiLp.norm_eq_sum h3, ENNReal.toReal_ofReal (by norm_num)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  norm_num

lemma c1 (s w : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    (w^2 - s^2)^3 + (s^2 + 6/5 * w^2)^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  nlinarith [mul_nonneg (sq_nonneg (s^2 - s*w + 1/5 * w^2))
      (by positivity : (0:ℝ) ≤ s^2 + 2*s*w + 1/5*w^2), sq_nonneg (s^3 + w^3)]

lemma c2 (s w : ℝ) (hw : 0 ≤ w) (h : w ≤ s) :
    (s^2 - w^2)^3 + (s^2 + 6/5 * w^2)^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ s = w + d := ⟨s - w, by linarith, by ring⟩
  have e : 14/5 * ((w + d)^3 + w^3)^2 - ((w + d)^2 - w^2)^3 - ((w + d)^2 + 6/5 * w^2)^3
      = 69/125 * w^6 + 114/25 * w^5 * d + 447/25 * w^4 * d^2 + 96/5 * w^3 * d^3
        + 57/5 * w^2 * d^4 + 24/5 * w * d^5 + 4/5 * d^6 := by ring
  have : 0 ≤ 69/125 * w^6 + 114/25 * w^5 * d + 447/25 * w^4 * d^2 + 96/5 * w^3 * d^3
        + 57/5 * w^2 * d^4 + 24/5 * w * d^5 + 4/5 * d^6 := by positivity
  linarith

lemma c3 (s w : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    (s^2 + w^2)^3 + (6/5 * w^2 - s^2)^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  nlinarith [mul_nonneg (sq_nonneg (s^2 - s*w + 1/5 * w^2))
      (by positivity : (0:ℝ) ≤ s^2 + 2*s*w + 1/5*w^2),
    sq_nonneg (s^3 + w^3), mul_nonneg (sq_nonneg s) (pow_nonneg (sq_nonneg w) 2)]

lemma c4 (s w : ℝ) (hw : 0 ≤ w) (h : w ≤ s) :
    (s^2 + w^2)^3 + (s^2 - 6/5 * w^2)^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ s = w + d := ⟨s - w, by linarith, by ring⟩
  have e : 14/5 * ((w + d)^3 + w^3)^2 - ((w + d)^2 + w^2)^3 - ((w + d)^2 - 6/5 * w^2)^3
      = 401/125 * w^6 + 234/25 * w^5 * d + 627/25 * w^4 * d^2 + 24 * w^3 * d^3
        + 63/5 * w^2 * d^4 + 24/5 * w * d^5 + 4/5 * d^6 := by ring
  have : 0 ≤ 401/125 * w^6 + 234/25 * w^5 * d + 627/25 * w^4 * d^2 + 24 * w^3 * d^3
        + 63/5 * w^2 * d^4 + 24/5 * w * d^5 + 4/5 * d^6 := by positivity
  linarith

lemma P1 (s w : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    |s^2 - w^2|^3 + |s^2 + 6/5 * w^2|^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ s^2 + 6/5 * w^2)]
  rcases le_total s w with h | h
  · rw [abs_of_nonpos (by nlinarith), show -(s^2 - w^2) = w^2 - s^2 by ring]
    exact c1 s w hs hw
  · rw [abs_of_nonneg (by nlinarith)]
    exact c2 s w hw h

lemma P2 (s w : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    |-s^2 - w^2|^3 + |-s^2 + 6/5 * w^2|^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  rw [abs_of_nonpos (by nlinarith), show -(-s^2 - w^2) = s^2 + w^2 by ring]
  rcases le_total (s^2) (6/5 * w^2) with h | h
  · rw [abs_of_nonneg (by linarith), show -s^2 + 6/5 * w^2 = 6/5 * w^2 - s^2 by ring]
    exact c3 s w hs hw
  · rw [abs_of_nonpos (by linarith), show -(-s^2 + 6/5 * w^2) = s^2 - 6/5 * w^2 by ring]
    exact c4 s w hw (by nlinarith)

lemma key (a b s w : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) (ha : |a| = s^2) (hb : |b| = w^2) :
    |a - b|^3 + |a + 6/5 * b|^3 ≤ 14/5 * (s^3 + w^3)^2 := by
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩
  · have ea : a = s^2 := by linarith
    have eb : b = w^2 := by linarith
    subst ea eb
    exact P1 s w hs hw
  · have ea : a = s^2 := by linarith
    have eb : b = -w^2 := by linarith
    subst ea eb
    have := P2 s w hs hw
    rw [← abs_neg (s^2 - -w^2), ← abs_neg (s^2 + 6/5 * -w^2)]
    convert this using 4 <;> ring
  · have ea : a = -s^2 := by linarith
    have eb : b = w^2 := by linarith
    subst ea eb
    exact P2 s w hs hw
  · have ea : a = -s^2 := by linarith
    have eb : b = -w^2 := by linarith
    subst ea eb
    have := P1 s w hs hw
    rw [← abs_neg (-s^2 - -w^2), ← abs_neg (-s^2 + 6/5 * -w^2)]
    convert this using 4 <;> ring

lemma rpow_threehalves (y : ℝ) : |y| ^ (3 / 2 : ℝ) = (√|y|) ^ 3 := by
  have hs : 0 ≤ √|y| := Real.sqrt_nonneg _
  conv_lhs => rw [← Real.sq_sqrt (abs_nonneg y)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs, ← Real.rpow_natCast]
  norm_num

lemma H0 (x : Fin 2 → ℝ) : lpNorm 1 (T0 x) ≤ 11/5 * lpNorm ∞ x := by
  rw [lp_one, T0_zero, T0_one]
  have h0 := abs_le.1 (lp_top_ge x 0)
  have h1 := abs_le.1 (lp_top_ge x 1)
  rcases abs_cases (x 0 - x 1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (x 0 + 6/5 * x 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma H1 (x : Fin 2 → ℝ) :
    lpNorm 3 (T0 x) ≤ (14/5 : ℝ) ^ (1/3 : ℝ) * lpNorm (ENNReal.ofReal (3 / 2)) x := by
  rw [lp_three, lp_threehalves, T0_zero, T0_one, rpow_threehalves, rpow_threehalves]
  set s := √|x 0| with hs_def
  set w := √|x 1| with hw_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hk := key (x 0) (x 1) s w hs hw (Real.sq_sqrt (abs_nonneg _)).symm
    (Real.sq_sqrt (abs_nonneg _)).symm
  have hA : 0 ≤ s^3 + w^3 := by positivity
  have hB : 0 ≤ |x 0 - x 1|^3 + |x 0 + 6/5 * x 1|^3 := by positivity
  calc (|x 0 - x 1|^3 + |x 0 + 6/5 * x 1|^3) ^ (1/3 : ℝ)
      ≤ (14/5 * (s^3 + w^3)^2) ^ (1/3 : ℝ) := Real.rpow_le_rpow hB hk (by norm_num)
    _ = (14/5 : ℝ) ^ (1/3 : ℝ) * (s^3 + w^3) ^ (2/3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hA]
        norm_num

lemma exps_p : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 3/4) * ∞⁻¹
    + ENNReal.ofReal (3/4) * (ENNReal.ofReal (3/2))⁻¹ := by
  rw [ENNReal.inv_top, mul_zero, zero_add, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  rw [show (3/4 : ℝ) * (3/2)⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

lemma exps_q : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 3/4) * 1⁻¹
    + ENNReal.ofReal (3/4) * 3⁻¹ := by
  rw [inv_one, mul_one, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 - 3/4 : ℝ) + 3/4 * 3⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

end OMA.P_mo_365696

open OMA.P_mo_365696

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365696.main) := by
  intro h
  have hx := h 2 2 T0 ∞ 1 (ENNReal.ofReal (3/2)) 3 2 2 (3/4) le_top le_rfl
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) exps_p exps_q
    (11/5) ((14/5 : ℝ) ^ (1/3 : ℝ)) (by norm_num) (by positivity) H0 H1 ![5, 13]
  have hc : (11/5 : ℝ) ^ (1 - 3/4 : ℝ) * ((14/5 : ℝ) ^ (1/3 : ℝ)) ^ (3/4 : ℝ)
      = (154/25 : ℝ) ^ (1/4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num), show (1 - 3/4 : ℝ) = 1/4 by norm_num,
      show (1/3 * (3/4) : ℝ) = 1/4 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [hc] at hx
  set c := (154/25 : ℝ) ^ (1/4 : ℝ) with hc_def
  have hc4 : c ^ 4 = 154/25 := by
    rw [hc_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hN := lp_two_sq (T0 ![5, 13])
  rw [T0_zero, T0_one] at hN
  have hM := lp_two_sq (![5, 13] : Fin 2 → ℝ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hN hM
  norm_num at hN hM
  have hN0 : 0 ≤ lpNorm 2 (T0 ![5, 13]) := norm_nonneg _
  have h4 := pow_le_pow_left₀ hN0 hx 4
  rw [mul_pow, hc4] at h4
  nlinarith [h4, hN, hM]
