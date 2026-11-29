import OMAStatements.S_mo_78067

open scoped ContDiff FourierTransform
open MeasureTheory Filter Topology

open OMA.S_mo_78067 Real

/-- `exp(-x²) ≤ exp(-x²/2)`; the weight `exp(-x²/2)` dominates all the functions below. -/
private lemma exp_le_half (x : ℝ) : rexp (-x ^ 2) ≤ rexp (-(1 / 2) * x ^ 2) :=
  Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])

private lemma sq_mul_exp_le (x : ℝ) : x ^ 2 * rexp (-x ^ 2) ≤ 2 * rexp (-(1 / 2) * x ^ 2) := by
  have h1 := Real.add_one_le_exp (x ^ 2 / 2)
  have h2 : rexp (-x ^ 2) = rexp (-(1 / 2) * x ^ 2) * rexp (-(1 / 2) * x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : rexp (x ^ 2 / 2) * rexp (-(1 / 2) * x ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hu := Real.exp_pos (-(1 / 2) * x ^ 2)
  have h4 : x ^ 2 * rexp (-(1 / 2) * x ^ 2) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hu.le]
  rw [h2]
  nlinarith

private lemma abs_mul_exp_le (x : ℝ) : |x| * rexp (-x ^ 2) ≤ 3 * rexp (-(1 / 2) * x ^ 2) := by
  have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  have h2 := sq_mul_exp_le x
  have h3 := exp_le_half x
  have h4 := Real.exp_pos (-x ^ 2)
  nlinarith [mul_le_mul_of_nonneg_right h1 h4.le]

section Bounds

variable (φ φ₁ φ₂ : ℝ → ℝ) (c : ℝ)

/-- The truncated Gaussian with scale `c`, and its first two derivatives. -/
private noncomputable def f0 (x : ℝ) : ℝ := φ (c * x) * rexp (-x ^ 2)

private noncomputable def f1 (x : ℝ) : ℝ :=
  c * φ₁ (c * x) * rexp (-x ^ 2) + φ (c * x) * (-2 * x * rexp (-x ^ 2))

private noncomputable def f2 (x : ℝ) : ℝ :=
  c ^ 2 * φ₂ (c * x) * rexp (-x ^ 2) + 2 * (c * φ₁ (c * x)) * (-2 * x * rexp (-x ^ 2)) +
    φ (c * x) * ((4 * x ^ 2 - 2) * rexp (-x ^ 2))

private lemma hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x => rexp (-x ^ 2)) (-2 * x * rexp (-x ^ 2)) x := by
  have h2 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).neg
    norm_num at this
    exact this
  have := h2.exp
  rw [show -2 * x * rexp (-x ^ 2) = rexp (-x ^ 2) * -(2 * x) by ring]
  exact this

private lemma hasDerivAt_gauss1 (x : ℝ) :
    HasDerivAt (fun x => -2 * x * rexp (-x ^ 2)) ((4 * x ^ 2 - 2) * rexp (-x ^ 2)) x := by
  have := ((hasDerivAt_id' x).const_mul (-2)).mul (hasDerivAt_gauss x)
  rw [show (4 * x ^ 2 - 2) * rexp (-x ^ 2) = -2 * 1 * rexp (-x ^ 2) + -2 * x * (-2 * x * rexp (-x ^ 2)) by ring]
  exact this

variable {φ φ₁ φ₂}

private lemma hasDerivAt_scale {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivAt (fun x => g (c * x)) (c * g' (c * x)) x := by
  have := (hg (c * x)).comp x ((hasDerivAt_id' x).const_mul c)
  rw [show c * g' (c * x) = g' (c * x) * (c * 1) by ring]
  exact this

private lemma hasDerivAt_f0 (h₀ : ∀ x, HasDerivAt φ (φ₁ x) x) (x : ℝ) :
    HasDerivAt (f0 φ c) (f1 φ φ₁ c x) x :=
  (hasDerivAt_scale c h₀ x).mul (hasDerivAt_gauss x)

private lemma hasDerivAt_f1 (h₀ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (h₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x) (x : ℝ) :
    HasDerivAt (f1 φ φ₁ c) (f2 φ φ₁ φ₂ c x) x := by
  have := (((hasDerivAt_scale c h₁ x).const_mul c).mul (hasDerivAt_gauss x)).add
    ((hasDerivAt_scale c h₀ x).mul (hasDerivAt_gauss1 x))
  have e1 : f1 φ φ₁ c = fun y =>
      c * φ₁ (c * y) * rexp (-y ^ 2) + φ (c * y) * (-2 * y * rexp (-y ^ 2)) := rfl
  rw [e1, show f2 φ φ₁ φ₂ c x = c * (c * φ₂ (c * x)) * rexp (-x ^ 2) +
      c * φ₁ (c * x) * (-2 * x * rexp (-x ^ 2)) + (c * φ₁ (c * x) * (-2 * x * rexp (-x ^ 2)) +
      φ (c * x) * ((4 * x ^ 2 - 2) * rexp (-x ^ 2))) by simp only [f2]; ring]
  exact this

variable {M₀ M₁ M₂ : ℝ}

private lemma abs_f0_le (b₀ : ∀ x, |φ x| ≤ M₀) (x : ℝ) :
    |f0 φ c x| ≤ M₀ * rexp (-(1 / 2) * x ^ 2) := by
  have he := Real.exp_pos (-x ^ 2)
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (b₀ 0)
  simp only [f0, abs_mul, abs_of_pos he]
  calc |φ (c * x)| * rexp (-x ^ 2) ≤ M₀ * rexp (-x ^ 2) := by gcongr; exact b₀ _
    _ ≤ M₀ * rexp (-(1 / 2) * x ^ 2) := mul_le_mul_of_nonneg_left (exp_le_half x) hM

private lemma abs_f1_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b₀ : ∀ x, |φ x| ≤ M₀)
    (b₁ : ∀ x, |φ₁ x| ≤ M₁) (x : ℝ) :
    |f1 φ φ₁ c x| ≤ (M₁ + 6 * M₀) * rexp (-(1 / 2) * x ^ 2) := by
  have he := Real.exp_pos (-x ^ 2)
  have hE := Real.exp_pos (-(1 / 2) * x ^ 2)
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (b₀ 0)
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (b₁ 0)
  have e1 := exp_le_half x
  have e2 := abs_mul_exp_le x
  have a0 := b₀ (c * x)
  have a1 := b₁ (c * x)
  have t1 : |c * φ₁ (c * x) * rexp (-x ^ 2)| ≤ M₁ * rexp (-(1 / 2) * x ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos he]
    have : c * |φ₁ (c * x)| ≤ M₁ := by nlinarith [abs_nonneg (φ₁ (c * x))]
    calc c * |φ₁ (c * x)| * rexp (-x ^ 2) ≤ M₁ * rexp (-x ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  have t2 : |φ (c * x) * (-2 * x * rexp (-x ^ 2))| ≤ 6 * M₀ * rexp (-(1 / 2) * x ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos he, show |(-2 : ℝ)| = 2 by norm_num]
    have := abs_nonneg x
    have := abs_nonneg (φ (c * x))
    calc |φ (c * x)| * (2 * |x| * rexp (-x ^ 2)) ≤ M₀ * (2 * (|x| * rexp (-x ^ 2))) := by
          rw [← mul_assoc 2]; gcongr
      _ ≤ M₀ * (2 * (3 * rexp (-(1 / 2) * x ^ 2))) := by gcongr
      _ = 6 * M₀ * rexp (-(1 / 2) * x ^ 2) := by ring
  calc |f1 φ φ₁ c x| ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

private lemma abs_f2_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (b₀ : ∀ x, |φ x| ≤ M₀)
    (b₁ : ∀ x, |φ₁ x| ≤ M₁) (b₂ : ∀ x, |φ₂ x| ≤ M₂) (x : ℝ) :
    |f2 φ φ₁ φ₂ c x| ≤ (M₂ + 12 * M₁ + 10 * M₀) * rexp (-(1 / 2) * x ^ 2) := by
  have he := Real.exp_pos (-x ^ 2)
  have hE := Real.exp_pos (-(1 / 2) * x ^ 2)
  have e1 := exp_le_half x
  have e2 := abs_mul_exp_le x
  have e3 := sq_mul_exp_le x
  have a0 := b₀ (c * x)
  have a1 := b₁ (c * x)
  have a2 := b₂ (c * x)
  have n0 := abs_nonneg (φ (c * x))
  have n1 := abs_nonneg (φ₁ (c * x))
  have n2 := abs_nonneg (φ₂ (c * x))
  have hx := abs_nonneg x
  have hM0 : 0 ≤ M₀ := n0.trans a0
  have t1 : |c ^ 2 * φ₂ (c * x) * rexp (-x ^ 2)| ≤ M₂ * rexp (-(1 / 2) * x ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2), abs_of_pos he]
    have : c ^ 2 * |φ₂ (c * x)| ≤ M₂ :=
      (mul_le_of_le_one_left n2 (by nlinarith)).trans a2
    calc c ^ 2 * |φ₂ (c * x)| * rexp (-x ^ 2) ≤ M₂ * rexp (-x ^ 2) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have t2 : |2 * (c * φ₁ (c * x)) * (-2 * x * rexp (-x ^ 2))| ≤
      12 * M₁ * rexp (-(1 / 2) * x ^ 2) := by
    have : |2 * (c * φ₁ (c * x)) * (-2 * x * rexp (-x ^ 2))| =
        4 * (c * |φ₁ (c * x)|) * (|x| * rexp (-x ^ 2)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos he]
      norm_num; ring
    rw [this]
    have : c * |φ₁ (c * x)| ≤ M₁ := by nlinarith
    calc 4 * (c * |φ₁ (c * x)|) * (|x| * rexp (-x ^ 2)) ≤ 4 * M₁ * (|x| * rexp (-x ^ 2)) := by
          gcongr
      _ ≤ 4 * M₁ * (3 * rexp (-(1 / 2) * x ^ 2)) := by
          gcongr; linarith
      _ = _ := by ring
  have t3 : |φ (c * x) * ((4 * x ^ 2 - 2) * rexp (-x ^ 2))| ≤
      10 * M₀ * rexp (-(1 / 2) * x ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos he]
    have h4 : |4 * x ^ 2 - 2| * rexp (-x ^ 2) ≤ 10 * rexp (-(1 / 2) * x ^ 2) := by
      calc |4 * x ^ 2 - 2| * rexp (-x ^ 2) ≤ (4 * x ^ 2 + 2) * rexp (-x ^ 2) := by
            gcongr; rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
        _ = 4 * (x ^ 2 * rexp (-x ^ 2)) + 2 * rexp (-x ^ 2) := by ring
        _ ≤ 4 * (2 * rexp (-(1 / 2) * x ^ 2)) + 2 * rexp (-(1 / 2) * x ^ 2) := by gcongr
        _ = _ := by ring
    calc |φ (c * x)| * (|4 * x ^ 2 - 2| * rexp (-x ^ 2))
        ≤ M₀ * (10 * rexp (-(1 / 2) * x ^ 2)) := by gcongr
      _ = _ := by ring
  calc |f2 φ φ₁ φ₂ c x| ≤ _ := abs_add_three _ _ _
    _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

end Bounds

section Fourier

variable {φ φ₁ φ₂ : ℝ → ℝ} {c M₀ M₁ M₂ : ℝ}

private lemma integrable_of_bound {h : ℝ → ℝ} (hc : Continuous h) {K : ℝ}
    (hb : ∀ x, |h x| ≤ K * rexp (-(1 / 2) * x ^ 2)) : Integrable (fun x => (h x : ℂ)) := by
  refine Integrable.ofReal ?_
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact hb x

private lemma integral_norm_le {h : ℝ → ℝ} {K : ℝ}
    (hb : ∀ x, |h x| ≤ K * rexp (-(1 / 2) * x ^ 2)) :
    ∫ x, ‖(h x : ℂ)‖ ≤ ∫ x, K * rexp (-(1 / 2) * x ^ 2) := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K)
    (Eventually.of_forall fun x => ?_)
  simpa [Complex.norm_real] using hb x

private lemma norm_fourier_le (h : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 h ξ‖ ≤ ∫ x, ‖h x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

private lemma fourier_bound (c₀ : Continuous φ) (c₁ : Continuous φ₁) (c₂ : Continuous φ₂)
    (h₀ : ∀ x, HasDerivAt φ (φ₁ x) x) (h₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x)
    (b₀ : ∀ x, |φ x| ≤ M₀) (b₁ : ∀ x, |φ₁ x| ≤ M₁) (b₂ : ∀ x, |φ₂ x| ≤ M₂)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ξ : ℝ) :
    ‖𝓕 (fun x => (f0 φ c x : ℂ)) ξ‖ ≤
      ((∫ x, M₀ * rexp (-(1 / 2) * x ^ 2)) +
        ∫ x, (M₂ + 12 * M₁ + 10 * M₀) * rexp (-(1 / 2) * x ^ 2)) / (1 + ξ ^ 2) := by
  set F : ℝ → ℂ := fun x => (f0 φ c x : ℂ) with hF
  have dF : deriv F = fun x => (f1 φ φ₁ c x : ℂ) :=
    funext fun x => ((hasDerivAt_f0 c h₀ x).ofReal_comp).deriv
  have ddF : deriv (deriv F) = fun x => (f2 φ φ₁ φ₂ c x : ℂ) := by
    rw [dF]; exact funext fun x => ((hasDerivAt_f1 c h₀ h₁ x).ofReal_comp).deriv
  have cf0 : Continuous (f0 φ c) := by unfold f0; fun_prop
  have cf1 : Continuous (f1 φ φ₁ c) := by unfold f1; fun_prop
  have cf2 : Continuous (f2 φ φ₁ φ₂ c) := by unfold f2; fun_prop
  have iF : Integrable F := integrable_of_bound cf0 (abs_f0_le c b₀)
  have iF1 : Integrable (deriv F) := by
    rw [dF]; exact integrable_of_bound cf1 (abs_f1_le c hc0 hc1 b₀ b₁)
  have iF2 : Integrable (deriv (deriv F)) := by
    rw [ddF]; exact integrable_of_bound cf2 (abs_f2_le c hc0 hc1 b₀ b₁ b₂)
  have dif : Differentiable ℝ F := fun x => ((hasDerivAt_f0 c h₀ x).ofReal_comp).differentiableAt
  have dif1 : Differentiable ℝ (deriv F) := by
    rw [dF]; exact fun x => ((hasDerivAt_f1 c h₀ h₁ x).ofReal_comp).differentiableAt
  have e1 := Real.fourier_deriv iF dif iF1
  have e2 := Real.fourier_deriv iF1 dif1 iF2
  have key : 𝓕 (deriv (deriv F)) ξ =
      (2 * π * Complex.I * ξ) * ((2 * π * Complex.I * ξ) * 𝓕 F ξ) := by
    rw [e2]; simp only [e1, smul_eq_mul]
  have A0 : ‖𝓕 F ξ‖ ≤ ∫ x, M₀ * rexp (-(1 / 2) * x ^ 2) :=
    (norm_fourier_le F ξ).trans (integral_norm_le (abs_f0_le c b₀))
  have A2 : ‖𝓕 (deriv (deriv F)) ξ‖ ≤
      ∫ x, (M₂ + 12 * M₁ + 10 * M₀) * rexp (-(1 / 2) * x ^ 2) := by
    refine (norm_fourier_le _ ξ).trans ?_
    rw [ddF]; exact integral_norm_le (abs_f2_le c hc0 hc1 b₀ b₁ b₂)
  have hn : ‖(2 * π * Complex.I * ξ) * ((2 * π * Complex.I * ξ) * 𝓕 F ξ)‖ =
      (2 * π * |ξ|) ^ 2 * ‖𝓕 F ξ‖ := by
    simp [Complex.norm_real, abs_of_pos pi_pos]; ring
  rw [key, hn] at A2
  have hξ : ξ ^ 2 ≤ (2 * π * |ξ|) ^ 2 := by
    have hpi : 1 ≤ (2 * π) ^ 2 := by nlinarith [pi_gt_three]
    rw [mul_pow, sq_abs]; exact le_mul_of_one_le_left (sq_nonneg ξ) hpi
  have := mul_le_mul_of_nonneg_right hξ (norm_nonneg (𝓕 F ξ))
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma scale_eq (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2) ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma tendsto_L1 (c₀ : Continuous φ) (h0 : φ 0 = 0) (b₀ : ∀ x, |φ x| ≤ M₀) :
    Tendsto (fun k : ℕ => ∫ x, ‖(f0 φ ((2 : ℝ) ^ (-(k : ℤ))) x : ℂ)‖) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    simp_rw [scale_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := tendsto_integral_of_dominated_convergence (fun x => M₀ * rexp (-(1 / 2) * x ^ 2))
    (F := fun (k : ℕ) x => ‖(f0 φ ((2 : ℝ) ^ (-(k : ℤ))) x : ℂ)‖) (f := fun _ => 0)
    (μ := volume) ?_ ?_ ?_ ?_
  · simpa using this
  · intro k; exact (by unfold f0; fun_prop : Continuous _).aestronglyMeasurable
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M₀
  · intro k
    exact Eventually.of_forall fun x => by simpa [Complex.norm_real] using abs_f0_le _ b₀ x
  · refine Eventually.of_forall fun x => ?_
    have hcont : Continuous fun c : ℝ => ‖((f0 φ c x : ℝ) : ℂ)‖ := by unfold f0; fun_prop
    have := (hcont.tendsto 0).comp hs
    simpa [Function.comp_def, f0, h0] using this

end Fourier

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_78067.main := by
  intro φ hφ hsupp htsupp _
  obtain ⟨hd0, hφ1⟩ := contDiff_infty_iff_deriv.1 hφ
  obtain ⟨hd1, hφ2⟩ := contDiff_infty_iff_deriv.1 hφ1
  have h₀ : ∀ x, HasDerivAt φ (deriv φ x) x := fun x => (hd0 x).hasDerivAt
  have h₁ : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x => (hd1 x).hasDerivAt
  have c₀ : Continuous φ := hφ.continuous
  have c₁ : Continuous (deriv φ) := hφ1.continuous
  have c₂ : Continuous (deriv (deriv φ)) := hφ2.continuous
  obtain ⟨M₀, b₀⟩ := c₀.bounded_above_of_compact_support hsupp
  obtain ⟨M₁, b₁⟩ := c₁.bounded_above_of_compact_support hsupp.deriv
  obtain ⟨M₂, b₂⟩ := c₂.bounded_above_of_compact_support hsupp.deriv.deriv
  simp only [Real.norm_eq_abs] at b₀ b₁ b₂
  have hzero : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => by have := htsupp h; norm_num at this
  set K := (∫ x, M₀ * rexp (-(1 / 2) * x ^ 2)) +
    ∫ x, (M₂ + 12 * M₁ + 10 * M₀) * rexp (-(1 / 2) * x ^ 2)
  set a : ℕ → ℝ := fun k => ∫ x, ‖truncGauss φ k x‖ with ha_def
  have ha : Tendsto a atTop (𝓝 0) := tendsto_L1 c₀ hzero b₀
  have hc : ∀ k : ℕ, 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) ∧ (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := fun k => by
    rw [scale_eq]; exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hb1 : ∀ k ξ, ‖𝓕 (truncGauss φ k) ξ‖ ≤ a k := fun k ξ => norm_fourier_le _ ξ
  have hb2 : ∀ k ξ, ‖𝓕 (truncGauss φ k) ξ‖ ≤ K / (1 + ξ ^ 2) := fun k ξ =>
    fourier_bound c₀ c₁ c₂ h₀ h₁ b₀ b₁ b₂ (hc k).1 (hc k).2 ξ
  set H : ℕ → ℝ → ℝ≥0∞ := fun k ξ =>
    min (ENNReal.ofReal (a k)) (ENNReal.ofReal (K / (1 + ξ ^ 2))) with hH_def
  have hH : Tendsto (fun k => ∫⁻ ξ, H k ξ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := volume)
      (fun ξ => ENNReal.ofReal (K / (1 + ξ ^ 2))) (F := H) (f := fun _ => 0) ?_ ?_ ?_ ?_
    · simpa using this
    · intro k; exact measurable_const.min (ENNReal.measurable_ofReal.comp (by fun_prop))
    · intro k; exact Eventually.of_forall fun ξ => min_le_right _ _
    · simp_rw [div_eq_mul_inv]
      exact ((integrable_inv_one_add_sq.const_mul K).lintegral_lt_top).ne
    · refine Eventually.of_forall fun ξ => ?_
      have h1 : Tendsto (fun k => ENNReal.ofReal (a k)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal ha
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) (fun k => min_le_left _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH
    (fun _ => zero_le) (fun k => ?_)
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_mono fun ξ => ?_
  rw [← ofReal_norm]
  exact le_min (ENNReal.ofReal_le_ofReal (hb1 k ξ)) (ENNReal.ofReal_le_ofReal (hb2 k ξ))
