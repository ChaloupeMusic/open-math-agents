import OMAStatements.S_mo_136717

open Complex OMA.S_mo_136717
open scoped Real

private lemma integral_exp_int (Ω L : ℝ) (M : ℕ) (hL : 0 < L) (hM : 2 * Ω * L = M) (m : ℤ) :
    ∫ f in (-Ω)..Ω, cexp (2 * π * I * ((L * m : ℝ) : ℂ) * f) =
      if m = 0 then ((2 * Ω : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
    ring
  · have hc : (2 * π * I * ((L * m : ℝ) : ℂ)) ≠ 0 := by
      have : (L * m : ℝ) ≠ 0 := mul_ne_zero hL.ne' (Int.cast_ne_zero.mpr hm)
      simp [Real.pi_ne_zero, I_ne_zero, hL.ne', hm]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨M * m, ?_⟩
    have : (M : ℂ) = 2 * Ω * L := by exact_mod_cast hM.symm
    push_cast
    rw [this]
    ring

private lemma norm_sq_sum (s : Finset ℤ) (L f : ℝ) :
    ((‖∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, cexp (2 * π * I * ((L * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) * f) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_mul, Complex.conj_ofReal, map_ofNat]
  ring

private lemma integral_norm_sq (s : Finset ℤ) (Ω L : ℝ) (M : ℕ) (hL : 0 < L) (hM : 2 * Ω * L = M) :
    ∫ f in (-Ω)..Ω, ‖∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f)‖ ^ 2 =
      2 * Ω * s.card := by
  have hint : ∀ m : ℤ, IntervalIntegrable
      (fun f : ℝ => cexp (2 * π * I * ((L * (m : ℝ) : ℝ) : ℂ) * f)) MeasureTheory.volume (-Ω) Ω :=
    fun m => (by fun_prop : Continuous _).intervalIntegrable _ _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm_sq_sum]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_finsetSum _ fun k _ => by fun_prop).intervalIntegrable _ _)]
  rw [Finset.sum_congr rfl fun j _ => intervalIntegral.integral_finsetSum fun k _ => hint (j - k)]
  simp only [integral_exp_int Ω L M hL hM, sub_eq_zero]
  simp [Finset.sum_ite_eq]
  ring

private lemma no_positive_constant (Ω δ A : ℝ) (hΩ : 0 < Ω) (hδ : 0 < δ) (hA : 0 < A)
    (h : ∀ t : ℤ → ℝ, Separated δ t → ∀ c : ℤ → ℂ, Summable (fun k => ‖c k‖) →
      A * ∑' k, ‖c k‖ ≤ ∫ f in (-Ω)..Ω, ‖∑' k, c k * cexp (2 * π * I * t k * f)‖) :
    False := by
  set M : ℕ := ⌈2 * Ω * δ⌉₊ with hMdef
  have hM1 : 2 * Ω * δ ≤ M := Nat.le_ceil _
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM1
  set L : ℝ := M / (2 * Ω) with hLdef
  have hL : 0 < L := by positivity
  have hLM : 2 * Ω * L = M := by rw [hLdef]; field_simp
  have hLδ : δ ≤ L := by rw [hLdef, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Ω ^ 2 / A ^ 2)
  set s : Finset ℤ := Finset.Ico 0 (n : ℤ) with hsdef
  have hs : (s.card : ℝ) = n := by simp [s]
  have hsep : Separated δ (fun k : ℤ => L * k) := by
    intro k l hkl
    rw [← mul_sub, abs_mul, abs_of_pos hL]
    have : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkl)
    nlinarith
  set c : ℤ → ℂ := fun k => if k ∈ s then 1 else 0 with hcdef
  have hsupp : ∀ k ∉ s, c k = 0 := fun k hk => if_neg hk
  have hcs : Summable (fun k => ‖c k‖) :=
    summable_of_ne_finset_zero (s := s) (by intro k hk; simp [hsupp k hk])
  have key := h (fun k => L * k) hsep c hcs
  have h1 : ∑' k, ‖c k‖ = n := by
    rw [tsum_eq_sum (s := s) (by intro k hk; simp [hsupp k hk]), ← hs]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [c, hk]
  have h2 : ∀ f : ℝ, ∑' k, c k * cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f) =
      ∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f) := by
    intro f
    rw [tsum_eq_sum (s := s) (by intro k hk; simp [hsupp k hk])]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [c, hk]
  simp only [h2, h1] at key
  have hS : Continuous fun f : ℝ => ∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f) :=
    continuous_finsetSum _ fun k _ => by fun_prop
  set a : ℝ := 2 * Ω / A with hadef
  have ha : 0 < a := by positivity
  have hle : ∫ f in (-Ω)..Ω, ‖∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f)‖ ≤
      ∫ f in (-Ω)..Ω,
        (‖∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f)‖ ^ 2 / (2 * a) + a / 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact hS.norm.intervalIntegrable _ _
    · exact ((hS.norm.pow 2).div_const _ |>.add continuous_const).intervalIntegrable _ _
    · intro f _
      have := sq_nonneg (‖∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f)‖ - a)
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
  have heq : ∫ f in (-Ω)..Ω,
        (‖∑ k ∈ s, cexp (2 * π * I * ((L * k : ℝ) : ℂ) * f)‖ ^ 2 / (2 * a) + a / 2) =
      A * n / 2 + 2 * Ω ^ 2 / A := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_div,
      integral_norm_sq s Ω L M hL hLM, hs]
    · simp only [intervalIntegral.integral_const, smul_eq_mul, hadef]
      field_simp
      ring
    · exact ((hS.norm.pow 2).div_const _).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have h3 : A * n / 2 ≤ 2 * Ω ^ 2 / A := by linarith
  rw [le_div_iff₀ hA] at h3
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_136717.main := by
  intro Ω hΩ δ hδ
  refine ⟨fun t _ c _ => ?_, fun A hA => ?_⟩
  · rw [zero_mul]
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  · by_contra hpos
    exact no_positive_constant Ω δ A hΩ hδ (lt_of_not_ge hpos) hA
