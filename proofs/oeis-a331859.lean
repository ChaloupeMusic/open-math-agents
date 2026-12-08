import OMAStatements.S_oeis_a331859

/-! A331859: every n with a(n) ≠ ⌊π√n⌋ is a record of a(n) = ⌈π / arctan √(1/n)⌉ - 1.
a is monotone, a(n) > π√n follows from arctan x < x, and a(n-1) < π√n from sin (arctan √(1/(n-1))) = 1/√n.
This version works directly with the statement's definition. It shortens the earlier proof, which was
adapted from the-omega-institute/trureturing (D5/S3/Constants/Billiards/CollidingBlocksRecords.lean,
Apache License 2.0). -/

open Real OMA.S_oeis_a331859 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331859.main := by
  intro n hn hne k hk hkn
  -- `t m = arctan √(1/m)` is positive and below `π/2`
  have tpos : ∀ m : ℕ, 1 ≤ m → 0 < arctan (√(1 / (m : ℝ))) := fun m hm =>
    arctan_pos.2 (Real.sqrt_pos.2 (one_div_pos.2 (Nat.cast_pos.2 hm)))
  -- monotonicity of `a`
  have mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → a i ≤ a j := by
    intro i j hi hij
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have ht : arctan (√(1 / (j : ℝ))) ≤ arctan (√(1 / (i : ℝ))) := by
      apply arctan_strictMono.monotone
      apply Real.sqrt_le_sqrt
      exact one_div_le_one_div_of_le (by linarith) hij'
    have : π / arctan (√(1 / (i : ℝ))) ≤ π / arctan (√(1 / (j : ℝ))) :=
      div_le_div_of_nonneg_left pi_pos.le (tpos j (le_trans hi hij)) ht
    unfold a
    have := Int.ceil_mono this
    omega
  -- lower bound: `⌊π √n⌋ ≤ a n`
  have sq : √(1 / (n : ℝ)) = 1 / √(n : ℝ) := by
    rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one]
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have tlt : arctan (√(1 / (n : ℝ))) < √(1 / (n : ℝ)) := by
    have h1 := tpos n hn
    have h2 := arctan_lt_pi_div_two (√(1 / (n : ℝ)))
    have := Real.lt_tan h1 h2
    rwa [tan_arctan] at this
  have fgt : π * √(n : ℝ) < π / arctan (√(1 / (n : ℝ))) := by
    rw [lt_div_iff₀ (tpos n hn)]
    rw [sq] at tlt ⊢
    exact (mul_lt_mul_of_pos_left tlt (mul_pos pi_pos hsqn)).trans_eq (by field_simp)
  have low : ⌊π * √(n : ℝ)⌋ ≤ a n := by
    unfold a
    have : ⌊π * √(n : ℝ)⌋ < ⌈π / arctan (√(1 / (n : ℝ)))⌉ := by
      rw [Int.lt_ceil]
      exact lt_of_le_of_lt (Int.floor_le _) fgt
    omega
  -- so `a n > π √n`
  have agt : π * √(n : ℝ) < (a n : ℝ) := by
    have h2 := Int.lt_floor_add_one (π * √(n : ℝ))
    have h3 : ((⌊π * √(n : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ (a n : ℝ) := by exact_mod_cast (by omega)
    push_cast at h3
    linarith
  -- key step: `a (n-1) < π √n` for `n ≥ 2`
  have n2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsin : sin (arctan (√(1 / (m : ℝ)))) = 1 / √((m + 1 : ℕ) : ℝ) := by
    rw [sin_arctan, Real.sq_sqrt (by positivity)]
    have e : (1 : ℝ) + 1 / (m : ℝ) = ((m + 1 : ℕ) : ℝ) / m := by
      push_cast; field_simp
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_one]
    have : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by positivity)
    have : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have tgt : 1 / √((m + 1 : ℕ) : ℝ) < arctan (√(1 / (m : ℝ))) := by
    rw [← hsin]; exact sin_lt (tpos m hm)
  have fm : π / arctan (√(1 / (m : ℝ))) < π * √((m + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (tpos m hm)]
    have hs : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    exact (by field_simp : π = π * √((m + 1 : ℕ) : ℝ) * (1 / √((m + 1 : ℕ) : ℝ))).trans_lt
      (mul_lt_mul_of_pos_left tgt (mul_pos pi_pos hs))
  have am : (a m : ℝ) < π / arctan (√(1 / (m : ℝ))) := by
    unfold a
    push_cast
    have := Int.ceil_lt_add_one (π / arctan (√(1 / (m : ℝ))))
    linarith
  have amn : a m < a (m + 1) := by
    have : (a m : ℝ) < (a (m + 1) : ℝ) := by linarith
    exact_mod_cast this
  exact lt_of_le_of_lt (mono k m hk (by omega)) amn
