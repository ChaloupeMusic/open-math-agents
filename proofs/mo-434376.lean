import OMAStatements.S_mo_434376

open MvPowerSeries OMA.S_mo_434376

private noncomputable abbrev R2 : Type := MvPowerSeries (Fin 2) ℚ

/-- The derivation `u₁ ∂/∂u₁ - u₂ ∂/∂u₂` of the answer. -/
private noncomputable def δ0 : Derivation ℚ R2 R2 :=
  (X 0 : R2) • pderiv ℚ 0 - (X 1 : R2) • pderiv ℚ 1

private lemma coeff_X_mul_pderiv (i : Fin 2) (f : R2) (n : Fin 2 →₀ ℕ) :
    coeff n ((X i : R2) * pderiv ℚ i f) = (n i : ℚ) * coeff n f := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with hle
  · have hi : 1 ≤ n i := Finsupp.single_le_iff.mp hle
    rw [coeff_pderiv, tsub_add_cancel_of_le hle, one_mul, Finsupp.tsub_apply,
      Finsupp.single_eq_same, Nat.cast_sub hi]
    push_cast
    ring
  · have hi : n i = 0 := by
      by_contra hne
      exact hle (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne))
    simp [hi]

private lemma coeff_δ0 (f : R2) (n : Fin 2 →₀ ℕ) :
    coeff n (δ0 f) = ((n 0 : ℚ) - n 1) * coeff n f := by
  simp only [δ0, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, map_sub,
    coeff_X_mul_pderiv]
  ring

private lemma δ0_ne : δ0 ≠ 0 := by
  intro h0
  have h1 := congrArg (fun D : Derivation ℚ R2 R2 => coeff (Finsupp.single 0 1) (D (X 0))) h0
  simp only [coeff_δ0, Derivation.zero_apply, map_zero] at h1
  simp [coeff_X] at h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434376.main) := by
  intro H
  obtain ⟨g, h, hg, hh, hne⟩ := H ℚ δ0 δ0_ne
  apply hne
  ext n
  have e1 := coeff_δ0 g n
  have e2 := coeff_δ0 h n
  rw [hg] at e1
  rw [hh, map_zero] at e2
  rw [map_zero]
  by_cases hd : (n 0 : ℚ) - n 1 = 0
  · rw [e1, hd, zero_mul]
  · exact (mul_eq_zero.mp e2.symm).resolve_left hd
