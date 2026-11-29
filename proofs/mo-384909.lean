import OMAStatements.S_mo_384909

/-! Proof without eigenvalues: along the segment s M + (1 - s) 1 (0 ≤ s < 1) the determinant
is real (the Hamiltonian condition makes M similar to -Mᵀ) and never zero (a skew-Hermitian
matrix plus a positive multiple of 1 is invertible); it equals 1 at s = 0, so by the
intermediate value theorem det M cannot be negative. -/

open Matrix OMA.S_mo_384909

private lemma sp_rel {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hsp : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ) :
    Mᵀ * J (Fin n) ℂ = J (Fin n) ℂ * (-M) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at hsp
  exact hsp

private lemma det_neg_eq {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hsp : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ) (a b : ℂ) :
    det (-(a • M) + b • 1) = det (a • M + b • 1) := by
  have key : J (Fin n) ℂ * (-(a • M) + b • 1) = (a • M + b • 1)ᵀ * J (Fin n) ℂ := by
    rw [transpose_add, transpose_smul, transpose_smul, transpose_one, Matrix.add_mul,
      Matrix.smul_mul, sp_rel hsp]
    simp [Matrix.mul_add]
  have h := congrArg det key
  rw [det_mul, det_mul, det_transpose, mul_comm (det (a • M + b • 1))] at h
  exact (isUnit_det_J (Fin n) ℂ).mul_left_cancel h

private lemma star_det_eq {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hskew : Mᴴ = -M) (hsp : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ) (a b : ℝ) :
    star (det ((a : ℂ) • M + (b : ℂ) • 1)) = det ((a : ℂ) • M + (b : ℂ) • 1) := by
  rw [← det_conjTranspose, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, hskew, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    smul_neg, det_neg_eq hsp]

private lemma re_quad {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hskew : Mᴴ = -M) (v : Fin n ⊕ Fin n → ℂ) : (star v ⬝ᵥ (M *ᵥ v)).re = 0 := by
  have h : star (star v ⬝ᵥ (M *ᵥ v)) = -(star v ⬝ᵥ (M *ᵥ v)) := by
    conv_lhs => rw [star_dotProduct]
    rw [star_star, star_mulVec, ← dotProduct_mulVec, hskew, neg_mulVec, dotProduct_neg]
  have := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith

private lemma det_ne_zero {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hskew : Mᴴ = -M) (a b : ℝ) (hb : 0 < b) :
    det ((a : ℂ) • M + (b : ℂ) • 1) ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hNv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have h1 : star v ⬝ᵥ (((a : ℂ) • M + (b : ℂ) • 1) *ᵥ v) = 0 := by rw [hNv, dotProduct_zero]
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, re_quad hskew,
    mul_zero, zero_add, Complex.zero_re] at h2
  have h3 : (star v ⬝ᵥ v).re = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact h
  apply hv
  have h4 : (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
  rw [h4, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)] at h3
  funext i
  exact Complex.normSq_eq_zero.mp (h3 i (Finset.mem_univ i))

theorem OMA.solution : type_of% @OMA.S_mo_384909.main := by
  intro n M hskew hsp
  have him : ∀ s : ℝ, (det ((s : ℂ) • M + ((1 - s : ℝ) : ℂ) • 1)).im = 0 := fun s =>
    Complex.conj_eq_iff_im.mp (star_det_eq hskew hsp s (1 - s))
  have hM : (M.det).im = 0 := by simpa using him 1
  refine ⟨?_, hM⟩
  set φ : ℝ → ℝ := fun s => (det ((s : ℂ) • M + ((1 - s : ℝ) : ℂ) • 1)).re with hφ
  have hcont : Continuous φ := by
    rw [hφ]
    fun_prop
  have h0 : φ 0 = 1 := by simp [hφ]
  have h1 : φ 1 = M.det.re := by simp [hφ]
  by_contra hneg
  push Not at hneg
  obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) by constructor <;> linarith)
  have hc1 : c < 1 := by
    rcases eq_or_lt_of_le hc.2 with h | h
    · subst h; linarith
    · exact h
  apply det_ne_zero hskew c (1 - c) (by linarith)
  exact Complex.ext hφc (him c)
