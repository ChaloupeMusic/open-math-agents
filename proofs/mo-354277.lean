import OMAStatements.S_mo_354277

open MvPolynomial OMA.S_mo_354277

private abbrev P := MvPolynomial (Fin 2) ℚ

private lemma pderiv_comm (f : P) : pderiv 1 (pderiv 0 f) = pderiv 0 (pderiv 1 f) := by
  have h : ⁅(pderiv 1 : Derivation ℚ P P), (pderiv 0 : Derivation ℚ P P)⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply]
    fin_cases k <;> simp [pderiv_X]
  have := congrArg (fun D : Derivation ℚ P P => D f) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.mp this

/-- The bracket `{f, g} = y (∂ₓ f ∂ᵧ g - ∂ᵧ f ∂ₓ g)`, so that `{x, y} = y`. -/
private noncomputable def brr (f g : P) : P :=
  X 1 * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)

private noncomputable def br : P →ₗ[ℚ] P →ₗ[ℚ] P :=
  LinearMap.mk₂ ℚ brr
    (fun a b c => by simp only [brr, map_add]; ring)
    (fun r a b => by simp only [brr, Algebra.smul_def, MvPolynomial.algebraMap_eq, pderiv_C_mul]; ring)
    (fun a b c => by simp only [brr, map_add]; ring)
    (fun r a b => by simp only [brr, Algebra.smul_def, MvPolynomial.algebraMap_eq, pderiv_C_mul]; ring)

private lemma br_apply (f g : P) : br f g = brr f g := rfl

private lemma poisson : IsPoissonBracket ℚ P br := by
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · simp only [br_apply, brr]; ring
  · simp only [br_apply, brr, map_sub, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), pderiv_comm]
    ring
  · simp only [br_apply, brr, pderiv_mul]; ring
  · simp only [br_apply, brr, pderiv_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_354277.main := by
  refine ⟨ℚ, inferInstance, inferInstance, 2, 1, br, fun _ => X 1, poisson, ?_, ?_, ?_⟩
  · intro a ha b
    have hspan : Ideal.span (Set.range fun _ : Fin 1 => (X 1 : P)) = Ideal.span {X 1} := by
      congr 1; ext p; simp
    rw [hspan, Ideal.mem_span_singleton] at ha ⊢
    obtain ⟨c, rfl⟩ := ha
    refine ⟨-(c * pderiv 0 b) - X 1 * pderiv 1 c * pderiv 0 b + X 1 * pderiv 0 c * pderiv 1 b, ?_⟩
    simp only [br_apply, brr, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  · refine ⟨fun i _ _ => if i = 0 then 1 else 0, ?_⟩
    intro i j
    fin_cases i <;> simp [br_apply, brr, pderiv_X]
  · intro Z hZ
    refine ⟨0, 0, 0, fun h0 => ?_⟩
    have := hZ 0 0
    simp [br_apply, brr, pderiv_X, h0] at this
