import OMAStatements.S_mo_218919

namespace OMA.P_mo_218919

open Matrix OMA.S_mo_218919 Topology

abbrev Mat (r : ℕ) : Type := Matrix (Fin r) (Fin r) ℂ
abbrev SL (r : ℕ) : Type := SpecialLinearGroup (Fin r) ℂ

variable {r : ℕ}

theorem coe_mul' (a b : SL r) : ((a * b : SL r) : Mat r) = (a : Mat r) * (b : Mat r) := rfl

theorem coe_one' : ((1 : SL r) : Mat r) = 1 := rfl

theorem det_coe' (g : SL r) : (g : Mat r).det = 1 := g.2

theorem exists_factor (S : Mat r) (hS : Sᵀ = S) : ∃ P : Mat r, Pᵀ * P = S := by
  classical
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hB : (Matrix.toBilin' S).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hS
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  let w := v.reindex (finCongr (Module.finrank_fin_fun ℂ))
  set B := Matrix.toBilin' S with hBdef
  have hw : ∀ i j, i ≠ j → B (w i) (w j) = 0 := by
    intro i j hij
    have hne : (finCongr (Module.finrank_fin_fun ℂ)).symm i ≠
        (finCongr (Module.finrank_fin_fun ℂ)).symm j :=
      fun h => hij ((finCongr _).symm.injective h)
    have h0 := hv hne
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact h0
  let e := Pi.basisFun ℂ (Fin r)
  have hD : LinearMap.BilinForm.toMatrix w B = diagonal (fun i => B (w i) (w i)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact hw i j h
  have hSD : (w.toMatrix e)ᵀ * diagonal (fun i => B (w i) (w i)) * w.toMatrix e = S := by
    rw [← hD, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix,
      LinearMap.BilinForm.toMatrix_basisFun, hBdef, LinearMap.BilinForm.toMatrix'_toBilin']
  choose c hc using fun i => IsAlgClosed.exists_eq_mul_self (B (w i) (w i))
  refine ⟨diagonal c * w.toMatrix e, ?_⟩
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal c),
    diagonal_mul_diagonal, ← Matrix.mul_assoc, ← hSD]
  congr 3
  funext i
  exact (hc i).symm

theorem exists_SL_factor (S : Mat r) (hS : Sᵀ = S) (hdet : S.det = 1) :
    ∃ g : SL r, (g : Mat r)ᵀ * g = S := by
  obtain ⟨P, hP⟩ := exists_factor S hS
  have hsq : P.det * P.det = 1 := by rw [← hdet, ← hP, det_mul, det_transpose]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact ⟨⟨P, h⟩, hP⟩
  · have hr : r ≠ 0 := by
      rintro rfl
      rw [Matrix.det_isEmpty] at h
      norm_num at h
    let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    let E : Mat r := diagonal (fun i => if i = i0 then -1 else 1)
    have hE : Eᵀ * E = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      split_ifs <;> norm_num
    have hEdet : E.det = -1 := by
      simp [E, det_diagonal, Finset.prod_ite_eq']
    refine ⟨⟨E * P, by rw [det_mul, hEdet, h]; norm_num⟩, ?_⟩
    change (E * P)ᵀ * (E * P) = S
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul, hP]

theorem mem_SO {k : SL r} : k ∈ SO r ↔ (k : Mat r)ᵀ * k = 1 := Iff.rfl

theorem coe_mul_inv (g : SL r) : (g : Mat r) * ((g⁻¹ : SL r) : Mat r) = 1 := by
  rw [← coe_mul', mul_inv_cancel, coe_one']

/-- The map `g ↦ gᵀ g`. -/
def phi (r : ℕ) (g : SL r) : SymDetOne r :=
  ⟨(g : Mat r)ᵀ * g, by rw [transpose_mul, transpose_transpose],
    by rw [det_mul, det_transpose, det_coe', one_mul]⟩

theorem phi_val (g : SL r) : (phi r g : Mat r) = (g : Mat r)ᵀ * g := rfl

theorem phi_surj : Function.Surjective (phi r) := by
  rintro ⟨S, hS, hdet⟩
  obtain ⟨g, hg⟩ := exists_SL_factor S hS hdet
  exact ⟨g, Subtype.ext hg⟩

theorem phi_eq_iff (g h : SL r) : phi r g = phi r h ↔ ∃ k : SO r, (k : SL r) * g = h := by
  constructor
  · intro hgh
    have hm : (g : Mat r)ᵀ * g = (h : Mat r)ᵀ * h := congrArg Subtype.val hgh
    refine ⟨⟨h * g⁻¹, ?_⟩, inv_mul_cancel_right h g⟩
    rw [mem_SO, coe_mul', transpose_mul]
    calc ((g⁻¹ : SL r) : Mat r)ᵀ * (h : Mat r)ᵀ * ((h : Mat r) * ((g⁻¹ : SL r) : Mat r))
        = ((g⁻¹ : SL r) : Mat r)ᵀ * ((h : Mat r)ᵀ * h) * ((g⁻¹ : SL r) : Mat r) := by
          simp only [Matrix.mul_assoc]
      _ = ((g⁻¹ : SL r) : Mat r)ᵀ * ((g : Mat r)ᵀ * g) * ((g⁻¹ : SL r) : Mat r) := by rw [hm]
      _ = ((g : Mat r) * ((g⁻¹ : SL r) : Mat r))ᵀ * ((g : Mat r) * ((g⁻¹ : SL r) : Mat r)) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [coe_mul_inv, transpose_one, Matrix.one_mul]
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    change (g : Mat r)ᵀ * g = ((k * g : SL r) : Mat r)ᵀ * ((k * g : SL r) : Mat r)
    symm
    rw [coe_mul', transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (k : Mat r)ᵀ, mem_SO.mp k.2, Matrix.one_mul]

theorem continuous_phi : Continuous (phi r) := by
  apply Continuous.subtype_mk
  fun_prop

/-- `SL_r(ℂ)` acts on symmetric matrices of determinant one by `g • S = g⁻ᵀ S g⁻¹`. -/
instance act : MulAction (SL r) (SymDetOne r) where
  smul g S := ⟨((g⁻¹ : SL r) : Mat r)ᵀ * S.1 * ((g⁻¹ : SL r) : Mat r),
    by rw [transpose_mul, transpose_mul, transpose_transpose, S.2.1, Matrix.mul_assoc],
    by rw [det_mul, det_mul, det_transpose, det_coe', S.2.2, one_mul, one_mul]⟩
  one_smul S := by
    apply Subtype.ext
    change ((1⁻¹ : SL r) : Mat r)ᵀ * S.1 * ((1⁻¹ : SL r) : Mat r) = S.1
    simp
  mul_smul g h S := by
    apply Subtype.ext
    change (((g * h)⁻¹ : SL r) : Mat r)ᵀ * S.1 * (((g * h)⁻¹ : SL r) : Mat r) =
      ((g⁻¹ : SL r) : Mat r)ᵀ * (((h⁻¹ : SL r) : Mat r)ᵀ * S.1 * ((h⁻¹ : SL r) : Mat r)) *
        ((g⁻¹ : SL r) : Mat r)
    rw [_root_.mul_inv_rev, coe_mul', transpose_mul]
    simp only [Matrix.mul_assoc]

theorem smul_val (g : SL r) (S : SymDetOne r) :
    ((g • S : SymDetOne r) : Mat r) =
      ((g⁻¹ : SL r) : Mat r)ᵀ * S.1 * ((g⁻¹ : SL r) : Mat r) := rfl

theorem smul_phi (g a : SL r) : g • phi r a = phi r (a * g⁻¹) := by
  apply Subtype.ext
  rw [smul_val, phi_val, phi_val, coe_mul', transpose_mul]
  simp only [Matrix.mul_assoc]

instance : MulAction.IsPretransitive (SL r) (SymDetOne r) := by
  refine ⟨fun S T => ?_⟩
  obtain ⟨a, rfl⟩ := phi_surj S
  obtain ⟨b, rfl⟩ := phi_surj T
  exact ⟨b⁻¹ * a, by rw [smul_phi, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩

instance : ContinuousSMul (SL r) (SymDetOne r) := by
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  fun_prop

instance : LocallyCompactSpace (Mat r) :=
  inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → ℂ))

instance : SecondCountableTopology (Mat r) :=
  inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))

instance : LocallyCompactSpace (SL r) :=
  SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

instance : SecondCountableTopology (SL r) :=
  SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

instance : SigmaCompactSpace (SL r) := sigmaCompactSpace_of_locallyCompact_secondCountable

theorem isClosed_symDetOne : IsClosed {S : Mat r | Sᵀ = S ∧ S.det = 1} :=
  (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by fun_prop) continuous_const)

instance : LocallyCompactSpace (SymDetOne r) :=
  isClosed_symDetOne.isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem isOpenMap_phi : IsOpenMap (phi r) := by
  have h1 : IsOpenMap (fun g : SL r => g • phi r 1) := isOpenMap_smul_of_sigmaCompact _
  have h2 : phi r = (fun g : SL r => g • phi r 1) ∘ (fun g : SL r => g⁻¹) := by
    funext g
    simp [smul_phi]
  rw [h2]
  exact h1.comp (Homeomorph.inv (SL r)).isOpenMap

theorem solution_aux (r : ℕ) : ∃ e : Orbits r ≃ₜ SymDetOne r,
    ∀ g : SpecialLinearGroup (Fin r) ℂ,
      (e (Quotient.mk _ g) : Matrix (Fin r) (Fin r) ℂ) = (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g := by
  let F : Orbits r → SymDetOne r := Quotient.lift (phi r) (by
    intro a b hab
    have hab' : a ∈ MulAction.orbit (SO r) b := hab
    rw [MulAction.mem_orbit_iff] at hab'
    exact ((phi_eq_iff b a).mpr hab').symm)
  have hF : ∀ g, F (Quotient.mk _ g) = phi r g := fun _ => rfl
  have hinj : Function.Injective F := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rename_i a b
    rw [hF, hF] at hxy
    apply Quotient.sound
    change a ∈ MulAction.orbit (SO r) b
    rw [MulAction.mem_orbit_iff]
    exact (phi_eq_iff b a).mp hxy.symm
  have hsurj : Function.Surjective F := by
    intro S
    obtain ⟨g, rfl⟩ := phi_surj S
    exact ⟨Quotient.mk _ g, rfl⟩
  have hcont : Continuous F := continuous_phi.quotient_lift _
  have hopen : IsOpenMap F := by
    intro U hU
    have : F '' U = phi r '' (Quotient.mk _ ⁻¹' U) := by
      rw [show phi r = F ∘ Quotient.mk (MulAction.orbitRel (SO r) (SL r)) from rfl,
        Set.image_comp, Set.image_preimage_eq U Quotient.mk_surjective]
    rw [this]
    exact isOpenMap_phi _ (hU.preimage continuous_quotient_mk')
  exact ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun g => rfl⟩

end OMA.P_mo_218919

theorem OMA.solution : type_of% @OMA.S_mo_218919.main := fun r => OMA.P_mo_218919.solution_aux r
