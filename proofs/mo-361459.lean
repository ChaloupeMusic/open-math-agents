import OMAStatements.S_mo_361459

open scoped TensorProduct

open Polynomial

namespace OMA.P361459

/-- The ring `ℚ[t², t³]`, the coordinate ring of the cuspidal cubic. -/
noncomputable def Aq : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ {X ^ 2, X ^ 3}

noncomputable def t2 : Aq :=
  ⟨X ^ 2, Algebra.subset_adjoin (by simp : X ^ 2 ∈ ({X ^ 2, X ^ 3} : Set ℚ[X]))⟩
noncomputable def t3 : Aq :=
  ⟨X ^ 3, Algebra.subset_adjoin (by simp : X ^ 3 ∈ ({X ^ 2, X ^ 3} : Set ℚ[X]))⟩

/-- Polynomials without linear term form a subalgebra containing `Aq`. -/
noncomputable def noLin : Subalgebra ℚ ℚ[X] where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    rw [coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [hp, hq]
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    simp [hp, hq]
  algebraMap_mem' := by
    intro r
    simp

lemma Aq_le : Aq ≤ noLin := by
  unfold Aq
  rw [Algebra.adjoin_le_iff]
  intro p hp
  rcases hp with rfl | rfl <;> simp [noLin, coeff_X_pow]

lemma X_notMem : (X : ℚ[X]) ∉ Aq := fun h => by
  have := Aq_le h
  simp [noLin] at this

instance : Algebra.FiniteType ℚ Aq := by
  rw [← Subalgebra.fg_iff_finiteType]
  exact ⟨{X ^ 2, X ^ 3}, by simp [Aq]⟩

lemma isIntegral_X : IsIntegral Aq (X : ℚ[X]) := by
  refine ⟨X ^ 2 - C t2, monic_X_pow_sub_C _ (by norm_num), ?_⟩
  simp [t2]

instance : Algebra.IsIntegral Aq ℚ[X] := by
  constructor
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    refine IsIntegral.mul ?_ (isIntegral_X.pow n)
    exact isIntegral_algebraMap (x := (⟨C c, Subalgebra.algebraMap_mem Aq c⟩ : Aq))

lemma not_isField : ¬ IsField Aq := by
  intro h
  have ht : t2 ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp [t2] at this
  obtain ⟨b, hb⟩ := h.mul_inv_cancel ht
  have := congrArg Subtype.val hb
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, t2] at this
  have hu : IsUnit ((X : ℚ[X]) ^ 2) := isUnit_iff_exists_inv.mpr ⟨_, this⟩
  rw [Polynomial.isUnit_iff_degree_eq_zero] at hu
  simp at hu

instance : Ring.KrullDimLE 1 Aq := by
  refine Ring.KrullDimLE.mk₁' fun I hI hprime => ?_
  obtain ⟨Q, -, hQ, hQI⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := ℚ[X]) I ⊥
    (by
      intro x hx
      simp only [Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := Subtype.ext hx
      simp [this])
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply hI
    rw [← hQI]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  have : Q.IsMaximal := hQ.isMaximal hQ0
  rw [← hQI]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

lemma dim_Aq : ringKrullDim Aq = 1 := by
  apply eq_of_le_of_not_lt ?_ fun h' => not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim Aq ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

end OMA.P361459

namespace OMA.Q361459

open TrivSqZeroExt

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N]
  [IsCentralScalar R N]

instance [Module.Finite R N] : Module.Finite R (TrivSqZeroExt R N) :=
  inferInstanceAs (Module.Finite R (R × N))

lemma comap_surj :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (TrivSqZeroExt R N))) := by
  intro p
  refine ⟨PrimeSpectrum.comap (fstHom R R N).toRingHom p, ?_⟩
  ext x
  simp [algebraMap_eq_inl]

lemma genRed [IsDomain R] (s : R) (hs0 : s ≠ 0) (hs : ∀ n : N, s • n = 0)
    (P : Ideal (TrivSqZeroExt R N)) [P.IsPrime] (hP : P ∈ minimalPrimes (TrivSqZeroExt R N)) :
    IsReduced (Localization.AtPrime P) := by
  set Q := RingHom.ker (fstHom R R N).toRingHom
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have hQP : Q ≤ P := by
    intro x hx
    have hx' : x.fst = 0 := hx
    have : x * x = 0 := by
      ext <;> simp [hx']
    exact (‹P.IsPrime›.mem_or_mem (this ▸ P.zero_mem)).elim id id
  have hPQ : P ≤ Q := hP.2 ⟨hQ, bot_le⟩ hQP
  have hsP : (inl s : TrivSqZeroExt R N) ∉ P := fun h => hs0 (by simpa [Q] using hPQ h)
  refine ⟨fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := hz
  induction z using Localization.induction_on with
  | H p =>
    obtain ⟨x, u⟩ := p
    rw [Localization.mk_pow, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hn
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
    obtain ⟨c, hc⟩ := hn
    have hc' := congrArg TrivSqZeroExt.fst hc
    simp only [fst_mul, fst_pow, fst_zero] at hc'
    have hcQ : (c : TrivSqZeroExt R N).fst ≠ 0 := fun h0 => c.2 (hQP h0)
    have hx : x.fst = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc').resolve_left hcQ)
    refine ⟨⟨inl s, hsP⟩, ?_⟩
    ext <;> simp [hx, hs]

lemma key {B : Type} [CommRing B] [Algebra R B] (n : N) (a c : R) (b : B)
    (hc : c • n = 0) (hb : algebraMap R B a = c • b) :
    algebraMap (TrivSqZeroExt R N) (TrivSqZeroExt R N ⊗[R] B) (inr (a • n)) = 0 := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    inr_smul, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, hb,
    ← TensorProduct.smul_tmul, ← inr_smul, hc, inr_zero, TensorProduct.zero_tmul]

end OMA.Q361459

namespace OMA.P361459

open OMA.Q361459 TrivSqZeroExt

lemma t2_ne : t2 ≠ 0 := by
  intro h0
  have := congrArg Subtype.val h0
  simp [t2] at this

lemma t3_ne : t3 ≠ 0 := by
  intro h0
  have := congrArg Subtype.val h0
  simp [t3] at this

lemma t3_sq : t3 * t3 = t2 * t2 * t2 := Subtype.ext (by simp [t2, t3]; ring)

lemma t2K : algebraMap Aq (FractionRing Aq) t2 ≠ 0 := by
  intro h
  exact t2_ne ((IsFractionRing.injective Aq (FractionRing Aq)) (h.trans (map_zero _).symm))

lemma t3K : algebraMap Aq (FractionRing Aq) t3 * algebraMap Aq (FractionRing Aq) t3 =
    algebraMap Aq (FractionRing Aq) t2 * algebraMap Aq (FractionRing Aq) t2 *
      algebraMap Aq (FractionRing Aq) t2 := by
  rw [← map_mul, ← map_mul, ← map_mul, t3_sq]

/-- The element `t = t³ / t²` of the normalization. -/
noncomputable def tau : integralClosure Aq (FractionRing Aq) :=
  ⟨algebraMap Aq (FractionRing Aq) t3 / algebraMap Aq (FractionRing Aq) t2, by
    refine ⟨X ^ 2 - C t2, monic_X_pow_sub_C _ (by norm_num), ?_⟩
    have h2 := t2K
    have h3 := t3K
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    field_simp
    linear_combination h3⟩

set_option synthInstance.maxHeartbeats 400000 in
lemma hb : algebraMap Aq (integralClosure Aq (FractionRing Aq)) (t2 * t2) =
    (t3 • tau : integralClosure Aq (FractionRing Aq)) := by
  apply Subtype.ext
  have h2 := t2K
  have h3 := t3K
  rw [Algebra.smul_def]
  change algebraMap Aq (FractionRing Aq) (t2 * t2) =
    algebraMap Aq (FractionRing Aq) t3 *
      (algebraMap Aq (FractionRing Aq) t3 / algebraMap Aq (FractionRing Aq) t2)
  rw [map_mul]
  field_simp
  linear_combination -h3

set_option synthInstance.maxHeartbeats 400000 in
lemma hs : ∀ n : Aq ⧸ Ideal.span {t3}, (t3 • n : Aq ⧸ Ideal.span {t3}) = 0 := by
  intro n
  induction n using Submodule.Quotient.induction_on with | H a => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

set_option synthInstance.maxHeartbeats 400000 in
lemma ne_zero : ((t2 * t2) • (1 : Aq ⧸ Ideal.span {t3}) : Aq ⧸ Ideal.span {t3}) ≠ 0 := by
  change Submodule.Quotient.mk ((t2 * t2) • (1 : Aq)) ≠ 0
  rw [Ne, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one, Ideal.mem_span_singleton']
  rintro ⟨a, ha⟩
  have h1 := congrArg Subtype.val ha
  simp only [MulMemClass.coe_mul, t2, t3] at h1
  have h2 : (a : ℚ[X]) = X := by
    apply mul_right_cancel₀ (pow_ne_zero 3 (X_ne_zero : (X : ℚ[X]) ≠ 0))
    rw [h1]
    ring
  exact X_notMem (h2 ▸ a.2)

end OMA.P361459

set_option synthInstance.maxHeartbeats 400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361459.main) := by
  intro h
  have hinj := h ℚ OMA.P361459.Aq
    (TrivSqZeroExt OMA.P361459.Aq (OMA.P361459.Aq ⧸ Ideal.span {OMA.P361459.t3}))
    OMA.P361459.dim_Aq OMA.Q361459.comap_surj
    (fun P _ hP => OMA.Q361459.genRed _ OMA.P361459.t3_ne OMA.P361459.hs P hP)
  have h0 := OMA.Q361459.key (B := integralClosure OMA.P361459.Aq (FractionRing OMA.P361459.Aq))
    (1 : OMA.P361459.Aq ⧸ Ideal.span {OMA.P361459.t3}) _ _ _ (OMA.P361459.hs 1) OMA.P361459.hb
  have := congrArg TrivSqZeroExt.snd (hinj (h0.trans (map_zero _).symm))
  rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
  exact OMA.P361459.ne_zero this
