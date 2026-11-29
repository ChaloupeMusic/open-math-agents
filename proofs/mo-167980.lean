import OMAStatements.S_mo_167980

namespace OMA.P_mo_167980

open MvPolynomial TrivSqZeroExt OMA.S_mo_167980

abbrev K := FractionRing (MvPolynomial ℕ ℚ)

noncomputable def x (i : ℕ) : K := algebraMap (MvPolynomial ℕ ℚ) K (X i)

lemma x_indep : AlgebraicIndependent ℚ x :=
  (MvPolynomial.algebraicIndependent_X ℕ ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial ℕ ℚ) K) (IsFractionRing.injective _ _)

lemma g_inj : Function.Injective (aeval (fun i => x (i + 1)) : MvPolynomial ℕ ℚ →ₐ[ℚ] K) :=
  algebraicIndependent_iff_injective_aeval.1 (x_indep.comp _ Nat.succ_injective)

noncomputable def α : K →ₐ[ℚ] K := IsFractionRing.liftAlgHom (K := K) g_inj

noncomputable abbrev E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (x '' Set.range Nat.succ)

lemma α_mem (c : K) : α c ∈ E := by
  have h : α.fieldRange = E := by
    refine IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq (K := K) g_inj ?_
    rw [← Algebra.adjoin_range_eq_range_aeval, ← Set.range_comp]
    rfl
  rw [← h]
  exact ⟨c, rfl⟩

lemma not_finite : ¬ Module.Finite E K := by
  intro h
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.of_finite E K
  have ht : Transcendental (Algebra.adjoin ℚ (x '' Set.range Nat.succ)) (x 0) :=
    x_indep.transcendental_adjoin (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff] at ht
  exact ht (Algebra.IsAlgebraic.isAlgebraic (x 0))

def V : Type := K

noncomputable instance : AddCommGroup V := inferInstanceAs (AddCommGroup K)
noncomputable instance : Module K V := inferInstanceAs (Module K K)
noncomputable instance : Module Kᵐᵒᵖ V :=
  Module.compHom V ((α : K →+* K).comp (RingEquiv.toOpposite K).symm.toRingHom)

def toK (v : V) : K := v
def ofK (v : K) : V := v

lemma smul_K (r : K) (v : V) : toK (r • v) = r * toK v := rfl
lemma smul_op (s : Kᵐᵒᵖ) (v : V) : toK (s • v) = α (MulOpposite.unop s) * toK v := rfl

instance : SMulCommClass K Kᵐᵒᵖ V :=
  ⟨fun r s v => by
    show r * (α (MulOpposite.unop s) * toK v) = α (MulOpposite.unop s) * (r * toK v)
    ring⟩

abbrev A := TrivSqZeroExt K V

lemma snd_mul' (a b : A) : toK (a * b).snd = a.fst * toK b.snd + α b.fst * toK a.snd := rfl

lemma ext' {a b : A} (h1 : a.fst = b.fst) (h2 : toK a.snd = toK b.snd) : a = b :=
  TrivSqZeroExt.ext h1 h2

lemma toK_zero : toK (0 : V) = 0 := rfl

def L0 : Submodule A A where
  carrier := {y | y.fst = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' c y hy := by simp_all [smul_eq_mul]

def R0 : Submodule Aᵐᵒᵖ A where
  carrier := {y | y.fst = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' c y hy := by simp_all [MulOpposite.smul_eq_mul_unop]

noncomputable def e : A := inr (ofK 1)

lemma e_fst : e.fst = 0 := rfl
lemma e_snd : toK e.snd = 1 := rfl

lemma e_ne : e ≠ 0 := by
  intro h
  have : toK e.snd = toK (0 : A).snd := by rw [h]
  exact one_ne_zero (show (1 : K) = 0 from this)

lemma span_e (y : A) : y ∈ Submodule.span A {e} ↔ y.fst = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    show a.fst * e.fst = 0
    rw [e_fst, mul_zero]
  · intro h
    refine ⟨inl (toK y.snd), ext' ?_ ?_⟩
    · show (inl (toK y.snd) : A).fst * e.fst = y.fst
      rw [e_fst, mul_zero, h]
    · show toK (inl (toK y.snd) * e).snd = toK y.snd
      rw [snd_mul', e_snd, e_fst, fst_inl, snd_inl, toK_zero]
      simp

lemma L0_eq_span : L0 = Submodule.span A {e} := by
  ext y
  rw [span_e]
  rfl

lemma L0_atom : IsAtom L0 := by
  refine ⟨fun h => e_ne ?_, fun L hL => ?_⟩
  · have : e ∈ L0 := e_fst
    rw [h] at this
    exact (Submodule.mem_bot A).1 this
  · by_contra hne
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hzf : z.fst = 0 := hL.le hz
    have hzs : toK z.snd ≠ 0 := fun h => hz0 (ext' (by simp [hzf]) (by rw [h]; rfl))
    apply hL.not_ge
    intro y hy
    have hy' : y.fst = 0 := hy
    have : y = inl (toK y.snd / toK z.snd) * z := by
      refine ext' ?_ ?_
      · simp [hy', hzf]
      · rw [snd_mul', hzf, fst_inl, snd_inl, toK_zero, map_zero, zero_mul, add_zero,
          div_mul_cancel₀ _ hzs]
    rw [this]
    exact L.smul_mem _ hz

lemma leftSocle_eq : leftSocle A = L0 := by
  apply le_antisymm
  · apply sSup_le
    rintro I (hI : IsAtom I) y hy
    by_contra hy0
    have hy0' : y.fst ≠ 0 := hy0
    have hsub : L0 ≤ I := by
      intro w hw
      have hw' : w.fst = 0 := hw
      have u_mem : inl (y.fst⁻¹) * y ∈ I := I.smul_mem (inl (y.fst⁻¹)) hy
      have : w = inr w.snd * (inl (y.fst⁻¹) * y) := by
        refine ext' ?_ ?_
        · simp [hw']
        · rw [snd_mul', fst_inr, zero_mul, zero_add, fst_mul, fst_inl, inv_mul_cancel₀ hy0',
            map_one, one_mul]
          rfl
      rw [this]
      exact I.smul_mem _ u_mem
    rcases hI.le_iff.1 hsub with h | h
    · exact L0_atom.1 h
    · apply hy0
      rw [h]
      exact hy
  · exact le_sSup L0_atom

lemma mul_mem_right (L : Submodule Aᵐᵒᵖ A) {y : A} (hy : y ∈ L) (a : A) : y * a ∈ L := by
  simpa using L.smul_mem (MulOpposite.op a) hy

lemma span_atom (y : A) (hy : y.fst = 0) (hy0 : y ≠ 0) :
    IsAtom (Submodule.span Aᵐᵒᵖ {y}) := by
  refine ⟨fun h => hy0 ?_, fun L hL => ?_⟩
  · have := Submodule.subset_span (R := Aᵐᵒᵖ) (Set.mem_singleton y)
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  · by_contra hne
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hL.le hz)
    rw [MulOpposite.smul_eq_mul_unop] at hz hz0
    have ha : (MulOpposite.unop a).fst ≠ 0 := by
      intro h
      apply hz0
      refine ext' ?_ ?_
      · simp [hy]
      · rw [snd_mul', hy, h, map_zero, zero_mul, zero_mul, add_zero]
        rfl
    apply hL.not_ge
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have : y = y * MulOpposite.unop a * inl ((MulOpposite.unop a).fst⁻¹) := by
      refine ext' ?_ ?_
      · simp [hy]
      · simp only [snd_mul', fst_mul, hy, fst_inl, snd_inl, toK_zero, zero_mul, mul_zero,
          zero_add]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [this]
    exact mul_mem_right L hz _

lemma rightSocle_eq : rightSocle A = R0 := by
  apply le_antisymm
  · apply sSup_le
    rintro I (hI : IsAtom I) y hy
    by_contra hy0
    have hy0' : y.fst ≠ 0 := hy0
    have hsub : R0 ≤ I := by
      intro w hw
      have hw' : w.fst = 0 := hw
      have u_mem : y * inl (y.fst⁻¹) ∈ I := by
        exact mul_mem_right I hy _
      have : w = y * inl (y.fst⁻¹) * inr w.snd := by
        refine ext' ?_ ?_
        · simp [hw']
        · rw [snd_mul', fst_inr, map_zero, zero_mul, add_zero, fst_mul, fst_inl,
            mul_inv_cancel₀ hy0', one_mul]
          rfl
      rw [this]
      exact mul_mem_right I u_mem _
    have hR0 : R0 ≠ ⊥ := by
      intro h
      have : e ∈ R0 := e_fst
      rw [h] at this
      exact e_ne ((Submodule.mem_bot _).1 this)
    rcases hI.le_iff.1 hsub with h | h
    · exact hR0 h
    · apply hy0
      rw [h]
      exact hy
  · intro y hy
    by_cases h0 : y = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · exact (le_sSup (span_atom y hy h0) : _ ≤ rightSocle A) (Submodule.subset_span rfl)

lemma not_fg (N : Submodule Aᵐᵒᵖ A) (hN : ∀ y, y ∈ N ↔ y.fst = 0) : ¬ N.FG := by
  rintro ⟨s, hs⟩
  let W : Submodule E K := Submodule.span E ((fun y : A => toK y.snd) '' s)
  have key : ∀ y ∈ N, y.fst = 0 ∧ toK y.snd ∈ W := by
    intro y hy
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      exact ⟨(hN y).1 (hs ▸ Submodule.subset_span hy'), Submodule.subset_span ⟨y, hy', rfl⟩⟩
    | zero => exact ⟨rfl, W.zero_mem⟩
    | add a b _ _ ha hb => exact ⟨by simp [ha.1, hb.1], W.add_mem ha.2 hb.2⟩
    | smul c a _ ha =>
      rw [MulOpposite.smul_eq_mul_unop]
      refine ⟨by simp [ha.1], ?_⟩
      rw [snd_mul', ha.1, zero_mul, zero_add]
      exact W.smul_mem (⟨α _, α_mem _⟩ : E) ha.2
  apply not_finite
  refine ⟨?_⟩
  have hW : W = ⊤ := eq_top_iff.2 fun v _ => (key (inr (ofK v)) ((hN _).2 rfl)).2
  rw [← hW]
  exact Submodule.fg_span (s.finite_toSet.image _)

end OMA.P_mo_167980

open OMA.P_mo_167980 in
theorem OMA.solution : type_of% @OMA.S_mo_167980.main := by
  refine ⟨⟨A, inferInstance, ?_, ?_⟩,
    ⟨A, inferInstance, ⟨Submodule.span A {e}, ⟨⟨e, rfl⟩⟩, ?_⟩, ?_⟩⟩
  · rw [leftSocle_eq, L0_eq_span]
    exact ⟨⟨e, rfl⟩⟩
  · rintro ⟨N, hN, hNs⟩
    refine not_fg N (fun y => ?_) hN
    rw [← SetLike.mem_coe, hNs, leftSocle_eq]
    rfl
  · ext y
    rw [rightSocle_eq, SetLike.mem_coe, span_e]
    rfl
  · rw [rightSocle_eq]
    exact not_fg R0 (fun y => Iff.rfl)
