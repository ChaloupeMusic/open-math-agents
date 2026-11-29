import OMAStatements.S_mo_337742

open TensorProduct

namespace OMA.P_mo_337742

variable {F K L V : Type*} [Field F] [Field K] [Algebra F K]
  [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V] [LieRingModule L V]
  [LieModule F L V]

/-- Descend from `K ⊗ V` to `V` along an `F`-linear form `φ : K → F`. -/
noncomputable def descend (φ : K →ₗ[F] F) : K ⊗[F] V →ₗ[F] V :=
  (TensorProduct.lid F V).toLinearMap ∘ₗ LinearMap.rTensor V φ

lemma descend_tmul (φ : K →ₗ[F] F) (a : K) (v : V) : descend φ (a ⊗ₜ[F] v) = φ a • v := by
  simp [descend]

lemma descend_lie (φ : K →ₗ[F] F) (x : L) (z : K ⊗[F] V) :
    descend φ ⁅(1 : K) ⊗ₜ[F] x, z⁆ = ⁅x, descend φ z⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, descend_tmul, descend_tmul, lie_smul]
  | add y z hy hz => rw [lie_add, map_add, hy, hz, map_add, lie_add]

lemma descend_mem (φ : K →ₗ[F] F) (N : LieSubmodule F L V) {z : K ⊗[F] V}
    (hz : z ∈ N.baseChange K) : descend φ z ∈ N := by
  rw [LieSubmodule.mem_baseChange_iff] at hz
  suffices ∀ c : K, descend φ (c • z) ∈ N by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m, hm, rfl⟩ := hw
    intro c
    simp only [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      descend_tmul]
    exact N.smul_mem _ hm
  | zero => intro c; simp
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact N.add_mem (hx c) (hy c)
  | smul d x _ hx => intro c; rw [smul_smul]; exact hx (c * d)

theorem complemented (h : ComplementedLattice (LieSubmodule K (K ⊗[F] L) (K ⊗[F] V))) :
    ComplementedLattice (LieSubmodule F L V) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨fun N => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_isCompl (N.baseChange K)
  have hC' : IsCompl (N.baseChange K : Submodule K (K ⊗[F] V)) C :=
    LieSubmodule.isCompl_toSubmodule.mpr hC
  set P := (N.baseChange K : Submodule K (K ⊗[F] V)).projection C hC' with hP
  have hPlie : ∀ (y : K ⊗[F] L) (w : K ⊗[F] V), P ⁅y, w⁆ = ⁅y, P w⁆ := by
    intro y w
    have h1 : P w ∈ N.baseChange K := Submodule.projection_apply_mem hC' w
    have h2 : w - P w ∈ (C : Submodule K (K ⊗[F] V)) := by
      rw [← Submodule.projection_apply_eq_zero_iff hC', map_sub,
        Submodule.projection_apply_of_mem_left hC' h1, sub_self]
    have : ⁅y, w⁆ = ⁅y, P w⁆ + ⁅y, w - P w⁆ := by rw [lie_sub, add_sub_cancel]
    rw [this, map_add, Submodule.projection_apply_of_mem_left hC' ((N.baseChange K).lie_mem h1),
      Submodule.projection_apply_of_mem_right hC' (C.lie_mem h2), add_zero]
  let q : V →ₗ[F] V := descend φ ∘ₗ (P.restrictScalars F) ∘ₗ TensorProduct.mk F K V 1
  have hq : ∀ v, q v = descend φ (P ((1 : K) ⊗ₜ[F] v)) := fun v => rfl
  have hqN : ∀ v, q v ∈ N := fun v =>
    descend_mem φ N (Submodule.projection_apply_mem hC' _)
  have hqid : ∀ v ∈ N, q v = v := by
    intro v hv
    rw [hq, Submodule.projection_apply_of_mem_left hC'
      (LieSubmodule.tmul_mem_baseChange_of_mem 1 hv), descend_tmul, hφ, one_smul]
  have hqlie : ∀ (x : L) (v : V), q ⁅x, v⁆ = ⁅x, q v⁆ := by
    intro x v
    rw [hq, hq, ← descend_lie, ← hPlie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  let D : LieSubmodule F L V :=
    { LinearMap.ker q with
      lie_mem := by
        intro x v hv
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, LinearMap.mem_ker] at hv ⊢
        rw [hqlie, hv, lie_zero] }
  have hD : ∀ v, v ∈ D ↔ q v = 0 := fun v => Iff.rfl
  refine ⟨D, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro v hv
    rw [LieSubmodule.mem_inf, hD] at hv
    rw [LieSubmodule.mem_bot, ← hqid v hv.1, hv.2]
  · rw [codisjoint_iff_le_sup]
    intro v _
    refine (LieSubmodule.mem_sup _ _ _).mpr ⟨q v, hqN v, v - q v, ?_, by abel⟩
    rw [hD, map_sub, hqid _ (hqN v), sub_self]

end OMA.P_mo_337742

theorem OMA.solution : type_of% @OMA.S_mo_337742.main := by
  intro F K L V _ _ _ _ _ _ _ _ _ _ h
  exact OMA.P_mo_337742.complemented h
