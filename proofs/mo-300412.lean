import OMAStatements.S_mo_300412

open Polynomial OMA.S_mo_300412

private noncomputable abbrev f : ℤ_[2][X] := X ^ 2 - C 2

private lemma f_monic : f.Monic := monic_X_pow_sub_C _ (by norm_num)

private abbrev Aw := AdjoinRoot f

private noncomputable abbrev xw : Aw := AdjoinRoot.root f

private lemma xw_sq : xw ^ 2 = (2 : Aw) := by
  have h := AdjoinRoot.mk_self (f := f)
  simp only [f, map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
  linear_combination h

private noncomputable instance : Module.Free ℤ_[2] Aw :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' f_monic).basis

private lemma flat_Aw : Module.Flat ℤ_[2] Aw := inferInstance

private lemma unit_padic (t : ℤ_[2]) : IsUnit (1 + 2 * t) := by
  have h : -(2 * t) ∈ nonunits ℤ_[2] := by
    rw [PadicInt.mem_nonunits, norm_neg, norm_mul]
    have h2 : ‖(2 : ℤ_[2])‖ < 1 := by
      have := PadicInt.norm_p (p := 2)
      push_cast at this
      rw [this]; norm_num
    calc ‖(2 : ℤ_[2])‖ * ‖t‖ ≤ ‖(2 : ℤ_[2])‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one t) (norm_nonneg _)
      _ < 1 := by simpa using h2
  have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h
  simpa [sub_neg_eq_add] using this

private lemma reprw (a : Aw) : ∃ c d : ℤ_[2], a = algebraMap ℤ_[2] Aw c + algebraMap ℤ_[2] Aw d * xw := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  have hq : AdjoinRoot.mk f g = AdjoinRoot.mk f (g %ₘ f) := by
    rw [← AdjoinRoot.modByMonicHom_mk f_monic]
    exact (AdjoinRoot.mk_leftInverse f_monic _).symm
  have hdeg : (g %ₘ f).degree ≤ 1 := by
    have h1 := degree_modByMonic_lt g f_monic
    rw [degree_X_pow_sub_C (by norm_num)] at h1
    exact Order.le_of_lt_succ h1
  refine ⟨(g %ₘ f).coeff 0, (g %ₘ f).coeff 1, ?_⟩
  rw [hq, eq_X_add_C_of_degree_le_one hdeg]
  simp [AdjoinRoot.algebraMap_eq, add_comm]

private lemma unit_one_add (a : Aw) : IsUnit (1 + xw * a) := by
  obtain ⟨c, d, rfl⟩ := reprw a
  have hN : IsUnit (algebraMap ℤ_[2] Aw ((1 + 2 * d) ^ 2 - 2 * c ^ 2)) := by
    have : (1 + 2 * d) ^ 2 - 2 * c ^ 2 = 1 + 2 * (2 * d + 2 * d ^ 2 - c ^ 2) := by ring
    rw [this]
    exact (unit_padic _).map _
  have key : (1 + xw * (algebraMap ℤ_[2] Aw c + algebraMap ℤ_[2] Aw d * xw)) *
      (1 + 2 * algebraMap ℤ_[2] Aw d - algebraMap ℤ_[2] Aw c * xw) =
      algebraMap ℤ_[2] Aw ((1 + 2 * d) ^ 2 - 2 * c ^ 2) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    linear_combination (algebraMap ℤ_[2] Aw d *
      (1 + 2 * algebraMap ℤ_[2] Aw d - algebraMap ℤ_[2] Aw c * xw) -
      algebraMap ℤ_[2] Aw c ^ 2) * xw_sq
  rw [← key] at hN
  exact isUnit_of_mul_isUnit_left hN

private noncomputable abbrev Ib : Ideal (Aw ⧸ Ideal.span {((2 : ℕ) : Aw)}) :=
  Ideal.span {Ideal.Quotient.mk _ xw}

private noncomputable def phi : Aw →+* ZMod 2 :=
  AdjoinRoot.lift (PadicInt.toZMod (p := 2)) 0 (by
    simp [f]
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, map_natCast]
    decide)

private lemma phi_x : phi xw = 0 := by simp [phi]

private lemma phi_two : phi ((2 : ℕ) : Aw) = 0 := by
  rw [map_natCast]; decide

private lemma Ib_ne_top : Ib ≠ ⊤ := by
  intro h
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : Aw)}) xw) :=
    Ideal.span_singleton_eq_top.mp h
  let psi : Aw ⧸ Ideal.span {((2 : ℕ) : Aw)} →+* ZMod 2 :=
    Ideal.Quotient.lift _ phi (fun b hb => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [map_mul, phi_two, mul_zero])
  have := hu.map psi
  simp [psi, phi_x] at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300412.main) := by
  intro h
  obtain ⟨I, hI, hp⟩ := h 2 Aw Ib Ib_ne_top
  have hx : Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : Aw)}) xw ∈
      I.map (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : Aw)})) := by
    rw [hI]; exact Ideal.subset_span rfl
  obtain ⟨i, hiI, hi⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hi
  obtain ⟨a, ha⟩ := hi
  -- i = xw * (1 + xw * a)
  have hi' : i = xw * (1 + xw * a) := by
    have : i = xw + a * ((2 : ℕ) : Aw) := by rw [ha]; ring
    rw [this]; push_cast; linear_combination a * xw_sq.symm
  obtain ⟨u, hu⟩ := unit_one_add a
  have hxI : xw ∈ I := by
    have : xw = i * ↑u⁻¹ := by rw [hi', ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]; exact I.mul_mem_right _ hiI
  apply hp
  have : ((2 : ℕ) : Aw) = xw * xw := by push_cast; rw [← pow_two, xw_sq]
  rw [this]; exact I.mul_mem_left _ hxI
