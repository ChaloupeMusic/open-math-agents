import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1

-- Credit: @SulkBash
-- Reduce S modulo a prime p > 2 N; an AP in the image lifts to an AP in S since the gaps agree mod p and are small.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro k N p hk hp S hS hfree
  have : NeZero p := ⟨by omega⟩
  have hb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.1 (hS hx)
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), Finset.card_image_of_injOn fun x hx y hy h => ?_, ?_⟩
  · have := (hb x hx).2; have := (hb y hy).2
    simpa [ZMod.val_cast_of_lt (show x < p by omega), ZMod.val_cast_of_lt (show y < p by omega)] using congrArg ZMod.val h
  · rintro ⟨a, d, hd, hmem⟩
    choose! x hxS hxe using fun i hi => Finset.mem_image.1 (hmem i hi)
    have hstep : ∀ i, i + 1 < k → (x (i+1) : ℤ) - x i = x 1 - x 0 := by
      intro i hi
      have hz : (((x (i+1) : ℤ) - x i - (x 1 - x 0) : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hxe (i+1) hi, hxe i (by omega), hxe 1 (by omega), hxe 0 (by omega)]
        push_cast; ring
      have b1 := hb _ (hxS (i+1) hi); have b2 := hb _ (hxS i (by omega))
      have b3 := hb _ (hxS 1 (by omega)); have b4 := hb _ (hxS 0 (by omega))
      have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz) (by rw [abs_lt]; constructor <;> omega)
      linarith
    have hform : ∀ i, i < k → (x i : ℤ) = x 0 + i * (x 1 - x 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hstep i hi
        have := ih (by omega)
        push_cast; linarith
    have fin (y : ℕ → ℕ) (e : ℕ) (he : 0 < e) (hy : ∀ i < k, y i ∈ S) (hl : ∀ i < k, (y i : ℤ) = y 0 + i * e) : False :=
      hfree ⟨y 0, e, he, fun i hi => by convert hy i hi using 1; exact_mod_cast (hl i hi).symm⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, (x 1 : ℤ) - x 0 = δ := ⟨_, rfl⟩
    simp only [hδ] at hform
    rcases lt_trichotomy δ 0 with h | h | h
    · obtain ⟨e, rfl⟩ : ∃ e : ℕ, δ = -e := ⟨(-δ).toNat, by omega⟩
      refine fin (fun i => x (k-1-i)) e (by omega) (fun i hi => hxS _ (by omega)) fun i hi => ?_
      have h1 := hform (k-1-i) (by omega)
      have h2 := hform (k-1) (by omega)
      push_cast [Nat.cast_sub (show i ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega)] at h1 h2
      simp only [Nat.sub_zero]
      linear_combination h1 - h2
    · exact hd (by
        have e1 := hxe 1 (by omega)
        rw [show x 1 = x 0 by omega, hxe 0 (by omega)] at e1
        simpa using e1)
    · obtain ⟨e, rfl⟩ : ∃ e : ℕ, δ = e := ⟨δ.toNat, by omega⟩
      exact fin x e (by omega) hxS hform
