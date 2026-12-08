import OMAReductions.R_oeis_a176268_R1
import Mathlib

namespace OMA.R_oeis_a176268_R1

/-- Below `B ^ 6`, squares have bases below `B ^ 3`, and higher powers have bases
below `B ^ 2` and exponents below `6 * B`. -/
private lemma card_higher_prime_powers (B : ℕ) (A : Finset ℕ)
    (hA : ∀ y ∈ A, y < B ^ 6 ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ y = p ^ k) :
    A.card ≤ 7 * B ^ 3 := by
  have hsubset : A ⊆ (Finset.range (B ^ 3)).image (· ^ 2) ∪
      (Finset.range (B ^ 2) ×ˢ Finset.range (6 * B)).image fun (p, k) => p ^ k := by
    intro y hy
    obtain ⟨hy, p, k, hp, hk, rfl⟩ := hA y hy
    by_cases htwo : k = 2
    · subst k
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_range.mpr (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by simpa [← pow_mul] using hy)), rfl⟩)
    · have hbase : p < B ^ 2 := lt_of_pow_lt_pow_left₀ 3 (by positivity)
        (by simpa [← pow_mul] using (Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k)).trans_lt hy)
      have hexponent : k < 6 * B := by
        have := (Nat.pow_le_pow_left hp.two_le k).trans_lt hy
        have := Nat.pow_lt_pow_left (@Nat.lt_two_pow_self B) (by decide : 6 ≠ 0)
        rw [← pow_mul, Nat.mul_comm] at this
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(p, k), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hbase, Finset.mem_range.mpr hexponent⟩, rfl⟩)
  calc
    A.card ≤ _ := Finset.card_le_card hsubset
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ B ^ 3 + B ^ 2 * (6 * B) := Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_range _)) (Finset.card_image_le.trans_eq (by simp))
    _ = 7 * B ^ 3 := by ring

end OMA.R_oeis_a176268_R1

theorem OMA.solution : OMA.R_oeis_a176268_R1.H2 := by
  intro C
  let d := 2 * (C + 1)
  let K := 7 * d ^ 3
  refine ⟨K ^ 2, ?_⟩
  intro t ht A hA
  let s := t.sqrt
  let B := d * s
  have hKs : K ≤ s := Nat.le_sqrt'.mpr ht
  have hK : 0 < K := by dsimp [K, d]; positivity
  have hs : 1 ≤ s := hK.trans_le hKs
  have ht_upper : t < (2 * s) ^ 2 :=
    Nat.sqrt_lt'.mp (show s < 2 * s by omega)
  have hC : C ≤ (C + 1) ^ 6 := calc
    C ≤ (C + 1) ^ 1 := by simp
    _ ≤ (C + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hscale : C * t ^ 3 < B ^ 6 := calc
    C * t ^ 3 ≤ (C + 1) ^ 6 * t ^ 3 := Nat.mul_le_mul_right _ hC
    _ < (C + 1) ^ 6 * ((2 * s) ^ 2) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ht_upper (by decide)) (by positivity)
    _ = B ^ 6 := by dsimp [B, d]; ring
  calc
    A.card ≤ 7 * B ^ 3 := OMA.R_oeis_a176268_R1.card_higher_prime_powers B A (by
      intro y hy
      obtain ⟨hy, hpower⟩ := hA y hy
      exact ⟨hy.trans_lt hscale, hpower⟩)
    _ = K * s ^ 3 := by dsimp [B, K]; ring
    _ ≤ s * s ^ 3 := Nat.mul_le_mul_right _ hKs
    _ = (s ^ 2) ^ 2 := by ring
    _ ≤ t ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' t) 2
