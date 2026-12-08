import OMAStatements.S_oeis_a029576
import Mathlib

open OMA.S_oeis_a029576

theorem OMA.solution : type_of% @OMA.S_oeis_a029576.main := by
  have hS (k : ℕ) : S k = 9 ^ k * (k.factorial : ℚ) *
      (1 - ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j / (9 ^ j * (j.factorial : ℚ))) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [S, ih, Finset.sum_range_succ _ (k + 1), Nat.factorial_succ]
      push_cast
      field_simp
      ring
  have Spos (k : ℕ) : 1 ≤ S (k + 1) := by
    induction k with
    | zero => norm_num [S]
    | succ k ih =>
      rw [S]
      push_cast
      rcases neg_one_pow_eq_or ℚ (k + 1 + 1) with h | h <;> rw [h] <;>
        nlinarith [(Nat.cast_nonneg k : (0:ℚ) ≤ k)]
  constructor
  · intro n hn hm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : (m + 1) / 9 = m / 9 := by omega
    simp only [a, Nat.add_sub_cancel, h, Nat.factorial_succ]
    push_cast
    ring
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hpos := Spos j
    have hj := hS (j + 1)
    have hj2 := hS (j + 2)
    have hne : (1 - ∑ i ∈ Finset.range (j + 1 + 1), (-1 : ℚ) ^ i / (9 ^ i * (i.factorial : ℚ))) ≠ 0 := by
      intro h0
      rw [h0] at hj
      simp at hj
      linarith
    simp only [a, show 9 * (j + 2) / 9 = j + 2 by omega, show (9 * (j + 2) - 1) / 9 = j + 1 by omega,
      show j + 2 - 1 = j + 1 by omega]
    rw [hj2, hj, ← Nat.mul_factorial_pred (by omega : 9 * (j + 2) ≠ 0), Nat.factorial_succ (j + 1)]
    push_cast
    field_simp
    ring
