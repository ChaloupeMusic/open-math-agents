import OMAStatements.S_oeis_a260489
import Mathlib

section
open OMA.S_oeis_a260489 Classical

noncomputable def C (N : ℕ) : ℕ := Nat.count positiveTerm N

lemma C_succ (n : ℕ) : C (n + 1) = C n + if positiveTerm n then 1 else 0 := by
  unfold C; rw [Nat.count_succ]

lemma p_two (m : ℕ) : positiveTerm (2 * m) ↔ positiveTerm m := by
  constructor
  · rintro ⟨e, k, h⟩
    rcases e with _ | e
    · simp at h; omega
    · exact ⟨e, k, by rw [pow_succ] at h; linarith⟩
  · rintro ⟨e, k, h⟩
    exact ⟨e + 1, k, by rw [h, pow_succ]; ring⟩

lemma p_odd (m : ℕ) : positiveTerm (2 * m + 1) ↔ m % 3 = 0 := by
  constructor
  · rintro ⟨e, k, h⟩
    rcases e with _ | e
    · simp at h; omega
    · rw [pow_succ] at h
      have : 2 * m + 1 = 2 * (2 ^ e * (6 * k + 1)) := by rw [h]; ring
      omega
  · intro h
    exact ⟨0, m / 3, by simp; omega⟩

lemma C_even : ∀ M : ℕ, C (2 * M) = C M + (M + 2) / 3
  | 0 => by simp [C]
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, C_succ, C_succ, C_even M, C_succ]
    simp only [p_two, p_odd]
    split_ifs <;> omega

lemma C_small : C 3 = 2 ∧ C 4 = 2 ∧ C 5 = 3 := by
  simp [C, Nat.count_succ, show ¬ positiveTerm 3 from fun h => by simpa using (p_odd 1).1 h, show positiveTerm 1 from ⟨0, 0, rfl⟩, show positiveTerm 2 from ⟨1, 0, rfl⟩,
    show positiveTerm 4 from ⟨2, 0, rfl⟩, show ¬ positiveTerm 0 by rintro ⟨e, k, h⟩; simp at h]

lemma bound : ∀ N : ℕ, 3 ≤ N → N + 2 ≤ 3 * C N
  | N, hN => by
    rcases Nat.lt_or_ge N 6 with h | h
    · interval_cases N <;> simp [C_small]
    · have := bound (N / 2) (by omega)
      have := C_even (N / 2)
      have : C (2 * (N / 2)) ≤ C N := Nat.count_monotone _ (by omega)
      omega

lemma pow_grow : ∀ K : ℕ, 2 ^ (K + 2) + K ≤ 3 * C (2 ^ (K + 2))
  | 0 => by simp [C_small]
  | K + 1 => by
    have := pow_grow K
    have : ¬ 3 ∣ 2 ^ (K + 2) := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
    rw [show 2 ^ (K + 1 + 2) = 2 * 2 ^ (K + 2) by ring, C_even]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a260489.main := by
  refine ⟨?_, fun B => ?_⟩
  · rintro (_ | j)
    · simp [a, term]
    · have := Nat.nth_lt_of_lt_count (show j < C (3 * j + 4) by have := bound (3 * j + 4) (by omega); omega)
      simp [a, term]
      omega
  · have := pow_grow (B + 1)
    generalize 2 ^ (B + 1 + 2) = N at this
    obtain ⟨j, hj⟩ : ∃ j, C N = j + 1 := ⟨C N - 1, by omega⟩
    have := Nat.nth_lt_of_lt_count (show j < C N by omega)
    exact ⟨j + 1, by simp [a, term]; omega⟩
end
