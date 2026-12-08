import OMAStatements.S_oeis_a318509
import Mathlib

open OMA.S_oeis_a318509

theorem s_even (k : ℕ) (hk : 1 ≤ k) : stern (2 * k) = stern k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = j * 2 + 2 by ring, stern, if_pos (by omega)]
  congr 1
  omega

theorem s_odd (k : ℕ) (hk : 1 ≤ k) : stern (2 * k + 1) = stern k + stern (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, stern, if_neg (by omega)]
  congr 2 <;> omega

theorem stern_par (n : ℕ) : (stern n % 2 = 0 ↔ n % 3 = 0) ∧ (1 ≤ n → 0 < stern n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [stern]
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · have h1 := ih k (by omega)
        rw [s_even k (by omega)]
        omega
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        rw [s_odd k (by omega)]
        obtain ⟨h3, h4⟩ := h1
        obtain ⟨h5, h6⟩ := h2
        have := h4 (by omega)
        have := h6 (by omega)
        refine ⟨?_, fun _ => by omega⟩
        rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> omega

theorem stern_three : stern 3 = 2 := by
  rw [stern]; simp [stern]

theorem v2_list (L : List ℕ) (hL : ∀ p ∈ L, p.Prime) :
    padicValNat 2 (L.map stern).prod = L.count 3 ∧ 0 < (L.map stern).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hL p (by simp)
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hL q (by simp [hq]))
    have hsp : 0 < stern p := (stern_par p).2 hp.one_lt.le
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_, Nat.mul_pos hsp ih2⟩
    rw [padicValNat.mul hsp.ne' ih2.ne', ih1, List.count_cons]
    by_cases h3 : p = 3
    · subst h3
      rw [stern_three]
      simp
      ring
    · have hnd : ¬ 3 ∣ p := by
        intro hd
        exact h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd).symm
      have hodd := (stern_par p).1
      have : p % 3 ≠ 0 := by omega
      have : padicValNat 2 (stern p) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [this]
      simp [h3]

theorem OMA.solution : type_of% @OMA.S_oeis_a318509.main := by
  intro n hn
  unfold a
  rw [(v2_list n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)).1,
    Nat.primeFactorsList_count_eq, Nat.factorization_def n Nat.prime_three]
