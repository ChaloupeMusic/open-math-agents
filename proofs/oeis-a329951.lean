import OMAStatements.S_oeis_a329951

open OMA.S_oeis_a329951

private theorem admissible (n p ℓ : ℕ) (hp : p.Prime)
    (hpnd : ¬ (p : ℤ) ∣ oddInput n) (hℓ : ℓ.Prime) :
    ∃ t : ℤ, ¬ (ℓ : ℤ) ∣ t * (2 * (p : ℤ) * t - oddInput n) := by
  by_contra! h
  have h1 := h 1
  simp only [one_mul, mul_one] at h1
  have h2 := h 2
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    simp only [Nat.cast_ofNat, oddInput] at h1
    omega
  · have hPrime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hnd2 : ¬ (ℓ : ℤ) ∣ 2 := by
      exact_mod_cast fun hd : ℓ ∣ 2 => hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd)
    have h3 := (hPrime.dvd_mul.mp h2).resolve_left hnd2
    have h4 : (ℓ : ℤ) ∣ 2 * (p : ℤ) := by
      rw [show 2 * (p : ℤ) = (2 * (p : ℤ) * 2 - oddInput n) - (2 * (p : ℤ) - oddInput n) by ring]
      exact dvd_sub h3 h1
    have h5 := (hPrime.dvd_mul.mp h4).resolve_left hnd2
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (by exact_mod_cast h5)
    exact hpnd (by simpa using dvd_sub h4 h1)

private theorem infinitePrimePairs (hDickson : DicksonConjecture)
    (n p : ℕ) (hp : p.Prime) (hpnd : ¬ (p : ℤ) ∣ oddInput n) :
    Set.Infinite {q : ℕ | q.Prime ∧
      (2 * (p : ℤ) * (q : ℤ) - oddInput n).toNat.Prime} := by
  refine (hDickson 2 ![1, 2 * (p : ℤ)] ![0, -oddInput n] (by decide) ?_ ?_).mono ?_
  · intro i
    fin_cases i
    · norm_num
    · have hpPos : (0 : ℤ) < p := by exact_mod_cast hp.pos
      simpa using mul_pos (by norm_num : (0 : ℤ) < 2) hpPos
  · intro ℓ hℓ
    simpa [Fin.prod_univ_two, sub_eq_add_neg] using admissible n p ℓ hp hpnd hℓ
  · intro q hq
    obtain ⟨_, hq⟩ := hq
    exact ⟨by simpa using hq 0, by simpa [sub_eq_add_neg] using hq 1⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a329951.main := by
  classical
  intro hDickson n hn
  refine ⟨infinitePrimePairs hDickson n, ?_⟩
  obtain ⟨p, hpLarge, hp⟩ := Nat.exists_infinite_primes (2 * n + 1)
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hpnd : ¬ (p : ℤ) ∣ oddInput n := by
    intro hd
    have hm : 0 < oddInput n := by unfold oddInput; omega
    have hle := Int.le_of_dvd hm hd
    unfold oddInput at hle
    omega
  obtain ⟨q, hq, hqLarge⟩ := (infinitePrimePairs hDickson n p hp hpnd).exists_gt 2
  obtain ⟨hqPrime, hkPrime⟩ := hq
  have hqOdd : Odd q := hqPrime.odd_of_ne_two (by omega)
  let z : ℤ := 2 * (p : ℤ) * (q : ℤ) - oddInput n
  change z.toNat.Prime at hkPrime
  have hz : 0 ≤ z := by
    by_contra! hneg
    have hzero := Int.toNat_of_nonpos hneg.le
    exact Nat.not_prime_zero (hzero ▸ hkPrime)
  have hex : ∃ k, IsCandidate n k := by
    refine ⟨z.toNat, hkPrime, p, q, hp, hpOdd, hqPrime, hqOdd, ?_⟩
    rw [Int.toNat_of_nonneg hz]
    dsimp [z]
    ring
  refine ⟨Nat.find hex, ?_⟩
  simp only [a, hn, if_true, dif_pos hex]
