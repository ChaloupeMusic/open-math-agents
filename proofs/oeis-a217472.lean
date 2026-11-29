import OMAStatements.S_oeis_a217472

open Polynomial Finset OMA.S_oeis_a217472

namespace A217472Proof

lemma lucas_pos : ∀ n, 0 < lucas n
  | 0 => by simp [lucas]
  | 1 => by simp [lucas]
  | n + 2 => by have := lucas_pos n; simp only [lucas]; omega

lemma lucas_rec (n : ℕ) : (lucas (n + 4) : ℤ) = 3 * lucas (n + 2) - lucas n := by
  have h1 : lucas (n + 4) = lucas (n + 3) + lucas (n + 2) := rfl
  have h2 : lucas (n + 3) = lucas (n + 2) + lucas (n + 1) := rfl
  have h3 : lucas (n + 2) = lucas (n + 1) + lucas n := rfl
  push_cast [h1, h2, h3]
  ring

/-- `H j` evaluated at `x * y` is `(x ^ (2j+1) - y ^ (2j+1)) / (x - y)` on the curve
`(x - y) ^ 2 = x * y - 1`. -/
noncomputable def H : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C 4 * X - 1
  | n + 2 => C 3 * (X * H (n + 1)) - H (n + 1) - X ^ 2 * H n

lemma H_eval (x y : ℤ) (h : (x - y) ^ 2 = x * y - 1) :
    ∀ j, x ^ (2 * j + 1) - y ^ (2 * j + 1) = (x - y) * (H j).eval (x * y)
  | 0 => by simp [H]
  | 1 => by simp [H]; linear_combination (x - y) * h
  | j + 2 => by
    have h1 := H_eval x y h j
    have h2 := H_eval x y h (j + 1)
    simp only [H, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination (x ^ (2 * j + 3) - y ^ (2 * j + 3)) * h + (3 * (x * y) - 1) * h2
      - (x * y) ^ 2 * h1

lemma H_eval_one : ∀ j, (H j).eval 1 = 2 * (j : ℤ) + 1
  | 0 => by simp [H]
  | 1 => by simp [H]
  | j + 2 => by
    have h1 := H_eval_one j
    have h2 := H_eval_one (j + 1)
    simp only [H, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at *
    rw [h1, h2]; push_cast; ring

lemma H_coeff : ∀ j, (∀ N, j < N → (H j).coeff N = 0) ∧ (H j).coeff j = lucas (2 * j + 1)
  | 0 => by
    refine ⟨fun N hN => ?_, by simp [H, lucas]⟩
    simp [H, coeff_one]; omega
  | 1 => by
    refine ⟨fun N hN => ?_, ?_⟩
    · simp [H, coeff_X, coeff_one]; omega
    · simp [H, coeff_X, coeff_one, lucas]
  | j + 2 => by
    obtain ⟨a1, b1⟩ := H_coeff j
    obtain ⟨a2, b2⟩ := H_coeff (j + 1)
    refine ⟨fun N hN => ?_, ?_⟩
    · obtain ⟨N, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      have e : ∀ p : ℤ[X], (X * p).coeff (N + 2) = p.coeff (N + 1) := fun p => coeff_X_mul p (N + 1)
      simp only [H, coeff_sub, coeff_C_mul, e, coeff_X_pow_mul]
      rw [a1 N (by omega), a2 (N + 1) (by omega), a2 (N + 2) (by omega)]
      ring
    · have e : ∀ p : ℤ[X], (X * p).coeff (j + 2) = p.coeff (j + 1) := fun p => coeff_X_mul p (j + 1)
      have e2 : ∀ p : ℤ[X], (X ^ 2 * p).coeff (j + 2) = p.coeff j := fun p => coeff_X_pow_mul p 2 j
      simp only [H, coeff_sub, coeff_C_mul, e, e2]
      rw [b1, b2, a2 (j + 2) (by omega), show 2 * (j + 2) + 1 = (2 * j + 1) + 4 by ring,
        lucas_rec, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring]
      simp

/-- `cp k = L(1) L(3) ⋯ L(2k-1)`. -/
def cp (k : ℕ) : ℤ := ∏ i ∈ range k, (lucas (2 * i + 1) : ℤ)

lemma cp_ne_zero (k : ℕ) : cp k ≠ 0 := by
  unfold cp
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact_mod_cast (lucas_pos _).ne'

lemma span : ∀ m (R : ℤ[X]), R.natDegree ≤ m → ∃ q : ℕ → ℤ,
    C (cp (m + 1)) * R = ∑ j ∈ range (m + 1), C (q j) * H j ∧ q m = cp m * R.coeff m
  | 0, R, hR => by
    refine ⟨fun _ => R.coeff 0, ?_, by simp [cp]⟩
    rw [eq_C_of_natDegree_le_zero hR]
    simp [cp, lucas, H]
  | m + 1, R, hR => by
    set r := R.coeff (m + 1)
    set R' := C (lucas (2 * (m + 1) + 1) : ℤ) * R - C r * H (m + 1) with hR'
    have hdeg : R'.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp only [hR', coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (m + 1) N with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR h), (H_coeff (m + 1)).1 N h]; ring
      · have : N = m + 1 := by omega
        subst this
        rw [(H_coeff (m + 1)).2]; ring
    obtain ⟨q, hq, -⟩ := span m R' hdeg
    refine ⟨fun j => if j = m + 1 then cp (m + 1) * r else q j, ?_, by simp [r]⟩
    have hs : ∑ j ∈ range (m + 1), C (if j = m + 1 then cp (m + 1) * r else q j) * H j =
        ∑ j ∈ range (m + 1), C (q j) * H j :=
      sum_congr rfl (fun j hj => by rw [if_neg (by simp at hj; omega)])
    rw [sum_range_succ]; dsimp only; rw [if_pos rfl, hs, ← hq]
    have : cp (m + 1 + 1) = cp (m + 1) * lucas (2 * (m + 1) + 1) := by
      simp [cp, prod_range_succ]
    rw [this, hR']
    simp only [C_mul]; ring

lemma cassini : ∀ n, (Nat.fib (n + 2) : ℤ) * Nat.fib n - Nat.fib (n + 1) ^ 2 = (-1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := cassini n
    have h1 : (Nat.fib (n + 1 + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [h1, show n + 1 + 1 = n + 2 by ring]
    linear_combination (-1) * ih - (Nat.fib (n + 2) : ℤ) * h2

noncomputable def E : ℕ → ℤ[X]
  | 0 => 0
  | k + 1 => X * E k + C (k : ℤ)

lemma E_eval (x : ℤ) : ∀ k, (x - 1) ^ 2 * (E k).eval x = x ^ k - 1 - k * (x - 1)
  | 0 => by simp [E]
  | k + 1 => by
    have ih := E_eval x k
    simp only [E, eval_add, eval_mul, eval_X, eval_C]
    push_cast
    linear_combination x * ih

lemma E_coeff : ∀ k d, (E k).coeff d = if d + 2 ≤ k then (k : ℤ) - 1 - d else 0
  | 0, d => by simp [E]
  | k + 1, 0 => by
    simp only [E, coeff_add, coeff_X_mul_zero, coeff_C_zero, zero_add]
    split_ifs with h
    · push_cast; ring
    · have : k = 0 := by omega
      subst this; simp
  | k + 1, d + 1 => by
    simp only [E, coeff_add, coeff_X_mul, coeff_C_succ, add_zero]
    rw [E_coeff k d]
    split_ifs with h1 h2 h2
    · push_cast; ring
    · omega
    · omega
    · rfl

theorem main_proof : ∀ m : ℕ, 1 ≤ m → ∃ P : Polynomial ℤ, P.natDegree = 2 * m - 1 ∧
    ∀ n : ℕ, ((∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1) : ℕ) : ℤ) *
        ∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1) =
      ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 * P.eval (Nat.fib (2 * n + 1) : ℤ) := by
  intro m hm
  have hmon : ((X - C (1 : ℤ)) ^ m).Monic := (monic_X_sub_C 1).pow m
  have hdegR : ((X - C (1 : ℤ)) ^ m).natDegree = m := by
    rw [natDegree_pow, natDegree_X_sub_C]; ring
  have hcoef : ((X - C (1 : ℤ)) ^ m).coeff m = 1 := by
    have := hmon.coeff_natDegree; rwa [hdegR] at this
  obtain ⟨q, hq, hqm⟩ := span m ((X - C 1) ^ m) hdegR.le
  have hev : ∀ p : ℤ, cp (m + 1) * (p - 1) ^ m = ∑ j ∈ range (m + 1), q j * (H j).eval p := by
    intro p
    have := congrArg (eval p) hq
    simpa [eval_finsetSum] using this
  have hsum1 : ∑ j ∈ range (m + 1), q j * (2 * (j : ℤ) + 1) = 0 := by
    have := hev 1
    simp only [H_eval_one, sub_self, zero_pow (by omega : m ≠ 0), mul_zero] at this
    exact this.symm
  have key : ∀ n, cp (m + 1) * ∑ k ∈ range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1) =
      ∑ j ∈ range (m + 1), q j * ((Nat.fib (2 * n + 1) : ℤ) ^ (2 * j + 1) - 1) := by
    intro n
    induction n with
    | zero => simp [zero_pow (by omega : 2 * m + 1 ≠ 0)]
    | succ n ih =>
      set x : ℤ := ((Nat.fib (2 * (n + 1) + 1) : ℕ) : ℤ)
      set y : ℤ := ((Nat.fib (2 * n + 1) : ℕ) : ℤ)
      set a : ℤ := ((Nat.fib (2 * (n + 1)) : ℕ) : ℤ)
      have hxy : x - y = a := by
        simp only [x, y, a]
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two,
          show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
        push_cast; ring
      have hp : x * y - 1 = a ^ 2 := by
        have hc := cassini (2 * n + 1)
        rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
          Even.neg_one_pow ⟨n + 1, by ring⟩] at hc
        linear_combination hc
      have hcurve : (x - y) ^ 2 = x * y - 1 := by rw [hxy, hp]
      have hdiff : ∑ j ∈ range (m + 1), q j * (x ^ (2 * j + 1) - 1) -
          ∑ j ∈ range (m + 1), q j * (y ^ (2 * j + 1) - 1) = cp (m + 1) * a ^ (2 * m + 1) := by
        rw [← sum_sub_distrib]
        have : ∀ j ∈ range (m + 1), q j * (x ^ (2 * j + 1) - 1) - q j * (y ^ (2 * j + 1) - 1) =
            (x - y) * (q j * (H j).eval (x * y)) := by
          intro j _
          rw [mul_left_comm, ← H_eval x y hcurve j]; ring
        rw [sum_congr rfl this, ← mul_sum, ← hev, hxy, hp]; ring
      rw [sum_range_succ, mul_add, ih]
      linear_combination -hdiff
  refine ⟨∑ j ∈ range (m + 1), C (q j) * E (2 * j + 1), ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro j hj
      rw [coeff_C_mul, E_coeff, if_neg (by simp at hj; omega)]; simp
    · rw [finsetSum_coeff, sum_eq_single m]
      · rw [coeff_C_mul, E_coeff, if_pos (by omega), hqm, hcoef]
        have : ((2 * m + 1 : ℕ) : ℤ) - 1 - ((2 * m - 1 : ℕ) : ℤ) = 1 := by omega
        rw [this, mul_one, mul_one]
        exact cp_ne_zero m
      · intro j hj hjm
        rw [coeff_C_mul, E_coeff, if_neg (by simp at hj; omega)]; simp
      · intro h; simp at h
  · intro n
    have hc : ((∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1) : ℕ) : ℤ) = cp (m + 1) := by
      simp [cp]
    rw [hc, key n, eval_finsetSum, mul_sum]
    set x : ℤ := ((Nat.fib (2 * n + 1) : ℕ) : ℤ)
    calc ∑ j ∈ range (m + 1), q j * (x ^ (2 * j + 1) - 1)
        = ∑ j ∈ range (m + 1), q j * (x ^ (2 * j + 1) - 1) -
            (x - 1) * ∑ j ∈ range (m + 1), q j * (2 * (j : ℤ) + 1) := by rw [hsum1]; ring
      _ = ∑ j ∈ range (m + 1), (x - 1) ^ 2 * eval x (C (q j) * E (2 * j + 1)) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [eval_mul, eval_C]
        have := E_eval x (2 * j + 1)
        push_cast at this
        linear_combination (-(q j)) * this

end A217472Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a217472.main := A217472Proof.main_proof
