import OMAStatements.S_oeis_a214981

/-!
Declared port, not solved by the submitter. Proof by Deep Bhattacharjee and Ushashi Bhattacharya,
'The number of terms in greedy Fibonacci-Lucas representations: paper, Lean 4 formalization and
verification code', Zenodo, 2026-10-15, doi:10.5281/zenodo.23385265, MIT License
(Copyright (c) 2026 Deep Bhattacharjee; the MIT notice applies to the ported code).
Changes: renamed namespace FibLucas to A214981Port; kept only FibLucas/Defs.lean, Greedy.lean,
Asymptotic.lean and Limit.lean, inlined in that order (Records, LogFormula, Kurkov and the unused
definitions a049651, a003714, compress, a048679, a035263, a329320 are omitted); `open` lines moved
outside the namespace blocks; bridge lemmas to the Left to Solve definitions added (site_lucas_eq,
site_inBasis_iff, site_findGreatest, site_greedyCount, site_a214981, site_a179180) and the final
OMA.solution derives the closed-interval statement from tendsto_ratio, limit_gt and limit_lt;
lemma names adapted to Lean 4.33.1 / pinned Mathlib: none needed, the ported code compiles
unchanged.
-/

/-
MIT License

Copyright (c) 2026 Deep Bhattacharjee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-! ## FibLucas/Defs.lean (only the definitions used by the limit theorem) -/

open Nat

namespace A214981Port

/-- The Lucas numbers `L 0 = 2`, `L 1 = 1`, `L (n+2) = L (n+1) + L n` (OEIS A000032). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

@[simp] lemma lucas_zero : lucas 0 = 2 := rfl
@[simp] lemma lucas_one : lucas 1 = 1 := rfl
lemma lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

lemma lucas_pos : ∀ n, 0 < lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [lucas_add_two]; have := lucas_pos n; omega

lemma le_lucas : ∀ n, n ≤ lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      rw [lucas_add_two]; have := le_lucas (n + 1); have := lucas_pos n; omega

/-- `InB s` says that `s` is a term of OEIS A116470: a positive Fibonacci number or a Lucas
number. -/
def InB (s : ℕ) : Prop := 0 < s ∧ ∃ k, fib k = s ∨ lucas k = s

lemma inB_iff_bounded (s : ℕ) :
    InB s ↔ 0 < s ∧ ∃ k < s + 2, fib k = s ∨ lucas k = s := by
  constructor
  · rintro ⟨hs, k, hk⟩
    refine ⟨hs, k, ?_, hk⟩
    rcases hk with hk | hk
    · have := le_fib_add_one k; omega
    · have := le_lucas k; omega
  · rintro ⟨hs, k, -, hk⟩
    exact ⟨hs, k, hk⟩

instance : DecidablePred InB := fun s =>
  decidable_of_iff _ (inB_iff_bounded s).symm

lemma inB_one : InB 1 := ⟨one_pos, 1, Or.inl fib_one⟩

/-- The greedy term of `n`: the largest term of A116470 that is at most `n` (`0` if `n = 0`). -/
def greedyTerm (n : ℕ) : ℕ := Nat.findGreatest InB n

lemma greedyTerm_le (n : ℕ) : greedyTerm n ≤ n := Nat.findGreatest_le n

lemma greedyTerm_pos {n : ℕ} (hn : 0 < n) : 0 < greedyTerm n :=
  Nat.findGreatest_pos.2 ⟨1, one_pos, hn, inB_one⟩

/-- OEIS A214973: the number of terms in the greedy representation of `n` using Fibonacci and
Lucas numbers. The greedy algorithm subtracts `greedyTerm n` and repeats until `0` is reached;
`a214973 0 = 0` counts the empty representation. -/
def a214973 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + a214973 (n - greedyTerm n)
termination_by n
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) (greedyTerm_pos (Nat.pos_of_ne_zero h))

lemma a214973_zero : a214973 0 = 0 := by rw [a214973]; simp

lemma a214973_of_pos {n : ℕ} (hn : 0 < n) : a214973 n = 1 + a214973 (n - greedyTerm n) := by
  rw [a214973]; simp [hn.ne']

/-- OEIS A214981: the number of terms in the greedy Lucas-and-Fibonacci representations of
`1, 2, ..., n`; partial sums of A214973. -/
def a214981 (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, a214973 i

/-- OEIS A007895: the number of terms in the Zeckendorf representation of `n`. -/
def a007895 (n : ℕ) : ℕ := (zeckendorf n).length

/-- OEIS A179180: partial sums of A007895, the total number of summands in the Zeckendorf
representations of `1, 2, ..., n`. -/
def a179180 (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, a007895 i

end A214981Port

/-! ## FibLucas/Greedy.lean -/

open Nat

namespace A214981Port

lemma lucas_succ_eq (n : ℕ) : lucas (n + 1) = fib n + fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      rw [show n + 2 + 1 = (n + 1) + 2 by ring, lucas_add_two, ih (n + 1) (by omega),
        ih n (by omega)]
      simp only [fib_add_two]
      ring

lemma lucas_mono_succ (a d : ℕ) : lucas (a + 1) ≤ lucas (a + 1 + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc lucas (a + 1) ≤ lucas (a + 1 + d) := ih
      _ ≤ lucas (a + 1 + (d + 1)) := by
        rw [show a + 1 + (d + 1) = (a + d) + 2 by ring, lucas_add_two,
          show a + d + 1 = a + 1 + d by ring]
        omega

lemma lucas_le_lucas {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
  exact lucas_mono_succ a d

lemma fib_le_fib {a b : ℕ} (h : a ≤ b) : fib a ≤ fib b := fib_mono h

/-- `F (m+4) < L (m+3) < F (m+5)` and `L (m+3) = F (m+2) + F (m+4)`. -/
lemma lucas_three (m : ℕ) : lucas (m + 3) = fib (m + 2) + fib (m + 4) := lucas_succ_eq (m + 2)

lemma fib_lt_lucas (m : ℕ) : fib (m + 4) < lucas (m + 3) := by
  rw [lucas_three]; have := fib_pos.2 (show 0 < m + 2 by omega); omega

lemma lucas_lt_fib (m : ℕ) : lucas (m + 3) < fib (m + 5) := by
  have h5 : fib (m + 5) = fib (m + 3) + fib (m + 4) := fib_add_two
  have h1 : fib (m + 2) < fib (m + 3) := fib_lt_fib_succ (by omega)
  rw [lucas_three]
  omega

/-- No term of A116470 lies strictly between `F (m+4)` and `L (m+3)`. -/
lemma not_inB_of_fib_lt {m s : ℕ} (h1 : fib (m + 4) < s) (h2 : s < lucas (m + 3)) :
    ¬ InB s := by
  rintro ⟨-, j, hj | hj⟩
  · subst hj
    rcases le_or_gt j (m + 4) with hjm | hjm
    · exact absurd (fib_mono hjm) (not_le.2 h1)
    · have : fib (m + 5) ≤ fib j := fib_mono (by omega)
      have := lucas_lt_fib m
      omega
  · subst hj
    rcases le_or_gt j (m + 2) with hjm | hjm
    · -- `L j ≤ F (m+4)`
      have hle : lucas j ≤ fib (m + 4) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · have : fib 4 ≤ fib (m + 4) := fib_mono (by omega)
          simp only [lucas_zero]
          have h4 : fib 4 = 3 := rfl
          omega
        · have h := lucas_le_lucas hj0 hjm
          rw [lucas_succ_eq (m + 1)] at h
          have : fib (m + 1) ≤ fib (m + 2) := fib_le_fib_succ
          rw [show m + 4 = (m + 2) + 2 by ring, fib_add_two, show m + 2 + 1 = m + 3 by ring]
          rw [show m + 1 + 2 = m + 3 by ring] at h
          omega
      omega
    · have := lucas_le_lucas (show 1 ≤ m + 3 by omega) (show m + 3 ≤ j by omega)
      omega

/-- No term of A116470 lies strictly between `L (m+3)` and `F (m+5)`. -/
lemma not_inB_of_lucas_lt {m s : ℕ} (h1 : lucas (m + 3) < s) (h2 : s < fib (m + 5)) :
    ¬ InB s := by
  rintro ⟨-, j, hj | hj⟩
  · subst hj
    rcases le_or_gt j (m + 4) with hjm | hjm
    · have := fib_mono hjm
      have := fib_lt_lucas m
      omega
    · have : fib (m + 5) ≤ fib j := fib_mono (by omega)
      omega
  · subst hj
    rcases le_or_gt j (m + 3) with hjm | hjm
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : fib 4 ≤ fib (m + 4) := fib_mono (by omega)
        have := fib_lt_lucas m
        have h4 : fib 4 = 3 := rfl
        simp only [lucas_zero] at h1
        omega
      · have := lucas_le_lucas hj0 hjm
        omega
    · have h := lucas_le_lucas (show 1 ≤ m + 4 by omega) (show m + 4 ≤ j by omega)
      rw [lucas_succ_eq (m + 3)] at h
      rw [show m + 3 + 2 = m + 5 by ring] at h
      omega

lemma inB_fib {k : ℕ} (hk : 0 < k) : InB (fib k) := ⟨fib_pos.2 hk, k, Or.inl rfl⟩

lemma inB_lucas (k : ℕ) : InB (lucas k) := ⟨lucas_pos k, k, Or.inr rfl⟩

/-- On `[F (m+4), L (m+3))` the greedy term is `F (m+4)`. -/
lemma greedyTerm_of_lt_lucas {m n : ℕ} (h1 : fib (m + 4) ≤ n) (h2 : n < lucas (m + 3)) :
    greedyTerm n = fib (m + 4) := by
  unfold greedyTerm
  rw [Nat.findGreatest_eq_iff]
  refine ⟨h1, fun _ => inB_fib (by omega), fun s hs hsn => not_inB_of_fib_lt hs (by omega)⟩

/-- On `[L (m+3), F (m+5))` the greedy term is `L (m+3)`. -/
lemma greedyTerm_of_lucas_le {m n : ℕ} (h1 : lucas (m + 3) ≤ n) (h2 : n < fib (m + 5)) :
    greedyTerm n = lucas (m + 3) := by
  unfold greedyTerm
  rw [Nat.findGreatest_eq_iff]
  refine ⟨h1, fun _ => inB_lucas _, fun s hs hsn => not_inB_of_lucas_lt hs (by omega)⟩

lemma greedyTerm_one : greedyTerm 1 = 1 := by
  unfold greedyTerm
  rw [Nat.findGreatest_eq_iff]
  exact ⟨le_rfl, fun _ => inB_one, fun s hs hsn => by omega⟩

lemma greedyTerm_two : greedyTerm 2 = 2 := by
  unfold greedyTerm
  rw [Nat.findGreatest_eq_iff]
  exact ⟨le_rfl, fun _ => inB_fib (k := 3) (by omega), fun s hs hsn => by omega⟩

/-- The greedy recursion on `[F (m+4), L (m+3))`. -/
lemma a214973_of_lt_lucas {m n : ℕ} (h1 : fib (m + 4) ≤ n) (h2 : n < lucas (m + 3)) :
    a214973 n = 1 + a214973 (n - fib (m + 4)) := by
  have hn : 0 < n := lt_of_lt_of_le (fib_pos.2 (by omega)) h1
  rw [a214973_of_pos hn, greedyTerm_of_lt_lucas h1 h2]

/-- The greedy recursion on `[L (m+3), F (m+5))`. -/
lemma a214973_of_lucas_le {m n : ℕ} (h1 : lucas (m + 3) ≤ n) (h2 : n < fib (m + 5)) :
    a214973 n = 1 + a214973 (n - lucas (m + 3)) := by
  have hn : 0 < n := lt_of_lt_of_le (lucas_pos _) h1
  rw [a214973_of_pos hn, greedyTerm_of_lucas_le h1 h2]

lemma a214973_one : a214973 1 = 1 := by
  rw [a214973_of_pos one_pos, greedyTerm_one, Nat.sub_self, a214973_zero]

lemma a214973_two : a214973 2 = 1 := by
  rw [a214973_of_pos two_pos, greedyTerm_two, Nat.sub_self, a214973_zero]

/-- The Zeckendorf recursion: on `[F k, F (k+1))` with `k ≥ 2`, the leading term is `F k`. -/
lemma a007895_of_mem {k n : ℕ} (hk : 2 ≤ k) (h1 : fib k ≤ n) (h2 : n < fib (k + 1)) :
    a007895 n = 1 + a007895 (n - fib k) := by
  have hn : 0 < n := lt_of_lt_of_le (fib_pos.2 (by omega)) h1
  have hg : greatestFib n = k := by
    apply le_antisymm
    · have := (greatestFib_lt (m := n) (n := k + 1)).2 h2; omega
    · exact le_greatestFib.2 h1
  unfold a007895
  rw [zeckendorf_of_pos hn, hg, List.length_cons]
  ring

lemma a007895_zero : a007895 0 = 0 := by simp [a007895]

/-! ## Shifted blocks of a summatory function -/

/-- If `f i = 1 + f (i - a)` on `[a, b)`, then for `a ≤ x ≤ b` the sum of `f` below `x` is the sum
below `a`, plus `x - a`, plus the sum below `x - a`. -/
lemma sum_range_shift (f : ℕ → ℕ) {a b x : ℕ} (hab : ∀ i, a ≤ i → i < b → f i = 1 + f (i - a))
    (hax : a ≤ x) (hxb : x ≤ b) :
    ∑ i ∈ Finset.range x, f i =
      ∑ i ∈ Finset.range a, f i + (x - a) + ∑ i ∈ Finset.range (x - a), f i := by
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by omega⟩
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left]
  have : ∑ j ∈ Finset.range y, f (a + j) = ∑ j ∈ Finset.range y, (1 + f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hab (a + j) (by omega) (by omega), Nat.add_sub_cancel_left]
  rw [this, Finset.sum_add_distrib]
  simp
  ring

end A214981Port

/-! ## FibLucas/Asymptotic.lean -/

open Nat Real Finset Filter Topology

namespace A214981Port

/-- `T x = ∑_{i<x} a214973 i`. -/
def T (x : ℕ) : ℕ := ∑ i ∈ range x, a214973 i

/-- `Z x = ∑_{i<x} a007895 i`. -/
def Z (x : ℕ) : ℕ := ∑ i ∈ range x, a007895 i

/-! ## Block decompositions -/

lemma T_of_le_lucas {m x : ℕ} (h1 : fib (m + 4) ≤ x) (h2 : x ≤ lucas (m + 3)) :
    T x = T (fib (m + 4)) + (x - fib (m + 4)) + T (x - fib (m + 4)) :=
  sum_range_shift a214973 (b := lucas (m + 3)) (fun _ hi hi' => a214973_of_lt_lucas hi hi') h1 h2

lemma T_of_lucas_le {m x : ℕ} (h1 : lucas (m + 3) ≤ x) (h2 : x ≤ fib (m + 5)) :
    T x = T (lucas (m + 3)) + (x - lucas (m + 3)) + T (x - lucas (m + 3)) :=
  sum_range_shift a214973 (b := fib (m + 5)) (fun _ hi hi' => a214973_of_lucas_le hi hi') h1 h2

lemma lucas_sub_fib (m : ℕ) : lucas (m + 3) - fib (m + 4) = fib (m + 2) := by
  rw [lucas_three]; omega

lemma fib_sub_lucas (m : ℕ) : fib (m + 5) - lucas (m + 3) = fib (m + 1) := by
  have h5 : fib (m + 5) = fib (m + 3) + fib (m + 4) := fib_add_two
  have h3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  rw [lucas_three]; omega

lemma T_lucas (m : ℕ) : T (lucas (m + 3)) = T (fib (m + 4)) + fib (m + 2) + T (fib (m + 2)) := by
  rw [T_of_le_lucas (fib_lt_lucas m).le le_rfl, lucas_sub_fib]

lemma T_fib_rec (m : ℕ) :
    T (fib (m + 5)) = T (lucas (m + 3)) + fib (m + 1) + T (fib (m + 1)) := by
  rw [T_of_lucas_le (lucas_lt_fib m).le le_rfl, fib_sub_lucas]

lemma Z_of_mem {k x : ℕ} (hk : 2 ≤ k) (h1 : fib k ≤ x) (h2 : x ≤ fib (k + 1)) :
    Z x = Z (fib k) + (x - fib k) + Z (x - fib k) :=
  sum_range_shift a007895 (b := fib (k + 1)) (fun _ hi hi' => a007895_of_mem hk hi hi') h1 h2

lemma Z_fib_rec (m : ℕ) :
    Z (fib (m + 3)) = Z (fib (m + 2)) + fib (m + 1) + Z (fib (m + 1)) := by
  have h3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  have h := Z_of_mem (k := m + 2) (x := fib (m + 3)) (by omega) (fib_mono (by omega)) le_rfl
  rw [show fib (m + 3) - fib (m + 2) = fib (m + 1) by omega] at h
  exact h

/-! ## Values at Fibonacci numbers -/

lemma T_one : T 1 = 0 := by simp [T, a214973_zero]
lemma T_two : T 2 = 1 := by simp [T, Finset.sum_range_succ, a214973_zero, a214973_one]
lemma T_three : T 3 = 2 := by
  simp [T, Finset.sum_range_succ, a214973_zero, a214973_one, a214973_two]

/-- `e j = 5 T (F j) - j F j`. -/
def e (j : ℕ) : ℤ := 5 * (T (fib j) : ℤ) - j * fib j

lemma e_rec (m : ℕ) : e (m + 5) = e (m + 4) + e (m + 2) + e (m + 1) := by
  unfold e
  rw [T_fib_rec, T_lucas]
  have h5 : (fib (m + 5) : ℤ) = fib (m + 3) + fib (m + 4) := by exact_mod_cast fib_add_two
  have h4 : (fib (m + 4) : ℤ) = fib (m + 2) + fib (m + 3) := by exact_mod_cast fib_add_two
  have h3 : (fib (m + 3) : ℤ) = fib (m + 1) + fib (m + 2) := by exact_mod_cast fib_add_two
  push_cast
  linear_combination (-(↑m : ℤ) - 5) * h5 - h4 - ((↑m : ℤ) + 6) * h3

lemma e_bound : ∀ j, 1 ≤ j → |e j| ≤ 2 * fib j
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [e, T_one]
  | 2, _ => by simp [e, T_one]
  | 3, _ => by
      have : fib 3 = 2 := rfl
      simp [e, this, T_two]
  | 4, _ => by
      have : fib 4 = 3 := rfl
      simp [e, this, T_three]
  | m + 5, _ => by
      rw [e_rec]
      have h1 := e_bound (m + 4) (by omega)
      have h2 := e_bound (m + 2) (by omega)
      have h3 := e_bound (m + 1) (by omega)
      have h5 : (fib (m + 5) : ℤ) = fib (m + 3) + fib (m + 4) := by exact_mod_cast fib_add_two
      have h3' : (fib (m + 3) : ℤ) = fib (m + 1) + fib (m + 2) := by exact_mod_cast fib_add_two
      calc |e (m + 4) + e (m + 2) + e (m + 1)|
          ≤ |e (m + 4)| + |e (m + 2)| + |e (m + 1)| := abs_add_three _ _ _
        _ ≤ 2 * fib (m + 4) + 2 * fib (m + 2) + 2 * fib (m + 1) := by linarith
        _ = 2 * fib (m + 5) := by rw [h5, h3']; ring

lemma Z_one : Z 1 = 0 := by simp [Z, a007895_zero]

/-- `5 Z (F (m+1)) = (m+1)(2 F (m+1) - F m) - 2 F (m+1)`. -/
lemma Z_fib : ∀ m : ℕ,
    5 * (Z (fib (m + 1)) : ℤ) = (m + 1) * (2 * fib (m + 1) - fib m) - 2 * fib (m + 1)
  | 0 => by simp [Z_one]
  | 1 => by
      have : fib 2 = 1 := rfl
      simp [this, Z_one]
  | m + 2 => by
      have hr := Z_fib_rec m
      have ih1 := Z_fib (m + 1)
      have ih0 := Z_fib m
      rw [show m + 2 + 1 = m + 3 by ring, hr]
      rw [show m + 1 + 1 = m + 2 by ring] at ih1
      have h3 : (fib (m + 3) : ℤ) = fib (m + 1) + fib (m + 2) := by exact_mod_cast fib_add_two
      have h2 : (fib (m + 2) : ℤ) = fib m + fib (m + 1) := by exact_mod_cast fib_add_two
      push_cast at ih1 ih0 ⊢
      linear_combination ih1 + ih0 - (2 * (↑m : ℤ) + 4) * h3 + ((↑m : ℤ) + 1) * h2

/-! ## Auxiliary inequalities -/

lemma succ_mul_fib_le (n d : ℕ) : (d + 1) * fib (n + 1) ≤ 2 * fib (n + d + 1) := by
  have h1 : fib (n + d + 1) = fib n * fib d + fib (n + 1) * fib (d + 1) := fib_add n d
  have h2 : d + 1 ≤ fib (d + 1) + 1 := le_fib_add_one (d + 1)
  have h3 : 0 < fib (d + 1) := fib_pos.2 (by omega)
  have h4 : d + 1 ≤ 2 * fib (d + 1) := by omega
  calc (d + 1) * fib (n + 1) ≤ 2 * fib (d + 1) * fib (n + 1) := Nat.mul_le_mul_right _ h4
    _ = 2 * (fib (n + 1) * fib (d + 1)) := by ring
    _ ≤ 2 * fib (n + d + 1) := by rw [h1]; omega

lemma le_two_mul_fib {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 * fib k := by
  have := le_fib_add_one k
  have := fib_pos.2 (show 0 < k by omega)
  omega

/-- If `greatestFib r ≤ k` then `(k - greatestFib r) r ≤ 2 F k`. -/
lemma gap_mul_le {r k : ℕ} (h : greatestFib r ≤ k) :
    ((k : ℤ) - greatestFib r) * r ≤ 2 * fib k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  set j := greatestFib r with hj
  rcases Nat.eq_or_lt_of_le h with hjk | hjk
  · rw [hjk]; simp
  have hrj : r < fib (j + 1) := lt_fib_greatestFib_add_one r
  have hkey := succ_mul_fib_le j (k - j - 1)
  rw [show j + (k - j - 1) + 1 = k by omega, show k - j - 1 + 1 = k - j by omega] at hkey
  have hcast : ((k : ℤ) - j) = ((k - j : ℕ) : ℤ) := by push_cast [hjk.le]; ring
  rw [hcast]
  have : (k - j) * r ≤ (k - j) * fib (j + 1) := Nat.mul_le_mul_left _ hrj.le
  exact_mod_cast this.trans hkey

lemma gap_nonneg {r k : ℕ} (h : greatestFib r ≤ k) : 0 ≤ ((k : ℤ) - greatestFib r) * r := by
  apply mul_nonneg _ (by positivity)
  have : (greatestFib r : ℤ) ≤ k := by exact_mod_cast h
  linarith

/-! ## The bound for `T` -/

theorem T_bound : ∀ x : ℕ, |5 * (T x : ℤ) - greatestFib x * x| ≤ 19 * x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  rcases Nat.lt_or_ge x 3 with hx | hx
  · interval_cases x
    · simp [T]
    · have : greatestFib 1 = 2 := by
        rw [show (1 : ℕ) = fib 2 from rfl, greatestFib_fib (by omega)]
      simp [T_one, this]
    · have : greatestFib 2 = 3 := by
        rw [show (2 : ℕ) = fib 3 from rfl, greatestFib_fib (by omega)]
      rw [T_two, this]; norm_num
  -- `k = greatestFib x ≥ 4`
  have hk4 : 4 ≤ greatestFib x := le_greatestFib.2 (by have : fib 4 = 3 := rfl; omega)
  obtain ⟨m, hm⟩ : ∃ m, greatestFib x = m + 4 := ⟨greatestFib x - 4, by omega⟩
  have hF : fib (m + 4) ≤ x := by have := fib_greatestFib_le x; rwa [hm] at this
  have hF' : x < fib (m + 5) := by have := lt_fib_greatestFib_add_one x; rwa [hm] at this
  have he4 := e_bound (m + 4) (by omega)
  have he2 := e_bound (m + 2) (by omega)
  have hL := lucas_three m
  have h4 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib_add_two
  have h23 : fib (m + 2) < fib (m + 3) := fib_lt_fib_succ (by omega)
  rw [hm]
  rcases le_or_gt x (lucas (m + 3)) with hxL | hxL
  · -- the greedy term is `F (m+4)`
    set r := x - fib (m + 4) with hr
    have hT := T_of_le_lucas hF hxL
    rw [← hr] at hT
    have hrx : r < x := by have := fib_pos.2 (show 0 < m + 4 by omega); omega
    have hrF : r ≤ fib (m + 2) := by omega
    have hKr : greatestFib r ≤ m + 4 := by
      have : greatestFib r < m + 3 := greatestFib_lt.2 (by omega)
      omega
    have ihr := ih r hrx
    have hg := gap_mul_le hKr
    have hg0 := gap_nonneg hKr
    have hxr : (x : ℤ) = fib (m + 4) + r := by
      have : x = fib (m + 4) + r := by omega
      exact_mod_cast this
    have hid : 5 * (T x : ℤ) - ((m + 4 : ℕ) : ℤ) * x =
        e (m + 4) + 5 * r + (5 * (T r : ℤ) - greatestFib r * r) -
          (((m + 4 : ℕ) : ℤ) - greatestFib r) * r := by
      rw [hT, hxr]; unfold e; push_cast; ring
    rw [hid]
    have hrF' : (r : ℤ) ≤ fib (m + 4) := by exact_mod_cast (hrF.trans (by omega))
    rw [abs_le] at he4 ihr ⊢
    constructor <;> linarith
  · -- the greedy term is `L (m+3)`
    set r := x - lucas (m + 3) with hr
    have hT := T_of_lucas_le hxL.le hF'.le
    rw [← hr] at hT
    have hTL := T_lucas m
    have hrx : r < x := by have := lucas_pos (m + 3); omega
    have hr1 : r < fib (m + 1) := by have := fib_sub_lucas m; omega
    have hKr : greatestFib r ≤ m + 4 := by
      have : greatestFib r < m + 1 := greatestFib_lt.2 hr1
      omega
    have ihr := ih r hrx
    have hg := gap_mul_le hKr
    have hg0 := gap_nonneg hKr
    have hxr : (x : ℤ) = fib (m + 2) + fib (m + 4) + r := by
      have : x = fib (m + 2) + fib (m + 4) + r := by omega
      exact_mod_cast this
    have hid : 5 * (T x : ℤ) - ((m + 4 : ℕ) : ℤ) * x =
        e (m + 4) + e (m + 2) + 3 * fib (m + 2) + 5 * r + (5 * (T r : ℤ) - greatestFib r * r) -
          (((m + 4 : ℕ) : ℤ) - greatestFib r) * r := by
      rw [hT, hTL, hxr]; unfold e; push_cast; ring
    rw [hid]
    have hr1' : (r : ℤ) ≤ fib (m + 4) := by
      have : fib (m + 1) ≤ fib (m + 4) := fib_mono (by omega)
      exact_mod_cast (hr1.le.trans this)
    have hpos : (0 : ℤ) ≤ fib (m + 2) := by positivity
    rw [abs_le] at he4 he2 ihr ⊢
    constructor <;> linarith

/-! ## The bound for `Z` -/

/-- The constant `c = 2 + ψ = (5 - √5)/2`. -/
noncomputable def c : ℝ := 2 + goldenConj

lemma c_eq : c = (5 - √5) / 2 := by
  unfold c goldenConj; ring

lemma c_pos : 0 < c := by
  have := neg_one_lt_goldenConj; unfold c; linarith

lemma c_le_two : c ≤ 2 := by
  have := goldenConj_neg; unfold c; linarith

lemma abs_goldenConj_pow_le_one (n : ℕ) : |goldenConj ^ n| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_le]
  constructor
  · exact neg_one_lt_goldenConj.le
  · exact goldenConj_neg.le.trans zero_le_one

/-- `|5 Z (F k) - c k F k| ≤ 4 F k` for `k ≥ 1`. -/
lemma Z_fib_bound (m : ℕ) :
    |5 * (Z (fib (m + 1)) : ℝ) - c * (m + 1 : ℕ) * fib (m + 1)| ≤ 4 * fib (m + 1) := by
  have hZ := Z_fib m
  have hZ' : 5 * (Z (fib (m + 1)) : ℝ) =
      (m + 1) * (2 * fib (m + 1) - fib m) - 2 * fib (m + 1) := by exact_mod_cast hZ
  have hpsi : goldenConj * fib (m + 1) + fib m = goldenConj ^ (m + 1) :=
    goldenConj_mul_fib_succ_add_fib m
  have hid : 5 * (Z (fib (m + 1)) : ℝ) - c * (m + 1 : ℕ) * fib (m + 1) =
      -((m + 1 : ℕ) : ℝ) * goldenConj ^ (m + 1) - 2 * fib (m + 1) := by
    rw [hZ', ← hpsi]; unfold c; push_cast; ring
  rw [hid]
  have hp := abs_goldenConj_pow_le_one (m + 1)
  have hk : ((m + 1 : ℕ) : ℝ) ≤ 2 * fib (m + 1) := by
    exact_mod_cast le_two_mul_fib (k := m + 1) (by omega)
  have hk0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : |((m + 1 : ℕ) : ℝ) * goldenConj ^ (m + 1)| ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_of_le_one_right hk0 hp
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

theorem Z_bound : ∀ x : ℕ, |5 * (Z x : ℝ) - c * greatestFib x * x| ≤ 13 * x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Z]
  have hk2 : 2 ≤ greatestFib x := le_greatestFib.2 (by have : fib 2 = 1 := rfl; omega)
  obtain ⟨m, hm⟩ : ∃ m, greatestFib x = m + 2 := ⟨greatestFib x - 2, by omega⟩
  have hF : fib (m + 2) ≤ x := by have := fib_greatestFib_le x; rwa [hm] at this
  have hF' : x < fib (m + 3) := by have := lt_fib_greatestFib_add_one x; rwa [hm] at this
  have h3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  set r := x - fib (m + 2) with hr
  have hZ := Z_of_mem (k := m + 2) (by omega) hF hF'.le
  rw [← hr] at hZ
  have hrx : r < x := by have := fib_pos.2 (show 0 < m + 2 by omega); omega
  have hr1 : r < fib (m + 1) := by omega
  have hKr : greatestFib r ≤ m + 2 := by
    have : greatestFib r < m + 1 := greatestFib_lt.2 hr1
    omega
  have ihr := ih r hrx
  have hg := gap_mul_le hKr
  have hg0 := gap_nonneg hKr
  have hg' : (((m + 2 : ℕ) : ℝ) - greatestFib r) * r ≤ 2 * fib (m + 2) := by exact_mod_cast hg
  have hg0' : (0 : ℝ) ≤ (((m + 2 : ℕ) : ℝ) - greatestFib r) * r := by exact_mod_cast hg0
  have hf := Z_fib_bound (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring] at hf
  have hxr : (x : ℝ) = fib (m + 2) + r := by
    have : x = fib (m + 2) + r := by omega
    exact_mod_cast this
  rw [hm]
  have hid : 5 * (Z x : ℝ) - c * ((m + 2 : ℕ) : ℝ) * x =
      (5 * (Z (fib (m + 2)) : ℝ) - c * ((m + 2 : ℕ) : ℝ) * fib (m + 2)) + 5 * r +
        (5 * (Z r : ℝ) - c * greatestFib r * r) -
          c * ((((m + 2 : ℕ) : ℝ) - greatestFib r) * r) := by
    rw [hZ, hxr]; push_cast; ring
  rw [hid]
  have hrF : (r : ℝ) ≤ fib (m + 2) := by
    have : fib (m + 1) ≤ fib (m + 2) := fib_le_fib_succ
    exact_mod_cast (hr1.le.trans this)
  have hc0 := c_pos
  have hc2 := c_le_two
  have hcg : c * ((((m + 2 : ℕ) : ℝ) - greatestFib r) * r) ≤ 2 * (2 * fib (m + 2)) := by
    calc c * ((((m + 2 : ℕ) : ℝ) - greatestFib r) * r)
        ≤ 2 * ((((m + 2 : ℕ) : ℝ) - greatestFib r) * r) :=
          mul_le_mul_of_nonneg_right hc2 hg0'
      _ ≤ 2 * (2 * fib (m + 2)) := by linarith
  have hcg0 : 0 ≤ c * ((((m + 2 : ℕ) : ℝ) - greatestFib r) * r) := mul_nonneg hc0.le hg0'
  rw [abs_le] at hf ihr ⊢
  constructor <;> linarith

end A214981Port

/-! ## FibLucas/Limit.lean -/

namespace A214981Port

lemma sum_Icc_one_eq_sum_range (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range (n + 1), f i := by
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (show 0 < n + 1 by omega), hf, zero_add]

lemma a214981_eq (n : ℕ) : a214981 n = T (n + 1) :=
  sum_Icc_one_eq_sum_range _ a214973_zero n

lemma a179180_eq (n : ℕ) : a179180 n = Z (n + 1) :=
  sum_Icc_one_eq_sum_range _ a007895_zero n

/-- **Kimberling's conjecture (A214981), value of the limit.** The ratio of the total number of
Zeckendorf summands of `1, ..., n` to the total number of terms of the greedy Fibonacci-and-Lucas
representations of `1, ..., n` tends to `(5 - √5)/2`. -/
theorem tendsto_ratio :
    Tendsto (fun n => (a179180 n : ℝ) / a214981 n) atTop (𝓝 ((5 - √5) / 2)) := by
  rw [← c_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (19 + 51 / ε)
  refine ⟨fib M, fun n hn => ?_⟩
  rw [a179180_eq, a214981_eq, Real.dist_eq]
  set x := n + 1 with hx
  have hK : M ≤ greatestFib x := le_greatestFib.2 (by omega)
  have hT : |5 * (T x : ℝ) - greatestFib x * x| ≤ 19 * x := by exact_mod_cast T_bound x
  have hZ := Z_bound x
  set K : ℝ := ((greatestFib x : ℕ) : ℝ) with hKdef
  set X : ℝ := ((x : ℕ) : ℝ) with hXdef
  set A : ℝ := ((T x : ℕ) : ℝ) with hA
  set B : ℝ := ((Z x : ℕ) : ℝ) with hB
  have hX : 0 < X := by rw [hXdef]; positivity
  have hKM : (M : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hK
  have hεM : 51 / ε < K - 19 := by linarith
  have h51 : 51 < ε * (K - 19) := by
    rw [div_lt_iff₀ hε] at hεM; linarith
  have hK19 : 0 < K - 19 := by
    have : 0 < 51 / ε := by positivity
    linarith
  rw [abs_le] at hT hZ
  have hApos : (K - 19) * X ≤ 5 * A := by nlinarith
  have hA0 : 0 < A := by
    have : 0 < (K - 19) * X := mul_pos hK19 hX
    linarith
  have hc0 := c_pos
  have hc2 := c_le_two
  have hid : B / A - c = (5 * B - c * (5 * A)) / (5 * A) := by
    field_simp
  have h5A : (0 : ℝ) < 5 * A := by linarith
  rw [hid, abs_div, abs_of_pos h5A, div_lt_iff₀ h5A]
  have hnum : |5 * B - c * (5 * A)| ≤ 51 * X := by
    have e1 : 5 * B - c * (5 * A) = (5 * B - c * K * X) - c * (5 * A - K * X) := by ring
    rw [e1, abs_le]
    have hcT1 : c * (5 * A - K * X) ≤ 2 * (19 * X) := by
      calc c * (5 * A - K * X) ≤ c * (19 * X) := mul_le_mul_of_nonneg_left hT.2 hc0.le
        _ ≤ 2 * (19 * X) := mul_le_mul_of_nonneg_right hc2 (by positivity)
    have hcT2 : -(2 * (19 * X)) ≤ c * (5 * A - K * X) := by
      calc -(2 * (19 * X)) ≤ -(c * (19 * X)) := by
            have := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 19 * X by positivity)
            linarith
        _ = c * (-(19 * X)) := by ring
        _ ≤ c * (5 * A - K * X) := mul_le_mul_of_nonneg_left hT.1 hc0.le
    constructor <;> linarith [hZ.1, hZ.2]
  calc |5 * B - c * (5 * A)| ≤ 51 * X := hnum
    _ < ε * (K - 19) * X := by nlinarith
    _ ≤ ε * (5 * A) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hApos hε.le

lemma limit_gt : (6 : ℝ) / 5 < (5 - √5) / 2 := by
  have : √5 < 13 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma limit_lt : (5 - √5) / 2 < (7 : ℝ) / 5 := by
  have : 11 / 5 < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **Kimberling's conjecture (A214981; J. Integer Seq. 23 (2020), Article 20.9.5,
Conjecture 2).** Let `V(n)` be the number of terms in the Zeckendorf representations of
`1, ..., n` and `W(n)` the number of terms in the greedy Fibonacci-and-Lucas representations of
`1, ..., n`. Then `lim V(n)/W(n)` exists and lies in the interval `(1.2, 1.4)`. -/
theorem kimberling_conjecture :
    ∃ L : ℝ, Tendsto (fun n => (a179180 n : ℝ) / a214981 n) atTop (𝓝 L) ∧
      6 / 5 < L ∧ L < 7 / 5 :=
  ⟨_, tendsto_ratio, limit_gt, limit_lt⟩

/-! ## Bridge lemmas to the Left to Solve definitions (added in the port) -/

lemma site_lucas_eq : ∀ n, OMA.S_oeis_a214981.lucas n = lucas n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show OMA.S_oeis_a214981.lucas n + OMA.S_oeis_a214981.lucas (n + 1) = lucas (n + 2)
      rw [lucas_add_two, site_lucas_eq n, site_lucas_eq (n + 1), Nat.add_comm]

lemma site_inBasis_iff (b : ℕ) : OMA.S_oeis_a214981.inBasis b = true ↔ InB b := by
  rw [inB_iff_bounded]
  simp [OMA.S_oeis_a214981.inBasis, List.any_eq_true, List.mem_range, site_lucas_eq]

lemma site_findGreatest (m : ℕ) :
    Nat.findGreatest (fun b => OMA.S_oeis_a214981.inBasis b = true) m = greedyTerm m := by
  have h := (Nat.findGreatest_eq_iff (P := InB)).1 (rfl : Nat.findGreatest InB m = greedyTerm m)
  rw [Nat.findGreatest_eq_iff]
  exact ⟨h.1, fun hne => (site_inBasis_iff _).2 (h.2.1 hne),
    fun k hk hkm => by rw [site_inBasis_iff]; exact h.2.2 hk hkm⟩

lemma site_greedyCount : ∀ k m, m ≤ k → OMA.S_oeis_a214981.greedyCount k m = a214973 m
  | 0, m, h => by
      obtain rfl : m = 0 := by omega
      simp [OMA.S_oeis_a214981.greedyCount, a214973_zero]
  | k + 1, m, h => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [OMA.S_oeis_a214981.greedyCount, a214973_zero]
      · have hg := greedyTerm_pos hm
        have hle := greedyTerm_le m
        rw [OMA.S_oeis_a214981.greedyCount, if_neg hm.ne', site_findGreatest,
          site_greedyCount k (m - greedyTerm m) (by omega), a214973_of_pos hm]

lemma site_a214981 (n : ℕ) : OMA.S_oeis_a214981.a214981 n = a214981 n := by
  unfold OMA.S_oeis_a214981.a214981 a214981
  refine Finset.sum_congr rfl fun k _ => ?_
  exact site_greedyCount k k le_rfl

lemma site_a179180 (n : ℕ) : OMA.S_oeis_a214981.a179180 n = a179180 n := rfl

end A214981Port

theorem OMA.solution : type_of% @OMA.S_oeis_a214981.main := by
  refine ⟨_, A214981Port.limit_gt.le, A214981Port.limit_lt.le, ?_⟩
  simp only [A214981Port.site_a179180, A214981Port.site_a214981]
  exact A214981Port.tendsto_ratio
