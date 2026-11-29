import Mathlib

/-!
# A217472: Coefficient table for the partial sums of odd powers of even-indexed Fibonacci numbers

Source: https://oeis.org/A217472

A217472 writes `pL(m) = L(1) L(3) ⋯ L(2m+1)` (A217473) and refers, for *Melham's conjecture on
pL(m)*sum(F(2*k)^(2*m+1),k=0..n)*, to A217475 (https://oeis.org/A217475), which states it
(R. S. Melham, Fibonacci Quart. 46/47 (2008/2009), eq. 2.7):

*pL(m) * sum(F(2*k)^(2*m+1),k=0..n) = (F(2*n+1)-1)^2*P(2*m-1,F(2*n+1)), where F=A000045 (Fibonacci),
L=A000032 (Lucas) and P is an integer polynomial of degree 2*m-1 in x=F(2*n+1), for m >= 1 and n >= 0.*

## Encoding

* `F = Nat.fib`; `lucas` is A000032 (`L(0) = 2`, `L(1) = 1`), which Mathlib does not define.
* The factor is the product `∏_{i=0}^{m} L(2i+1)`. The text of A217475 writes `sum(L(2*i+1),i=0..m)`
  there, but that is a misprint: A217472 names the factor `pL(m)` (a product), the worked examples of
  both entries multiply by `1*4` and `1*4*11`, and Melham writes `L_1 L_3 ⋯ L_{2m+1}`. With the sum
  the claim already fails at `m = 1` (`5 * sum F(2k)^3 = (5/4) (x-1)^2 (x+2)`).
* One polynomial `P` per `m`, with integer coefficients and `natDegree = 2m - 1`, works for every
  `n ≥ 0`; the sum runs over `k = 0..n` as in the OEIS (the term `F(0) = 0` is harmless).
-/

namespace OMA.S_oeis_a217472

/-- The Lucas numbers (A000032): `L(0) = 2`, `L(1) = 1`, `L(n) = L(n-1) + L(n-2)`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ P : Polynomial ℤ, P.natDegree = 2 * m - 1 ∧
    ∀ n : ℕ, ((∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1) : ℕ) : ℤ) *
        ∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1) =
      ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 * P.eval (Nat.fib (2 * n + 1) : ℤ) := by
  sorry

end OMA.S_oeis_a217472
