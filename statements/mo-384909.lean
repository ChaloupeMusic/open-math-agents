import Mathlib

/-!
Source: https://mathoverflow.net/questions/384909

The Lie algebra sp(n) of the compact group Sp(n) = Sp(2n, C) ∩ U(2n) is read, as in the answer,
as the set of complex 2n x 2n matrices that are both skew-Hermitian (Lie algebra of U(2n)) and
Hamiltonian, i.e. in `LieAlgebra.Symplectic.sp` (Lie algebra of Sp(2n, C): Mᵀ J = -J M; the sign
convention for J does not change this condition). Since the
determinant is a complex number, nonnegativity is stated as: its imaginary part vanishes and its
real part is nonnegative. The asker also wants a proof avoiding eigenvalues; this is a constraint
on the method, which a formal statement cannot express, so only the mathematical claim is stated.
-/

open Matrix

namespace OMA.S_mo_384909

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
    Mᴴ = -M → M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ →
    0 ≤ M.det.re ∧ M.det.im = 0 := by sorry

end OMA.S_mo_384909
