import OMAStatements.S_arxiv_2212_12451
import Mathlib

open OMA.S_arxiv_2212_12451

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  have hS : ∀ i j, i ≠ j → ∀ m, Odd m → M i * M j ^ m = -(M j ^ m * M i) := fun i j h m hm => by
    have := (SemiconjBy.pow_right (show SemiconjBy (M i) (M j) (-M j) by
      rw [SemiconjBy, neg_mul, hM i j h]) m).eq
    rwa [hm.neg_pow, neg_mul] at this
  have h3 : ∀ i j, i ≠ j → M i ^ k * M j ^ k = -(M j ^ k * M i ^ k) := fun i j hij => by
    have := (SemiconjBy.pow_right (show SemiconjBy (M i ^ k) (M j) (-M j) by
      rw [SemiconjBy, neg_mul, hS j i hij.symm k hk, neg_neg]) k).eq
    rwa [hk.neg_pow, neg_mul] at this
  obtain ⟨a, ha⟩ : ∃ a : Fin n → R, a = fun i => M i ^ k := ⟨_, rfl⟩
  have h3' : ∀ i j, i ≠ j → a i * a j = -(a j * a i) := by
    intro i j hij; rw [ha]; exact h3 i j hij
  have hdiag : ∀ i, (M i ^ 2) ^ k = a i * a i := by
    intro i; rw [ha, ← pow_mul, ← pow_add, two_mul]
  have hsum : (∑ i, M i ^ k) = ∑ i, a i := by rw [ha]
  simp only [hdiag]
  rw [hsum]
  have hsplit : ∀ i j : Fin n, a i * a j =
      (if i < j then a i * a j else 0) + (if j < i then a i * a j else 0) +
        (if i = j then a i * a j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))]
  simp only [Finset.sum_add_distrib]
  have hswap : ∑ i, ∑ j, (if j < i then a i * a j else 0) =
      ∑ i, ∑ j, (if i < j then a j * a i else 0) := Finset.sum_comm
  have hcancel : ∑ i, ∑ j, (if i < j then a i * a j else 0) +
      ∑ i, ∑ j, (if i < j then a j * a i else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    by_cases h : i < j
    · simp only [h, if_true]; rw [h3' i j h.ne]; abel
    · simp [h]
  rw [hswap, hcancel, zero_add]
  simp
