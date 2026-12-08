import OMAStatements.S_oeis_a182129
import Mathlib
open OMA.S_oeis_a182129
open Filter Topology

lemma Z1 (n : ℕ) : ∃ L0 : ℕ, ∀ L ≥ L0, 10 * (9 * L) ^ n < 10 ^ L := by
  obtain ⟨L0, h⟩ := eventually_atTop.1 ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ) < 10)).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / (10 * 9 ^ n))))
  refine ⟨L0, fun L hL => ?_⟩
  have h1 := h L hL
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  exact_mod_cast (by push_cast; rw [mul_pow]; linarith : ((10 * (9 * L) ^ n : ℕ) : ℝ) < ((10 ^ L : ℕ) : ℝ))

lemma Z6 (n k : ℕ) : ∃ B : ℕ, k ≤ B ∧ ∀ x ≤ B, f n x ≤ B := by
  obtain ⟨L0, hL0⟩ := Z1 n
  refine ⟨max k ((9 * L0) ^ n), le_max_left _ _, fun x hx => ?_⟩
  have h3 : f n x ≤ (9 * (Nat.digits 10 x).length) ^ n := Nat.pow_le_pow_left (by
    have := List.sum_le_card_nsmul (Nat.digits 10 x) 9 fun d hd => by
      have := Nat.digits_lt_base (by norm_num : 1 < 10) hd
      omega
    simpa [mul_comm] using this) n
  by_cases hc : (Nat.digits 10 x).length ≤ L0
  · exact h3.trans ((Nat.pow_le_pow_left (by omega) n).trans (le_max_right _ _))
  · have := hL0 _ (not_le.1 hc).le
    have := Nat.base_pow_length_digits_le 10 x (by norm_num) (by rintro rfl; simp at hc)
    omega
theorem OMA.solution : type_of% @OMA.S_oeis_a182129.main := by
  intro n k _ _
  obtain ⟨B, hkB, hB⟩ := Z6 n k
  exact (Set.finite_Iic B).exists_lt_map_eq_of_forall_mem (f := fun i => (f n)^[i] k) fun i => by
    induction i with
    | zero => exact hkB
    | succ i ih => rw [Function.iterate_succ_apply']; exact hB _ ih
