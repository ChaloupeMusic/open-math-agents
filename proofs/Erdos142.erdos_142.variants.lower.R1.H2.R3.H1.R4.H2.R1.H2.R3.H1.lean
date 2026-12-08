import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H2.R3.H1 (reduction by @Dolcruz)


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R3.H1 := by
  intro q N S A B hq1 hq12 hA hB hS hc hE
  have hcN : (S.card : ℝ) ≤ N := by exact_mod_cast (by simpa using Finset.card_le_card hS)
  have h4 : (4 : ℝ) ≤ 4 * N / S.card := by
    rw [le_div_iff₀ (by exact_mod_cast hc)]
    linarith
  generalize hL : Real.log (4 * N / S.card) = L at hE ⊢
  have hL4 : Real.log 4 ≤ L := hL ▸ Real.log_le_log (by norm_num) h4
  have h14 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hLB : L ≤ L ^ B := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  have h256 : (256 : ℝ) ≤ Real.exp (A * L ^ B) := by
    rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 4 ^ 4 by norm_num, Real.log_pow]
    push_cast
    nlinarith
  have hN := h256.trans hE
  have hN' : 256 ≤ N := by exact_mod_cast hN
  refine ⟨hN', fun r hr => ?_, fun r hr j hj => ?_, fun r hr => ?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have := (Nat.le_div_iff_mul_le (by omega)).1 h2
    have := Nat.mul_le_mul h1 hq1
    rw [Finset.mem_Icc, mul_comm q j]
    omega
  · have h1 := Nat.lt_mul_div_succ (N - r) (show 0 < q by omega)
    have h2 := Nat.mul_le_mul_right ((N - r) / q + 1) hq12
    generalize (N - r) / q = d at *
    have h3 : (N : ℝ) < 12 * ((d : ℝ) + 1) + 12 := by exact_mod_cast (by omega)
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left h256 d.cast_nonneg]
