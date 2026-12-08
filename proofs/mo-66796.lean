import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq hqQ h3 h4
  by_contra hcon
  rw [ge_iff_le, not_le] at hcon
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have hA : 0 ≤ A := (abs_nonneg _).trans hu
  set S := 1 / Q^2 with hS
  have hSpos : 0 < S := by positivity
  have hqS : (q:ℝ)^2 * S ≤ 1 := by
    rw [hS, mul_one_div, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hqpos.le hqQ 2
  have hc : |((u : ℝ) * α + (v : ℝ) * β + γ) / β| < S := by
    rw [abs_div, div_lt_iff₀ hβpos]
    calc _ < |β| / Q^2 := hcon
      _ = S * |β| := by rw [hS]; ring
  have h1' : |θ₁ - α / β| < S / 100 := h1.trans_eq (by rw [hS]; field_simp)
  have key : (q:ℝ) * θ₂ - ((-(u * p + q * v) : ℤ):ℝ) = q * ((u:ℝ) * (θ₁ - α / β) + (θ₂ - γ / β) + ((u : ℝ) * α + (v : ℝ) * β + γ) / β) - u * q * (θ₁ - p / q) := by
    push_cast; field_simp; ring
  have hua : |(u:ℝ) * (θ₁ - α / β)| ≤ A * (S/100) := by
    rw [abs_mul]; exact mul_le_mul hu h1'.le (abs_nonneg _) hA
  have hud : |(u:ℝ) * q * (θ₁ - p / q)| ≤ A / q := by
    rw [abs_mul, abs_mul, abs_of_pos hqpos]
    calc |(u:ℝ)| * q * |θ₁ - p / q| ≤ A * q * (1 / (q:ℝ)^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hqpos.le) h3.le (abs_nonneg _) (by positivity)
      _ = A / q := by field_simp
  have hE := (abs_add_three _ _ _).trans_lt (add_lt_add (add_lt_add_of_le_of_lt hua h2) hc)
  have hmain : |(q:ℝ) * θ₂ - ((-(u * p + q * v) : ℤ):ℝ)| < q * (A * (S/100) + S + S) + A / q := by
    rw [key]
    calc _ ≤ |(q:ℝ) * ((u:ℝ) * (θ₁ - α / β) + (θ₂ - γ / β) + ((u : ℝ) * α + (v : ℝ) * β + γ) / β)| + |(u:ℝ) * q * (θ₁ - p / q)| := abs_sub _ _
      _ < q * (A * (S/100) + S + S) + A / q := by
        rw [abs_mul, abs_of_pos hqpos]
        have := mul_lt_mul_of_pos_left hE hqpos
        linarith
  have hfin := (mul_le_mul_of_nonneg_left (round_le ((q:ℝ) * θ₂) (-(u * p + q * v))) hqpos.le).trans_lt (mul_lt_mul_of_pos_left hmain hqpos)
  have : (q:ℝ) * (q * (A * (S/100) + S + S) + A / q) = (q^2 * S) * (A/100 + 2) + A := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right hqS (by positivity : (0:ℝ) ≤ A/100 + 2)]
