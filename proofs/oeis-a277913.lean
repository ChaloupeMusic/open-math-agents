import OMAStatements.S_oeis_a277913

namespace Proof_S_oeis_a277913

open OMA.S_oeis_a277913 Filter
open scoped Topology

/-- The number one below a square has least positive Pell ordinate one. -/
private lemma qualifies_quadratic (k : ℕ) (hk : 0 < k) :
    qualifies (k ^ 2 + 2 * k) := by
  have hl : k ^ 2 < k ^ 2 + 2 * k := by omega
  refine ⟨by omega, ?_, 1, ?_, one_dvd _⟩
  · refine fun ⟨a, ha⟩ => Nat.not_exists_sq (m := k) ?_ ?_ ⟨a, ha.symm⟩ <;> nlinarith
  · exact ⟨⟨by decide, k + 1, by simp only [one_pow, mul_one]; ring⟩, fun y hy => hy.1⟩

private lemma qualifies_infinite : (Set.ofPred qualifies).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hmem : (b + 1) ^ 2 + 2 * (b + 1) ∈ Set.ofPred qualifies :=
    qualifies_quadratic (b + 1) (Nat.succ_pos b)
  have := hb hmem
  omega

private lemma term_pos (n : ℕ) : 0 < term n :=
  (Nat.nth_mem_of_infinite qualifies_infinite n).1

private lemma ratio_le (n : ℕ) :
    (term (n + 1) : ℝ) / term n ≤ (1 + 2 / (Nat.sqrt (term n) : ℝ)) ^ 2 := by
  let r := Nat.sqrt (term n)
  have hr : 0 < (r : ℝ) := by
    exact_mod_cast Nat.sqrt_pos.mpr (term_pos n)
  have hnext : term (n + 1) ≤ (r + 1) ^ 2 + 2 * (r + 1) := by
    have hlt : term n < (r + 1) ^ 2 := Nat.lt_succ_sqrt' _
    apply le_of_not_gt
    intro h
    have hle := Nat.le_nth_of_lt_nth_succ h (qualifies_quadratic (r + 1) (Nat.succ_pos r))
    change (r + 1) ^ 2 + 2 * (r + 1) ≤ term n at hle
    omega
  have hnext' : (term (n + 1) : ℝ) ≤ ((r : ℝ) + 2) ^ 2 := by
    have hcast : (term (n + 1) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 + 2 * ((r : ℝ) + 1) := by
      exact_mod_cast hnext
    nlinarith only [hcast]
  have hsquare : (r : ℝ) ^ 2 ≤ (term n : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (term n)
  change (term (n + 1) : ℝ) / term n ≤ (1 + 2 / (r : ℝ)) ^ 2
  calc
    _ ≤ ((r : ℝ) + 2) ^ 2 / term n := div_le_div_of_nonneg_right hnext' (Nat.cast_nonneg _)
    _ ≤ ((r : ℝ) + 2) ^ 2 / (r : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hr _) hsquare
    _ = _ := by rw [← div_pow, add_div, div_self hr.ne']

private lemma tendsto_ratios :
    Tendsto (fun n : ℕ => (term (n + 1) : ℝ) / term n) atTop (𝓝 1) := by
  have hmono : StrictMono term := Nat.nth_strictMono qualifies_infinite
  have hsqrt : Tendsto (fun n => Nat.sqrt (term n)) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k ^ 2)] with n hn
    exact Nat.le_sqrt'.2 (hn.trans (hmono.id_le n))
  have hdiv : Tendsto (fun n => (2 : ℝ) / (Nat.sqrt (term n) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hsqrt
  have hupper : Tendsto (fun n => (1 + 2 / (Nat.sqrt (term n) : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow 2
  refine tendsto_const_nhds.squeeze hupper (fun n => ?_) ratio_le
  have hpos : 0 < (term n : ℝ) := by exact_mod_cast term_pos n
  apply (le_div_iff₀ hpos).2
  rw [one_mul]
  exact_mod_cast hmono.monotone (Nat.le_succ n)

end Proof_S_oeis_a277913

theorem OMA.solution : type_of% @OMA.S_oeis_a277913.main := by
  exact Proof_S_oeis_a277913.tendsto_ratios
