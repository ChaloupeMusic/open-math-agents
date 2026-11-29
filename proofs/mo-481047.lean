import OMAStatements.S_mo_481047

open MeasureTheory

open Filter Topology Finset OMA.S_mo_481047

namespace OMA.P_mo_481047

/-- The sign of the point `j` in the equation of index `k`: `+1` below the threshold. -/
noncomputable def sg (k j : ℕ) : ℝ := if j ≤ k then 1 else -1

/-- `p` is a probability vector on the points `x 0, …, x M` solving the equations `k < M`. -/
def Good (x : ℕ → ℝ) (M : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∀ j, M < j → p j = 0) ∧ (∑ j ∈ range (M + 1), p j) = 1 ∧
    ∀ k, k < M → ∑ j ∈ range (M + 1), sg k j * p j * x j ^ k = 0

lemma mix (A B : ℝ) (hA : 0 ≤ A) (hB : B ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * A + b * B = 0 := by
  by_cases h : A - B = 0
  · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith⟩
  · have hpos : 0 < A - B := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨-B / (A - B), A / (A - B), div_nonneg (by linarith) hpos.le,
      div_nonneg hA hpos.le, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring

lemma finite_case (M : ℕ) : ∀ x : ℕ → ℝ, Monotone x → 0 ≤ x 0 → ∃ p, Good x M p := by
  induction M with
  | zero =>
    intro x _ _
    refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp only; split_ifs <;> norm_num
    · intro j hj; simp [Nat.pos_iff_ne_zero.mp hj]
    · simp
    · intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ M ih =>
    intro x hx hx0
    have hxnn : ∀ j, 0 ≤ x j := fun j => le_trans hx0 (hx (Nat.zero_le j))
    obtain ⟨p, hp0, hpM, hp1, hpe⟩ := ih x hx hx0
    obtain ⟨q, hq0, hqM, hq1, hqe⟩ := ih (fun j => if j = M then x (M + 1) else x j)
      (by
        intro a b hab
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact hx (by omega)
        · exact hx (by omega)
        · exact hx hab)
      (by show 0 ≤ (if (0:ℕ) = M then x (M + 1) else x 0); split_ifs; exacts [hxnn _, hx0])
    let qt : ℕ → ℝ := fun j => if j = M then 0 else if j = M + 1 then q M else q j
    have hqt_lt : ∀ j, j < M → qt j = q j := fun j hj => by
      simp only [qt, if_neg (Nat.ne_of_lt hj), if_neg (by omega : j ≠ M + 1)]
    have hqtM : qt M = 0 := by simp [qt]
    have hqtM1 : qt (M + 1) = q M := by simp [qt]
    have hlin : ∀ k (a b : ℝ), ∑ j ∈ range (M + 2), sg k j * (a * p j + b * qt j) * x j ^ k
        = a * ∑ j ∈ range (M + 2), sg k j * p j * x j ^ k
          + b * ∑ j ∈ range (M + 2), sg k j * qt j * x j ^ k := by
      intro k a b
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hpe' : ∀ k, k < M → ∑ j ∈ range (M + 2), sg k j * p j * x j ^ k = 0 := by
      intro k hk
      rw [Finset.sum_range_succ, hpM (M + 1) (by omega), hpe k hk]; ring
    have hqe' : ∀ k, k < M → ∑ j ∈ range (M + 2), sg k j * qt j * x j ^ k = 0 := by
      intro k hk
      have h := hqe k hk
      rw [Finset.sum_range_succ] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hqtM, hqtM1]
      have hs : ∑ j ∈ range M, sg k j * qt j * x j ^ k
          = ∑ j ∈ range M, sg k j * q j * (if j = M then x (M + 1) else x j) ^ k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < M := Finset.mem_range.mp hj
        rw [hqt_lt j hj', if_neg (Nat.ne_of_lt hj')]
      rw [hs]
      simp only [↓reduceIte] at h
      simp only [sg, if_neg (by omega : ¬ M ≤ k), if_neg (by omega : ¬ M + 1 ≤ k)] at h ⊢
      linarith
    have hA : 0 ≤ ∑ j ∈ range (M + 2), sg M j * p j * x j ^ M := by
      rw [Finset.sum_range_succ, hpM (M + 1) (by omega), mul_zero, zero_mul, add_zero]
      refine Finset.sum_nonneg fun j hj => ?_
      have : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [sg, if_pos this, one_mul]
      exact mul_nonneg (hp0 j) (pow_nonneg (hxnn j) _)
    have hB : ∑ j ∈ range (M + 2), sg M j * qt j * x j ^ M ≤ 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hqtM, hqtM1]
      have hs : ∑ j ∈ range M, sg M j * qt j * x j ^ M = ∑ j ∈ range M, q j * x j ^ M := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < M := Finset.mem_range.mp hj
        rw [hqt_lt j hj']
        simp only [sg, if_pos hj'.le, one_mul]
      rw [hs]
      simp only [sg, if_pos le_rfl, if_neg (by omega : ¬ M + 1 ≤ M)]
      suffices h : ∑ j ∈ range M, q j * x j ^ M ≤ q M * x (M + 1) ^ M by linarith
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · subst hM0; simp [hq0 0]
      · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
        have h := hqe m (by omega)
        rw [Finset.sum_range_succ] at h
        have hs2 : ∑ j ∈ range (m + 1), sg m j * q j * (if j = m + 1 then x (m + 1 + 1) else x j) ^ m
            = ∑ j ∈ range (m + 1), q j * x j ^ m := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < m + 1 := Finset.mem_range.mp hj
          simp only [sg, if_pos (Nat.lt_succ_iff.mp hj'), if_neg (Nat.ne_of_lt hj'), one_mul]
        rw [hs2] at h
        simp only [sg, if_neg (by omega : ¬ m + 1 ≤ m), ↓reduceIte] at h
        have hle : ∑ j ∈ range (m + 1), q j * x j ^ (m + 1)
            ≤ ∑ j ∈ range (m + 1), q j * x j ^ m * x (m + 1 + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j < m + 1 := Finset.mem_range.mp hj
          rw [pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hx (by omega))
            (mul_nonneg (hq0 j) (pow_nonneg (hxnn j) _))
        rw [← Finset.sum_mul] at hle
        have : ∑ j ∈ range (m + 1), q j * x j ^ m = q (m + 1) * x (m + 1 + 1) ^ m := by linarith
        rw [this] at hle
        calc _ ≤ _ := hle
          _ = _ := by ring
    obtain ⟨a, b, ha, hb, hab, habe⟩ := mix _ _ hA hB
    refine ⟨fun j => a * p j + b * qt j, ?_, ?_, ?_, ?_⟩
    · intro j
      have : 0 ≤ qt j := by
        simp only [qt]; split_ifs
        · exact le_rfl
        · exact hq0 M
        · exact hq0 j
      exact add_nonneg (mul_nonneg ha (hp0 j)) (mul_nonneg hb this)
    · intro j hj
      have : qt j = q j := by
        simp only [qt, if_neg (by omega : j ≠ M), if_neg (by omega : j ≠ M + 1)]
      simp only [hpM j (by omega), this, hqM j (by omega), mul_zero, add_zero]
    · show ∑ j ∈ range (M + 2), (a * p j + b * qt j) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ j ∈ range (M + 2), p j = 1 := by
        rw [Finset.sum_range_succ, hpM (M + 1) (by omega), hp1, add_zero]
      have h2 : ∑ j ∈ range (M + 2), qt j = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hqtM, hqtM1, ← hq1,
          Finset.sum_range_succ, add_zero]
        congr 1
        exact Finset.sum_congr rfl fun j hj => hqt_lt j (Finset.mem_range.mp hj)
      rw [h1, h2, mul_one, mul_one, hab]
    · intro k hk
      show ∑ j ∈ range (M + 2), sg k j * (a * p j + b * qt j) * x j ^ k = 0
      rw [hlin]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [hpe' k hk, hqe' k hk]; ring
      · exact habe

/-- The points `y j = j / 2 + 1 / 4`, one in each interval `[j / 2, (j + 1) / 2)`. -/
noncomputable def y (j : ℕ) : ℝ := (j : ℝ) / 2 + 1 / 4

lemma y_pos (j : ℕ) : 0 < y j := by unfold y; positivity

lemma y_mono : Monotone y := by
  intro a b hab
  unfold y
  have : (a : ℝ) ≤ b := by exact_mod_cast hab
  linarith

lemma y_le (j : ℕ) : y j ≤ (j : ℝ) + 1 := by
  unfold y
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

lemma good_le_one {x : ℕ → ℝ} {M : ℕ} {p : ℕ → ℝ} (hp : Good x M p) (j : ℕ) : p j ≤ 1 := by
  obtain ⟨h0, hM, h1, -⟩ := hp
  by_cases hj : j ≤ M
  · rw [← h1]
    exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.mpr (by omega))
  · rw [hM j (by omega)]; norm_num

/-- The tail bound of the answer: `p j ≤ 2 ^ (1 - j / 2)`, uniformly in `M`. -/
lemma tail {M : ℕ} {p : ℕ → ℝ} (hp : Good y M p) (j : ℕ) : p j * 2 ^ (j / 2) ≤ 2 := by
  have hle1 := good_le_one hp
  obtain ⟨h0, hM, h1, he⟩ := hp
  rcases Nat.eq_zero_or_pos (j / 2) with hj0 | hjpos
  · rw [hj0, pow_zero, mul_one]; linarith [hle1 j]
  obtain ⟨l, hl⟩ : ∃ l, j / 2 = l + 1 := ⟨j / 2 - 1, by omega⟩
  by_cases hjM : M < j
  · rw [hM j hjM]; norm_num
  by_cases hlM : M ≤ l
  · exfalso; omega
  have hlM' : l < M := by omega
  have hjr : j ∈ range (M + 1) := Finset.mem_range.mpr (by omega)
  have key : p j * y j ^ l ≤ y l ^ l := by
    have hsum := he l hlM'
    have hterm : ∀ i ∈ range (M + 1), sg l i * p i * y i ^ l
        ≤ p i * y l ^ l - (if i = j then p j * y j ^ l else 0) := by
      intro i _
      by_cases hil : i ≤ l
      · have hij : i ≠ j := by omega
        rw [if_neg hij, sub_zero]
        simp only [sg, if_pos hil, one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (y_pos i).le (y_mono hil) l) (h0 i)
      · simp only [sg, if_neg hil]
        have h1' : 0 ≤ p i * y i ^ l := mul_nonneg (h0 i) (pow_nonneg (y_pos i).le l)
        have h2' : 0 ≤ p i * y l ^ l := mul_nonneg (h0 i) (pow_nonneg (y_pos l).le l)
        split_ifs with hij
        · subst hij; linarith
        · linarith
    have := Finset.sum_le_sum hterm
    rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, h1] at this
    simp only [Finset.sum_ite_eq', if_pos hjr] at this
    linarith
  have h2y : 2 * y l ≤ y j := by
    unfold y
    have : (2 * l + 2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 * l + 2 ≤ j)
    linarith
  have hyl : 0 < y l ^ l := pow_pos (y_pos l) l
  have : p j * 2 ^ l * y l ^ l ≤ 1 * y l ^ l := by
    calc p j * 2 ^ l * y l ^ l = p j * (2 * y l) ^ l := by ring
      _ ≤ p j * y j ^ l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [y_pos l]) h2y l) (h0 j)
      _ ≤ y l ^ l := key
      _ = 1 * y l ^ l := by ring
  have h3 : p j * 2 ^ l ≤ 1 := le_of_mul_le_mul_right this hyl
  rw [hl, pow_succ]; linarith

lemma half_pow_le (j : ℕ) : (1 / 2 : ℝ) ^ (j / 2) ≤ 4 / 3 * (3 / 4) ^ j := by
  have h1 : (1 / 2 : ℝ) ^ (j / 2) ≤ (9 / 16) ^ (j / 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (9 / 16 : ℝ) ^ (j / 2) = (3 / 4) ^ (2 * (j / 2)) := by rw [pow_mul]; norm_num
  have h3 : (3 / 4 : ℝ) ^ (2 * (j / 2) + 1) ≤ (3 / 4) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at h3
  linarith

/-- A summable bound for the `k`-th moments of all finite solutions. -/
noncomputable def bnd (k j : ℕ) : ℝ := 8 / 3 * (((j : ℝ) + 1) ^ k * (3 / 4) ^ j)

lemma bound {M : ℕ} {p : ℕ → ℝ} (hp : Good y M p) (j k : ℕ) : |p j * y j ^ k| ≤ bnd k j := by
  have h0 := hp.1 j
  have ht := tail hp j
  have hp' : p j ≤ 2 * (1 / 2) ^ (j / 2) := by
    have h22 : (2 : ℝ) ^ (j / 2) * (1 / 2) ^ (j / 2) = 1 := by rw [← mul_pow]; norm_num
    calc p j = p j * 2 ^ (j / 2) * (1 / 2) ^ (j / 2) := by rw [mul_assoc, h22, mul_one]
      _ ≤ 2 * (1 / 2) ^ (j / 2) := mul_le_mul_of_nonneg_right ht (by positivity)
  rw [abs_of_nonneg (mul_nonneg h0 (pow_nonneg (y_pos j).le k))]
  have hy : y j ^ k ≤ ((j : ℝ) + 1) ^ k := pow_le_pow_left₀ (y_pos j).le (y_le j) k
  have hh := half_pow_le j
  unfold bnd
  calc p j * y j ^ k ≤ (2 * (1 / 2) ^ (j / 2)) * ((j : ℝ) + 1) ^ k :=
        mul_le_mul hp' hy (pow_nonneg (y_pos j).le k) (by positivity)
    _ ≤ (2 * (4 / 3 * (3 / 4) ^ j)) * ((j : ℝ) + 1) ^ k := by gcongr
    _ = _ := by ring

lemma bnd_summable (k : ℕ) : Summable (bnd k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k (r := (3 / 4 : ℝ)) (by norm_num)
  have h' := ((summable_nat_add_iff 1).mpr h).mul_left (8 / 3 * (4 / 3))
  refine h'.congr fun j => ?_
  unfold bnd; push_cast; ring

end OMA.P_mo_481047

open OMA.P_mo_481047

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481047.main) := by
  intro hmain
  apply hmain
  choose P hP using fun M => finite_case M y y_mono (y_pos 0).le
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := P) fun M => by
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    exact fun j => ⟨(hP M).1 j, good_le_one (hP M) j⟩
  have hpt : ∀ j, Tendsto (fun n => P (φ n) j) atTop (𝓝 (p j)) :=
    fun j => tendsto_pi_nhds.1 hlim j
  have hp0 : ∀ j, 0 ≤ p j := fun j => ge_of_tendsto' (hpt j) fun n => (hP (φ n)).1 j
  have hpb : ∀ j k, |p j * y j ^ k| ≤ bnd k j := fun j k =>
    le_of_tendsto' (((hpt j).mul_const (y j ^ k)).abs) fun n => bound (hP (φ n)) j k
  have hsm : ∀ k, Summable fun j => p j * y j ^ k := fun k =>
    (bnd_summable k).of_norm_bounded fun j => by rw [Real.norm_eq_abs]; exact hpb j k
  have hsg : ∀ k j, |sg k j| = 1 := fun k j => by unfold sg; split_ifs <;> norm_num
  have hsms : ∀ k, Summable fun j => sg k j * p j * y j ^ k := fun k =>
    (bnd_summable k).of_norm_bounded fun j => by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, hsg, one_mul]; exact hpb j k
  have hfin : ∀ M (f : ℕ → ℝ), (∀ j, M < j → f j = 0) →
      ∑' j, f j = ∑ j ∈ range (M + 1), f j := by
    intro M f hf
    exact tsum_eq_sum fun j hj => hf j (by simp at hj; omega)
  have heq : ∀ k, ∑' j, sg k j * p j * y j ^ k = 0 := by
    intro k
    have hT := tendsto_tsum_of_dominated_convergence
      (f := fun n j => sg k j * P (φ n) j * y j ^ k)
      (g := fun j => sg k j * p j * y j ^ k) (bnd_summable k)
      (fun j => ((hpt j).const_mul (sg k j)).mul_const (y j ^ k))
      (Eventually.of_forall fun n j => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, hsg, one_mul]; exact bound (hP (φ n)) j k)
    have hev : ∀ᶠ n in atTop, (0 : ℝ) = ∑' j, sg k j * P (φ n) j * y j ^ k := by
      filter_upwards [eventually_gt_atTop k] with n hn
      have hk : k < φ n := lt_of_lt_of_le hn (hφ.id_le n)
      rw [hfin (φ n) (fun j => sg k j * P (φ n) j * y j ^ k)
        (fun j hj => by simp only [(hP (φ n)).2.1 j hj, mul_zero, zero_mul])]
      exact ((hP (φ n)).2.2.2 k hk).symm
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' hev)
  have hsum1 : ∑' j, p j = 1 := by
    have hT := tendsto_tsum_of_dominated_convergence (f := fun n j => P (φ n) j)
      (g := fun j => p j) (bnd_summable 0) hpt
      (Eventually.of_forall fun n j => by
        have := bound (hP (φ n)) j 0
        rwa [pow_zero, mul_one, ← Real.norm_eq_abs] at this)
    have hev : ∀ᶠ n in atTop, (1 : ℝ) = ∑' j, P (φ n) j := Eventually.of_forall fun n => by
      rw [hfin (φ n) (P (φ n)) (hP (φ n)).2.1]; exact ((hP (φ n)).2.2.1).symm
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' hev)
  set μ : Measure ℝ := Measure.sum fun j => ENNReal.ofReal (p j) • Measure.dirac (y j) with hμ
  have hc : ∀ j, ENNReal.ofReal (p j) ≠ ⊤ := fun j => ENNReal.ofReal_ne_top
  have hint : ∀ g : ℝ → ℝ, ∫ u, g u ∂μ = ∑' j, p j * g (y j) := by
    intro g
    rw [hμ, integral_sum_dirac hc]
    exact tsum_congr fun j => by rw [ENNReal.toReal_ofReal (hp0 j), smul_eq_mul]
  have hsm0 : Summable p := by simpa using hsm 0
  -- `U = max u 0` is non-negative everywhere and equals the identity on the atoms `y j > 0`.
  have hmax : ∀ j, max (y j) 0 = y j := fun j => max_eq_left (y_pos j).le
  refine ⟨ℝ, inferInstance, μ, ⟨?_⟩, fun u => max u 0, measurable_id.max measurable_const,
    fun u => le_max_right u 0, ?_, ?_⟩
  · rw [hμ, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hsm0, hsum1, ENNReal.ofReal_one]
  · intro k
    rw [hμ]
    refine integrable_sum_dirac hc ?_
    refine (hsm k).congr fun j => ?_
    show _ = _ * ‖(max (y j) 0) ^ k‖
    rw [ENNReal.toReal_ofReal (hp0 j), hmax, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (y_pos j).le k)]
  · intro k
    simp only [hint, hmax]
    have hterm : ∀ j, p j * (y j ^ k * (if ((k : ℝ) + 1) / 2 ≤ y j then 1 else 0))
        = (p j * y j ^ k - sg k j * p j * y j ^ k) / 2 := by
      intro j
      by_cases hj : j ≤ k
      · have hnot : ¬ (((k : ℝ) + 1) / 2 ≤ y j) := by
          rw [not_le]
          unfold y
          have : (j : ℝ) ≤ k := by exact_mod_cast hj
          linarith
        rw [if_neg hnot]
        simp only [sg, if_pos hj]
        ring
      · have hmem : ((k : ℝ) + 1) / 2 ≤ y j := by
          unfold y
          have : (k : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : k + 1 ≤ j)
          linarith
        rw [if_pos hmem]
        simp only [sg, if_neg hj]
        ring
    rw [tsum_congr hterm, tsum_div_const, (hsm k).tsum_sub (hsms k), heq k, sub_zero]
    have hpos : 0 < ∑' j, p j * y j ^ k := by
      obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
        by_contra h
        have h' : ∀ j, p j = 0 := fun j => le_antisymm (not_lt.mp fun hj => h ⟨j, hj⟩) (hp0 j)
        simp [h'] at hsum1
      exact (hsm k).tsum_pos (fun j => mul_nonneg (hp0 j) (pow_nonneg (y_pos j).le k)) i
        (mul_pos hi (pow_pos (y_pos i) k))
    have hne := hpos.ne'
    field_simp
