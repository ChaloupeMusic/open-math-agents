import OMAStatements.S_mo_378906

open MeasureTheory Set

namespace OMA.P_mo_378906

lemma bnd {a c s F : ℝ} (ha0 : 0 ≤ a) (haF : a ≤ F) (hc : 1 ≤ c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |a / c * Real.exp (a / c) * (s + a / c - a)| ≤ F * Real.exp F * (1 + F) := by
  have hc0 : 0 < c := by linarith
  have hu0 : 0 ≤ a / c := div_nonneg ha0 hc0.le
  have hua : a / c ≤ a := div_le_self ha0 hc
  have hw : |s + a / c - a| ≤ 1 + F := by rw [abs_le]; constructor <;> linarith
  have hF : 0 ≤ F := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
  gcongr <;> linarith

lemma bnd1 {a c s F : ℝ} (ha0 : 0 ≤ a) (haF : a ≤ F) (hc : 1 ≤ c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |1 / c * Real.exp (a / c) * (s + a / c - a)| ≤ 1 * Real.exp F * (1 + F) := by
  have hc0 : 0 < c := by linarith
  have hu0 : 0 ≤ a / c := div_nonneg ha0 hc0.le
  have hua : a / c ≤ a := div_le_self ha0 hc
  have hw : |s + a / c - a| ≤ 1 + F := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / c), abs_of_pos (Real.exp_pos _)]
  gcongr
  · rw [div_le_one hc0]; exact hc
  · linarith

lemma core (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) (F : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfF : ∀ x, f x ≤ F) (hg1 : ∀ y, 1 ≤ g y)
    (H1 : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..1, 1 / g y * Real.exp (f x / g y) * (x + f x / g y - f x) = 0)
    (H2 : ∀ y ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, f x / g y ^ 2 * Real.exp (f x / g y) * (y + f x / g y - f x) = 0) :
    False := by
  have hfm : Measurable f := hf.measurable
  have hgm : Measurable g := hg.measurable
  have hg0 : ∀ y, 0 < g y := fun y => by linarith [hg1 y]
  set μ : Measure ℝ := volume.restrict (Ioc 0 1) with hμ
  set Φ : ℝ → ℝ → ℝ := fun x y => f x / g y * Real.exp (f x / g y) with hΦdef
  set F1 : ℝ × ℝ → ℝ := fun z => Φ z.1 z.2 * (z.1 + f z.1 / g z.2 - f z.1) with hF1
  set F2 : ℝ × ℝ → ℝ := fun z => Φ z.1 z.2 * (z.2 + f z.1 / g z.2 - f z.1) with hF2
  have hae : ∀ᵐ z ∂(μ.prod μ), z ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
    rw [hμ, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have iF1 : Integrable F1 (μ.prod μ) := by
    refine Integrable.of_bound (by fun_prop) (F * Real.exp F * (1 + F)) ?_
    filter_upwards [hae] with z hz
    exact bnd (hf0 _) (hfF _) (hg1 _) hz.1.1.le hz.1.2
  have iF2 : Integrable F2 (μ.prod μ) := by
    refine Integrable.of_bound (by fun_prop) (F * Real.exp F * (1 + F)) ?_
    filter_upwards [hae] with z hz
    exact bnd (hf0 _) (hfF _) (hg1 _) hz.2.1.le hz.2.2
  have I1 : ∫ z, F1 z ∂(μ.prod μ) = 0 := by
    rw [integral_prod _ iF1]
    have : ∀ x ∈ Ioc (0 : ℝ) 1, ∫ y, F1 (x, y) ∂μ = 0 := by
      intro x hx
      have h := H1 x (Ioc_subset_Icc_self hx)
      rw [intervalIntegral.integral_of_le zero_le_one] at h
      calc ∫ y, F1 (x, y) ∂μ
          = ∫ y, f x * (1 / g y * Real.exp (f x / g y) * (x + f x / g y - f x)) ∂μ := by
            congr 1; ext y; simp only [hF1, hΦdef]; ring
        _ = 0 := by rw [integral_const_mul, h, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc this]; simp
  have I2 : ∫ z, F2 z ∂(μ.prod μ) = 0 := by
    rw [integral_prod_symm _ iF2]
    have : ∀ y ∈ Ioc (0 : ℝ) 1, ∫ x, F2 (x, y) ∂μ = 0 := by
      intro y hy
      have h := H2 y (Ioc_subset_Icc_self hy)
      rw [intervalIntegral.integral_of_le zero_le_one] at h
      have hgy := (hg0 y).ne'
      calc ∫ x, F2 (x, y) ∂μ
          = ∫ x, g y * (f x / g y ^ 2 * Real.exp (f x / g y) * (y + f x / g y - f x)) ∂μ := by
            congr 1; ext x; simp only [hF2, hΦdef]; field_simp
        _ = 0 := by rw [integral_const_mul, h, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc this]; simp
  set T : ℝ × ℝ → ℝ := fun z => Φ z.1 z.2 * (z.1 - z.2) with hT
  have hTF : T = fun z => F1 z - F2 z := by ext z; simp only [hT, hF1, hF2]; ring
  have iT : Integrable T (μ.prod μ) := by rw [hTF]; exact iF1.sub iF2
  have IT : ∫ z, T z ∂(μ.prod μ) = 0 := by rw [hTF, integral_sub iF1 iF2, I1, I2, sub_zero]
  set K : ℝ × ℝ → ℝ := fun z => T z + T z.swap with hK
  have iK : Integrable K (μ.prod μ) := iT.add iT.swap
  have IK : ∫ z, K z ∂(μ.prod μ) = 0 := by
    refine (integral_add iT iT.swap).trans ?_
    show ∫ z, T z ∂(μ.prod μ) + ∫ z, T z.swap ∂(μ.prod μ) = 0
    rw [integral_prod_swap T, IT, add_zero]
  -- h t = t * exp t is monotone on [0, ∞)
  have hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → s * Real.exp s ≤ t * Real.exp t := fun s t hs hst =>
    mul_le_mul hst (Real.exp_le_exp.mpr hst) (Real.exp_pos _).le (by linarith)
  have hord : ∀ x y, y ≤ x → f y / g x ≤ f x / g y := fun x y hxy =>
    calc f y / g x ≤ f y / g y := div_le_div_of_nonneg_left (hf0 y) (hg0 y) (hg hxy)
      _ ≤ f x / g y := div_le_div_of_nonneg_right (hf hxy) (hg0 y).le
  have hΦ : ∀ x y, y ≤ x → Φ y x ≤ Φ x y := fun x y hxy =>
    hmono _ _ (div_nonneg (hf0 y) (hg0 x).le) (hord x y hxy)
  have hKe : ∀ z : ℝ × ℝ, K z = (Φ z.1 z.2 - Φ z.2 z.1) * (z.1 - z.2) := by
    intro z; simp only [hK, hT, Prod.fst_swap, Prod.snd_swap]; ring
  have hK0 : ∀ z, 0 ≤ K z := by
    intro z; rw [hKe]
    rcases le_total z.2 z.1 with h | h
    · exact mul_nonneg (by linarith [hΦ _ _ h]) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hΦ _ _ h]) (by linarith)
  rcases lt_or_ge (f (1 / 4)) (f (3 / 4)) with hlt | hge
  · set t1 := f (3 / 4) / g (1 / 4) with ht1
    set t0 := f (1 / 4) / g (3 / 4) with ht0
    have ht00 : 0 ≤ t0 := div_nonneg (hf0 _) (hg0 _).le
    have ht01 : t0 < t1 := by
      calc t0 ≤ f (1 / 4) / g (1 / 4) :=
            div_le_div_of_nonneg_left (hf0 _) (hg0 _) (hg (by norm_num))
        _ < t1 := div_lt_div_of_pos_right hlt (hg0 _)
    have hδ : 0 < t1 * Real.exp t1 - t0 * Real.exp t0 := by
      have := calc t0 * Real.exp t0 ≤ t0 * Real.exp t1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht01.le) ht00
        _ < t1 * Real.exp t1 := mul_lt_mul_of_pos_right ht01 (Real.exp_pos _)
      linarith
    set δ := (t1 * Real.exp t1 - t0 * Real.exp t0) / 2 with hδdef
    set R : Set (ℝ × ℝ) := Ioc (3 / 4 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (1 / 4) with hR
    have hle : ∀ z, R.indicator (fun _ => δ) z ≤ K z := by
      intro z
      by_cases hz : z ∈ R
      · rw [indicator_of_mem hz, hKe]
        obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hz
        have a1 : t1 * Real.exp t1 ≤ Φ z.1 z.2 :=
          hmono _ _ (div_nonneg (hf0 _) (hg0 _).le)
            (calc t1 ≤ f z.1 / g (1 / 4) := div_le_div_of_nonneg_right (hf hx1.le) (hg0 _).le
              _ ≤ f z.1 / g z.2 := div_le_div_of_nonneg_left (hf0 _) (hg0 _) (hg hy2))
        have a0 : Φ z.2 z.1 ≤ t0 * Real.exp t0 :=
          hmono _ _ (div_nonneg (hf0 _) (hg0 _).le)
            (calc f z.2 / g z.1 ≤ f (1 / 4) / g z.1 := div_le_div_of_nonneg_right (hf hy2) (hg0 _).le
              _ ≤ t0 := div_le_div_of_nonneg_left (hf0 _) (hg0 _) (hg hx1.le))
        rw [hδdef]
        nlinarith
      · rw [indicator_of_notMem hz]; exact hK0 z
    have hint : ∫ z, R.indicator (fun _ => δ) z ∂(μ.prod μ) ≤ ∫ z, K z ∂(μ.prod μ) :=
      integral_mono ((integrable_const δ).indicator (measurableSet_Ioc.prod measurableSet_Ioc))
        iK hle
    rw [IK, integral_indicator_const _ (measurableSet_Ioc.prod measurableSet_Ioc)] at hint
    have hR' : (μ.prod μ).real R = 1 / 16 := by
      rw [hR, Measure.real, Measure.prod_prod, hμ, Measure.restrict_apply measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, Ioc_inter_Ioc]
      norm_num [Real.volume_Ioc]
    rw [hR', smul_eq_mul] at hint
    linarith
  · have heq : f (3 / 4) = f (1 / 4) := le_antisymm hge (hf (by norm_num))
    have iE : ∀ x ∈ Icc (0 : ℝ) 1, IntervalIntegrable
        (fun y => 1 / g y * Real.exp (f x / g y) * (x + f x / g y - f x)) volume 0 1 := by
      intro x hx
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Measure.integrableOn_of_bounded (M := 1 * Real.exp F * (1 + F)) (by simp)
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact bnd1 (hf0 _) (hfF _) (hg1 _) hx.1 hx.2
    have m3 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have m1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hsub := intervalIntegral.integral_sub (iE _ m3) (iE _ m1)
    rw [H1 _ m3, H1 _ m1, sub_zero] at hsub
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on ((iE _ m3).sub (iE _ m1))
      (fun y _ => by
        have : 1 / g y * Real.exp (f (3 / 4) / g y) * (3 / 4 + f (3 / 4) / g y - f (3 / 4)) -
            1 / g y * Real.exp (f (1 / 4) / g y) * (1 / 4 + f (1 / 4) / g y - f (1 / 4)) =
            1 / g y * Real.exp (f (1 / 4) / g y) * (1 / 2) := by rw [heq]; ring
        have hy0 := hg0 y
        calc (0 : ℝ) < 1 / g y * Real.exp (f (1 / 4) / g y) * (1 / 2) := by positivity
          _ = _ := this.symm) zero_lt_one
    have h00 : (0 : ℝ) < 0 := by convert hpos using 1; exact hsub.symm
    exact lt_irrefl _ h00

end OMA.P_mo_378906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378906.main) := by
  rintro ⟨f, g, hf, hg, hf00, hg01, hf0, hg0, H1, H2⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  set f' : ℝ → ℝ := fun x => f (Set.projIcc 0 1 h01 x) with hf'
  set g' : ℝ → ℝ := fun y => g (Set.projIcc 0 1 h01 y) with hg'
  have ef : ∀ x ∈ Set.Icc (0 : ℝ) 1, f' x = f x := fun x hx => by
    show f (Set.projIcc 0 1 h01 x) = f x
    rw [Set.projIcc_of_mem h01 hx]
  have eg : ∀ y ∈ Set.Icc (0 : ℝ) 1, g' y = g y := fun y hy => by
    show g (Set.projIcc 0 1 h01 y) = g y
    rw [Set.projIcc_of_mem h01 hy]
  have mf : Monotone f' := fun a b hab =>
    hf (Subtype.mem _) (Subtype.mem _) (Set.monotone_projIcc h01 hab)
  have mg : Monotone g' := fun a b hab =>
    hg (Subtype.mem _) (Subtype.mem _) (Set.monotone_projIcc h01 hab)
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine OMA.P_mo_378906.core f' g' mf mg (f 1) (fun x => hf0 _ (Subtype.mem _))
    (fun x => hf (Subtype.mem _) m1 (Set.projIcc 0 1 h01 x).2.2)
    (fun y => hg01 ▸ hg m0 (Subtype.mem _) (Set.projIcc 0 1 h01 y).2.1) ?_ ?_
  · intro x hx
    rw [ef x hx]
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans (H1 x hx)
    rw [Set.uIcc_of_le h01] at hy
    simp only [eg y hy]
  · intro y hy
    rw [eg y hy]
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans (H2 y hy)
    rw [Set.uIcc_of_le h01] at hx
    simp only [ef x hx]
