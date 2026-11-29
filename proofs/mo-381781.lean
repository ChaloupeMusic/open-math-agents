import OMAStatements.S_mo_381781

open MeasureTheory Set Filter Topology

namespace M381781

def sl (K : Set (ℝ × ℝ)) (s : ℝ) : Set ℝ := {y | (s, y) ∈ K}

noncomputable def len (K : Set (ℝ × ℝ)) (s : ℝ) : ℝ := (volume (sl K s)).toReal

lemma isClosed_sl {K : Set (ℝ × ℝ)} (hK : IsClosed K) (s : ℝ) : IsClosed (sl K s) :=
  hK.preimage (continuous_const.prodMk continuous_id)

lemma vol_sl_lt_top {K : Set (ℝ × ℝ)} (hK : IsCompact K) (s : ℝ) : volume (sl K s) < ⊤ :=
  lt_of_le_of_lt (measure_mono (show sl K s ⊆ Prod.snd '' K from fun y hy => ⟨(s, y), hy, rfl⟩))
    (hK.image continuous_snd).measure_lt_top

lemma ae_len {n : ℕ} (Q : Fin n → Set (ℝ × ℝ)) (hc : ∀ i, Convex ℝ (Q i))
    (hk : ∀ i, IsCompact (Q i))
    (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j))) :
    ∀ᵐ s, len (⋃ i, Q i) s = ∑ i, len (Q i) s := by
  have hN : volume (⋃ i, frontier (Q i)) = 0 :=
    measure_iUnion_null fun i => (hc i).addHaar_frontier volume
  have key : ∀ z ∉ ⋃ i, frontier (Q i),
      (⋃ i, Q i).indicator (1 : ℝ × ℝ → ENNReal) z = ∑ i, (Q i).indicator 1 z := by
    intro z hz
    simp only [mem_iUnion, not_exists] at hz
    have hint : ∀ j, z ∈ Q j → z ∈ interior (Q j) := fun j hj => by
      by_contra h
      exact hz j ⟨subset_closure hj, h⟩
    by_cases h : ∃ i, z ∈ Q i
    · obtain ⟨i, hi⟩ := h
      rw [indicator_of_mem (mem_iUnion.2 ⟨i, hi⟩), Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        rw [indicator_of_notMem]
        intro hj
        exact (hd hji).le_bot ⟨hint j hj, hint i hi⟩
      · simp
    · push Not at h
      rw [indicator_of_notMem (by simpa using h)]
      simp [h]
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∉ ⋃ i, frontier (Q i) :=
    (measure_eq_zero_iff_ae_notMem).1 hN
  rw [Measure.volume_eq_prod] at hae
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with s hs
  have hm : ∀ (K : Set (ℝ × ℝ)), IsCompact K → MeasurableSet (sl K s) := fun K hK =>
    (isClosed_sl hK.isClosed s).measurableSet
  have hU : IsCompact (⋃ i, Q i) := isCompact_iUnion hk
  unfold len
  rw [← ENNReal.toReal_sum (fun i _ => (vol_sl_lt_top (hk i) s).ne)]
  congr 1
  rw [← lintegral_indicator_one (hm _ hU)]
  have : ∀ i, volume (sl (Q i) s) = ∫⁻ y, (sl (Q i) s).indicator 1 y :=
    fun i => (lintegral_indicator_one (hm _ (hk i))).symm
  simp_rw [this]
  rw [← lintegral_finsetSum _ (fun i _ => (measurable_one.indicator (hm _ (hk i))))]
  apply lintegral_congr_ae
  filter_upwards [hs] with y hy
  have e : ∀ K : Set (ℝ × ℝ), (sl K s).indicator (1 : ℝ → ENNReal) y = K.indicator 1 (s, y) :=
    fun K => by by_cases hK : (s, y) ∈ K <;> simp [sl, hK]
  rw [e, Finset.sum_congr rfl (fun i _ => e (Q i))]
  exact key (s, y) hy

noncomputable def aK (K : Set (ℝ × ℝ)) : ℝ := sInf (Prod.fst '' K)
noncomputable def bK (K : Set (ℝ × ℝ)) : ℝ := sSup (Prod.fst '' K)
noncomputable def lo (K : Set (ℝ × ℝ)) (s : ℝ) : ℝ := sInf (sl K s)
noncomputable def hi (K : Set (ℝ × ℝ)) (s : ℝ) : ℝ := sSup (sl K s)

lemma eq_Icc {s : Set ℝ} (hc : IsCompact s) (hv : Convex ℝ s) (hn : s.Nonempty) :
    s = Icc (sInf s) (sSup s) := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩
  · exact (convex_iff_ordConnected.1 hv).out (hc.sInf_mem hn) (hc.sSup_mem hn)

structure Good (K : Set (ℝ × ℝ)) : Prop where
  cpt : IsCompact K
  cvx : Convex ℝ K
  int : (interior K).Nonempty

variable {K : Set (ℝ × ℝ)}

lemma Good.fst_eq (h : Good K) : Prod.fst '' K = Icc (aK K) (bK K) :=
  eq_Icc (h.cpt.image continuous_fst) (h.cvx.linear_image (LinearMap.fst ℝ ℝ ℝ))
    ((h.int.mono interior_subset).image _)

lemma Good.lt (h : Good K) : aK K < bK K := by
  obtain ⟨z, hz⟩ := h.int
  have ho : IsOpen (Prod.fst '' interior K) := isOpenMap_fst _ isOpen_interior
  have hsub : Prod.fst '' interior K ⊆ Icc (aK K) (bK K) := by
    rw [← h.fst_eq]; exact image_mono interior_subset
  by_contra hab
  push Not at hab
  have hs : Prod.fst '' interior K ⊆ {aK K} := fun x hx => by
    have := hsub hx
    simp only [mem_Icc] at this
    simp only [mem_singleton_iff]
    linarith [this.1, this.2]
  have := interior_maximal hs ho
  rw [interior_singleton] at this
  exact this ⟨z, hz, rfl⟩

lemma Good.sl_ne (h : Good K) {s : ℝ} (hs : s ∈ Icc (aK K) (bK K)) : (sl K s).Nonempty := by
  rw [← h.fst_eq] at hs
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨z.2, by simpa [sl] using hz⟩

lemma Good.sl_cpt (h : Good K) (s : ℝ) : IsCompact (sl K s) :=
  (h.cpt.image continuous_snd).of_isClosed_subset (isClosed_sl h.cpt.isClosed s)
    (fun y hy => ⟨(s, y), hy, rfl⟩)

lemma Good.sl_cvx (h : Good K) (s : ℝ) : Convex ℝ (sl K s) := by
  intro y hy y' hy' p q hp hq hpq
  have := h.cvx hy hy' hp hq hpq
  simp only [sl, mem_ofPred_eq] at *
  convert this using 1
  exact Prod.ext (by simp; rw [← add_mul, hpq, one_mul]) (by simp)

lemma Good.sl_eq (h : Good K) {s : ℝ} (hs : s ∈ Icc (aK K) (bK K)) :
    sl K s = Icc (lo K s) (hi K s) :=
  eq_Icc (h.sl_cpt s) (h.sl_cvx s) (h.sl_ne hs)

lemma Good.lo_le_hi (h : Good K) {s : ℝ} (hs : s ∈ Icc (aK K) (bK K)) : lo K s ≤ hi K s :=
  let ⟨_, hy⟩ := h.sl_ne hs
  le_trans (csInf_le (h.sl_cpt s).bddBelow hy) (le_csSup (h.sl_cpt s).bddAbove hy)

lemma Good.len_eq (h : Good K) {s : ℝ} (hs : s ∈ Icc (aK K) (bK K)) :
    len K s = hi K s - lo K s := by
  rw [len, h.sl_eq hs, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [h.lo_le_hi hs])]

lemma Good.len_out (h : Good K) {s : ℝ} (hs : s ∉ Icc (aK K) (bK K)) : len K s = 0 := by
  have : sl K s = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    intro hy
    exact hs (h.fst_eq ▸ ⟨(s, y), hy, rfl⟩)
  simp [len, this]

lemma Good.hi_concave (h : Good K) : ConcaveOn ℝ (Icc (aK K) (bK K)) (hi K) := by
  refine ⟨convex_Icc _ _, fun s hs t ht p q hp hq hpq => ?_⟩
  have h1 : (s, hi K s) ∈ K := (h.sl_cpt s).sSup_mem (h.sl_ne hs)
  have h2 : (t, hi K t) ∈ K := (h.sl_cpt t).sSup_mem (h.sl_ne ht)
  have := h.cvx h1 h2 hp hq hpq
  have hmem : p • hi K s + q • hi K t ∈ sl K (p • s + q • t) := by
    simpa [sl] using this
  exact le_csSup (h.sl_cpt _).bddAbove hmem

lemma Good.lo_convex (h : Good K) : ConvexOn ℝ (Icc (aK K) (bK K)) (lo K) := by
  refine ⟨convex_Icc _ _, fun s hs t ht p q hp hq hpq => ?_⟩
  have h1 : (s, lo K s) ∈ K := (h.sl_cpt s).sInf_mem (h.sl_ne hs)
  have h2 : (t, lo K t) ∈ K := (h.sl_cpt t).sInf_mem (h.sl_ne ht)
  have := h.cvx h1 h2 hp hq hpq
  have hmem : p • lo K s + q • lo K t ∈ sl K (p • s + q • t) := by
    simpa [sl] using this
  exact csInf_le (h.sl_cpt _).bddBelow hmem

lemma Good.len_concave (h : Good K) : ConcaveOn ℝ (Icc (aK K) (bK K)) (len K) :=
  (h.hi_concave.sub h.lo_convex).congr fun _ hs => (h.len_eq hs).symm

lemma Good.avoid (h : Good K) {s : ℝ} {F : Set (ℝ × ℝ)} (hF : IsClosed F)
    (hs : ∀ y, (s, y) ∈ K → (s, y) ∉ F) : ∀ᶠ t in 𝓝 s, ∀ y, (t, y) ∈ K → (t, y) ∉ F := by
  have hc : IsClosed (Prod.fst '' (K ∩ F)) :=
    ((h.cpt.inter_right hF).image continuous_fst).isClosed
  have : s ∉ Prod.fst '' (K ∩ F) := by
    rintro ⟨z, ⟨hzK, hzF⟩, rfl⟩
    exact hs z.2 (by simpa using hzK) (by simpa using hzF)
  filter_upwards [hc.isOpen_compl.mem_nhds this] with t ht y hy hyF
  exact ht ⟨(t, y), ⟨hy, hyF⟩, rfl⟩

lemma Good.usc (h : Good K) {s : ℝ} (hs : s ∈ Icc (aK K) (bK K)) {c : ℝ} (hc : len K s < c) :
    ∀ᶠ t in 𝓝 s, t ∈ Icc (aK K) (bK K) → len K t < c := by
  rw [h.len_eq hs] at hc
  set δ := (c - (hi K s - lo K s)) / 2 with hδ
  have hδp : 0 < δ := by rw [hδ]; linarith
  have e1 := h.avoid (s := s) (F := {z | hi K s + δ ≤ z.2})
    (isClosed_le continuous_const continuous_snd) (fun y hy hF => by
      have : y ≤ hi K s := le_csSup (h.sl_cpt s).bddAbove (show y ∈ sl K s from hy)
      simp only [mem_ofPred_eq] at hF
      linarith)
  have e2 := h.avoid (s := s) (F := {z | z.2 ≤ lo K s - δ})
    (isClosed_le continuous_snd continuous_const) (fun y hy hF => by
      have : lo K s ≤ y := csInf_le (h.sl_cpt s).bddBelow (show y ∈ sl K s from hy)
      simp only [mem_ofPred_eq] at hF
      linarith)
  filter_upwards [e1, e2] with t h1 h2 ht
  rw [h.len_eq ht]
  have a1 : ¬ (hi K s + δ ≤ hi K t) := h1 (hi K t) ((h.sl_cpt t).sSup_mem (h.sl_ne ht))
  have a2 : ¬ (lo K t ≤ lo K s - δ) := h2 (lo K t) ((h.sl_cpt t).sInf_mem (h.sl_ne ht))
  push Not at a1 a2
  linarith

lemma conc_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) {c : ℝ}
    (hc : c < f b) : ∀ᶠ t in 𝓝[<] b, c < f t := by
  have hA : Tendsto (fun t => f a + (t - a) / (b - a) * (f b - f a)) (𝓝 b) (𝓝 (f b)) := by
    have : Continuous (fun t => f a + (t - a) / (b - a) * (f b - f a)) := by fun_prop
    convert this.tendsto b using 2
    have : b - a ≠ 0 := by linarith
    field_simp; ring
  filter_upwards [nhdsWithin_le_nhds (hA.eventually (lt_mem_nhds hc)), Ioo_mem_nhdsLT hab]
    with t h1 ht
  refine lt_of_lt_of_le h1 ?_
  have hba : 0 < b - a := by linarith
  have w1 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
  have w2 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
  have w3 : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hba.ne']; ring
  have := hf.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) w1 w2 w3
  have hne : b - a ≠ 0 := hba.ne'
  have e : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by
    field_simp; ring
  simp only [smul_eq_mul] at this
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

lemma conc_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f) {c : ℝ}
    (hc : c < f a) : ∀ᶠ t in 𝓝[>] a, c < f t := by
  have hA : Tendsto (fun t => f b + (b - t) / (b - a) * (f a - f b)) (𝓝 a) (𝓝 (f a)) := by
    have : Continuous (fun t => f b + (b - t) / (b - a) * (f a - f b)) := by fun_prop
    convert this.tendsto a using 2
    have : b - a ≠ 0 := by linarith
    field_simp; ring
  filter_upwards [nhdsWithin_le_nhds (hA.eventually (lt_mem_nhds hc)), Ioo_mem_nhdsGT hab]
    with t h1 ht
  refine lt_of_lt_of_le h1 ?_
  have hba : 0 < b - a := by linarith
  have w1 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
  have w2 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
  have w3 : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hba.ne']; ring
  have := hf.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) w1 w2 w3
  have hne : b - a ≠ 0 := hba.ne'
  have e : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by
    field_simp; ring
  simp only [smul_eq_mul] at this
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

lemma Good.tend_b (h : Good K) : Tendsto (len K) (𝓝[<] (bK K)) (𝓝 (len K (bK K))) := by
  have hab := h.lt
  refine tendsto_order.2 ⟨fun c hc => conc_right hab h.len_concave hc, fun c hc => ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h.usc (right_mem_Icc.2 hab.le) hc), Ioo_mem_nhdsLT hab]
    with t h1 ht
  exact h1 (Ioo_subset_Icc_self ht)

lemma Good.tend_a (h : Good K) : Tendsto (len K) (𝓝[>] (aK K)) (𝓝 (len K (aK K))) := by
  have hab := h.lt
  refine tendsto_order.2 ⟨fun c hc => conc_left hab h.len_concave hc, fun c hc => ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h.usc (left_mem_Icc.2 hab.le) hc), Ioo_mem_nhdsGT hab]
    with t h1 ht
  exact h1 (Ioo_subset_Icc_self ht)

lemma Good.contAt (h : Good K) {s : ℝ} (hs : s ∈ Ioo (aK K) (bK K)) : ContinuousAt (len K) s := by
  have := h.len_concave.continuousOn_interior
  rw [interior_Icc] at this
  exact this.continuousAt (isOpen_Ioo.mem_nhds hs)

noncomputable def Rv (K : Set (ℝ × ℝ)) (s : ℝ) : ℝ := if s ∈ Ico (aK K) (bK K) then len K s else 0
noncomputable def Lv (K : Set (ℝ × ℝ)) (s : ℝ) : ℝ := if s ∈ Ioc (aK K) (bK K) then len K s else 0

lemma Good.tend_R (h : Good K) (s : ℝ) : Tendsto (len K) (𝓝[>] s) (𝓝 (Rv K s)) := by
  unfold Rv
  by_cases h1 : s < aK K
  · rw [if_neg (fun hs => by linarith [hs.1])]
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with t ht
    exact (h.len_out (fun ht' => by linarith [ht'.1, (show t < aK K from ht)])).symm
  by_cases h2 : bK K ≤ s
  · rw [if_neg (fun hs => by linarith [hs.2])]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h.len_out (fun ht' => by linarith [ht'.2, (show s < t from ht)])).symm
  push Not at h1 h2
  rw [if_pos ⟨h1, h2⟩]
  rcases h1.eq_or_lt with e | h1
  · rw [← e]; exact h.tend_a
  · exact (h.contAt ⟨h1, h2⟩).tendsto.mono_left nhdsWithin_le_nhds

lemma Good.tend_L (h : Good K) (s : ℝ) : Tendsto (len K) (𝓝[<] s) (𝓝 (Lv K s)) := by
  unfold Lv
  by_cases h1 : bK K < s
  · rw [if_neg (fun hs => by linarith [hs.2])]
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h1)] with t ht
    exact (h.len_out (fun ht' => by linarith [ht'.2, (show bK K < t from ht)])).symm
  by_cases h2 : s ≤ aK K
  · rw [if_neg (fun hs => by linarith [hs.1])]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h.len_out (fun ht' => by linarith [ht'.1, (show t < s from ht)])).symm
  push Not at h1 h2
  rw [if_pos ⟨h2, h1⟩]
  rcases h1.eq_or_lt with e | h1
  · rw [e]; exact h.tend_b
  · exact (h.contAt ⟨h2, h1⟩).tendsto.mono_left nhdsWithin_le_nhds

lemma Good.jump_sum (h : Good K) (E : Finset ℝ) (ha : aK K ∈ E) (hb : bK K ∈ E) :
    ∑ s ∈ E, (Rv K s - Lv K s) = len K (aK K) - len K (bK K) := by
  have hab := h.lt
  have key : ∀ s, Rv K s - Lv K s =
      (if s = aK K then len K (aK K) else 0) - (if s = bK K then len K (bK K) else 0) := by
    intro s
    unfold Rv Lv
    by_cases h1 : s = aK K
    · subst h1; simp [hab, hab.ne]
    by_cases h2 : s = bK K
    · subst h2; simp [hab, hab.ne']
    rw [if_neg h1, if_neg h2]
    by_cases h3 : s ∈ Ioo (aK K) (bK K)
    · rw [if_pos ⟨h3.1.le, h3.2⟩, if_pos ⟨h3.1, h3.2.le⟩]; ring
    · rw [if_neg (show s ∉ Ico (aK K) (bK K) from fun ⟨x1, x2⟩ =>
          h3 ⟨lt_of_le_of_ne x1 (fun e => h1 e.symm), x2⟩),
        if_neg (show s ∉ Ioc (aK K) (bK K) from fun ⟨x1, x2⟩ => h3 ⟨x1, lt_of_le_of_ne x2 h2⟩)]
  simp_rw [key, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq', ha, hb]

lemma uniq {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) {F : Filter ℝ}
    (hF : ∀ U ∈ F, 0 < volume U) {u v : ℝ} (hf : Tendsto f F (𝓝 u))
    (hg : Tendsto g F (𝓝 v)) : u = v := by
  have : (F ⊓ ae volume).NeBot := by
    rw [inf_neBot_iff]
    intro U hU V hV
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : U ⊆ Vᶜ := fun x hx hxV => by
      have : x ∈ U ∩ V := ⟨hx, hxV⟩
      rw [hne] at this
      exact this
    exact (hF U hU).ne' (measure_mono_null hsub (mem_ae_iff.1 hV))
  exact tendsto_nhds_unique (hf.mono_left inf_le_left)
    ((hg.mono_left inf_le_left).congr' (mem_inf_of_right (hfg.mono fun x hx => hx.symm)))

lemma pos_lt (s : ℝ) : ∀ U ∈ 𝓝[<] s, 0 < volume U := by
  intro U hU
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hU
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hl)

lemma pos_gt (s : ℝ) : ∀ U ∈ 𝓝[>] s, 0 < volume U := by
  intro U hU
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hl)

theorem key {n : ℕ} (Q : Fin n → Set (ℝ × ℝ)) (hQ : ∀ i, Good (Q i)) (hK : Good (⋃ i, Q i))
    (hd : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))
    (hs : ∀ i, len (Q i) (aK (Q i)) = len (Q i) (bK (Q i))) :
    len (⋃ i, Q i) (aK (⋃ i, Q i)) = len (⋃ i, Q i) (bK (⋃ i, Q i)) := by
  set K := ⋃ i, Q i with hKdef
  have hae := ae_len Q (fun i => (hQ i).cvx) (fun i => (hQ i).cpt) hd
  rw [← hKdef] at hae
  have hR : ∀ s, Rv K s = ∑ i, Rv (Q i) s := fun s =>
    uniq hae (pos_gt s) (hK.tend_R s) (tendsto_finsetSum _ fun i _ => (hQ i).tend_R s)
  have hL : ∀ s, Lv K s = ∑ i, Lv (Q i) s := fun s =>
    uniq hae (pos_lt s) (hK.tend_L s) (tendsto_finsetSum _ fun i _ => (hQ i).tend_L s)
  let E : Finset ℝ := {aK K, bK K} ∪ Finset.univ.image (fun i => aK (Q i)) ∪
    Finset.univ.image (fun i => bK (Q i))
  have h1 := hK.jump_sum E (by simp [E]) (by simp [E])
  have h2 : ∀ i, ∑ s ∈ E, (Rv (Q i) s - Lv (Q i) s) = 0 := fun i => by
    rw [(hQ i).jump_sum E (by simp [E]) (by simp [E]), hs i, sub_self]
  have : ∑ s ∈ E, (Rv K s - Lv K s) = 0 := by
    simp_rw [hR, hL, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => h2 i
  linarith

lemma Good.sym (h : Good K) {c : ℝ × ℝ} (hc : ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) :
    len K (aK K) = len K (bK K) := by
  have hab := h.lt
  have hfe := h.fst_eq
  have mem : ∀ z ∈ K, aK K ≤ z.1 ∧ z.1 ≤ bK K := fun z hz => by
    have : z.1 ∈ Icc (aK K) (bK K) := hfe ▸ ⟨z, hz, rfl⟩
    exact this
  have hsum : aK K + bK K = 2 * c.1 := by
    obtain ⟨za, hza, hza1⟩ : aK K ∈ Prod.fst '' K := hfe ▸ left_mem_Icc.2 hab.le
    obtain ⟨zb, hzb, hzb1⟩ : bK K ∈ Prod.fst '' K := hfe ▸ right_mem_Icc.2 hab.le
    have e1 := mem _ (hc za hza)
    have e2 := mem _ (hc zb hzb)
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at e1 e2
    linarith [e1.1, e1.2, e2.1, e2.2]
  have hsl : sl K (aK K) = (fun y => 2 * c.2 - y) ⁻¹' sl K (bK K) := by
    ext y
    simp only [sl, mem_ofPred_eq, mem_preimage]
    constructor
    · intro hy
      have := hc _ hy
      convert this using 1
      ext <;> simp; linarith
    · intro hy
      have := hc _ hy
      convert this using 1
      ext <;> simp; linarith
  unfold len
  rw [hsl, (Measure.measurePreserving_sub_left volume (2 * c.2)).measure_preimage
    (isClosed_sl h.cpt.isClosed _).measurableSet.nullMeasurableSet]

/-! ## Part B: support functions -/

def dot (p x : ℝ × ℝ) : ℝ := p.1 * x.1 + p.2 * x.2

noncomputable def hS (S : Finset (ℝ × ℝ)) (hne : S.Nonempty) (x : ℝ × ℝ) : ℝ :=
  S.sup' hne fun v => dot v x

lemma le_hS {S : Finset (ℝ × ℝ)} (hne : S.Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (ℝ × ℝ))) (x : ℝ × ℝ) : dot p x ≤ hS S hne x := by
  have hlin : IsLinearMap ℝ (fun p : ℝ × ℝ => dot p x) :=
    ⟨fun p q => by simp [dot]; ring, fun c p => by simp [dot]; ring⟩
  exact convexHull_min (fun v hv => by
    show dot v x ≤ hS S hne x
    exact Finset.le_sup' (fun v => dot v x) hv) (convex_halfSpace_le hlin _) hp

lemma loc {S : Finset (ℝ × ℝ)} (hne : S.Nonempty) {x0 p q : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (ℝ × ℝ))) (hq : q ∈ convexHull ℝ (S : Set (ℝ × ℝ)))
    (hseg : ∀ v ∈ S, dot v x0 = hS S hne x0 → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ v = p + θ • (q - p)) :
    ∀ᶠ y in 𝓝 x0, hS S hne y = max (dot p y) (dot q y) := by
  have ev : ∀ᶠ y in 𝓝 x0, ∀ v ∈ S, ∀ v' ∈ S, dot v x0 < dot v' x0 → dot v y < dot v' y := by
    rw [eventually_all_finset]; intro v _
    rw [eventually_all_finset]; intro v' _
    by_cases hlt : dot v x0 < dot v' x0
    · have hc : Continuous (fun y => dot v' y - dot v y) := by unfold dot; fun_prop
      filter_upwards [hc.continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < dot v' x0 - dot v x0 by linarith))] with y hy _
      linarith
    · exact Eventually.of_forall fun y h => absurd h hlt
  filter_upwards [ev] with y hy
  apply le_antisymm
  · obtain ⟨v, hv, hve⟩ := Finset.exists_mem_eq_sup' hne (fun v => dot v y)
    obtain ⟨v0, hv0, hv0e⟩ := Finset.exists_mem_eq_sup' hne (fun v => dot v x0)
    have hve' : hS S hne y = dot v y := hve
    have hv0e' : hS S hne x0 = dot v0 x0 := hv0e
    have hvmax : dot v x0 = hS S hne x0 := by
      have u1 : dot v x0 ≤ hS S hne x0 := Finset.le_sup' (fun v => dot v x0) hv
      refine le_antisymm u1 ?_
      rw [hv0e']
      by_contra hlt
      push Not at hlt
      have h1 := hy v hv v0 hv0 hlt
      have h2 : dot v0 y ≤ hS S hne y := Finset.le_sup' (fun v => dot v y) hv0
      linarith
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := hseg v hv hvmax
    rw [hve']
    have e : dot (p + θ • (q - p)) y = (1 - θ) * dot p y + θ * dot q y := by
      simp [dot]; ring
    rw [e]
    have m1 := le_max_left (dot p y) (dot q y)
    have m2 := le_max_right (dot p y) (dot q y)
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 m1), mul_nonneg hθ0 (sub_nonneg.2 m2)]
  · exact max_le (le_hS hne hp y) (le_hS hne hq y)

noncomputable def TlF (x0 z : ℝ × ℝ) : ℝ × ℝ :=
  ((x0.1 * z.1 - x0.2 * z.2) / (x0.1 ^ 2 + x0.2 ^ 2),
    (x0.2 * z.1 + x0.1 * z.2) / (x0.1 ^ 2 + x0.2 ^ 2))

noncomputable def Tl (x0 : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := TlF x0
  map_add' a b := by ext <;> simp [TlF] <;> ring
  map_smul' c a := by ext <;> simp [TlF] <;> ring

lemma Tl_apply (x0 z : ℝ × ℝ) : Tl x0 z = TlF x0 z := rfl

def Tf (x0 v : ℝ × ℝ) : ℝ × ℝ := (dot v x0, x0.1 * v.2 - x0.2 * v.1)

lemma N_pos {x0 : ℝ × ℝ} (h : x0 ≠ 0) : 0 < x0.1 ^ 2 + x0.2 ^ 2 := by
  by_contra hle
  push Not at hle
  have ha : x0.1 ^ 2 = 0 := by nlinarith [sq_nonneg x0.1, sq_nonneg x0.2]
  have hb : x0.2 ^ 2 = 0 := by nlinarith [sq_nonneg x0.1, sq_nonneg x0.2]
  exact h (Prod.ext (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ha)
    (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb))

lemma Tl_Tf {x0 : ℝ × ℝ} (h : x0 ≠ 0) (v : ℝ × ℝ) : Tl x0 (Tf x0 v) = v := by
  have hN := (N_pos h).ne'
  ext <;> simp [Tl_apply, TlF, Tf, dot] <;> field_simp <;> ring

lemma Tf_Tl {x0 : ℝ × ℝ} (h : x0 ≠ 0) (z : ℝ × ℝ) : Tf x0 (Tl x0 z) = z := by
  have hN := (N_pos h).ne'
  ext <;> simp [Tl_apply, TlF, Tf, dot] <;> field_simp <;> ring

noncomputable def H (x0 : ℝ × ℝ) (h : x0 ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := Tl x0
  invFun := Tf x0
  left_inv z := Tf_Tl h z
  right_inv v := Tl_Tf h v
  continuous_toFun := (Tl x0).continuous_of_finiteDimensional
  continuous_invFun := by unfold Tf dot; fun_prop

lemma good_pre {x0 : ℝ × ℝ} (h : x0 ≠ 0) {Q : Set (ℝ × ℝ)} (hc : IsCompact Q) (hv : Convex ℝ Q)
    (hi : (interior Q).Nonempty) : Good (Tl x0 ⁻¹' Q) where
  cpt := (H x0 h).isCompact_preimage.2 hc
  cvx := hv.linear_preimage (Tl x0)
  int := by
    have e := (H x0 h).preimage_interior Q
    change Tl x0 ⁻¹' interior Q = interior (Tl x0 ⁻¹' Q) at e
    rw [← e]
    obtain ⟨z, hz⟩ := hi
    exact ⟨Tf x0 z, by simpa [Tl_Tf h] using hz⟩

lemma seg_aux (x0 : ℝ × ℝ) (s lo hi t : ℝ) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      Tl x0 (s, t) = Tl x0 (s, lo) + θ • (Tl x0 (s, hi) - Tl x0 (s, lo)) := by
  rcases (h1.trans h2).eq_or_lt with e | hlt
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    have : t = lo := le_antisymm (by rw [e]; exact h2) h1
    simp [this]
  · refine ⟨(t - lo) / (hi - lo), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), ?_⟩
    rw [← map_sub, ← map_smul, ← map_add]
    congr 1
    have hne : hi - lo ≠ 0 := by linarith
    ext
    · simp
    · simp; field_simp; ring

lemma local_lin {S : Finset (ℝ × ℝ)} (hne : S.Nonempty) {x0 : ℝ × ℝ} (hx0 : x0 ≠ 0)
    (hK : Good (Tl x0 ⁻¹' convexHull ℝ (S : Set (ℝ × ℝ))))
    (heq : len (Tl x0 ⁻¹' convexHull ℝ (S : Set (ℝ × ℝ)))
        (aK (Tl x0 ⁻¹' convexHull ℝ (S : Set (ℝ × ℝ)))) =
      len (Tl x0 ⁻¹' convexHull ℝ (S : Set (ℝ × ℝ)))
        (bK (Tl x0 ⁻¹' convexHull ℝ (S : Set (ℝ × ℝ))))) :
    ∃ V, ∀ᶠ y in 𝓝 x0, hS S hne y - hS S hne (-y) = dot V y := by
  set P := convexHull ℝ (S : Set (ℝ × ℝ)) with hP
  set K := Tl x0 ⁻¹' P with hKd
  have hfst : ∀ z : ℝ × ℝ, z.1 = dot (Tl x0 z) x0 := fun z =>
    (congrArg Prod.fst (Tf_Tl hx0 z)).symm
  have hTf : ∀ v ∈ P, Tf x0 v ∈ K := fun v hv => by
    show Tl x0 (Tf x0 v) ∈ P
    rw [Tl_Tf hx0]; exact hv
  obtain ⟨v0, hv0, hv0e⟩ := Finset.exists_mem_eq_sup' hne (fun v => dot v x0)
  obtain ⟨v1, hv1, hv1e⟩ := Finset.exists_mem_eq_sup' hne (fun v => dot v (-x0))
  have hv0e' : hS S hne x0 = dot v0 x0 := hv0e
  have hv1e' : hS S hne (-x0) = dot v1 (-x0) := hv1e
  have dneg : ∀ p x : ℝ × ℝ, dot p (-x) = - dot p x := fun p x => by simp [dot]; ring
  have hb : bK K = dot v0 x0 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨Tf x0 v0, hTf _ (subset_convexHull ℝ _ hv0), rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hfst z, ← hv0e']
    exact le_hS hne hz x0
  have ha : aK K = dot v1 x0 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨Tf x0 v1, hTf _ (subset_convexHull ℝ _ hv1), rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hfst z]
    have := le_hS hne hz (-x0)
    rw [hv1e', dneg, dneg] at this
    linarith
  have hab := hK.lt
  have hbI : bK K ∈ Icc (aK K) (bK K) := right_mem_Icc.2 hab.le
  have haI : aK K ∈ Icc (aK K) (bK K) := left_mem_Icc.2 hab.le
  have hseg : ∀ s ∈ Icc (aK K) (bK K), ∀ v ∈ S, dot v x0 = s →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        v = Tl x0 (s, lo K s) + θ • (Tl x0 (s, hi K s) - Tl x0 (s, lo K s)) := by
    intro s hs v hv hvs
    have e : ((s, (Tf x0 v).2) : ℝ × ℝ) = Tf x0 v := Prod.ext hvs.symm rfl
    have hmem : (Tf x0 v).2 ∈ sl K s := by
      have := hTf v (subset_convexHull ℝ _ hv)
      rw [← e] at this; exact this
    rw [hK.sl_eq hs] at hmem
    obtain ⟨θ, h0, h1, he⟩ := seg_aux x0 s (lo K s) (hi K s) _ hmem.1 hmem.2
    refine ⟨θ, h0, h1, ?_⟩
    rw [← he, e, Tl_Tf hx0]
  have hmemlo : ∀ s ∈ Icc (aK K) (bK K), Tl x0 (s, lo K s) ∈ P := fun s hs =>
    (hK.sl_cpt s).sInf_mem (hK.sl_ne hs)
  have hmemhi : ∀ s ∈ Icc (aK K) (bK K), Tl x0 (s, hi K s) ∈ P := fun s hs =>
    (hK.sl_cpt s).sSup_mem (hK.sl_ne hs)
  have e1 := loc hne (x0 := x0) (hmemlo _ hbI) (hmemhi _ hbI) (fun v hv hvx =>
    hseg _ hbI v hv (by rw [hb, hvx, hv0e']))
  have e2 := loc hne (x0 := -x0) (hmemlo _ haI) (hmemhi _ haI) (fun v hv hvx =>
    hseg _ haI v hv (by rw [ha]; rw [hv1e', dneg, dneg] at hvx; linarith))
  have e2' : ∀ᶠ y in 𝓝 x0, hS S hne (-y) = max (dot (Tl x0 (aK K, lo K (aK K))) (-y))
      (dot (Tl x0 (aK K, hi K (aK K))) (-y)) := by
    have : Tendsto (fun y : ℝ × ℝ => -y) (𝓝 x0) (𝓝 (-x0)) := continuous_neg.tendsto x0
    exact this.eventually e2
  set N := x0.1 ^ 2 + x0.2 ^ 2 with hN
  set L := hi K (bK K) - lo K (bK K) with hLd
  have hL : hi K (aK K) - lo K (aK K) = L := by
    rw [← hK.len_eq haI, heq, hK.len_eq hbI]
  have hdiff : ∀ s lo hi : ℝ, ∀ y, dot (Tl x0 (s, hi)) y =
      dot (Tl x0 (s, lo)) y + (hi - lo) * ((x0.1 * y.2 - x0.2 * y.1) / N) := by
    intro s lo hi y; simp only [Tl_apply, TlF, dot]; ring
  refine ⟨Tl x0 (bK K, lo K (bK K)) + Tl x0 (aK K, lo K (aK K)) + (L / N) • (-x0.2, x0.1), ?_⟩
  filter_upwards [e1, e2'] with y h1 h2
  have hV : dot (Tl x0 (bK K, lo K (bK K)) + Tl x0 (aK K, lo K (aK K)) +
      (L / N) • (-x0.2, x0.1)) y = dot (Tl x0 (bK K, lo K (bK K))) y +
      dot (Tl x0 (aK K, lo K (aK K))) y + L * ((x0.1 * y.2 - x0.2 * y.1) / N) := by
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h1, h2, dneg, dneg, hdiff _ (lo K (bK K)) (hi K (bK K)) y,
    hdiff _ (lo K (aK K)) (hi K (aK K)) y, hL, hV]
  rcases le_total 0 (L * ((x0.1 * y.2 - x0.2 * y.1) / N)) with hk | hk <;>
    simp only [max_def] <;> split_ifs <;> linarith

noncomputable def lin (V : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  V.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + V.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma lin_apply (V y : ℝ × ℝ) : lin V y = dot V y := by simp [lin, dot]

lemma glob {φ : ℝ × ℝ → ℝ} (hodd : ∀ y, φ (-y) = -φ y)
    (hloc : ∀ x ≠ 0, ∃ V, ∀ᶠ y in 𝓝 x, φ y = dot V y) : ∃ V, ∀ y, φ y = dot V y := by
  set s : Set (ℝ × ℝ) := {0}ᶜ with hs
  have hso : IsOpen s := isOpen_compl_singleton
  have hsc : IsPreconnected s := (isConnected_compl_singleton_of_one_lt_rank
    (by rw [rank_prod', Module.rank_self]; norm_num) 0).isPreconnected
  have hd : ∀ x ∈ s, ∃ V, ∀ᶠ z in 𝓝 x, HasFDerivAt φ (lin V) z := by
    intro x hx
    obtain ⟨V, hV⟩ := hloc x hx
    refine ⟨V, ?_⟩
    filter_upwards [hV.eventually_nhds] with z hz
    exact (lin V).hasFDerivAt.congr_of_eventuallyEq (hz.mono fun w hw => by rw [hw, lin_apply])
  have hD : ∀ x ∈ s, HasFDerivAt (fderiv ℝ φ) (0 : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) x := by
    intro x hx
    obtain ⟨V, hV⟩ := hd x hx
    exact (hasFDerivAt_const (lin V) x).congr_of_eventuallyEq (hV.mono fun z hz => hz.fderiv)
  have h10 : ((1, 0) : ℝ × ℝ) ∈ s := by simp [hs]
  have hconst : ∀ x ∈ s, fderiv ℝ φ x = fderiv ℝ φ (1, 0) := fun x hx =>
    hso.is_const_of_fderiv_eq_zero hsc
      (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z hz).fderiv) hx h10
  set L := fderiv ℝ φ (1, 0) with hLd
  have hdiff : ∀ x ∈ s, HasFDerivAt φ L x := fun x hx => by
    obtain ⟨V, hV⟩ := hd x hx
    have := hV.self_of_nhds
    rw [← hconst x hx, this.fderiv]; exact this
  have hψ : ∀ x ∈ s, φ x - L x = φ (1, 0) - L (1, 0) := fun x hx =>
    hso.is_const_of_fderiv_eq_zero (f := fun x => φ x - L x) hsc
      (fun z hz => ((hdiff z hz).sub L.hasFDerivAt).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [Pi.zero_apply, (show HasFDerivAt (fun x => φ x - L x) (L - L) z from
        (hdiff z hz).sub L.hasFDerivAt).fderiv, sub_self]) hx h10
  have hC : φ (1, 0) - L (1, 0) = 0 := by
    have := hψ (-(1, 0)) (by simp [hs])
    rw [hodd, map_neg] at this
    linarith
  refine ⟨(L (1, 0), L (0, 1)), fun y => ?_⟩
  have hL : L y = dot (L (1, 0), L (0, 1)) y := by
    have : y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; simp [dot]; ring
  by_cases hy : y = 0
  · subst hy
    have := hodd 0
    rw [neg_zero] at this
    simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    linarith
  · have := hψ y hy
    rw [← hL]; linarith

lemma sym_of {S : Finset (ℝ × ℝ)} (hne : S.Nonempty) (V : ℝ × ℝ)
    (hV : ∀ y, hS S hne y - hS S hne (-y) = dot V y) :
    ∀ z ∈ convexHull ℝ (S : Set (ℝ × ℝ)), (2 : ℝ) • ((1 / 2 : ℝ) • V) - z ∈
      convexHull ℝ (S : Set (ℝ × ℝ)) := by
  intro z hz
  rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  by_contra hn
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isCompact_convexHull ℝ S.finite_toSet).isClosed hn
  set y : ℝ × ℝ := (f (1, 0), f (0, 1)) with hy
  have hfy : ∀ p : ℝ × ℝ, f p = dot p y := fun p => by
    have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; simp [dot, hy]
  obtain ⟨v, hv, hve⟩ := Finset.exists_mem_eq_sup' hne (fun v => dot v y)
  have hve' : hS S hne y = dot v y := hve
  have h1 : hS S hne y < u := by
    rw [hve', ← hfy]; exact hf v (subset_convexHull ℝ _ hv)
  have h2 := le_hS hne hz (-y)
  have h3 := hV y
  rw [hfy] at hu
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at hu h2 h3
  nlinarith

end M381781

open M381781 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381781.main) := by
  rintro ⟨P, hPc, hPi, hPz, n, Q, hQ, hU, hd⟩
  apply hPz
  choose T hT hTi using fun i => (hQ i).1
  choose c hc using fun i => (hQ i).2
  set S : Finset (ℝ × ℝ) := Finset.univ.biUnion T with hSdef
  have hPS : P = convexHull ℝ (S : Set (ℝ × ℝ)) := by
    apply Subset.antisymm
    · rw [← hU]
      refine iUnion_subset fun i => ?_
      rw [hT i]
      exact convexHull_mono (fun x hx => by
        simp only [hSdef, Finset.coe_biUnion, Finset.coe_univ, mem_iUnion]
        exact ⟨i, by simp, hx⟩)
    · refine convexHull_min (fun x hx => ?_) hPc
      simp only [hSdef, Finset.coe_biUnion, mem_iUnion] at hx
      obtain ⟨i, _, hi⟩ := hx
      rw [← hU]
      exact mem_iUnion.2 ⟨i, hT i ▸ subset_convexHull ℝ _ hi⟩
  refine ⟨⟨S, hPS, hPi⟩, ?_⟩
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.coe_empty, convexHull_empty] at hPS
    obtain ⟨z, hz⟩ := hPi
    rw [hPS] at hz
    exact interior_subset hz
  have hPcpt : IsCompact P := hPS ▸ Set.Finite.isCompact_convexHull ℝ S.finite_toSet
  have hQcpt : ∀ i, IsCompact (Q i) := fun i =>
    (hT i) ▸ Set.Finite.isCompact_convexHull ℝ (T i).finite_toSet
  have hQcvx : ∀ i, Convex ℝ (Q i) := fun i => (hT i) ▸ convex_convexHull ℝ _
  have hloc : ∀ x0 ≠ (0 : ℝ × ℝ), ∃ V, ∀ᶠ y in 𝓝 x0,
      hS S hne y - hS S hne (-y) = dot V y := by
    intro x0 hx0
    have hQ' : ∀ i, Good (Tl x0 ⁻¹' Q i) := fun i =>
      good_pre hx0 (hQcpt i) (hQcvx i) (hTi i)
    have hK : Good (⋃ i, Tl x0 ⁻¹' Q i) := by
      rw [← preimage_iUnion, hU]; exact good_pre hx0 hPcpt hPc hPi
    have hd' : Pairwise fun i j =>
        Disjoint (interior (Tl x0 ⁻¹' Q i)) (interior (Tl x0 ⁻¹' Q j)) := by
      intro i j hij
      have e : ∀ k, Tl x0 ⁻¹' interior (Q k) = interior (Tl x0 ⁻¹' Q k) := fun k =>
        (H x0 hx0).preimage_interior (Q k)
      rw [← e i, ← e j]
      exact (hd hij).preimage _
    have hsym : ∀ i, len (Tl x0 ⁻¹' Q i) (aK (Tl x0 ⁻¹' Q i)) =
        len (Tl x0 ⁻¹' Q i) (bK (Tl x0 ⁻¹' Q i)) := by
      intro i
      refine (hQ' i).sym (c := Tf x0 (c i)) fun z hz => ?_
      show Tl x0 ((2 : ℝ) • Tf x0 (c i) - z) ∈ Q i
      rw [map_sub, map_smul, Tl_Tf hx0]
      exact hc i _ hz
    have heq := key (fun i => Tl x0 ⁻¹' Q i) hQ' hK hd' hsym
    rw [← preimage_iUnion, hU, hPS] at heq hK
    exact local_lin hne hx0 hK heq
  obtain ⟨V, hV⟩ := glob (φ := fun y => hS S hne y - hS S hne (-y))
    (fun y => by simp only [neg_neg]; ring) hloc
  exact ⟨(1 / 2 : ℝ) • V, by rw [hPS]; exact sym_of hne V hV⟩
