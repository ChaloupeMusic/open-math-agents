import OMAStatements.S_mo_309897

open Filter Topology OMA.S_mo_309897

/-- Two cluster points of a real function along `𝓝[O] x`, `O` open, in an extremally
disconnected space, coincide. -/
private theorem mapClusterPt_unique {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X]
    {O : Set X} (hO : IsOpen O) {φ : X → ℝ} (hφ : ContinuousOn φ O) (x : X) :
    ∀ a b : EReal, MapClusterPt a (𝓝[O] x) (fun y => (φ y : EReal)) →
      MapClusterPt b (𝓝[O] x) (fun y => (φ y : EReal)) → ¬ a < b := by
  intro a b ha hb hab
  obtain ⟨r, har, hrb⟩ := exists_between hab
  have hφE : ContinuousOn (fun y => (φ y : EReal)) O :=
    continuous_coe_real_ereal.comp_continuousOn hφ
  have hA : IsOpen (O ∩ (fun y => (φ y : EReal)) ⁻¹' Set.Iio r) :=
    hφE.isOpen_inter_preimage hO isOpen_Iio
  have hB : IsOpen (O ∩ (fun y => (φ y : EReal)) ⁻¹' Set.Ioi r) :=
    hφE.isOpen_inter_preimage hO isOpen_Ioi
  have hd : Disjoint (O ∩ (fun y => (φ y : EReal)) ⁻¹' Set.Iio r)
      (O ∩ (fun y => (φ y : EReal)) ⁻¹' Set.Ioi r) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, h1⟩ ⟨_, h2⟩
    have h1' : (φ y : EReal) < r := h1
    have h2' : r < (φ y : EReal) := h2
    exact lt_asymm h1' h2'
  have key : ∀ (c : EReal) (s : Set EReal), IsOpen s → c ∈ s →
      MapClusterPt c (𝓝[O] x) (fun y => (φ y : EReal)) →
      x ∈ closure (O ∩ (fun y => (φ y : EReal)) ⁻¹' s) := by
    intro c s hs hc hcl
    have hfr := (mapClusterPt_iff_frequently.1 hcl) s (hs.mem_nhds hc)
    rw [mem_closure_iff_frequently]
    rw [Filter.Frequently, nhdsWithin, Filter.eventually_inf_principal] at hfr
    refine fun h => hfr (h.mono fun y hy hyO hys => hy ⟨hyO, hys⟩)
  have h1 := key a _ isOpen_Iio har ha
  have h2 := key b _ isOpen_Ioi hrb hb
  exact Set.disjoint_left.1
    (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hd hA hB) h1 h2

private theorem hasUniqueExtension {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X]
    {W : Set X} (hWc : IsClosed W) (hWi : interior W = ∅) {φ : X → ℝ}
    (hφ : ContinuousOn φ Wᶜ) : HasUniqueExtension W φ := by
  set O := Wᶜ with hOdef
  have hOo : IsOpen O := hWc.isOpen_compl
  have hOd : Dense O := interior_eq_empty_iff_dense_compl.1 hWi
  have hne : ∀ x, NeBot (𝓝[O] x) := fun x => mem_closure_iff_nhdsWithin_neBot.1 (hOd x)
  set φE : X → EReal := fun y => (φ y : EReal) with hφEdef
  have hφE : ContinuousOn φE O := continuous_coe_real_ereal.comp_continuousOn hφ
  have hlim : ∀ x, ∃ y, Tendsto φE (𝓝[O] x) (𝓝 y) := by
    intro x
    have := hne x
    obtain ⟨y, hy⟩ := (isCompact_univ (X := EReal)).exists_mapClusterPt
      (f := 𝓝[O] x) (u := φE) (by simp)
    refine ⟨y, tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_⟩
    rcases lt_trichotomy z y with h | h | h
    · exact absurd h (mapClusterPt_unique hOo hφ x z y hz hy.2)
    · exact h
    · exact absurd h (mapClusterPt_unique hOo hφ x y z hy.2 hz)
  set HE := extendFrom O φE with hHEdef
  have hHEc : Continuous HE := continuous_extendFrom hOd hlim
  have hHEO : ∀ x ∈ O, HE x = φE x := extendFrom_extends hφE
  have hHEt : ∀ x, Tendsto φE (𝓝[O] x) (𝓝 (HE x)) := fun x => tendsto_extendFrom (hlim x)
  set Z : Set X := HE ⁻¹' {⊥, ⊤} with hZdef
  have hZO : Z ⊆ W := by
    intro x hx
    by_contra hxW
    have := hHEO x hxW
    rcases hx with hx | hx
    · rw [hx] at this; exact EReal.coe_ne_bot _ this.symm
    · rw [hx] at this; exact EReal.coe_ne_top _ this.symm
  have hcoe : ∀ x ∉ Z, HE x = ((HE x).toReal : EReal) := by
    intro x hx
    simp only [hZdef, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact (EReal.coe_toReal hx.2 hx.1).symm
  -- the comparison lemma used for uniqueness and to check the limit condition
  have hcmp : ∀ Z' h', ExtendsOn W φ Z' h' →
      (∀ x ∉ Z', HE x = (h' x : EReal)) ∧ (∀ x ∈ Z', x ∈ Z) := by
    rintro Z' h' ⟨⟨hZ'c, -, hh'c, hh't⟩, hZ'W, hh'φ⟩
    have hOZ' : O ⊆ Z'ᶜ := fun y hy hyZ => hy (hZ'W hyZ)
    constructor
    · intro x hx
      have := hne x
      have hca : ContinuousAt h' x := hh'c.continuousAt (hZ'c.isOpen_compl.mem_nhds hx)
      have t1 : Tendsto h' (𝓝[O] x) (𝓝 (h' x)) := hca.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto φE (𝓝[O] x) (𝓝 (h' x : EReal)) := by
        refine (tendsto_nhdsWithin_congr (fun y hy => ?_) (EReal.tendsto_coe.2 t1))
        simp [hφEdef, hh'φ y hy]
      exact tendsto_nhds_unique (hHEt x) t2
    · intro x hx
      have := hne x
      by_contra hxZ
      have t1 : Tendsto (fun q => |h' q|) (𝓝[O] x) atTop :=
        (hh't x hx).mono_left (nhdsWithin_mono _ hOZ')
      have t2 : Tendsto φE (𝓝[O] x) (𝓝 ((HE x).toReal : EReal)) := hcoe x hxZ ▸ hHEt x
      have t3 : Tendsto φ (𝓝[O] x) (𝓝 (HE x).toReal) := EReal.tendsto_coe.1 t2
      have t4 : Tendsto (fun q => |h' q|) (𝓝[O] x) (𝓝 |(HE x).toReal|) := by
        refine tendsto_nhdsWithin_congr (fun y hy => ?_) t3.abs
        simp [hh'φ y hy]
      exact not_tendsto_atTop_of_tendsto_nhds t4 t1
  refine ⟨Z, fun x => (HE x).toReal, ⟨⟨?_, ?_, ?_, ?_⟩, hZO, ?_⟩, ?_⟩
  · exact (Set.toFinite ({⊥, ⊤} : Set EReal)).isClosed.preimage hHEc
  · exact Set.eq_empty_of_subset_empty (hWi ▸ interior_mono hZO)
  · intro x hx
    have : ContinuousAt EReal.toReal (HE x) := by
      refine EReal.continuousOn_toReal.continuousAt (IsOpen.mem_nhds ?_ ?_)
      · exact (Set.toFinite ({⊥, ⊤} : Set EReal)).isClosed.isOpen_compl
      · exact hx
    exact (this.comp hHEc.continuousAt).continuousWithinAt
  · intro p hp
    rw [tendsto_atTop]
    intro M
    have hev : ∀ᶠ q in 𝓝[Zᶜ] p, q ∉ Z := self_mem_nhdsWithin
    rcases hp with hp | hp
    · have : ∀ᶠ q in 𝓝[Zᶜ] p, HE q < ((-M : ℝ) : EReal) :=
        nhdsWithin_le_nhds (hHEc.continuousAt.eventually (gt_mem_nhds (hp ▸ EReal.bot_lt_coe _)))
      filter_upwards [this, hev] with q hq hqZ
      rw [hcoe q hqZ, EReal.coe_lt_coe_iff] at hq
      linarith [neg_le_abs (HE q).toReal]
    · have : ∀ᶠ q in 𝓝[Zᶜ] p, ((M : ℝ) : EReal) < HE q :=
        nhdsWithin_le_nhds (hHEc.continuousAt.eventually (lt_mem_nhds (hp ▸ EReal.coe_lt_top _)))
      filter_upwards [this, hev] with q hq hqZ
      rw [hcoe q hqZ, EReal.coe_lt_coe_iff] at hq
      exact (le_of_lt hq).trans (le_abs_self _)
  · intro x hx
    simp [hHEO x hx, hφEdef]
  · rintro Z' h' hext
    obtain ⟨h1, h2⟩ := hcmp Z' h' hext
    have hZZ' : Z' = Z := by
      ext x
      refine ⟨h2 x, fun hxZ => ?_⟩
      by_contra hx
      have := h1 x hx
      rcases hxZ with hxZ | hxZ
      · rw [hxZ] at this; exact EReal.coe_ne_bot _ this.symm
      · rw [hxZ] at this; exact EReal.coe_ne_top _ this.symm
    refine ⟨hZZ', fun x hx => ?_⟩
    show h' x = (HE x).toReal
    rw [h1 x (hZZ' ▸ hx)]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_309897.main := by
  intro X _ _ _ _ _ Zf Zg f g hf hg
  obtain ⟨hfc, hfi, hfo, -⟩ := hf
  obtain ⟨hgc, hgi, hgo, -⟩ := hg
  have hWc : IsClosed (Zf ∪ Zg) := hfc.union hgc
  have hWi : interior (Zf ∪ Zg) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hfc hgi, hfi]
  have hf' : ContinuousOn f (Zf ∪ Zg)ᶜ := hfo.mono (by intro x hx; simp_all)
  have hg' : ContinuousOn g (Zf ∪ Zg)ᶜ := hgo.mono (by intro x hx; simp_all)
  exact ⟨hasUniqueExtension hWc hWi (hf'.add hg'), hasUniqueExtension hWc hWi (hf'.mul hg')⟩
