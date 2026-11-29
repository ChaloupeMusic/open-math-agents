import OMAStatements.S_mo_355521

open OMA.S_mo_355521

/-- The sources of the four embeddings, as subsets of `ℕ × ℕ`. -/
private def srcSet : Fin 4 → Set (ℕ × ℕ) :=
  ![∅, {(1, 0), (0, 1)}, {(1, 0), (0, 1)}, {(0, 1), (1, 0), (1, 2), (2, 1)}]

/-- The point added by each embedding. -/
private def newPt : Fin 4 → ℕ × ℕ := ![(0, 0), (0, 0), (1, 1), (1, 1)]

private def tgtSet (i : Fin 4) : Set (ℕ × ℕ) := insert (newPt i) (srcSet i)

private def incl (i : Fin 4) : srcSet i ↪o tgtSet i :=
  OrderEmbedding.ofMapLEIff (Set.inclusion (Set.subset_insert _ _)) (fun _ _ => Iff.rfl)

private lemma finite_src (i : Fin 4) : Finite (srcSet i) := by
  fin_cases i <;> simp [srcSet] <;> infer_instance

private lemma finite_tgt (i : Fin 4) : Finite (tgtSet i) := by
  have := finite_src i
  exact Set.Finite.to_subtype ((Set.toFinite (srcSet i)).insert _)

/-- Extending a monotone map from `S` to `insert c S` by a value `m` placed correctly. -/
private lemma extend {P L : Type} [PartialOrder P] [PartialOrder L] (S : Set P) (c : P)
    (f : S →o L) (m : L) (h1 : ∀ s (hs : s ∈ S), s ≤ c → f ⟨s, hs⟩ ≤ m)
    (h2 : ∀ s (hs : s ∈ S), c ≤ s → m ≤ f ⟨s, hs⟩) :
    ∃ g : (insert c S : Set P) →o L,
      ∀ a, g (Set.inclusion (Set.subset_insert c S) a) = f a := by
  classical
  let g0 : ↥(insert c S : Set P) → L := fun u => if h : u.1 ∈ S then f ⟨u.1, h⟩ else m
  have hc : ∀ u : (insert c S : Set P), u.1 ∉ S → u.1 = c := by
    intro u hu
    rcases u.2 with h | h
    · exact h
    · exact absurd h hu
  refine ⟨⟨g0, ?_⟩, ?_⟩
  · intro u v huv
    simp only [g0]
    by_cases hu : u.1 ∈ S <;> by_cases hv : v.1 ∈ S <;> simp only [hu, hv, dite_true, dite_false]
    · exact f.monotone huv
    · exact h1 _ hu ((show u.1 ≤ v.1 from huv).trans (hc v hv).le)
    · exact h2 _ hv ((hc u hu).symm.le.trans (show u.1 ≤ v.1 from huv))
    · exact le_rfl
  · intro a
    exact dif_pos a.2

/-- A finite nonempty directed set has a greatest element. -/
private lemma exists_greatest {L : Type} [PartialOrder L] (D : Set L) (hfin : D.Finite)
    (hne : D.Nonempty) (hdir : ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, x ≤ z ∧ y ≤ z) :
    ∃ m ∈ D, ∀ d ∈ D, d ≤ m := by
  obtain ⟨m, hm⟩ := hfin.exists_maximal hne
  refine ⟨m, hm.prop, fun d hd => ?_⟩
  obtain ⟨z, hz, hmz, hdz⟩ := hdir m hm.prop d hd
  exact hdz.trans (hm.2 hz hmz)

private lemma exists_least {L : Type} [PartialOrder L] (D : Set L) (hfin : D.Finite)
    (hne : D.Nonempty) (hdir : ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, z ≤ x ∧ z ≤ y) :
    ∃ m ∈ D, ∀ d ∈ D, m ≤ d := by
  obtain ⟨m, hm⟩ := hfin.exists_minimal hne
  refine ⟨m, hm.prop, fun d hd => ?_⟩
  obtain ⟨z, hz, hzm, hzd⟩ := hdir m hm.prop d hd
  exact (hm.2 hz hzm).trans hzd

/-- The four lifting conditions, read directly on `L`, make a finite poset a lattice. -/
private lemma lattice_of_conditions {L : Type} [Finite L] [PartialOrder L] (h0 : Nonempty L)
    (h1 : ∀ a b : L, ∃ c, c ≤ a ∧ c ≤ b) (h2 : ∀ a b : L, ∃ c, a ≤ c ∧ b ≤ c)
    (h3 : ∀ x y p q : L, x ≤ p → x ≤ q → y ≤ p → y ≤ q →
      ∃ c, x ≤ c ∧ y ≤ c ∧ c ≤ p ∧ c ≤ q) : IsLatticePoset L := by
  refine ⟨h0, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨m, ⟨hma, hmb⟩, hm⟩ := exists_least {c | a ≤ c ∧ b ≤ c} (Set.toFinite _)
      (h2 a b) (fun u hu v hv => by
        obtain ⟨z, h1, h2, h3, h4⟩ := h3 a b u v hu.1 hv.1 hu.2 hv.2
        exact ⟨z, ⟨h1, h2⟩, h3, h4⟩)
    refine ⟨m, ?_, fun l hl => hm l ⟨hl (by simp), hl (by simp)⟩⟩
    intro z hz
    rcases hz with rfl | rfl
    · exact hma
    · exact hmb
  · obtain ⟨m, ⟨hma, hmb⟩, hm⟩ := exists_greatest {c | c ≤ a ∧ c ≤ b} (Set.toFinite _)
      (h1 a b) (fun u hu v hv => by
        obtain ⟨z, h1, h2, h3, h4⟩ := h3 u v a b hu.1 hu.2 hv.1 hv.2
        exact ⟨z, ⟨h3, h4⟩, h1, h2⟩)
    refine ⟨m, ?_, fun l hl => hm l ⟨hl (by simp), hl (by simp)⟩⟩
    intro z hz
    rcases hz with rfl | rfl
    · exact hma
    · exact hmb

private lemma src0 : srcSet 0 = ∅ := rfl
private lemma src1 : srcSet 1 = {(1, 0), (0, 1)} := rfl
private lemma src2 : srcSet 2 = {(1, 0), (0, 1)} := rfl
private lemma src3 : srcSet 3 = {(0, 1), (1, 0), (1, 2), (2, 1)} := rfl

/-- Lifting against `∅ → 1` gives an element. -/
private lemma cond0 {L : Type} [PartialOrder L] (h : HasRightLifting L (incl 0)) : Nonempty L := by
  let f : srcSet 0 →o L := ⟨fun u => absurd u.2 (by simp [src0]), fun u => absurd u.2 (by simp [src0])⟩
  obtain ⟨g, -⟩ := h f
  exact ⟨g ⟨newPt 0, Set.mem_insert _ _⟩⟩

/-- On the discrete two-point poset every map is monotone. -/
private lemma two_le {u v : srcSet 1} (huv : u ≤ v) : u = v := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  rw [src1] at hu hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp_all [Subtype.mk_le_mk, Prod.mk_le_mk]

private lemma tle {i : Fin 4} {s t : ℕ × ℕ} (hs : s ∈ tgtSet i) (ht : t ∈ tgtSet i) (h : s ≤ t) :
    (⟨s, hs⟩ : tgtSet i) ≤ ⟨t, ht⟩ := h

private lemma cond1 {L : Type} [PartialOrder L] (h : HasRightLifting L (incl 1)) (a b : L) :
    ∃ c, c ≤ a ∧ c ≤ b := by
  classical
  have ha : ((1, 0) : ℕ × ℕ) ∈ srcSet 1 := by simp [src1]
  have hb : ((0, 1) : ℕ × ℕ) ∈ srcSet 1 := by simp [src1]
  let f : srcSet 1 →o L := ⟨fun u => if u.1 = (1, 0) then a else b,
    fun u v huv => by rw [two_le huv]⟩
  obtain ⟨g, hg⟩ := h f
  refine ⟨g ⟨newPt 1, Set.mem_insert _ _⟩, ?_, ?_⟩
  · exact (g.monotone (tle _ (Set.mem_insert_of_mem _ ha) (by simp [newPt]))).trans_eq
      ((hg ⟨(1, 0), ha⟩).trans
        (show (if ((1, 0) : ℕ × ℕ) = (1, 0) then a else b) = a from if_pos rfl))
  · exact (g.monotone (tle _ (Set.mem_insert_of_mem _ hb) (by simp [newPt]))).trans_eq
      ((hg ⟨(0, 1), hb⟩).trans
        (show (if ((0, 1) : ℕ × ℕ) = (1, 0) then a else b) = b from if_neg (by simp)))

private lemma cond2 {L : Type} [PartialOrder L] (h : HasRightLifting L (incl 2)) (a b : L) :
    ∃ c, a ≤ c ∧ b ≤ c := by
  classical
  have ha : ((1, 0) : ℕ × ℕ) ∈ srcSet 2 := by simp [src2]
  have hb : ((0, 1) : ℕ × ℕ) ∈ srcSet 2 := by simp [src2]
  let f : srcSet 2 →o L := ⟨fun u => if u.1 = (1, 0) then a else b,
    fun u v huv => by rw [two_le huv]⟩
  obtain ⟨g, hg⟩ := h f
  have ea : g ⟨(1, 0), Set.mem_insert_of_mem _ ha⟩ = a := (hg ⟨(1, 0), ha⟩).trans
    (show (if ((1, 0) : ℕ × ℕ) = (1, 0) then a else b) = a from if_pos rfl)
  have eb : g ⟨(0, 1), Set.mem_insert_of_mem _ hb⟩ = b := (hg ⟨(0, 1), hb⟩).trans
    (show (if ((0, 1) : ℕ × ℕ) = (1, 0) then a else b) = b from if_neg (by simp))
  refine ⟨g ⟨newPt 2, Set.mem_insert _ _⟩, ?_, ?_⟩
  · exact ea ▸ g.monotone (tle _ _ (by simp [newPt]))
  · exact eb ▸ g.monotone (tle _ _ (by simp [newPt]))

private lemma cond3 {L : Type} [PartialOrder L] (h : HasRightLifting L (incl 3)) (x y p q : L)
    (hxp : x ≤ p) (hxq : x ≤ q) (hyp : y ≤ p) (hyq : y ≤ q) :
    ∃ c, x ≤ c ∧ y ≤ c ∧ c ≤ p ∧ c ≤ q := by
  classical
  have hx : ((0, 1) : ℕ × ℕ) ∈ srcSet 3 := by simp [src3]
  have hy : ((1, 0) : ℕ × ℕ) ∈ srcSet 3 := by simp [src3]
  have hp : ((1, 2) : ℕ × ℕ) ∈ srcSet 3 := by simp [src3]
  have hq : ((2, 1) : ℕ × ℕ) ∈ srcSet 3 := by simp [src3]
  let f0 : srcSet 3 → L := fun u =>
    if u.1 = (0, 1) then x else if u.1 = (1, 0) then y else if u.1 = (1, 2) then p else q
  have hf : Monotone f0 := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    have huv' : u ≤ v := huv
    rw [src3] at hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp_all [f0, Prod.mk_le_mk]
  obtain ⟨g, hg⟩ := h ⟨f0, hf⟩
  have ex : g ⟨(0, 1), Set.mem_insert_of_mem _ hx⟩ = x := (hg ⟨(0, 1), hx⟩).trans (by simp [f0])
  have ey : g ⟨(1, 0), Set.mem_insert_of_mem _ hy⟩ = y := (hg ⟨(1, 0), hy⟩).trans (by simp [f0])
  have ep : g ⟨(1, 2), Set.mem_insert_of_mem _ hp⟩ = p := (hg ⟨(1, 2), hp⟩).trans (by simp [f0])
  have eq : g ⟨(2, 1), Set.mem_insert_of_mem _ hq⟩ = q := (hg ⟨(2, 1), hq⟩).trans (by simp [f0])
  refine ⟨g ⟨newPt 3, Set.mem_insert _ _⟩, ?_, ?_, ?_, ?_⟩
  · exact ex ▸ g.monotone (tle _ _ (by simp [newPt]))
  · exact ey ▸ g.monotone (tle _ _ (by simp [newPt]))
  · exact ep ▸ g.monotone (tle _ _ (by simp [newPt]))
  · exact eq ▸ g.monotone (tle _ _ (by simp [newPt]))

private lemma lift0 {L : Type} [PartialOrder L] (hL : Nonempty L) : HasRightLifting L (incl 0) := by
  intro f
  obtain ⟨m⟩ := hL
  exact extend (srcSet 0) (newPt 0) f m (fun s hs => absurd hs (by simp [src0]))
    (fun s hs => absurd hs (by simp [src0]))

private lemma lift1 {L : Type} [PartialOrder L] (hL : IsLatticePoset L) : HasRightLifting L (incl 1) := by
  intro f
  have ha : ((1, 0) : ℕ × ℕ) ∈ srcSet 1 := by simp [src1]
  have hb : ((0, 1) : ℕ × ℕ) ∈ srcSet 1 := by simp [src1]
  obtain ⟨m, hm⟩ := (hL.2 (f ⟨(1, 0), ha⟩) (f ⟨(0, 1), hb⟩)).2
  refine extend (srcSet 1) (newPt 1) f m (fun s hs hle => ?_) (fun s hs hle => ?_)
  · have hs' := hs
    rw [src1] at hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl <;> simp [newPt] at hle
  · have hs' := hs
    rw [src1] at hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl
    · exact hm.1 (by simp)
    · exact hm.1 (by simp)

private lemma lift2 {L : Type} [PartialOrder L] (hL : IsLatticePoset L) : HasRightLifting L (incl 2) := by
  intro f
  have ha : ((1, 0) : ℕ × ℕ) ∈ srcSet 2 := by simp [src2]
  have hb : ((0, 1) : ℕ × ℕ) ∈ srcSet 2 := by simp [src2]
  obtain ⟨m, hm⟩ := (hL.2 (f ⟨(1, 0), ha⟩) (f ⟨(0, 1), hb⟩)).1
  refine extend (srcSet 2) (newPt 2) f m (fun s hs hle => ?_) (fun s hs hle => ?_)
  · have hs' := hs
    rw [src2] at hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl
    · exact hm.1 (by simp)
    · exact hm.1 (by simp)
  · have hs' := hs
    rw [src2] at hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl <;> simp [newPt] at hle

private lemma lift3 {L : Type} [PartialOrder L] (hL : IsLatticePoset L) : HasRightLifting L (incl 3) := by
  intro f
  have hx : ((0, 1) : ℕ × ℕ) ∈ srcSet 3 := by simp [src3]
  have hy : ((1, 0) : ℕ × ℕ) ∈ srcSet 3 := by simp [src3]
  obtain ⟨m, hm⟩ := (hL.2 (f ⟨(0, 1), hx⟩) (f ⟨(1, 0), hy⟩)).1
  refine extend (srcSet 3) (newPt 3) f m (fun s hs hle => ?_) (fun s hs hle => ?_)
  · have hs' := hs
    rw [src3] at hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact hm.1 (by simp)
    · exact hm.1 (by simp)
    · simp [newPt] at hle
    · simp [newPt] at hle
  · have hs' := hs
    rw [src3] at hs'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · simp [newPt] at hle
    · simp [newPt] at hle
    all_goals
      refine hm.2 ?_
      intro z hz
      rcases hz with rfl | rfl <;> apply f.monotone <;> rw [Subtype.mk_le_mk] <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_355521.main := by
  refine ⟨4, fun i => srcSet i, fun i => tgtSet i, finite_src, finite_tgt,
    fun i => inferInstance, fun i => inferInstance, incl, ?_⟩
  intro L _ _
  constructor
  · intro hL i
    fin_cases i
    · exact lift0 hL.1
    · exact lift1 hL
    · exact lift2 hL
    · exact lift3 hL
  · intro h
    exact lattice_of_conditions (cond0 (h 0)) (cond1 (h 1)) (cond2 (h 2)) (cond3 (h 3))
