import OMAStatements.S_mo_366383

/-! Proof of the count of digraphs with a unique Eulerian tour, following the bijection of
Antoine Labelle (https://mathoverflow.net/a/369951) with labelled pairs of parentheses. -/

open Nat

open Finset Function OMA.S_mo_366383 Fin.NatCast

namespace OMA.P366383

lemma rot_pow_apply {m : ℕ} (k : ℕ) (i : Fin (m + 1)) :
    (finRotate (m + 1) ^ k) i = i + (k : Fin (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
    push_cast; abel

/-- An Euler successor function: the next arc of a tour, seen as a single cycle on the arcs. -/
def EulerSucc {n : ℕ} (G : Digraph (Fin n)) (σ : Arc G → Arc G) : Prop :=
  (∀ e, (σ e).1.1 = e.1.2) ∧ ∀ e e', ∃ k, σ^[k] e = e'

lemma iterate_fin_succ {α : Type*} (f : α → α) (x : α) {m : ℕ} (hm : minimalPeriod f x = m + 1)
    (j : Fin (m + 1)) : f^[(j + 1 : Fin (m + 1)).val] x = f (f^[j.val] x) := by
  rw [Fin.val_add, ← iterate_succ_apply' f]
  have : ((1 : Fin (m + 1)) : ℕ) = 1 % (m + 1) := Fin.val_one' _
  rw [this, Nat.add_mod_mod]
  have h2 := iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := (j : ℕ) + 1)
  rw [hm] at h2; exact h2

lemma tour_of_succ {n : ℕ} {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ)
    (e0 : Arc G) :
    ∃ q, ∃ t : Fin q ≃ Arc G, IsEulerianTour G t ∧ ∀ i, t (finRotate q i) = σ (t i) := by
  obtain ⟨k, hk⟩ := hσ.2 (σ e0) e0
  have hper : e0 ∈ periodicPts σ := ⟨k + 1, Nat.succ_pos _, by
    show σ^[k + 1] e0 = e0
    rw [iterate_succ_apply]; exact hk⟩
  have hp := minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨m, hm⟩ : ∃ m, minimalPeriod σ e0 = m + 1 := ⟨minimalPeriod σ e0 - 1, by omega⟩
  have hbij : Bijective (fun j : Fin (m + 1) => σ^[j.val] e0) := by
    constructor
    · intro a b hab
      have ha : (a : ℕ) ∈ Set.Iio (minimalPeriod σ e0) := by rw [hm]; exact a.2
      have hb : (b : ℕ) ∈ Set.Iio (minimalPeriod σ e0) := by rw [hm]; exact b.2
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod ha hb hab)
    · intro e
      obtain ⟨k', hk'⟩ := hσ.2 e0 e
      refine ⟨⟨k' % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, ?_⟩
      simp only
      rw [← hm, iterate_mod_minimalPeriod_eq]; exact hk'
  let t := Equiv.ofBijective _ hbij
  have hrot : ∀ i, t (finRotate (m + 1) i) = σ (t i) := by
    intro i
    rw [finRotate_apply]
    exact iterate_fin_succ σ e0 hm i
  refine ⟨m + 1, t, fun i => ?_, hrot⟩
  rw [hrot, hσ.1]

/-- The successor function of a tour. -/
def succOf {n q : ℕ} {G : Digraph (Fin n)} (t : Fin q ≃ Arc G) : Arc G → Arc G :=
  fun e => t (finRotate q (t.symm e))

lemma succOf_iterate {n q : ℕ} {G : Digraph (Fin n)} (t : Fin q ≃ Arc G) (k : ℕ) (e : Arc G) :
    (succOf t)^[k] e = t ((finRotate q ^ k) (t.symm e)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, succOf, Equiv.symm_apply_apply, _root_.pow_succ', Equiv.Perm.mul_apply]

lemma succOf_euler {n q : ℕ} {G : Digraph (Fin n)} (t : Fin q ≃ Arc G)
    (ht : IsEulerianTour G t) : EulerSucc G (succOf t) := by
  refine ⟨fun e => ?_, fun e e' => ?_⟩
  · simp only [succOf]
    rw [← ht, Equiv.apply_symm_apply]
  · cases q with
    | zero => exact (Fin.elim0 (t.symm e))
    | succ m =>
      refine ⟨(t.symm e' - t.symm e : Fin (m + 1)).val, ?_⟩
      rw [succOf_iterate, rot_pow_apply, Fin.cast_val_eq_self]
      simp

lemma rot_of_same_succ {n q : ℕ} {G : Digraph (Fin n)} (σ : Arc G → Arc G) (t t' : Fin q ≃ Arc G)
    (ht : ∀ i, t (finRotate q i) = σ (t i)) (ht' : ∀ i, t' (finRotate q i) = σ (t' i)) :
    ∃ k : ℕ, ∀ i, t' i = t ((finRotate q ^ k) i) := by
  cases q with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ m =>
    refine ⟨(t.symm (t' 0)).val, fun i => ?_⟩
    rw [rot_pow_apply, Fin.cast_val_eq_self]
    have key : ∀ j : ℕ, t' (j : Fin (m + 1)) = t ((j : Fin (m + 1)) + t.symm (t' 0)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : ((j + 1 : ℕ) : Fin (m + 1)) = finRotate (m + 1) (j : Fin (m + 1)) := by
          rw [finRotate_apply]; push_cast; rfl
        rw [h1, ht', ih, ← ht, finRotate_apply, finRotate_apply]
        congr 1; abel
    have := key i.val
    rwa [Fin.cast_val_eq_self] at this

lemma unique_iff {n : ℕ} (G : Digraph (Fin n)) (e0 : Arc G) :
    HasUniqueEulerianTour G ↔ ∃ σ, EulerSucc G σ ∧ ∀ σ', EulerSucc G σ' → σ' = σ := by
  constructor
  · rintro ⟨q, t, ht, huniq⟩
    refine ⟨succOf t, succOf_euler t ht, fun σ' hσ' => ?_⟩
    obtain ⟨q', t', ht', hrot'⟩ := tour_of_succ hσ' e0
    have hq : q' = q := Fin.equiv_iff_eq.mp ⟨t'.trans t.symm⟩
    subst hq
    obtain ⟨k, hk⟩ := huniq t' ht'
    funext e
    obtain ⟨i, rfl⟩ := t'.surjective e
    rw [← hrot', hk, hk, succOf, Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← _root_.pow_succ']
  · rintro ⟨σ, hσ, huniq⟩
    obtain ⟨q, t, ht, hrot⟩ := tour_of_succ hσ e0
    refine ⟨q, t, ht, fun t' ht' => ?_⟩
    have h := huniq _ (succOf_euler t' ht')
    refine rot_of_same_succ σ t t' hrot (fun i => ?_)
    rw [← h, succOf, Equiv.symm_apply_apply]

end OMA.P366383

namespace OMA.P366383

/-- Each value is taken at most twice. -/
def AtMostTwice {N : ℕ} {α : Type*} (s : Fin N → α) : Prop :=
  ∀ i j k, s i = s j → s j = s k → i = j ∨ j = k ∨ i = k

/-- No pattern `x y x y` with `x ≠ y`. -/
def NonCrossing {N : ℕ} {α : Type*} (s : Fin N → α) : Prop :=
  ∀ a b c d : Fin N, a < b → b < c → c < d → s a = s c → s b = s d → s a = s b

lemma surj_of_cyc {β : Type*} (μ : β → β) (hcyc : ∀ x y, ∃ k, μ^[k] x = y) : Surjective μ := by
  intro y
  obtain ⟨k, hk⟩ := hcyc (μ y) y
  exact ⟨μ^[k] y, by rw [← iterate_succ_apply' μ, iterate_succ_apply]; exact hk⟩

lemma fin_val_add_one_of_lt {N : ℕ} [NeZero N] (x : Fin N) (hx : x.val + 1 < N) :
    (x + 1 : Fin N).val = x.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hx]

lemma fin_val_sub_one {N : ℕ} [NeZero N] (b : Fin N) (hb : 0 < b.val) :
    (b - 1 : Fin N).val = b.val - 1 := by
  have hc : (⟨b.val - 1, by omega⟩ : Fin N) + 1 = b := by
    apply Fin.ext
    rw [fin_val_add_one_of_lt _ (by simp; omega)]
    simp; omega
  rw [← eq_sub_of_add_eq hc]

lemma succ_unique {N : ℕ} [NeZero N] {α : Type*} (s : Fin N → α) (h2 : AtMostTwice s)
    (hnc : NonCrossing s) (μ : Fin N → Fin N) (hμ : ∀ i, s (μ i) = s (i + 1))
    (hcyc : ∀ x y, ∃ k, μ^[k] x = y) : ∀ i, μ i = i + 1 := by
  have hinj : Injective μ := Finite.injective_iff_surjective.mpr (surj_of_cyc μ hcyc)
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  -- the two occurrences `j = i0 + 1` and `j' = μ i0` of the same letter
  have hjj : s (μ i0) = s (i0 + 1) := hμ i0
  have hp : μ (μ i0 - 1) = i0 + 1 := by
    have h3 : s (μ (μ i0 - 1)) = s (i0 + 1) := by rw [hμ, sub_add_cancel, hjj]
    rcases h2 _ _ _ h3 hjj.symm with h | h | h
    · exact h
    · exact absurd h.symm hi0
    · exfalso; apply hi0
      have := hinj h
      calc μ i0 = μ i0 - 1 + 1 := (sub_add_cancel _ _).symm
        _ = i0 + 1 := by rw [this]
  obtain ⟨a, b, hab, hsab, hμb⟩ : ∃ a b : Fin N, a < b ∧ s a = s b ∧ μ (b - 1) = a := by
    rcases lt_trichotomy (i0 + 1) (μ i0) with h | h | h
    · exact ⟨i0 + 1, μ i0, h, hjj.symm, hp⟩
    · exact absurd h.symm hi0
    · exact ⟨μ i0, i0 + 1, h, hjj, by rw [add_sub_cancel_right]⟩
  have hb0 : 0 < b.val := lt_of_le_of_lt (Nat.zero_le _) hab
  have three : ∀ y : Fin N, a < y → y < b → s y = s a → False := by
    intro y hay hyb hy
    rcases h2 a y b hy.symm (hy.trans hsab) with h | h | h
    · exact (_root_.ne_of_lt hay) h
    · exact (_root_.ne_of_lt hyb) h
    · exact (_root_.ne_of_lt hab) h
  have hinv : ∀ x : Fin N, a ≤ x → x < b → a ≤ μ x ∧ μ x < b := by
    intro x hax hxb
    by_cases hxe : x.val = b.val - 1
    · have : x = b - 1 := Fin.ext (by rw [fin_val_sub_one b hb0]; exact hxe)
      rw [this, hμb]; exact ⟨le_rfl, hab⟩
    · have hxv : x.val + 1 < b.val := by
        have := Fin.lt_def.mp hxb; omega
      have hy : (x + 1 : Fin N).val = x.val + 1 := fin_val_add_one_of_lt x (by have := b.2; omega)
      set y := x + 1 with hydef
      have hay : a < y := Fin.lt_def.mpr (by rw [hy]; exact Nat.lt_succ_of_le hax)
      have hyb : y < b := Fin.lt_def.mpr (by rw [hy]; exact hxv)
      set z := μ x with hz
      have hsz : s z = s y := hμ x
      rcases lt_trichotomy z a with h | h | h
      · exfalso
        have := hnc z a y b h hay hyb hsz hsab
        exact three y hay hyb (hsz.symm.trans this)
      · exfalso; exact three y hay hyb (by rw [← hsz, h])
      · rcases lt_trichotomy z b with h' | h' | h'
        · exact ⟨le_of_lt h, h'⟩
        · exfalso; exact three y hay hyb (by rw [← hsz, h', hsab])
        · exfalso
          have := hnc a y b z hay hyb h' hsab hsz.symm
          exact three y hay hyb this.symm
  have hall : ∀ k, a ≤ μ^[k] a ∧ μ^[k] a < b := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hab⟩
    | succ k ih => rw [iterate_succ_apply']; exact hinv _ ih.1 ih.2
  obtain ⟨k, hk⟩ := hcyc a b
  have := (hall k).2
  rw [hk] at this
  exact lt_irrefl _ this

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

lemma val_one_of {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ((1 : Fin N) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

lemma add_one_last {N : ℕ} [NeZero N] (j : Fin N) (hj : j.val + 1 = N) : j + 1 = 0 :=
  Fin.ext (by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hj, Nat.mod_self]; rfl)

lemma add_one_ne {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : Fin N) : x + 1 ≠ x := by
  intro h
  have : (1 : Fin N) = 0 := by
    have := congrArg (· - x) h; simpa using this
  have h' := congrArg Fin.val this
  rw [val_one_of hN] at h'; simp at h'

lemma add_two_ne {N : ℕ} [NeZero N] (hN : 3 ≤ N) (x : Fin N) : x + 1 + 1 ≠ x := by
  intro h
  have : (1 : Fin N) + 1 = 0 := by
    have := congrArg (· - x) h; simp at this; rw [← this]; abel
  have h' := congrArg Fin.val this
  rw [Fin.val_add, val_one_of (by omega), Nat.mod_eq_of_lt (by omega)] at h'; simp at h'

/-- `s` lists cyclically the tails of a closed walk through the arcs of `G`. -/
def IsWord {N : ℕ} [NeZero N] (G : Digraph (Fin n)) (s : Fin N → Fin n) : Prop :=
  ∀ x y, G.Adj x y ↔ ∃ i, s i = x ∧ s (i + 1) = y

/-- The arc leaving position `i`. -/
def arcAt {N : ℕ} [NeZero N] {G : Digraph (Fin n)} {s : Fin N → Fin n} (hs : IsWord G s)
    (i : Fin N) : Arc G :=
  ⟨(s i, s (i + 1)), (hs _ _).mpr ⟨i, rfl, rfl⟩⟩

lemma pair_inj_lt {N : ℕ} [NeZero N] {s : Fin N → Fin n} (hnc : NonCrossing s)
    {i j : Fin N} (hij : i < j) (h1 : s i = s j) (h1' : s (i + 1) = s (j + 1))
    (hxy : s i ≠ s (i + 1)) : False := by
  have hiv : i.val + 1 < N := by have := j.2; have := Fin.lt_def.mp hij; omega
  have hi1 : (i + 1 : Fin N).val = i.val + 1 := fin_val_add_one_of_lt i hiv
  have hne : i + 1 ≠ j := by
    intro h; apply hxy; rw [h1, h]
  have hi1j : i + 1 < j := by
    rw [Fin.lt_def, hi1]
    have := Fin.lt_def.mp hij
    have : (i + 1 : Fin N).val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  have hii1 : i < i + 1 := by rw [Fin.lt_def, hi1]; omega
  by_cases hj : j.val + 1 < N
  · have hj1 : (j + 1 : Fin N).val = j.val + 1 := fin_val_add_one_of_lt j hj
    have hjj : j < j + 1 := by rw [Fin.lt_def, hj1]; omega
    exact hxy (hnc i (i + 1) j (j + 1) hii1 hi1j hjj h1 h1')
  · have hz : j + 1 = 0 := add_one_last j (by have := j.2; omega)
    rw [hz] at h1'
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0
      apply hxy; rw [h1', ← this]
    · have h0i : (0 : Fin N) < i :=
        lt_of_le_of_ne (Fin.zero_le _) (fun h => hi0 (by rw [← h]; rfl))
      have hres := hnc 0 i (i + 1) j h0i hii1 hi1j h1'.symm h1
      exact hxy (hres.symm.trans h1'.symm)

lemma pair_inj {N : ℕ} [NeZero N] (hN : 3 ≤ N) {s : Fin N → Fin n} (h2 : AtMostTwice s)
    (hnc : NonCrossing s) {i j : Fin N} (h1 : s i = s j) (h1' : s (i + 1) = s (j + 1)) :
    i = j := by
  by_contra hij
  by_cases hxy : s i = s (i + 1)
  · by_cases hj : i + 1 = j
    · subst hj
      rcases h2 i (i + 1) (i + 1 + 1) h1 (h1.symm.trans (hxy.trans h1')) with h | h | h
      · exact hij h
      · exact add_one_ne (by omega) _ h.symm
      · exact add_two_ne hN _ h.symm
    · rcases h2 i (i + 1) j hxy (hxy.symm.trans h1) with h | h | h
      · exact add_one_ne (by omega) _ h.symm
      · exact hj h
      · exact hij h
  · rcases lt_or_gt_of_ne hij with h | h
    · exact pair_inj_lt hnc h h1 h1' hxy
    · exact pair_inj_lt hnc h h1.symm h1'.symm (by rw [← h1, ← h1']; exact hxy)

lemma arcAt_bij {N : ℕ} [NeZero N] (hN : 3 ≤ N) {G : Digraph (Fin n)} {s : Fin N → Fin n}
    (hs : IsWord G s) (h2 : AtMostTwice s) (hnc : NonCrossing s) : Bijective (arcAt hs) := by
  constructor
  · intro i j h
    have h' := congrArg Subtype.val h
    simp only [arcAt, Prod.mk.injEq] at h'
    exact pair_inj hN h2 hnc h'.1 h'.2
  · rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨i, rfl, rfl⟩ := (hs x y).mp hxy
    exact ⟨i, rfl⟩

lemma word_unique {N : ℕ} [NeZero N] (hN : 3 ≤ N) {G : Digraph (Fin n)} {s : Fin N → Fin n}
    (hs : IsWord G s) (h2 : AtMostTwice s) (hnc : NonCrossing s) :
    ∃ σ, EulerSucc G σ ∧ (∀ σ', EulerSucc G σ' → σ' = σ) ∧
      ∀ i, σ (arcAt hs i) = arcAt hs (i + 1) := by
  have hbij := arcAt_bij hN hs h2 hnc
  let E := Equiv.ofBijective _ hbij
  have hE : ∀ i, E.symm (arcAt hs i) = i := fun i => E.symm_apply_apply i
  have hE' : ∀ e, arcAt hs (E.symm e) = e := fun e => E.apply_symm_apply e
  let σ : Arc G → Arc G := fun e => arcAt hs (E.symm e + 1)
  have hσ : ∀ i, σ (arcAt hs i) = arcAt hs (i + 1) := fun i => by simp only [σ, hE]
  have hit : ∀ (k : ℕ) i, σ^[k] (arcAt hs i) = arcAt hs (i + (k : Fin N)) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [iterate_succ_apply', ih, hσ]; push_cast; rw [add_assoc]
  refine ⟨σ, ⟨fun e => ?_, fun e e' => ?_⟩, fun σ' hσ' => ?_, hσ⟩
  · obtain ⟨i, rfl⟩ := hbij.2 e
    rw [hσ]; rfl
  · obtain ⟨i, rfl⟩ := hbij.2 e
    obtain ⟨j, rfl⟩ := hbij.2 e'
    refine ⟨(j - i).val, ?_⟩
    rw [hit, Fin.cast_val_eq_self, add_sub_cancel]
  · let μ : Fin N → Fin N := fun i => E.symm (σ' (arcAt hs i))
    have hμ : ∀ i, s (μ i) = s (i + 1) := by
      intro i
      have : (arcAt hs (μ i)).1.1 = (σ' (arcAt hs i)).1.1 := by simp only [μ, hE']
      rw [hσ'.1] at this
      exact this
    have hitμ : ∀ (k : ℕ) i, μ^[k] i = E.symm (σ'^[k] (arcAt hs i)) := by
      intro k
      induction k with
      | zero => intro i; simp [hE]
      | succ k ih => intro i; rw [iterate_succ_apply', ih, iterate_succ_apply']; simp only [μ, hE']
    have hcyc : ∀ x y, ∃ k, μ^[k] x = y := by
      intro x y
      obtain ⟨k, hk⟩ := hσ'.2 (arcAt hs x) (arcAt hs y)
      exact ⟨k, by rw [hitμ, hk, hE]⟩
    have hU := succ_unique s h2 hnc μ hμ hcyc
    funext e
    obtain ⟨i, rfl⟩ := hbij.2 e
    rw [hσ, ← hU i]
    simp only [μ, hE']

lemma word_rot {N : ℕ} [NeZero N] (hN : 3 ≤ N) {G : Digraph (Fin n)} {s s' : Fin N → Fin n}
    (hs : IsWord G s) (h2 : AtMostTwice s) (hnc : NonCrossing s)
    (hs' : IsWord G s') (h2' : AtMostTwice s') (hnc' : NonCrossing s') :
    ∃ k : Fin N, ∀ i, s' i = s (i + k) := by
  obtain ⟨σ, -, huniq, hσ⟩ := word_unique hN hs h2 hnc
  obtain ⟨σ', hσ'e, -, hσ'⟩ := word_unique hN hs' h2' hnc'
  have hEq := huniq σ' hσ'e
  obtain ⟨k, hk⟩ := (arcAt_bij hN hs h2 hnc).2 (arcAt hs' 0)
  have key : ∀ j : ℕ, arcAt hs' (j : Fin N) = arcAt hs ((j : Fin N) + k) := by
    intro j
    induction j with
    | zero => simp [hk]
    | succ j ih =>
      push_cast
      rw [← hσ', ih, hEq, hσ]
      congr 1; abel
  refine ⟨k, fun i => ?_⟩
  have := congrArg (fun e : Arc G => e.1.1) (key i.val)
  simp only [Fin.cast_val_eq_self, arcAt] at this
  exact this

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

lemma succ_forced {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ)
    (huniq : ∀ σ', EulerSucc G σ' → σ' = σ) {q : ℕ} [NeZero q] (t : Fin q ≃ Arc G)
    (ht : ∀ i, t (i + 1) = σ (t i)) (μ : Fin q → Fin q)
    (hμ : ∀ i, (t (μ i)).1.1 = (t (i + 1)).1.1) (hcyc : ∀ x y, ∃ k, μ^[k] x = y) :
    ∀ i, μ i = i + 1 := by
  let σ' : Arc G → Arc G := fun e => t (μ (t.symm e))
  have hit : ∀ (k : ℕ) e, σ'^[k] e = t (μ^[k] (t.symm e)) := by
    intro k
    induction k with
    | zero => intro e; simp
    | succ k ih => intro e; rw [iterate_succ_apply', ih, iterate_succ_apply']; simp [σ']
  have he : EulerSucc G σ' := by
    refine ⟨fun e => ?_, fun e e' => ?_⟩
    · simp only [σ']
      rw [hμ, ht, Equiv.apply_symm_apply, hσ.1]
    · obtain ⟨k, hk⟩ := hcyc (t.symm e) (t.symm e')
      exact ⟨k, by rw [hit, hk, Equiv.apply_symm_apply]⟩
  have h := huniq σ' he
  intro i
  apply t.injective
  rw [ht, ← h]
  simp [σ']

lemma swap_pres {β α : Type*} [DecidableEq β] (s : β → α) {a b : β} (h : s a = s b) (i : β) :
    s (Equiv.swap a b i) = s i := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

lemma cyc_of_root {q : ℕ} (μ : Fin q → Fin q) (r : Fin q) (hreach : ∀ y, ∃ k, μ^[k] r = y)
    (P : ℕ) (hP : μ^[P + 1] r = r) : ∀ x y, ∃ k, μ^[k] x = y := by
  intro x y
  obtain ⟨kx, rfl⟩ := hreach x
  obtain ⟨ky, rfl⟩ := hreach y
  refine ⟨ky + P * kx, ?_⟩
  rw [← iterate_add_apply]
  have hper : IsPeriodicPt μ (P + 1) r := hP
  have := (hper.mul_const kx).eq
  rw [show ky + P * kx + kx = ky + (P + 1) * kx by ring, iterate_add_apply, this]

lemma cast_ne_cast {q : ℕ} [NeZero q] {m k : ℕ} (hm : m < q) (hk : k < q) (h : m ≠ k) :
    ((m : ℕ) : Fin q) ≠ (k : Fin q) := by
  intro h'
  have := congrArg Fin.val h'
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk] at this
  exact h this

lemma walk {q : ℕ} [NeZero q] (f : Fin q → Fin q) (u L : ℕ)
    (h : ∀ j < L, f ((u + j + 1 : ℕ) : Fin q) = ((u + j + 1 : ℕ) : Fin q)) :
    (fun i : Fin q => f (i + 1))^[L] ((u : ℕ) : Fin q) = ((u + L : ℕ) : Fin q) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [iterate_succ_apply', ih (fun j hj => h j (by omega))]
    have := h L (by omega)
    push_cast at this ⊢
    rw [this, add_assoc]

lemma step_cast' {q : ℕ} [NeZero q] (m k : ℕ) (h : m + 1 = k) :
    ((m : ℕ) : Fin q) + 1 = (k : Fin q) := by
  rw [← h]; push_cast; rfl

/-- A crossing `0 < b < c < d` with `s 0 = s c`, `s b = s d` in the word of the unique tour is
impossible: exchanging the two middle stretches gives a second tour. -/
lemma no_crossing {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ)
    (huniq : ∀ σ', EulerSucc G σ' → σ' = σ) {q : ℕ} [NeZero q] (t : Fin q ≃ Arc G)
    (ht : ∀ i, t (i + 1) = σ (t i)) (b c d : ℕ) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hdq : d < q) (h1 : (t 0).1.1 = (t (c : Fin q)).1.1)
    (h2 : (t (b : Fin q)).1.1 = (t (d : Fin q)).1.1) : False := by
  let f : Equiv.Perm (Fin q) :=
    Equiv.swap (0 : Fin q) (c : Fin q) * Equiv.swap (b : Fin q) (d : Fin q)
  let μ : Fin q → Fin q := fun i => f (i + 1)
  have c0 : ((0 : ℕ) : Fin q) = 0 := by simp
  have hne : ∀ {m k : ℕ}, m < q → k < q → m ≠ k → ((m : ℕ) : Fin q) ≠ (k : Fin q) :=
    fun hm hk h => cast_ne_cast hm hk h
  have hfix : ∀ m : ℕ, m < q → m ≠ 0 → m ≠ b → m ≠ c → m ≠ d →
      f (m : Fin q) = (m : Fin q) := by
    intro m hm h0 hb' hc' hd'
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hne hm (by omega) hb') (hne hm hdq hd'),
      Equiv.swap_apply_of_ne_of_ne (by rw [← c0]; exact hne hm (by omega) h0)
        (hne hm (by omega) hc')]
  have fb : f (b : Fin q) = (d : Fin q) := by
    simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (by rw [← c0]; exact hne hdq (by omega) (by omega))
      (hne hdq (by omega) (by omega))
  have fd : f (d : Fin q) = (b : Fin q) := by
    simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by rw [← c0]; exact hne (by omega) (by omega) (by omega))
      (hne (by omega) (by omega) (by omega))
  have fc : f (c : Fin q) = 0 := by
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hne (by omega) (by omega) (by omega))
      (hne (by omega) hdq (by omega)), Equiv.swap_apply_right]
  have f0 : f 0 = (c : Fin q) := by
    simp only [f, Equiv.Perm.mul_apply]
    have z_ne : ∀ k : ℕ, 0 < k → k < q → (0 : Fin q) ≠ (k : Fin q) := fun k hk hkq => by
      rw [← c0]; exact cast_ne_cast (by omega) hkq (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne (z_ne b hb (by omega)) (z_ne d (by omega) hdq),
      Equiv.swap_apply_left]
  have hs : ∀ i, (t (f i)).1.1 = (t i).1.1 := by
    intro i
    simp only [f, Equiv.Perm.mul_apply]
    rw [swap_pres (fun j => (t j).1.1) h1, swap_pres (fun j => (t j).1.1) h2]
  have hfix' : ∀ u L : ℕ, (∀ j < L, u + j + 1 < q ∧ u + j + 1 ≠ 0 ∧ u + j + 1 ≠ b ∧
      u + j + 1 ≠ c ∧ u + j + 1 ≠ d) → μ^[L] ((u : ℕ) : Fin q) = ((u + L : ℕ) : Fin q) :=
    fun u L hL => walk f u L (fun j hj => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hL j hj
      exact hfix _ a1 a2 a3 a4 a5)
  have e1 : ∀ L, L ≤ b - 1 → μ^[L] 0 = ((L : ℕ) : Fin q) := fun L hL => by
    have := hfix' 0 L (fun j hj => ⟨by omega, by omega, by omega, by omega, by omega⟩)
    simpa using this
  have T1 : μ^[b] 0 = (d : Fin q) := by
    have : μ^[(b - 1) + 1] 0 = (d : Fin q) := by
      rw [iterate_succ_apply', e1 _ le_rfl]; simp only [μ]
      rw [step_cast' _ b (by omega), fb]
    rwa [Nat.sub_add_cancel hb] at this
  have e2 : ∀ L, L ≤ q - 1 - d → μ^[L + b] 0 = ((d + L : ℕ) : Fin q) := fun L hL => by
    rw [iterate_add_apply, T1]
    exact hfix' d L (fun j hj => ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have T2 : μ^[(q - d) + b] 0 = (c : Fin q) := by
    have : μ^[((q - 1 - d) + b) + 1] 0 = (c : Fin q) := by
      rw [iterate_succ_apply', e2 _ le_rfl]; simp only [μ]
      rw [step_cast' _ q (by omega), Fin.natCast_self, f0]
    rwa [show (q - 1 - d) + b + 1 = (q - d) + b by omega] at this
  have e3 : ∀ L, L ≤ d - c - 1 → μ^[L + ((q - d) + b)] 0 = ((c + L : ℕ) : Fin q) :=
    fun L hL => by
      rw [iterate_add_apply, T2]
      exact hfix' c L (fun j hj => ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have T3 : μ^[(d - c) + ((q - d) + b)] 0 = (b : Fin q) := by
    have : μ^[((d - c - 1) + ((q - d) + b)) + 1] 0 = (b : Fin q) := by
      rw [iterate_succ_apply', e3 _ le_rfl]; simp only [μ]
      rw [step_cast' _ d (by omega), fd]
    rwa [show (d - c - 1) + ((q - d) + b) + 1 = (d - c) + ((q - d) + b) by omega] at this
  have e4 : ∀ L, L ≤ c - b - 1 →
      μ^[L + ((d - c) + ((q - d) + b))] 0 = ((b + L : ℕ) : Fin q) := fun L hL => by
    rw [iterate_add_apply, T3]
    exact hfix' b L (fun j hj => ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have T4 : μ^[(q - 1) + 1] 0 = 0 := by
    have : μ^[((c - b - 1) + ((d - c) + ((q - d) + b))) + 1] 0 = 0 := by
      rw [iterate_succ_apply', e4 _ le_rfl]; simp only [μ]
      rw [step_cast' _ c (by omega), fc]
    rwa [show (c - b - 1) + ((d - c) + ((q - d) + b)) + 1 = (q - 1) + 1 by omega] at this
  have hreach : ∀ y, ∃ k, μ^[k] 0 = y := by
    intro y
    have hy : y = ((y.val : ℕ) : Fin q) := (Fin.cast_val_eq_self y).symm
    have hyq := y.2
    by_cases y1 : y.val < b
    · exact ⟨y.val, by rw [e1 _ (by omega), ← hy]⟩
    by_cases y2 : d ≤ y.val
    · exact ⟨(y.val - d) + b, by rw [e2 _ (by omega), hy]; congr 2; omega⟩
    by_cases y3 : c ≤ y.val
    · exact ⟨(y.val - c) + ((q - d) + b), by rw [e3 _ (by omega), hy]; congr 2; omega⟩
    · exact ⟨(y.val - b) + ((d - c) + ((q - d) + b)), by rw [e4 _ (by omega), hy]; congr 2; omega⟩
  have hcyc := cyc_of_root μ 0 hreach (q - 1) T4
  have hforced := succ_forced hσ huniq t ht μ (fun i => hs (i + 1)) hcyc
  have h := hforced ((c - 1 : ℕ) : Fin q)
  simp only [μ] at h
  rw [step_cast' (c - 1) c (by omega), fc] at h
  have hc0 : (0 : ℕ) ≠ c := by omega
  have hq0 : 0 < q := by omega
  exact cast_ne_cast (m := 0) (k := c) hq0 (by omega) hc0 (by simpa using h)

/-- Three visits of the same vertex in the word of the unique tour are impossible:
exchanging the first two returns gives a second tour. -/
lemma no_triple {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ)
    (huniq : ∀ σ', EulerSucc G σ' → σ' = σ) {q : ℕ} [NeZero q] (t : Fin q ≃ Arc G)
    (ht : ∀ i, t (i + 1) = σ (t i)) (p r : ℕ) (hp : 0 < p) (hpr : p < r) (hrq : r < q)
    (h1 : (t 0).1.1 = (t (p : Fin q)).1.1) (h2 : (t (p : Fin q)).1.1 = (t (r : Fin q)).1.1) :
    False := by
  let f : Equiv.Perm (Fin q) :=
    Equiv.swap (0 : Fin q) (p : Fin q) * Equiv.swap (p : Fin q) (r : Fin q)
  let μ : Fin q → Fin q := fun i => f (i + 1)
  have c0 : ((0 : ℕ) : Fin q) = 0 := by simp
  have hne : ∀ {m k : ℕ}, m < q → k < q → m ≠ k → ((m : ℕ) : Fin q) ≠ (k : Fin q) :=
    fun hm hk h => cast_ne_cast hm hk h
  have z_ne : ∀ k : ℕ, 0 < k → k < q → (0 : Fin q) ≠ (k : Fin q) := fun k hk hkq => by
    rw [← c0]; exact cast_ne_cast (by omega) hkq (by omega)
  have hfix : ∀ m : ℕ, m < q → m ≠ 0 → m ≠ p → m ≠ r → f (m : Fin q) = (m : Fin q) := by
    intro m hm h0 hp' hr'
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hne hm (by omega) hp') (hne hm hrq hr'),
      Equiv.swap_apply_of_ne_of_ne (by rw [← c0]; exact hne hm (by omega) h0)
        (hne hm (by omega) hp')]
  have f0 : f 0 = (p : Fin q) := by
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (z_ne p hp (by omega)) (z_ne r (by omega) hrq),
      Equiv.swap_apply_left]
  have fp : f (p : Fin q) = (r : Fin q) := by
    simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (z_ne r (by omega) hrq).symm
      (hne hrq (by omega) (by omega))
  have fr : f (r : Fin q) = 0 := by
    simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hs : ∀ i, (t (f i)).1.1 = (t i).1.1 := by
    intro i
    simp only [f, Equiv.Perm.mul_apply]
    rw [swap_pres (fun j => (t j).1.1) h1, swap_pres (fun j => (t j).1.1) h2]
  have hfix' : ∀ u L : ℕ, (∀ j < L, u + j + 1 < q ∧ u + j + 1 ≠ 0 ∧ u + j + 1 ≠ p ∧
      u + j + 1 ≠ r) → μ^[L] ((u : ℕ) : Fin q) = ((u + L : ℕ) : Fin q) :=
    fun u L hL => walk f u L (fun j hj => by
      obtain ⟨a1, a2, a3, a4⟩ := hL j hj
      exact hfix _ a1 a2 a3 a4)
  have e1 : ∀ L, L ≤ p - 1 → μ^[L] 0 = ((L : ℕ) : Fin q) := fun L hL => by
    have := hfix' 0 L (fun j hj => ⟨by omega, by omega, by omega, by omega⟩)
    simpa using this
  have T1 : μ^[p] 0 = (r : Fin q) := by
    have : μ^[(p - 1) + 1] 0 = (r : Fin q) := by
      rw [iterate_succ_apply', e1 _ le_rfl]; simp only [μ]
      rw [step_cast' _ p (by omega), fp]
    rwa [Nat.sub_add_cancel hp] at this
  have e2 : ∀ L, L ≤ q - 1 - r → μ^[L + p] 0 = ((r + L : ℕ) : Fin q) := fun L hL => by
    rw [iterate_add_apply, T1]
    exact hfix' r L (fun j hj => ⟨by omega, by omega, by omega, by omega⟩)
  have T2 : μ^[(q - r) + p] 0 = (p : Fin q) := by
    have : μ^[((q - 1 - r) + p) + 1] 0 = (p : Fin q) := by
      rw [iterate_succ_apply', e2 _ le_rfl]; simp only [μ]
      rw [step_cast' _ q (by omega), Fin.natCast_self, f0]
    rwa [show (q - 1 - r) + p + 1 = (q - r) + p by omega] at this
  have e3 : ∀ L, L ≤ r - p - 1 → μ^[L + ((q - r) + p)] 0 = ((p + L : ℕ) : Fin q) :=
    fun L hL => by
      rw [iterate_add_apply, T2]
      exact hfix' p L (fun j hj => ⟨by omega, by omega, by omega, by omega⟩)
  have T3 : μ^[(q - 1) + 1] 0 = 0 := by
    have : μ^[((r - p - 1) + ((q - r) + p)) + 1] 0 = 0 := by
      rw [iterate_succ_apply', e3 _ le_rfl]; simp only [μ]
      rw [step_cast' _ r (by omega), fr]
    rwa [show (r - p - 1) + ((q - r) + p) + 1 = (q - 1) + 1 by omega] at this
  have hreach : ∀ y, ∃ k, μ^[k] 0 = y := by
    intro y
    have hy : y = ((y.val : ℕ) : Fin q) := (Fin.cast_val_eq_self y).symm
    have hyq := y.2
    by_cases y1 : y.val < p
    · exact ⟨y.val, by rw [e1 _ (by omega), ← hy]⟩
    by_cases y2 : r ≤ y.val
    · exact ⟨(y.val - r) + p, by rw [e2 _ (by omega), hy]; congr 2; omega⟩
    · exact ⟨(y.val - p) + ((q - r) + p), by rw [e3 _ (by omega), hy]; congr 2; omega⟩
  have hcyc := cyc_of_root μ 0 hreach (q - 1) T3
  have hforced := succ_forced hσ huniq t ht μ (fun i => hs (i + 1)) hcyc
  have h := hforced ((p - 1 : ℕ) : Fin q)
  simp only [μ] at h
  rw [step_cast' (p - 1) p (by omega), fp] at h
  exact hne hrq (by omega) (by omega) h

end OMA.P366383

namespace OMA.P366383

/-- No pattern `x y x y` with `x ≠ y`. -/
def NonCrossing' {N : ℕ} {α : Type*} (s : Fin N → α) : Prop :=
  ∀ a b c d : Fin N, a < b → b < c → c < d → s a = s c → s b = s d → s a = s b

/-- Words of length `2n` using each letter of `Fin n` exactly twice, without crossing. -/
noncomputable def Dset (n : ℕ) : Finset (Fin (2 * n) → Fin n) := by
  classical
  exact Finset.univ.filter (fun s => (∀ v, (Finset.univ.filter (fun i => s i = v)).card = 2) ∧
    NonCrossing' s)

section Aux

variable {α : Type*} [DecidableEq α]

def NCl (l : List α) : Prop := ∀ x y : α, x ≠ y → ¬ List.Sublist [x, y, x, y] l

def Cnt (S : Finset α) (l : List α) : Prop := ∀ v, l.count v = if v ∈ S then 2 else 0

omit [DecidableEq α] in
lemma NCl.mono {l l' : List α} (h : NCl l') (hs : List.Sublist l l') : NCl l :=
  fun x y hxy h4 => h x y hxy (h4.trans hs)

lemma mem_of_Cnt {S : Finset α} {l : List α} (h : Cnt S l) (v : α) : v ∈ l ↔ v ∈ S := by
  rw [← List.count_pos_iff, h v]
  split_ifs with hv <;> simp [hv]

lemma length_of_Cnt [Fintype α] {S : Finset α} {l : List α} (h : Cnt S l) :
    l.length = 2 * S.card := by
  have h1 : ∑ a : α, Multiset.count a (l : Multiset α) = Multiset.card (l : Multiset α) :=
    Multiset.sum_count_eq_card (by simp)
  simp only [Multiset.coe_count, Multiset.coe_card] at h1
  rw [← h1, Finset.sum_congr rfl (fun v _ => h v), Finset.sum_ite_mem]
  simp [mul_comm]

noncomputable def LS [Fintype α] (S : Finset α) : Finset (List α) := by
  classical
  exact ((Finset.univ : Finset (Fin (2 * S.card) → α)).image List.ofFn).filter
    (fun l => Cnt S l ∧ NCl l)

lemma mem_LS [Fintype α] {S : Finset α} {l : List α} : l ∈ LS S ↔ Cnt S l ∧ NCl l := by
  unfold LS
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨fun i => l.get (Fin.cast (length_of_Cnt h.1).symm i), ?_⟩, h⟩
    apply List.ext_get
    · simp [length_of_Cnt h.1]
    · intro i h1 h2
      simp

lemma LS_empty [Fintype α] : LS (∅ : Finset α) = {[]} := by
  ext l
  rw [mem_LS, Finset.mem_singleton]
  constructor
  · intro h
    have := length_of_Cnt h.1
    simpa using this
  · rintro rfl
    refine ⟨fun v => by simp, ?_⟩
    intro x y _ h
    simp at h

lemma NCl_join {x : α} {a b : List α} (ha : NCl a) (hb : NCl b) (hxa : x ∉ a) (hxb : x ∉ b)
    (hab : ∀ v ∈ a, v ∉ b) : NCl (x :: (a ++ x :: b)) := by
  intro p q hpq h
  have hc : (a ++ x :: b).count x = 1 := by
    simp [List.count_eq_zero.2 hxa, List.count_eq_zero.2 hxb]
  rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
  · by_cases hp : p = x
    · subst hp
      have := h.count_le p
      simp [hc, hpq, Ne.symm hpq] at this
    by_cases hq : q = x
    · subst hq
      have := h.count_le q
      simp [hc, hpq, Ne.symm hpq] at this
    have h' : List.Sublist [p, q, p, q] (a ++ b) := by
      have ha' : a.filter (fun z => !decide (z = x)) = a := List.filter_eq_self.2 (fun z hz => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        rintro rfl
        exact hxa hz)
      have hb' : b.filter (fun z => !decide (z = x)) = b := List.filter_eq_self.2 (fun z hz => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        rintro rfl
        exact hxb hz)
      have := h.filter (fun z => z ≠ x)
      simpa [List.filter_append, List.filter_cons, hp, hq, ha', hb'] using this
    rcases List.sublist_append_iff.1 h' with ⟨l1, l2, e, h1, h2⟩
    simp only [List.cons_eq_append_iff, List.nil_eq_append_iff] at e
    rcases e with ⟨rfl, rfl⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ |
      ⟨_, rfl, rfl, rfl⟩⟩⟩⟩
    · exact hb p q hpq h2
    · exact hab p (h1.subset (by simp)) (h2.subset (by simp))
    · exact hab p (h1.subset (by simp)) (h2.subset (by simp))
    · exact hab q (h1.subset (by simp)) (h2.subset (by simp))
    · exact ha p q hpq h1
  · simp only [List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rcases List.sublist_append_iff.1 h with ⟨l1, l2, e, h1, h2⟩
    simp only [List.cons_eq_append_iff, List.nil_eq_append_iff] at e
    rcases e with ⟨rfl, rfl⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩⟩⟩
    · rcases List.sublist_cons_iff.1 h2 with h2 | ⟨r, hr, _⟩
      · exact hxb (h2.subset (by simp))
      · simp only [List.cons.injEq] at hr
        exact hpq hr.1.symm
    · have := h2.subset (by simp : q ∈ [p, q])
      simp only [List.mem_cons] at this
      rcases this with h3 | h3
      · exact hpq h3.symm
      · exact hab q (h1.subset (by simp)) h3
    · exact hxa (h1.subset (by simp))
    · exact hxa (h1.subset (by simp))

omit [DecidableEq α] in
lemma cross_of {x v : α} {a b : List α} (hva : v ∈ a) (hvb : v ∈ b) :
    List.Sublist [x, v, x, v] (x :: (a ++ x :: b)) :=
  ((List.singleton_sublist.2 hva).append
    ((List.singleton_sublist.2 hvb).cons_cons x)).cons_cons x

lemma count_join (v x : α) (a b : List α) :
    (x :: (a ++ x :: b)).count v = a.count v + b.count v + if x = v then 2 else 0 := by
  by_cases h : x = v <;> simp [h] <;> omega

lemma card_LS_rec [Fintype α] (S : Finset α) (hS : S.Nonempty) :
    (LS S).card = ∑ x ∈ S, ∑ A ∈ (S.erase x).powerset,
      (LS A).card * (LS (S.erase x \ A)).card := by
  have key : (S.sigma fun x => (S.erase x).powerset.sigma
      fun A => LS A ×ˢ LS (S.erase x \ A)).card = (LS S).card := by
    apply Finset.card_bij (fun p _ => p.1 :: (p.2.2.1 ++ p.1 :: p.2.2.2))
    · rintro ⟨x, A, a, b⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at hp
      obtain ⟨hx, hA, ha, hb⟩ := hp
      rw [mem_LS] at ha hb ⊢
      have hma := mem_of_Cnt ha.1
      have hmb := mem_of_Cnt hb.1
      have hxA : x ∉ A := fun h => by simpa using hA h
      refine ⟨fun v => ?_, NCl_join ha.2 hb.2 (by rw [hma]; exact hxA) (by rw [hmb]; simp) ?_⟩
      · rw [count_join, ha.1 v, hb.1 v]
        have := @hA v
        simp only [Finset.mem_erase, Finset.mem_sdiff] at this ⊢
        by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ S <;> by_cases h3 : x = v <;> simp_all <;>
          exact Ne.symm h3
      · intro v hv hv'
        rw [hma] at hv
        rw [hmb] at hv'
        exact (Finset.mem_sdiff.1 hv').2 hv
    · rintro ⟨x, A, a, b⟩ hp ⟨x', A', a', b'⟩ hp' e
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, mem_LS] at hp hp'
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have hxa : x ∉ a := by
        rw [mem_of_Cnt hp.2.2.1.1]
        exact fun h => by simpa using hp.2.1 h
      have hxb : x ∉ b := by
        rw [mem_of_Cnt hp.2.2.2.1]
        simp
      obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem hxa hxb).1 e
      have : A = A' := by
        ext v
        rw [← mem_of_Cnt hp.2.2.1.1, ← mem_of_Cnt hp'.2.2.1.1]
      subst this
      rfl
    · intro l hl
      rw [mem_LS] at hl
      obtain ⟨hc, hn⟩ := hl
      have hm := mem_of_Cnt hc
      have hlen := length_of_Cnt hc
      cases l with
      | nil =>
        have := Finset.card_pos.2 hS
        rw [List.length_nil] at hlen
        omega
      | cons x t =>
        have hxS : x ∈ S := (hm x).1 (by simp)
        have hct : t.count x = 1 := by
          have := hc x
          simp [hxS] at this
          omega
        obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < t.count x))
        have hxa : x ∉ a := by
          rw [← List.count_eq_zero]
          simp [List.count_append] at hct
          omega
        have hxb : x ∉ b := by
          rw [← List.count_eq_zero]
          simp [List.count_append] at hct
          omega
        have hab : ∀ v ∈ a, v ∉ b := fun v hva hvb =>
          hn x v (fun e => hxa (e ▸ hva)) (cross_of hva hvb)
        refine ⟨⟨x, a.toFinset, a, b⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, mem_LS]
        refine ⟨hxS, ?_, ⟨?_, hn.mono ((List.sublist_append_left a _).cons x)⟩,
          ⟨?_, hn.mono (((List.sublist_cons_self x b).trans (List.sublist_append_right a _)).cons x)⟩⟩
        · intro v hv
          rw [List.mem_toFinset] at hv
          rw [Finset.mem_erase]
          exact ⟨fun e => hxa (e ▸ hv), (hm v).1 (by simp [hv])⟩
        · intro v
          have h1 := hc v
          rw [count_join] at h1
          by_cases hva : v ∈ a
          · have hvb := hab v hva
            have hvx : x ≠ v := fun e => hxa (e ▸ hva)
            have hvS := (hm v).1 (by simp [hva])
            rw [List.count_eq_zero.2 hvb] at h1
            simp [hva, hvx, hvS] at h1 ⊢
            omega
          · rw [List.count_eq_zero.2 hva]
            simp [hva]
        · intro v
          have h1 := hc v
          rw [count_join] at h1
          by_cases hvb : v ∈ b
          · have hva : v ∉ a := fun h => hab v h hvb
            have hvx : x ≠ v := fun e => hxb (e ▸ hvb)
            have hvS := (hm v).1 (by simp [hvb])
            rw [List.count_eq_zero.2 hva] at h1
            simp [hva, hvx, hvS, Ne.symm hvx] at h1 ⊢
            omega
          · rw [List.count_eq_zero.2 hvb] at h1 ⊢
            simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
            split_ifs with hh
            · obtain ⟨⟨hvx, hvS⟩, hva⟩ := hh
              rw [List.count_eq_zero.2 hva] at h1
              simp [hvS, Ne.symm hvx] at h1
            · rfl
  rw [← key, Finset.card_sigma]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_sigma]
  simp only [Finset.card_product]

lemma card_LS [Fintype α] (m : ℕ) : ∀ (S : Finset α), S.card = m →
    (LS S).card = m ! * catalan m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS
  rcases m with _ | k
  · rw [Finset.card_eq_zero.1 hS, LS_empty]
    simp
  · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [card_LS_rec S hne]
    have inner : ∀ x ∈ S, ∑ A ∈ (S.erase x).powerset, (LS A).card * (LS (S.erase x \ A)).card
        = k ! * catalan (k + 1) := by
      intro x hx
      have hcard : (S.erase x).card = k := by
        rw [Finset.card_erase_of_mem hx, hS]
        rfl
      rw [Finset.sum_congr rfl (g := fun A => (fun i => (i ! * catalan i) *
        ((k - i)! * catalan (k - i))) A.card)]
      · rw [Finset.sum_powerset_apply_card (fun i => (i ! * catalan i) *
          ((k - i)! * catalan (k - i))), hcard, catalan_succ,
          Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (k - i)) _, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [smul_eq_mul, ← Nat.choose_mul_factorial_mul_factorial hi]
        ring
      · intro A hA
        rw [Finset.mem_powerset] at hA
        have h1 : A.card ≤ k := hcard ▸ Finset.card_le_card hA
        rw [ih A.card (by omega) A rfl, ih (k - A.card) (by omega) _
          (by rw [Finset.card_sdiff_of_subset hA, hcard])]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, hS, smul_eq_mul, Nat.factorial_succ]
    ring

end Aux

lemma count_ofFn {n m : ℕ} (s : Fin m → Fin n) (v : Fin n) :
    (List.ofFn s).count v = (Finset.univ.filter (fun i => s i = v)).card := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

lemma nc_iff {N : ℕ} {β : Type*} [DecidableEq β] (s : Fin N → β) :
    NonCrossing' s ↔ NCl (List.ofFn s) := by
  rw [List.ofFn_eq_map]
  constructor
  · intro h x y hxy hs
    obtain ⟨l', hl', e⟩ := List.sublist_map_iff.1 hs
    have hp := (List.pairwise_lt_finRange N).sublist hl'
    rcases l' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at e
    simp at hp
    obtain ⟨rfl, rfl, h3, h4⟩ := e
    exact hxy (h a b c d hp.1.1 hp.2.1.1 hp.2.2 h3 h4)
  · intro h a b c d hab hbc hcd hac hbd
    by_contra hne
    apply h (s a) (s b) hne
    have : [s a, s b, s a, s b] = List.map s [a, b, c, d] := by simp [hac, hbd]
    rw [this]
    apply List.Sublist.map
    have hp : List.Pairwise (· < ·) [a, b, c, d] := by
      simp
      exact ⟨⟨hab, hab.trans hbc, (hab.trans hbc).trans hcd⟩, ⟨hbc, hbc.trans hcd⟩, hcd⟩
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · exact List.subperm_of_subset hp.nodup (fun z _ => List.mem_finRange z)
    · exact hp.imp le_of_lt
    · exact (List.pairwise_lt_finRange N).imp le_of_lt

lemma mem_Dset {n : ℕ} (s : Fin (2 * n) → Fin n) : s ∈ Dset n ↔
    (∀ v, (Finset.univ.filter (fun i => s i = v)).card = 2) ∧ NonCrossing' s := by
  unfold Dset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_Dset (n : ℕ) : (Dset n).card = n ! * catalan n := by
  rw [← card_LS n (Finset.univ : Finset (Fin n)) (by simp)]
  apply Finset.card_bij (fun s _ => List.ofFn s)
  · intro s hs
    rw [mem_Dset] at hs
    rw [mem_LS, ← nc_iff]
    refine ⟨fun v => ?_, hs.2⟩
    rw [count_ofFn]
    simpa using hs.1 v
  · intro s _ t _ e
    exact List.ofFn_injective e
  · intro l hl
    rw [mem_LS] at hl
    have hlen : l.length = 2 * n := by
      rw [length_of_Cnt hl.1]
      simp
    have hl' : List.ofFn (fun i => l.get (Fin.cast hlen.symm i)) = l :=
      List.ext_get (by simp [hlen]) (by simp)
    refine ⟨fun i => l.get (Fin.cast hlen.symm i), ?_, hl'⟩
    rw [mem_Dset]
    rw [← hl', ← nc_iff] at hl
    refine ⟨fun v => ?_, hl.2⟩
    have := hl.1 v
    rw [count_ofFn] at this
    simpa using this

end OMA.P366383

namespace OMA.P366383

/-- Digraphs (loops allowed) with a unique Eulerian tour in which every vertex has two
outgoing arcs. -/
def Reg (n : ℕ) : Set (Digraph (Fin n)) :=
  {H | HasUniqueEulerianTour H ∧ ∀ v, Nat.card {e : Arc H // e.1.1 = v} = 2}

/-- The graph traced by a cyclic word. -/
def wordGraph {n N : ℕ} [NeZero N] (s : Fin N → Fin n) : Digraph (Fin n) :=
  ⟨fun x y => ∃ i, s i = x ∧ s (i + 1) = y⟩

end OMA.P366383

namespace OMA.P366383

lemma card_filter_natcard {N : ℕ} {α : Type*} [DecidableEq α] (s : Fin N → α) (v : α) :
    (Finset.univ.filter (fun i => s i = v)).card = Nat.card {i // s i = v} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma twice_of_count {N : ℕ} {α : Type*} [DecidableEq α] (s : Fin N → α)
    (h : ∀ v, (Finset.univ.filter (fun i => s i = v)).card = 2) : AtMostTwice s := by
  intro i j k hij hjk
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have hsub : ({i, j, k} : Finset (Fin N)) ⊆ Finset.univ.filter (fun x => s x = s j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact hij
    · rfl
    · exact hjk.symm
  have := Finset.card_le_card hsub
  rw [h, Finset.card_eq_three.mpr ⟨i, j, k, h1, h3, h2, rfl⟩] at this
  omega

lemma wordGraph_mem {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n) {s : Fin (2 * n) → Fin n}
    (hs : s ∈ Dset n) : wordGraph s ∈ Reg n := by
  rw [mem_Dset] at hs
  have h2 := twice_of_count s hs.1
  have hnc : NonCrossing s := hs.2
  have hw : IsWord (wordGraph s) s := fun _ _ => Iff.rfl
  have hN : 3 ≤ 2 * n := by omega
  obtain ⟨σ, hσ, huniq, -⟩ := word_unique hN hw h2 hnc
  refine ⟨(unique_iff _ (arcAt hw 0)).mpr ⟨σ, hσ, huniq⟩, fun v => ?_⟩
  have e : {i // s i = v} ≃ {e : Arc (wordGraph s) // e.1.1 = v} :=
    (Equiv.ofBijective _ (arcAt_bij hN hw h2 hnc)).subtypeEquiv (fun i => Iff.rfl)
  rw [← Nat.card_congr e, ← card_filter_natcard]
  exact hs.1 v

lemma nc_of_tour {n : ℕ} {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ)
    (huniq : ∀ σ', EulerSucc G σ' → σ' = σ) {q : ℕ} [NeZero q] (t : Fin q ≃ Arc G)
    (ht : ∀ i, t (i + 1) = σ (t i)) : NonCrossing' (fun i => (t i).1.1) := by
  intro a b c d hab hbc hcd hac hbd
  exfalso
  let t' : Fin q ≃ Arc G := (Equiv.addRight a).trans t
  have ht' : ∀ i, t' (i + 1) = σ (t' i) := by
    intro i
    simp only [t', Equiv.trans_apply, Equiv.coe_addRight]
    rw [add_right_comm]; exact ht _
  have hv : ∀ x : Fin q, t' (((x - a : Fin q).val : ℕ) : Fin q) = t x := by
    intro x
    simp only [t', Equiv.trans_apply, Equiv.coe_addRight, Fin.cast_val_eq_self, sub_add_cancel]
  have hb := Fin.sub_val_of_le (le_of_lt hab)
  have hc := Fin.sub_val_of_le (le_of_lt (hab.trans hbc))
  have hd := Fin.sub_val_of_le (le_of_lt ((hab.trans hbc).trans hcd))
  have lab := Fin.lt_def.mp hab
  have lbc := Fin.lt_def.mp hbc
  have lcd := Fin.lt_def.mp hcd
  refine no_crossing hσ huniq t' ht' (b - a).val (c - a).val (d - a).val
    (by omega) (by omega) (by omega) (d - a).2 ?_ ?_
  · rw [hv c]; simpa [t'] using hac
  · rw [hv b, hv d]; exact hbd

lemma dset_of_tour {n : ℕ} [NeZero (2 * n)] {H : Digraph (Fin n)} {σ : Arc H → Arc H}
    (hσ : EulerSucc H σ) (huniq : ∀ σ', EulerSucc H σ' → σ' = σ)
    (hdeg : ∀ v, Nat.card {e : Arc H // e.1.1 = v} = 2) (t : Fin (2 * n) ≃ Arc H)
    (ht : ∀ i, t (i + 1) = σ (t i)) :
    (fun i => (t i).1.1) ∈ Dset n ∧ wordGraph (fun i => (t i).1.1) = H := by
  have hnext : ∀ i, (t (i + 1)).1.1 = (t i).1.2 := fun i => by rw [ht, hσ.1]
  refine ⟨(mem_Dset _).mpr ⟨fun v => ?_, nc_of_tour hσ huniq t ht⟩, ?_⟩
  · rw [card_filter_natcard]
    exact (Nat.card_congr (t.subtypeEquiv (fun i => Iff.rfl))).trans (hdeg v)
  · ext x y
    show (∃ i, (t i).1.1 = x ∧ (t (i + 1)).1.1 = y) ↔ H.Adj x y
    constructor
    · rintro ⟨i, rfl, rfl⟩
      rw [hnext]; exact (t i).2
    · intro h
      refine ⟨t.symm ⟨(x, y), h⟩, by simp, by rw [hnext]; simp⟩

lemma card_arc {n : ℕ} {H : Digraph (Fin n)}
    (hdeg : ∀ v, Nat.card {e : Arc H // e.1.1 = v} = 2) : Nat.card (Arc H) = 2 * n := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun e : Arc H => e.1.1)), Nat.card_sigma]
  simp [hdeg]
  ring

lemma exists_word {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n) {H : Digraph (Fin n)}
    (hH : H ∈ Reg n) : ∃ s ∈ Dset n, wordGraph s = H := by
  obtain ⟨hU, hdeg⟩ := hH
  have hne : Nonempty {e : Arc H // e.1.1 = ⟨0, by omega⟩} :=
    (Nat.card_pos_iff.mp (by rw [hdeg]; norm_num)).1
  obtain ⟨⟨e0, -⟩⟩ := hne
  obtain ⟨σ, hσ, huniq⟩ := (unique_iff H e0).mp hU
  obtain ⟨q, t, -, hrot⟩ := tour_of_succ hσ e0
  have hq : q = 2 * n := by
    rw [← card_arc hdeg, ← Nat.card_congr t, Nat.card_eq_fintype_card, Fintype.card_fin]
  subst hq
  have ht : ∀ i, t (i + 1) = σ (t i) := fun i => by rw [← hrot, finRotate_apply]
  exact ⟨_, dset_of_tour hσ huniq hdeg t ht⟩

lemma fiber_card {n : ℕ} [NeZero (2 * n)] [DecidableEq (Digraph (Fin n))] (hn : 2 ≤ n)
    {s0 : Fin (2 * n) → Fin n} (hs0 : s0 ∈ Dset n) :
    ((Dset n).filter (fun s => wordGraph s = wordGraph s0)).card = 2 * n := by
  have hN : 3 ≤ 2 * n := by omega
  have hd := (mem_Dset s0).mp hs0
  have h2 := twice_of_count s0 hd.1
  have hnc : NonCrossing s0 := hd.2
  have hw : IsWord (wordGraph s0) s0 := fun _ _ => Iff.rfl
  obtain ⟨σ, hσ, huniq, hσa⟩ := word_unique hN hw h2 hnc
  have hdeg := (wordGraph_mem hn hs0).2
  let E := Equiv.ofBijective _ (arcAt_bij hN hw h2 hnc)
  have key : (Dset n).filter (fun s => wordGraph s = wordGraph s0) =
      Finset.univ.image (fun k : Fin (2 * n) => fun i => s0 (i + k)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hg⟩
      have hsd := (mem_Dset s).mp hs
      have hws : IsWord (wordGraph s0) s := by
        rw [← hg]; exact fun _ _ => Iff.rfl
      obtain ⟨k, hk⟩ := word_rot hN hw h2 hnc hws (twice_of_count s hsd.1) hsd.2
      exact ⟨k, funext fun i => (hk i).symm⟩
    · rintro ⟨k, rfl⟩
      let t : Fin (2 * n) ≃ Arc (wordGraph s0) := (Equiv.addRight k).trans E
      have ht : ∀ i, t (i + 1) = σ (t i) := by
        intro i
        simp only [t, E, Equiv.trans_apply, Equiv.coe_addRight, Equiv.ofBijective_apply, hσa]
        rw [add_right_comm]
      exact dset_of_tour hσ huniq hdeg t ht
  rw [key, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro k k' hkk
  have e0 := congrFun hkk 0
  have e1 := congrFun hkk 1
  simp only [zero_add] at e0 e1
  exact pair_inj hN h2 hnc e0 (by rw [add_comm k 1, add_comm k' 1]; exact e1)

theorem cardD_Reg (n : ℕ) (hn : 2 ≤ n) : (Dset n).card = 2 * n * Nat.card (Reg n) := by
  classical
  have : NeZero (2 * n) := ⟨by omega⟩
  have hR : Reg n = ↑((Dset n).image wordGraph) := by
    ext H
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hH; exact exists_word hn hH
    · rintro ⟨s, hs, rfl⟩; exact wordGraph_mem hn hs
  rw [hR, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_image wordGraph (Dset n),
    Finset.sum_congr rfl (g := fun _ => 2 * n), Finset.sum_const, smul_eq_mul, mul_comm]
  intro H hH
  obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hH
  exact fiber_card hn hs0

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

lemma fixed_all {G : Digraph (Fin n)} {τ : Arc G → Arc G} (hτ : EulerSucc G τ) {e : Arc G}
    (he : τ e = e) (e' : Arc G) : e' = e := by
  obtain ⟨k, hk⟩ := hτ.2 e e'
  rw [← hk, Function.iterate_fixed he]

section transfer

variable {G H : Digraph (Fin n)} (hGH : ∀ x y, G.Adj x y ↔ H.Adj x y ∧ x ≠ y)
  (hout : ∀ x, H.Adj x x → ∃ y, G.Adj x y) (hin : ∀ x, H.Adj x x → ∃ y, G.Adj y x)
  (houtU : ∀ x, H.Adj x x → ∀ y z, G.Adj x y → G.Adj x z → y = z)

include hGH in
lemma g_ne {x y : Fin n} (h : G.Adj x y) : x ≠ y := ((hGH x y).mp h).2

/-- Arcs of `G` seen in `H`. -/
def ι (g : Arc G) : Arc H := ⟨g.1, ((hGH _ _).mp g.2).1⟩

lemma ι_inj : Injective (ι hGH) := by
  intro a b h
  have := congrArg Subtype.val h
  exact Subtype.ext this

/-- The chosen arc of `G` leaving a looped vertex. -/
noncomputable def outArc (x : Fin n) (hx : H.Adj x x) : Arc G :=
  ⟨(x, Classical.choose (hout x hx)), Classical.choose_spec (hout x hx)⟩

include houtU in
lemma outArc_eq (x : Fin n) (hx : H.Adj x x) (g : Arc G) (hg : g.1.1 = x) :
    g = outArc hout x hx := by
  apply Subtype.ext
  apply Prod.ext hg
  have h1 := g.2
  rw [hg] at h1
  exact houtU x hx _ _ h1 (Classical.choose_spec (hout x hx))

include hGH in
lemma ne_of_arc_tail {g : Arc G} : g.1.1 ≠ g.1.2 := g_ne hGH g.2

open Classical in
/-- Insert the forced loops. -/
noncomputable def lift (σ : Arc G → Arc G) (e : Arc H) : Arc H :=
  if he : H.Adj e.1.2 e.1.2 then
    (if e.1.1 = e.1.2 then ι hGH (outArc hout e.1.2 he) else ⟨(e.1.2, e.1.2), he⟩)
  else ι hGH (σ ⟨e.1, (hGH _ _).mpr ⟨e.2, fun h => he (h ▸ e.2)⟩⟩)

lemma lift_loop (σ : Arc G → Arc G) (e : Arc H) (he : H.Adj e.1.2 e.1.2) (hl : e.1.1 = e.1.2) :
    lift hGH hout σ e = ι hGH (outArc hout e.1.2 he) := by
  unfold lift; rw [dif_pos he, if_pos hl]

lemma lift_in (σ : Arc G → Arc G) (e : Arc H) (he : H.Adj e.1.2 e.1.2) (hl : e.1.1 ≠ e.1.2) :
    lift hGH hout σ e = ⟨(e.1.2, e.1.2), he⟩ := by
  unfold lift; rw [dif_pos he, if_neg hl]

lemma lift_else (σ : Arc G → Arc G) (g : Arc G) (hv : ¬ H.Adj g.1.2 g.1.2) :
    lift hGH hout σ (ι hGH g) = ι hGH (σ g) := by
  unfold lift
  rw [dif_neg (show ¬ H.Adj (ι hGH g).1.2 (ι hGH g).1.2 from hv)]; rfl

include houtU in
lemma tau_loop {τ : Arc H → Arc H} (hτ : EulerSucc H τ) (x : Fin n) (hx : H.Adj x x) :
    τ ⟨(x, x), hx⟩ = ι hGH (outArc hout x hx) := by
  have ht : (τ ⟨(x, x), hx⟩).1.1 = x := hτ.1 _
  by_cases hh : (τ ⟨(x, x), hx⟩).1.2 = x
  · exfalso
    have hfix : τ ⟨(x, x), hx⟩ = ⟨(x, x), hx⟩ := Subtype.ext (Prod.ext ht hh)
    have := fixed_all hτ hfix (ι hGH (outArc hout x hx))
    have h2 := congrArg (fun e : Arc H => e.1.2) this
    simp only [ι, outArc] at h2
    exact g_ne hGH (Classical.choose_spec (hout x hx)) h2.symm
  · have hg : G.Adj (τ ⟨(x, x), hx⟩).1.1 (τ ⟨(x, x), hx⟩).1.2 :=
      (hGH _ _).mpr ⟨(τ ⟨(x, x), hx⟩).2, by rw [ht]; exact Ne.symm hh⟩
    have := outArc_eq hout houtU x hx ⟨_, hg⟩ ht
    rw [← this]; rfl

include houtU hin in
lemma lift_euler {σ : Arc G → Arc G} (hσ : EulerSucc G σ) :
    EulerSucc H (lift hGH hout σ) := by
  have hstep : ∀ g : Arc G, ∃ m, (lift hGH hout σ)^[m] (ι hGH g) = ι hGH (σ g) := by
    intro g
    by_cases hv : H.Adj g.1.2 g.1.2
    · refine ⟨2, ?_⟩
      have e1 : lift hGH hout σ (ι hGH g) = ⟨(g.1.2, g.1.2), hv⟩ :=
        lift_in hGH hout σ (ι hGH g) hv (ne_of_arc_tail hGH)
      have e2 : lift hGH hout σ ⟨(g.1.2, g.1.2), hv⟩ = ι hGH (σ g) := by
        rw [lift_loop hGH hout σ _ hv rfl]
        congr 1
        exact (outArc_eq hout houtU _ hv (σ g) (hσ.1 g)).symm
      show lift hGH hout σ (lift hGH hout σ (ι hGH g)) = _
      rw [e1, e2]
    · exact ⟨1, lift_else hGH hout σ g hv⟩
  have hiter : ∀ (k : ℕ) (g : Arc G),
      ∃ m, (lift hGH hout σ)^[m] (ι hGH g) = ι hGH (σ^[k] g) := by
    intro k
    induction k with
    | zero => intro g; exact ⟨0, rfl⟩
    | succ k ih =>
      intro g
      obtain ⟨m1, hm1⟩ := ih g
      obtain ⟨m2, hm2⟩ := hstep (σ^[k] g)
      refine ⟨m2 + m1, ?_⟩
      rw [iterate_add_apply, hm1, hm2, iterate_succ_apply']
  have hto : ∀ e : Arc H, ∃ g : Arc G, ∃ m, (lift hGH hout σ)^[m] e = ι hGH g := by
    intro e
    by_cases hl : e.1.1 = e.1.2
    · have hx : H.Adj e.1.2 e.1.2 := hl ▸ e.2
      exact ⟨outArc hout e.1.2 hx, 1, lift_loop hGH hout σ e hx hl⟩
    · exact ⟨⟨e.1, (hGH _ _).mpr ⟨e.2, hl⟩⟩, 0, rfl⟩
  have hfrom : ∀ e : Arc H, ∃ g : Arc G, ∃ m, (lift hGH hout σ)^[m] (ι hGH g) = e := by
    intro e
    by_cases hl : e.1.1 = e.1.2
    · have hx : H.Adj e.1.2 e.1.2 := hl ▸ e.2
      obtain ⟨y, hy⟩ := hin e.1.2 hx
      refine ⟨⟨(y, e.1.2), hy⟩, 1, ?_⟩
      show lift hGH hout σ (ι hGH ⟨(y, e.1.2), hy⟩) = e
      rw [lift_in hGH hout σ (ι hGH ⟨(y, e.1.2), hy⟩) hx (g_ne hGH hy)]
      exact Subtype.ext (Prod.ext hl.symm rfl)
    · exact ⟨⟨e.1, (hGH _ _).mpr ⟨e.2, hl⟩⟩, 0, rfl⟩
  refine ⟨fun e => ?_, fun e e' => ?_⟩
  · by_cases hx : H.Adj e.1.2 e.1.2
    · by_cases hl : e.1.1 = e.1.2
      · rw [lift_loop hGH hout σ e hx hl]; rfl
      · rw [lift_in hGH hout σ e hx hl]
    · have hl : e.1.1 ≠ e.1.2 := fun h => hx (h ▸ e.2)
      have := lift_else hGH hout σ ⟨e.1, (hGH _ _).mpr ⟨e.2, hl⟩⟩ hx
      rw [show e = ι hGH ⟨e.1, (hGH _ _).mpr ⟨e.2, hl⟩⟩ from rfl, this]
      exact hσ.1 _
  · obtain ⟨g1, m1, hm1⟩ := hto e
    obtain ⟨g2, m2, hm2⟩ := hfrom e'
    obtain ⟨k, hk⟩ := hσ.2 g1 g2
    obtain ⟨m, hm⟩ := hiter k g1
    refine ⟨m2 + (m + m1), ?_⟩
    rw [iterate_add_apply, iterate_add_apply, hm1, hm, hk, hm2]

end transfer

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

section transfer2

variable {G H : Digraph (Fin n)} (hGH : ∀ x y, G.Adj x y ↔ H.Adj x y ∧ x ≠ y)
  (hout : ∀ x, H.Adj x x → ∃ y, G.Adj x y) (hin : ∀ x, H.Adj x x → ∃ y, G.Adj y x)
  (houtU : ∀ x, H.Adj x x → ∀ y z, G.Adj x y → G.Adj x z → y = z)

open Classical in
/-- Skip the loops. -/
noncomputable def proj (τ : Arc H → Arc H) (g : Arc G) : Arc G :=
  if h1 : (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2 then
    ⟨(τ (ι hGH g)).1, (hGH _ _).mpr ⟨(τ (ι hGH g)).2, h1⟩⟩
  else if h2 : (τ (τ (ι hGH g))).1.1 ≠ (τ (τ (ι hGH g))).1.2 then
    ⟨(τ (τ (ι hGH g))).1, (hGH _ _).mpr ⟨(τ (τ (ι hGH g))).2, h2⟩⟩
  else g

lemma proj_a (τ : Arc H → Arc H) (g : Arc G)
    (h1 : (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2) : ι hGH (proj hGH τ g) = τ (ι hGH g) := by
  unfold proj; rw [dif_pos h1]; rfl

lemma proj_b (τ : Arc H → Arc H) (g : Arc G)
    (h1 : ¬ (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2)
    (h2 : (τ (τ (ι hGH g))).1.1 ≠ (τ (τ (ι hGH g))).1.2) :
    ι hGH (proj hGH τ g) = τ (τ (ι hGH g)) := by
  unfold proj; rw [dif_neg h1, dif_pos h2]; rfl

/-- After a loop the successor is a genuine arc. -/
lemma after_loop {τ : Arc H → Arc H} (hτ : EulerSucc H τ) (g : Arc G)
    (h1 : ¬ (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2) :
    ∃ hx : H.Adj g.1.2 g.1.2, τ (ι hGH g) = ⟨(g.1.2, g.1.2), hx⟩ := by
  push Not at h1
  have ht : (τ (ι hGH g)).1.1 = g.1.2 := hτ.1 _
  have hx : H.Adj g.1.2 g.1.2 := by
    have := (τ (ι hGH g)).2
    rw [← h1, ht] at this; exact this
  exact ⟨hx, Subtype.ext (Prod.ext ht (h1 ▸ ht))⟩

include hout houtU in
lemma after_loop2 {τ : Arc H → Arc H} (hτ : EulerSucc H τ) (g : Arc G)
    (h1 : ¬ (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2) :
    (τ (τ (ι hGH g))).1.1 ≠ (τ (τ (ι hGH g))).1.2 := by
  obtain ⟨hx, he⟩ := after_loop hGH hτ g h1
  rw [he, tau_loop hGH hout houtU hτ _ hx]
  exact ne_of_arc_tail hGH

include hout houtU in
lemma proj_euler {τ : Arc H → Arc H} (hτ : EulerSucc H τ) : EulerSucc G (proj hGH τ) := by
  refine ⟨fun g => ?_, fun g g' => ?_⟩
  · have key : (ι hGH (proj hGH τ g)).1.1 = g.1.2 := by
      by_cases h1 : (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2
      · rw [proj_a hGH τ g h1]; exact hτ.1 _
      · rw [proj_b hGH τ g h1 (after_loop2 hGH hout houtU hτ g h1), hτ.1]
        obtain ⟨hx, he⟩ := after_loop hGH hτ g h1
        rw [he]
    exact key
  · have main : ∀ m : ℕ, ∀ g g' : Arc G, τ^[m] (ι hGH g) = ι hGH g' →
        ∃ k, (proj hGH τ)^[k] g = g' := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro g g' hm
        rcases m with _ | m
        · exact ⟨0, ι_inj hGH hm⟩
        · rw [iterate_succ_apply] at hm
          by_cases h1 : (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2
          · rw [← proj_a hGH τ g h1] at hm
            obtain ⟨k, hk⟩ := ih m (by omega) _ _ hm
            exact ⟨k + 1, by rw [iterate_succ_apply]; exact hk⟩
          · rcases m with _ | m
            · exfalso
              simp only [iterate_zero, id] at hm
              apply h1
              rw [hm]; exact ne_of_arc_tail hGH
            · rw [iterate_succ_apply,
                ← proj_b hGH τ g h1 (after_loop2 hGH hout houtU hτ g h1)] at hm
              obtain ⟨k, hk⟩ := ih m (by omega) _ _ hm
              exact ⟨k + 1, by rw [iterate_succ_apply]; exact hk⟩
    obtain ⟨m, hm⟩ := hτ.2 (ι hGH g) (ι hGH g')
    exact main m g g' hm

include hout houtU in
lemma proj_lift {σ : Arc G → Arc G} (hσ : EulerSucc G σ) :
    proj hGH (lift hGH hout σ) = σ := by
  funext g
  apply ι_inj hGH
  by_cases hv : H.Adj g.1.2 g.1.2
  · have e1 : lift hGH hout σ (ι hGH g) = ⟨(g.1.2, g.1.2), hv⟩ :=
      lift_in hGH hout σ (ι hGH g) hv (ne_of_arc_tail hGH)
    have e2 : lift hGH hout σ ⟨(g.1.2, g.1.2), hv⟩ = ι hGH (σ g) := by
      rw [lift_loop hGH hout σ _ hv rfl]
      congr 1
      exact (outArc_eq hout houtU _ hv (σ g) (hσ.1 g)).symm
    have h1 : ¬ (lift hGH hout σ (ι hGH g)).1.1 ≠ (lift hGH hout σ (ι hGH g)).1.2 := by
      rw [e1]; simp
    have h2 : (lift hGH hout σ (lift hGH hout σ (ι hGH g))).1.1 ≠
        (lift hGH hout σ (lift hGH hout σ (ι hGH g))).1.2 := by
      rw [e1, e2]; exact ne_of_arc_tail hGH
    rw [proj_b hGH _ g h1 h2, e1, e2]
  · have e1 := lift_else hGH hout σ g hv
    have h1 : (lift hGH hout σ (ι hGH g)).1.1 ≠ (lift hGH hout σ (ι hGH g)).1.2 := by
      rw [e1]; exact ne_of_arc_tail hGH
    rw [proj_a hGH _ g h1, e1]

include hout houtU in
lemma lift_proj {τ : Arc H → Arc H} (hτ : EulerSucc H τ) :
    lift hGH hout (proj hGH τ) = τ := by
  have hinj : Injective τ := Finite.injective_iff_surjective.mpr (surj_of_cyc τ hτ.2)
  funext e
  by_cases hx : H.Adj e.1.2 e.1.2
  · by_cases hl : e.1.1 = e.1.2
    · rw [lift_loop hGH hout _ e hx hl]
      have : e = ⟨(e.1.2, e.1.2), hx⟩ := Subtype.ext (Prod.ext hl rfl)
      have h := tau_loop hGH hout houtU hτ _ hx
      rw [← this] at h; exact h.symm
    · rw [lift_in hGH hout _ e hx hl]
      have ht : (τ e).1.1 = e.1.2 := hτ.1 e
      by_cases hl2 : (τ e).1.2 = e.1.2
      · exact Subtype.ext (Prod.ext (show e.1.2 = (τ e).1.1 from ht.symm)
          (show e.1.2 = (τ e).1.2 from hl2.symm))
      · exfalso
        have hg : G.Adj (τ e).1.1 (τ e).1.2 := (hGH _ _).mpr ⟨(τ e).2, by rw [ht]; exact Ne.symm hl2⟩
        have h3 : τ e = ι hGH (outArc hout e.1.2 hx) := by
          have := outArc_eq hout houtU _ hx ⟨_, hg⟩ ht
          rw [← this]; rfl
        rw [← tau_loop hGH hout houtU hτ _ hx] at h3
        have := hinj h3
        exact hl (by rw [this])
  · have hl : e.1.1 ≠ e.1.2 := fun h => hx (h ▸ e.2)
    let g : Arc G := ⟨e.1, (hGH _ _).mpr ⟨e.2, hl⟩⟩
    have hge : e = ι hGH g := rfl
    rw [hge, lift_else hGH hout _ g hx]
    have h1 : (τ (ι hGH g)).1.1 ≠ (τ (ι hGH g)).1.2 := by
      intro h
      obtain ⟨hx', -⟩ := after_loop hGH hτ g (by push Not; exact h)
      exact hx hx'
    exact proj_a hGH τ g h1

include hGH hout hin houtU in
theorem unique_transfer (e0 : Arc G) : HasUniqueEulerianTour G ↔ HasUniqueEulerianTour H := by
  rw [unique_iff G e0, unique_iff H (ι hGH e0)]
  constructor
  · rintro ⟨σ0, h0, hu⟩
    refine ⟨lift hGH hout σ0, lift_euler hGH hout hin houtU h0, fun τ hτ => ?_⟩
    rw [← lift_proj hGH hout houtU hτ, hu _ (proj_euler hGH hout houtU hτ)]
  · rintro ⟨τ0, h0, hu⟩
    refine ⟨proj hGH τ0, proj_euler hGH hout houtU h0, fun σ hσ => ?_⟩
    rw [← proj_lift hGH hout houtU hσ, hu _ (lift_euler hGH hout hin houtU hσ)]

end transfer2

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

/-- Remove the loops. -/
def del (H : Digraph (Fin n)) : Digraph (Fin n) := ⟨fun x y => H.Adj x y ∧ x ≠ y⟩

/-- Add a loop at every vertex with a single outgoing arc. -/
def aug (G : Digraph (Fin n)) : Digraph (Fin n) :=
  ⟨fun x y => G.Adj x y ∨ (x = y ∧ Nat.card {e : Arc G // e.1.1 = x} = 1)⟩

open Classical in
lemma deg_eq (G : Digraph (Fin n)) (x : Fin n) :
    Nat.card {e : Arc G // e.1.1 = x} = (Finset.univ.filter (fun y => G.Adj x y)).card := by
  have e : {e : Arc G // e.1.1 = x} ≃ {y // G.Adj x y} :=
    { toFun := fun e => ⟨e.1.1.2, by have := e.1.2; rw [e.2] at this; exact this⟩
      invFun := fun y => ⟨⟨(x, y.1), y.2⟩, rfl⟩
      left_inv := fun e => by
        obtain ⟨⟨⟨a, b⟩, h⟩, h'⟩ := e
        simp only at h'
        subst h'
        rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma in_of_out {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ) (a : Arc G) :
    ∃ y, G.Adj y a.1.1 := by
  obtain ⟨g, hg⟩ := surj_of_cyc σ hσ.2 a
  refine ⟨g.1.1, ?_⟩
  have h1 := g.2
  have h2 : g.1.2 = a.1.1 := by rw [← hσ.1 g, hg]
  rw [← h2]; exact h1

lemma out_of_in {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ) (g : Arc G) :
    ∃ y, G.Adj g.1.2 y := ⟨(σ g).1.2, by have := (σ g).2; rw [hσ.1] at this; exact this⟩

open Classical in
/-- In the word of the unique tour no vertex is left three times. -/
lemma deg_le_two {G : Digraph (Fin n)} {σ : Arc G → Arc G} (hσ : EulerSucc G σ)
    (huniq : ∀ σ', EulerSucc G σ' → σ' = σ) (x : Fin n) :
    (Finset.univ.filter (fun y => G.Adj x y)).card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y1, h1, y2, h2, y3, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hcon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
  let a1 : Arc G := ⟨(x, y1), h1⟩
  obtain ⟨q, t, -, hrot⟩ := tour_of_succ hσ a1
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; exact (t.symm a1).elim0
    · exact h
  have : NeZero q := ⟨by omega⟩
  have ht : ∀ i, t (i + 1) = σ (t i) := fun i => by rw [← finRotate_apply, hrot]
  let p1 := t.symm a1
  let t' : Fin q ≃ Arc G := (Equiv.addRight p1).trans t
  have ht' : ∀ i, t' (i + 1) = σ (t' i) := by
    intro i
    simp only [t', Equiv.trans_apply, Equiv.coe_addRight]
    rw [← ht]; congr 1; abel
  let r2 := t'.symm ⟨(x, y2), h2⟩
  let r3 := t'.symm ⟨(x, y3), h3⟩
  have hx0 : (t' 0).1.1 = x := by
    simp only [t', Equiv.trans_apply, Equiv.coe_addRight, zero_add, p1, Equiv.apply_symm_apply]
    rfl
  have hx2 : (t' r2).1.1 = x := by simp only [r2, Equiv.apply_symm_apply]
  have hx3 : (t' r3).1.1 = x := by simp only [r3, Equiv.apply_symm_apply]
  have hne : ∀ (u v : Fin n) (hu : G.Adj x u) (hv : G.Adj x v), u ≠ v →
      t'.symm ⟨(x, u), hu⟩ ≠ t'.symm ⟨(x, v), hv⟩ := by
    intro u v hu hv huv h
    have := congrArg (fun e : Arc G => e.1.2) (t'.symm.injective h)
    exact huv this
  have h0 : t'.symm a1 = 0 := by
    apply t'.injective
    rw [Equiv.apply_symm_apply]
    simp only [t', Equiv.trans_apply, Equiv.coe_addRight, zero_add, p1, Equiv.apply_symm_apply]
  have r2ne : r2 ≠ 0 := by rw [← h0]; exact hne _ _ h2 h1 (Ne.symm h12)
  have r3ne : r3 ≠ 0 := by rw [← h0]; exact hne _ _ h3 h1 (Ne.symm h13)
  have r23 : r2 ≠ r3 := hne _ _ h2 h3 h23
  have pos : ∀ r : Fin q, r ≠ 0 → 0 < r.val := fun r hr => by
    rcases Nat.eq_zero_or_pos r.val with h | h
    · exact absurd (Fin.ext h) hr
    · exact h
  have key : ∀ r r' : Fin q, r ≠ 0 → r.val < r'.val → (t' r).1.1 = x → (t' r').1.1 = x →
      False := by
    intro r r' hr hlt hr1 hr2
    apply no_triple hσ huniq t' ht' r.val r'.val (pos r hr) hlt r'.2
    · rw [Fin.cast_val_eq_self, hx0, hr1]
    · rw [Fin.cast_val_eq_self, Fin.cast_val_eq_self, hr1, hr2]
  rcases lt_or_gt_of_ne (fun h => r23 (Fin.ext h)) with h | h
  · exact key r2 r3 r2ne h hx2 hx3
  · exact key r3 r2 r3ne h hx3 hx2

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

open Classical in
lemma card_filter_eq_natcard (P : Fin n → Prop) :
    (Finset.univ.filter P).card = Nat.card {y // P y} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
lemma aug_mem (hn : 2 ≤ n) {G : Digraph (Fin n)} (hG : G ∈ Counted n) : aug G ∈ Reg n := by
  obtain ⟨hloop, hiso, htour⟩ := hG
  let x0 : Fin n := ⟨0, by omega⟩
  have hout0 : ∀ x, ∃ y, G.Adj x y := by
    intro x
    obtain ⟨w, hw | hw⟩ := hiso x
    · exact ⟨w, hw⟩
    · have e0 : Arc G := ⟨(w, x), hw⟩
      obtain ⟨σ, hσ, -⟩ := (unique_iff G e0).mp htour
      exact out_of_in hσ ⟨(w, x), hw⟩
  obtain ⟨y0, hy0⟩ := hout0 x0
  let e0 : Arc G := ⟨(x0, y0), hy0⟩
  obtain ⟨σ, hσ, huniq⟩ := (unique_iff G e0).mp htour
  have hin0 : ∀ x, ∃ y, G.Adj y x := by
    intro x
    obtain ⟨y, hy⟩ := hout0 x
    exact in_of_out hσ ⟨(x, y), hy⟩
  have hdeg : ∀ x, 1 ≤ (Finset.univ.filter (fun y => G.Adj x y)).card ∧
      (Finset.univ.filter (fun y => G.Adj x y)).card ≤ 2 := by
    intro x
    refine ⟨?_, deg_le_two hσ huniq x⟩
    obtain ⟨y, hy⟩ := hout0 x
    exact Finset.card_pos.mpr ⟨y, by simp [hy]⟩
  have hGH : ∀ x y, G.Adj x y ↔ (aug G).Adj x y ∧ x ≠ y := by
    intro x y
    constructor
    · intro h; exact ⟨Or.inl h, fun hxy => hloop x (hxy ▸ h)⟩
    · rintro ⟨h | ⟨hxy, -⟩, hne⟩
      · exact h
      · exact absurd hxy hne
  have hone : ∀ x, (aug G).Adj x x → (Finset.univ.filter (fun y => G.Adj x y)).card = 1 := by
    intro x hx
    rcases hx with h | ⟨-, h⟩
    · exact absurd h (hloop x)
    · rw [← deg_eq]; exact h
  refine ⟨?_, fun x => ?_⟩
  · refine (unique_transfer hGH (fun x _ => hout0 x) (fun x _ => hin0 x) ?_ e0).mp htour
    intro x hx y z hy hz
    have h1 := hone x hx
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hy' : y ∈ Finset.univ.filter (fun y => G.Adj x y) := by simp [hy]
    have hz' : z ∈ Finset.univ.filter (fun y => G.Adj x y) := by simp [hz]
    rw [ha, Finset.mem_singleton] at hy' hz'
    rw [hy', hz']
  · rw [deg_eq]
    have h1' : Nat.card {e : Arc G // e.1.1 = x} = 1 ↔ (Finset.univ.filter (fun y => G.Adj x y)).card = 1 := by
      rw [deg_eq]
    by_cases h1 : (Finset.univ.filter (fun y => G.Adj x y)).card = 1
    · have hset : Finset.univ.filter (fun y => (aug G).Adj x y) =
          insert x (Finset.univ.filter (fun y => G.Adj x y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        change (G.Adj x y ∨ (x = y ∧ Nat.card {e : Arc G // e.1.1 = x} = 1)) ↔ _
        have hc := h1'.mpr h1
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact Or.inr h
          · exact Or.inl h.symm
        · rintro (h | h)
          · exact Or.inr ⟨h.symm, hc⟩
          · exact Or.inl h
      rw [hset, Finset.card_insert_of_notMem (by simp [hloop x]), h1]
    · have hset : Finset.univ.filter (fun y => (aug G).Adj x y) =
          Finset.univ.filter (fun y => G.Adj x y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (G.Adj x y ∨ (x = y ∧ Nat.card {e : Arc G // e.1.1 = x} = 1)) ↔ _
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact h
          · exact absurd (h1'.mp h) h1
        · intro h; exact Or.inl h
      rw [hset]
      have := hdeg x
      omega

end OMA.P366383

namespace OMA.P366383

variable {n : ℕ}

open Classical in
lemma del_mem (hn : 2 ≤ n) {H : Digraph (Fin n)} (hH : H ∈ Reg n) : del H ∈ Counted n := by
  obtain ⟨htour, hdeg⟩ := hH
  have hdeg' : ∀ x, (Finset.univ.filter (fun y => H.Adj x y)).card = 2 := fun x => by
    rw [← deg_eq]; exact hdeg x
  have hother : ∀ x, ∃ y, H.Adj x y ∧ x ≠ y := by
    intro x
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by rw [hdeg' x]; omega) x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨y, hy, Ne.symm hne⟩
  have hGH : ∀ x y, (del H).Adj x y ↔ H.Adj x y ∧ x ≠ y := fun x y => Iff.rfl
  have hout : ∀ x, H.Adj x x → ∃ y, (del H).Adj x y := fun x _ => hother x
  have houtU : ∀ x, H.Adj x x → ∀ y z, (del H).Adj x y → (del H).Adj x z → y = z := by
    intro x hx y z hy hz
    by_contra hyz
    have h3 : 2 < (Finset.univ.filter (fun y => H.Adj x y)).card :=
      Finset.two_lt_card.mpr ⟨x, by simp [hx], y, by simp [hy.1], z, by simp [hz.1],
        hy.2, hz.2, hyz⟩
    rw [hdeg' x] at h3; omega
  have hin : ∀ x, H.Adj x x → ∃ y, (del H).Adj y x := by
    intro x hx
    let l : Arc H := ⟨(x, x), hx⟩
    obtain ⟨σ, hσ, -⟩ := (unique_iff H l).mp htour
    obtain ⟨e, he⟩ := surj_of_cyc σ hσ.2 l
    have hhead : e.1.2 = x := by rw [← hσ.1 e, he]
    refine ⟨e.1.1, ?_, ?_⟩
    · have := e.2; rw [hhead] at this; exact this
    · intro h
      have hel : e = l := Subtype.ext (Prod.ext h hhead)
      rw [hel] at he
      obtain ⟨y, hy, hne⟩ := hother x
      have := fixed_all hσ he ⟨(x, y), hy⟩
      exact hne (congrArg (fun a : Arc H => a.1.2) this).symm
  obtain ⟨y0, hy0⟩ := hother ⟨0, by omega⟩
  let e0 : Arc (del H) := ⟨(⟨0, by omega⟩, y0), hy0⟩
  refine ⟨fun v h => h.2 rfl, fun v => ?_, (unique_transfer hGH hout hin houtU e0).mpr htour⟩
  obtain ⟨y, hy⟩ := hother v
  exact ⟨y, Or.inl hy⟩

lemma del_aug {G : Digraph (Fin n)} (hloop : ∀ v, ¬ G.Adj v v) : del (aug G) = G := by
  apply Digraph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨h | ⟨hxy, -⟩, hne⟩
    · exact h
    · exact absurd hxy hne
  · intro h
    exact ⟨Or.inl h, fun hxy => hloop x (hxy ▸ h)⟩

open Classical in
lemma aug_del {H : Digraph (Fin n)} (hH : H ∈ Reg n) : aug (del H) = H := by
  have hdeg' : ∀ x, (Finset.univ.filter (fun y => H.Adj x y)).card = 2 := fun x => by
    rw [← deg_eq]; exact hH.2 x
  have key : ∀ x, Nat.card {e : Arc (del H) // e.1.1 = x} = 1 ↔ H.Adj x x := by
    intro x
    rw [deg_eq]
    have hset : Finset.univ.filter (fun y => (del H).Adj x y) =
        (Finset.univ.filter (fun y => H.Adj x y)).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      change (H.Adj x y ∧ x ≠ y) ↔ _
      constructor
      · rintro ⟨h, hne⟩; exact ⟨Ne.symm hne, h⟩
      · rintro ⟨hne, h⟩; exact ⟨h, Ne.symm hne⟩
    rw [hset]
    by_cases hx : H.Adj x x
    · rw [Finset.card_erase_of_mem (by simp [hx]), hdeg' x]
      simp [hx]
    · rw [Finset.erase_eq_of_notMem (by simp [hx]), hdeg' x]
      simp [hx]
  apply Digraph.ext
  funext x y
  apply propext
  change ((H.Adj x y ∧ x ≠ y) ∨ (x = y ∧ Nat.card {e : Arc (del H) // e.1.1 = x} = 1)) ↔ _
  by_cases hxy : x = y
  · subst hxy
    rw [key]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact absurd rfl h
      · exact h
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hxy
    · intro h; exact Or.inl ⟨h, hxy⟩

theorem card_Counted_Reg (n : ℕ) (hn : 2 ≤ n) : Nat.card (Counted n) = Nat.card (Reg n) := by
  apply Nat.card_congr
  exact
    { toFun := fun G => ⟨aug G.1, aug_mem hn G.2⟩
      invFun := fun H => ⟨del H.1, del_mem hn H.2⟩
      left_inv := fun G => Subtype.ext (del_aug G.2.1)
      right_inv := fun H => Subtype.ext (aug_del H.2) }

end OMA.P366383

namespace OMA.P366383

lemma count_eq (n : ℕ) (hn : 2 ≤ n) :
    2 * n * Nat.card (Counted n) = n ! * catalan n := by
  rw [card_Counted_Reg n hn, ← cardD_Reg n hn, card_Dset]

lemma closed_form (m : ℕ) :
    (m + 2) ! * catalan (m + 2) = 2 * (m + 2) * (2 * (m + 2) - 1).descFactorial (m + 2 - 2) := by
  have h1 := succ_mul_catalan_eq_centralBinom (m + 2)
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (2 * (m + 2)) (m + 2)
  have h3 : (2 * (m + 2)).descFactorial (m + 2) =
      (2 * m + 4) * ((m + 3) * (2 * m + 3).descFactorial m) := by
    rw [show 2 * (m + 2) = (2 * m + 3) + 1 by ring, show m + 2 = (m + 1) + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    congr 2
    omega
  rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show m + 2 - 2 = m by omega]
  have h4 : (m + 3) * ((m + 2) ! * catalan (m + 2)) =
      (m + 3) * (2 * (m + 2) * (2 * m + 3).descFactorial m) := by
    have : (m + 3) * ((m + 2) ! * catalan (m + 2)) = (m + 2) ! * ((m + 2 + 1) * catalan (m + 2)) := by
      ring
    rw [this, h1, ← h2, h3]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h4

end OMA.P366383

theorem OMA.solution : type_of% @OMA.S_mo_366383.main := by
  intro n hn
  have h := OMA.P366383.count_eq n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hc := OMA.P366383.closed_form m
  have hfac : (m + 2) ! = (m + 2) * (m + 1) ! := Nat.factorial_succ (m + 1)
  have hA : 2 * Nat.card (OMA.S_mo_366383.Counted (m + 2)) = (m + 2 - 1) ! * catalan (m + 2) := by
    rw [show m + 2 - 1 = m + 1 by omega]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 2 by omega)
    rw [← mul_assoc, ← mul_assoc, mul_comm (m + 2) 2, h, hfac]
  refine ⟨by omega, ?_⟩
  have hB : 2 * (m + 2) * Nat.card (OMA.S_mo_366383.Counted (m + 2)) =
      2 * (m + 2) * (2 * (m + 2) - 1).descFactorial (m + 2 - 2) := by
    rw [h, hc]
  exact Nat.eq_of_mul_eq_mul_left (by omega) hB
