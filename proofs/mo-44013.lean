import OMAStatements.S_mo_44013

open OMA.S_mo_44013

namespace OMA.P_mo_44013

/-- The nine elements: `z` bottom, `o` top, `s = s₁`, `t = t₁`, `u = s*`, `v = t*`,
`a = s₁ ⊓ t₁`, `b = s₁ ⊓ t*`, `c = s* ⊓ t₁`. -/
inductive E
  | z | a | b | c | s | t | u | v | o
  deriving DecidableEq

open E

def E.inf : E → E → E
  | z, _ => z
  | _, z => z
  | o, y => y
  | x, o => x
  | a, a => a | a, s => a | a, t => a | s, a => a | t, a => a
  | b, b => b | b, s => b | b, v => b | s, b => b | v, b => b
  | c, c => c | c, u => c | c, t => c | u, c => c | t, c => c
  | s, s => s | t, t => t | u, u => u | v, v => v
  | s, t => a | t, s => a
  | s, v => b | v, s => b
  | u, t => c | t, u => c
  | _, _ => z

def E.sup : E → E → E
  | z, y => y
  | x, z => x
  | o, _ => o
  | _, o => o
  | a, a => a | b, b => b | c, c => c | s, s => s | t, t => t | u, u => u | v, v => v
  | a, b => s | b, a => s | a, s => s | s, a => s | b, s => s | s, b => s
  | a, c => t | c, a => t | a, t => t | t, a => t | c, t => t | t, c => t
  | c, u => u | u, c => u
  | b, v => v | v, b => v
  | _, _ => o

instance : Max E := ⟨E.sup⟩
instance : Min E := ⟨E.inf⟩

instance : Lattice E :=
  Lattice.mk'
    (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x y w; cases x <;> cases y <;> cases w <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x y w; cases x <;> cases y <;> cases w <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)

instance : OrderBot E where
  bot := z
  bot_le x := by cases x <;> rfl

theorem le_iff (x y : E) : x ≤ y ↔ x ⊔ y = y := sup_eq_right.symm

theorem disj_pair {x y : E} (hxy : x ≠ y) (h : x ⊓ y = z) :
    MutuallyDisjoint ({x, y} : Set E) := by
  intro w hw
  rcases hw with rfl | hw
  · refine ⟨y, ?_, h⟩
    have : ({w, y} : Set E) \ {w} = {y} := by
      ext q; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · rintro rfl; exact ⟨Or.inr rfl, fun h' => hxy h'.symm⟩
    rw [this]; exact isLUB_singleton
  · rw [Set.mem_singleton_iff] at hw; subst hw
    refine ⟨x, ?_, by rw [inf_comm]; exact h⟩
    have : ({x, w} : Set E) \ {w} = {x} := by
      ext q; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
      · rintro rfl; exact ⟨Or.inl rfl, hxy⟩
    rw [this]; exact isLUB_singleton

end OMA.P_mo_44013

open OMA.P_mo_44013 OMA.P_mo_44013.E

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44013.main) := by
  intro h
  have h1 := h E {s, u} {t, v} (disj_pair (by decide) rfl) (disj_pair (by decide) rfl)
  have ha : a ∈ Set.image2 (· ⊓ ·) ({s, u} : Set E) ({t, v} : Set E) :=
    ⟨s, Or.inl rfl, t, Or.inl rfl, rfl⟩
  obtain ⟨y, hy, hay⟩ := h1 a ha
  have hb : b ∈ Set.image2 (· ⊓ ·) ({s, u} : Set E) ({t, v} : Set E) \ {a} :=
    ⟨⟨s, Or.inl rfl, v, Or.inr rfl, rfl⟩, by decide⟩
  have hc : c ∈ Set.image2 (· ⊓ ·) ({s, u} : Set E) ({t, v} : Set E) \ {a} :=
    ⟨⟨u, Or.inr rfl, t, Or.inl rfl, rfl⟩, by decide⟩
  have hby := (le_iff _ _).1 (hy.1 hb)
  have hcy := (le_iff _ _).1 (hy.1 hc)
  cases y <;> first | exact absurd hby (by decide) | exact absurd hcy (by decide) | exact absurd hay (by decide)
