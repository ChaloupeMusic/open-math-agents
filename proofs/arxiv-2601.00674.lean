import OMAStatements.S_arxiv_2601_00674
import Mathlib

namespace OMA.P_arxiv_2601_00674

open OMA.S_arxiv_2601_00674

theorem step_of (a b c d : ℤ) (rest : Multisegment) {X Y : Multisegment} (h : LinkedBefore a b c d)
    (hX : X = seg a b + seg c d + rest := by (try simp only [merged]) <;> abel)
    (hY : Y = merged a b c d + rest := by (try simp only [merged]) <;> abel) : Step X Y := by
  subst hX hY
  exact Step.merge a b c d rest h

theorem inner1 (b c e f : ℤ) (hec : e ≤ c) (hcb : c ≤ b + 1) (hbf : b < f)
    (r : Multisegment) :
    Relation.ReflTransGen Step (seg c f + seg e b + r) (seg c b + seg e f + r) := by
  rcases lt_or_eq_of_le hec with hlt | heq
  · exact .single (step_of e b c f r ⟨hlt, hcb, hbf⟩)
  · rw [heq, add_comm (seg c f)]

theorem inner2 (b c e f : ℤ) (hec : e < c) (hcb : c ≤ b + 1) (hbf : b ≤ f)
    (r : Multisegment) :
    Relation.ReflTransGen Step (seg e b + seg c f + r) (seg c b + seg e f + r) := by
  rcases lt_or_eq_of_le hbf with hlt | heq
  · exact .single (step_of e b c f r ⟨hec, hcb, hlt⟩)
  · rw [heq, add_comm (seg e f)]

theorem part1a (a b c d e f : ℤ) (h : LinkedBefore a b c d) (hec : e ≤ c)
    (hfd : f ≤ d) (h2 : LinkedBefore a b e f) :
    Below (merged a b c d + seg e f) (merged a b e f + seg c d) := by
  obtain ⟨h1, h2', h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h2
  unfold Below
  rcases lt_or_eq_of_le hfd with hlt | rfl
  · refine .head (step_of a f c d (seg e b) ⟨h1, by omega, hlt⟩ (by simp only [merged]; abel) rfl) ?_
    convert inner1 b c e f hec h2' k3 (seg a d) using 1 <;> (try simp only [merged]) <;> abel
  · convert inner1 b c e f hec h2' k3 (seg a f) using 1 <;> (try simp only [merged]) <;> abel

theorem part1b (a b c d e f : ℤ) (h2 : LinkedBefore a b e f) :
    Below (merged a b e f + seg c d) (seg a b + seg c d + seg e f) :=
  .single (step_of a b e f (seg c d) h2)

theorem part2a (a b c d e f : ℤ) (h : LinkedBefore a b c d) (hae : a ≤ e) (hec : e ≤ c)
    (hbf : b ≤ f) (h2 : LinkedBefore e f c d) :
    Below (merged a b c d + seg e f) (merged e f c d + seg a b) := by
  obtain ⟨h1, h2', h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h2
  unfold Below
  rcases lt_or_eq_of_le hae with hlt | rfl
  · refine .head (step_of a b e d (seg c f) ⟨hlt, by omega, h3⟩ (by simp only [merged]; abel) rfl) ?_
    convert inner2 b c e f k1 h2' hbf (seg a d) using 1 <;> (try simp only [merged]) <;> abel
  · convert inner2 b c a f k1 h2' hbf (seg a d) using 1 <;> (try simp only [merged]) <;> abel

theorem part2b (a b c d e f : ℤ) (h2 : LinkedBefore e f c d) :
    Below (merged e f c d + seg a b) (seg a b + seg c d + seg e f) :=
  .single (step_of e f c d (seg a b) h2)

theorem solution_main : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f h hae hec hbf hfd
  exact ⟨fun h2 => ⟨part1a a b c d e f h hec hfd h2, part1b a b c d e f h2⟩,
    fun h2 => ⟨part2a a b c d e f h hae hec hbf h2, part2b a b c d e f h2⟩⟩

end OMA.P_arxiv_2601_00674

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main :=
  OMA.P_arxiv_2601_00674.solution_main
