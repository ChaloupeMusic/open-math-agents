import OMAStatements.S_mo_262924
import Mathlib
open OMA.S_mo_262924

theorem OMA.solution : type_of% @OMA.S_mo_262924.main := by
  rintro ⟨A, hA, hc⟩
  let z : Pos → ℝ := fun _ => 0
  obtain ⟨s, hs⟩ := hA z
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ s, 2 ≤ (n : ℝ) * (x : Pos).val :=
    ⟨∑ x ∈ s, ⌈2 / x.val⌉₊, fun x hx => (div_le_iff₀ x.property).1 ((Nat.le_ceil _).trans
      (by exact_mod_cast Finset.single_le_sum (f := fun x : Pos => ⌈2 / x.val⌉₊) (fun _ _ => Nat.zero_le _) hx))⟩
  let g : Pos → ℝ := fun x => Real.exp (-1 / x.val) * max 0 (min 1 (2 - (n : ℝ) * x.val))
  have he := hs g (by
    intro x hx
    have h : 2 - (n:ℝ)*x.val ≤ 0 := by linarith [hn x hx]
    simp [z, g, max_eq_left ((min_le_right _ _).trans h)])
  have hz := hc z (Or.inl rfl) 0 ⟨1, by norm_num, by simp [z]⟩
  have hg := hc g (Or.inr ⟨n,rfl⟩) 1 (by
    refine ⟨1 / ((n:ℝ)+1), by positivity, ?_⟩
    intro x hx
    have h := (lt_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp hx
    have hh : 1 ≤ 2 - (n:ℝ)*x.val := by nlinarith [x.property]
    simp [g, min_eq_left hh])
  rw [← he] at hg
  linarith [(abs_le.mp hz).2, (abs_le.mp hg).1]
