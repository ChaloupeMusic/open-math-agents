import OMAStatements.S_oeis_a339621

-- Problem: oeis-a339621
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a339621.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib
open Finset Nat

namespace A339621

theorem term_lt_sum {s : Finset ℕ} (h1 : 1 ∈ s) (hs : 1 < ∑ x ∈ s, x)
    {d : ℕ} (hd : d ∈ s) : d < ∑ x ∈ s, x := by
  by_cases he : d = 1
  · simpa [he] using hs
  have hrem : 1 ∈ s.erase d := mem_erase.mpr ⟨Ne.symm he, h1⟩
  have hlow : 1 ≤ ∑ x ∈ s.erase d, x :=
    single_le_sum (f := fun x : ℕ => x) (fun i _ => zero_le i) hrem
  have hsplit := sum_erase_add s (fun x : ℕ => x) hd
  omega

theorem previous_mem {s : Finset ℕ} {t : ℕ} (h1 : 1 ∈ s)
    (hf : ∀ d ∈ s, ∃ i, fib i = d)
    (hs : (∑ x ∈ s, x) = fib (t + 2)) (hbig : 1 < fib (t + 2)) :
    fib (t + 1) ∈ s := by
  by_contra hmiss
  have hsub : s ⊆ (range (t + 1)).image fib := by
    intro d hd
    obtain ⟨i, rfl⟩ := hf d hd
    apply mem_image.mpr
    refine ⟨i, mem_range.mpr ?_, rfl⟩
    have hlt := term_lt_sum h1 (hs.symm ▸ hbig) hd
    have hne : i ≠ t + 1 := by
      rintro rfl
      exact hmiss hd
    by_contra! hle
    have hmono := fib_mono (show t + 2 ≤ i by omega)
    omega
  have hcap : (∑ x ∈ (range (t + 1)).image fib, x) ≤
      ∑ i ∈ range (t + 1), fib i := by
    exact sum_image_le_of_nonneg (f := fun x : ℕ => x) (fun i _ => zero_le i)
  have hle := (sum_le_sum_of_subset (f := fun x : ℕ => x) hsub).trans hcap
  have hfull : (∑ i ∈ range (t + 1), fib i) + 1 = fib (t + 2) := (Nat.fib_succ_eq_succ_sum _).symm
  omega

theorem odd_impossible (k : ℕ) (s : Finset ℕ) (h1 : 1 ∈ s)
    (hf : ∀ d ∈ s, ∃ i, fib i = d) :
    (∑ x ∈ s, x) ≠ fib (2 * k + 3) := by
  induction k generalizing s with
  | zero =>
    intro hs
    have htwo : (∑ x ∈ s, x) = 2 := hs
    have hsub : s ⊆ ({0, 1} : Finset ℕ) := by
      intro d hd
      have hlt := term_lt_sum h1 (by omega) hd
      simp only [mem_insert, mem_singleton]
      omega
    have hle := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have hsmall : (∑ x ∈ s, x) ≤ 1 := by simpa using hle
    omega
  | succ k ih =>
    intro hs
    let t := 2 * k + 3
    rw [show 2 * (k + 1) + 3 = t + 2 by dsimp [t]; omega] at hs
    have hbig : 1 < fib (t + 1) := calc
      1 < fib 3 := by decide
      _ ≤ fib (t + 1) := fib_mono (by dsimp [t]; omega)
    have hp := previous_mem h1 hf hs (hbig.trans_le (fib_mono (by omega)))
    apply ih (s.erase (fib (t + 1))) (mem_erase.mpr ⟨by omega, h1⟩)
      (fun d hd => hf d (mem_of_mem_erase hd))
    have hsplit := sum_erase_add s (fun x : ℕ => x) hp
    rw [hs, fib_add_two (n := t)] at hsplit
    change (∑ x ∈ s.erase (fib (t + 1)), x) = fib t
    omega

end A339621

theorem OMA.solution : type_of% @OMA.S_oeis_a339621.main := by
  intro m ⟨j, hj⟩
  let s := (m ^ 2 + 1).divisors.filter
    (fun d => d ∈ (range (d + 2)).image fib)
  have h1 : 1 ∈ s := mem_filter.mpr ⟨mem_divisors.mpr ⟨one_dvd _, by positivity⟩, mem_image.mpr ⟨1, by decide, rfl⟩⟩
  have hf (d : ℕ) (hd : d ∈ s) : ∃ i, fib i = d :=
    let ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp hd).2
    ⟨i, hi⟩
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact ⟨n, hj⟩
  · rcases n with _ | k
    · exact ⟨1, hj⟩
    · exact (A339621.odd_impossible k s h1 hf hj).elim
