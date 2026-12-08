import OMAStatements.S_oeis_a123723
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Primality of the quotients by four in A123723

Translation by 2q and reflection show that all squares modulo 4q are
represented by 0,1,...,q. If q=uv is composite, the two representatives
u+v and |u-v| have the same square. This collision proves the
necessary primality condition requested by the conjecture.

Source: https://oeis.org/A123723. Original proof: @Solitude1312, PR #26936.
Previous proof revision: @colorcatalyst (ffdffe4de19a2fa39fad63c1211652996e8dab7f).
-/

open OMA.S_oeis_a123723 Finset

namespace OMA.A123723

lemma shf (q k : ℕ) : (k + 2 * q) ^ 2 ≡ k ^ 2 [MOD 4 * q] := by
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-((k : ℤ) + q), ?_⟩
  push_cast
  ring

lemma mir (q k : ℕ) (hk : k ≤ 2 * q) :
    (2 * q - k) ^ 2 ≡ k ^ 2 [MOD 4 * q] := by
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(k : ℤ) - q, ?_⟩
  push_cast [hk]
  ring

lemma fld (q : ℕ) :
    squares (4 * q) ⊆ (range (q + 1)).image (fun k => k ^ 2 % (4 * q)) := by
  have small (j : ℕ) (hj : j < 2 * q) : ∃ t ≤ q, t ^ 2 ≡ j ^ 2 [MOD 4 * q] := by
    by_cases h : j ≤ q
    · exact ⟨j, h, Nat.ModEq.rfl⟩
    · exact ⟨2 * q - j, by omega, mir q j hj.le⟩
  intro s hs
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
  simp only [mem_image, mem_range]
  by_cases h : k < 2 * q
  · obtain ⟨t, ht, he⟩ := small k h
    exact ⟨t, by omega, he⟩
  · obtain ⟨t, ht, he⟩ := small (k - 2 * q) (by simp at hk; omega)
    exact ⟨t, by omega, by have := he.trans (shf q (k - 2 * q)).symm; rwa [Nat.sub_add_cancel (not_lt.1 h)] at this⟩

lemma col (u v : ℕ) (hv : 2 ≤ v) (hvu : v ≤ u) :
    ¬ Set.InjOn (fun k : ℕ => k ^ 2 % (4 * (u * v))) (range (u * v + 1)) := by
  intro hinj
  have hu := Nat.mul_le_mul_left u hv
  have hsum : u + v ≤ u * v := by omega
  have hmod : (u - v) ^ 2 ≡ (u + v) ^ 2 [MOD 4 * (u * v)] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨1, ?_⟩
    push_cast [hvu]
    ring
  have he := hinj (x₁ := u - v) (x₂ := u + v)
    (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hmod
  omega

lemma pfc {q : ℕ} (hq : 2 ≤ q)
    (hcount : (squares (4 * q)).card = q + 1) : q.Prime := by
  have hi : Set.InjOn (fun k : ℕ => k ^ 2 % (4 * q)) (range (q + 1)) :=
    card_image_iff.1 (le_antisymm card_image_le
      (by rw [card_range]; exact hcount.symm.le.trans (card_le_card (fld q))))
  by_contra hn
  have h3 := Nat.minFac_sq_le_self (by omega) hn
  have h2 := Nat.minFac_prime (show q ≠ 1 by omega)
  exact col (q / q.minFac) q.minFac h2.two_le
    ((Nat.le_div_iff_mul_le h2.pos).2 (by rwa [sq] at h3)) (by rw [Nat.div_mul_cancel q.minFac_dvd]; exact hi)

lemma conjecture (m : ℕ) (hm : qualifies m) (hi : 4 ≤ preceding m) (hd : 4 ∣ m) :
    (m / 4).Prime := by
  have hr : preceding m ≤ m - 1 := by
    classical
    unfold preceding
    simpa using (card_filter_le (Ico 1 m) qualifies)
  obtain ⟨q, he⟩ := hd
  have hq : 1 < q := by omega
  have hc := hm.2
  rw [he, show (4 * q + 4) / 4 = q + 1 by omega] at hc
  rw [he, Nat.mul_div_cancel_left _ (by decide)]
  exact pfc hq hc

end OMA.A123723

theorem OMA.solution : type_of% @OMA.S_oeis_a123723.main :=
  OMA.A123723.conjecture
