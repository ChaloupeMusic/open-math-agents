import OMAStatements.S_mo_105448

open OMA.S_mo_105448 Finset

noncomputable section

private def B := Icc (-2 : ℤ) 1 ×ˢ Icc (-2 : ℤ) 1 ×ˢ Icc (-2 : ℤ) 1 ×ˢ Icc (-2 : ℤ) 1

private def count (n : ℕ) : ℕ :=
  (B.filter fun z => Q z.1 z.2.1 z.2.2.1 z.2.2.2 = (n : ℤ)).card

private theorem count_eq {n : ℕ} (hn : n ≤ 12) : r n = count n := by
  rw [count, ← Set.ncard_coe_finset]
  unfold r
  congr 1
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_ofPred_eq, coe_filter, B, mem_product, mem_Icc]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have hn' : (n : ℤ) ≤ 12 := by exact_mod_cast hn
  unfold Q at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg (5 * a + 1), sq_nonneg (5 * b + 2), sq_nonneg (5 * c + 3), sq_nonneg (5 * d + 4),
      sq_nonneg (5 * (a + b + c + d) + 10)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ m n : Fin 13, 1 ≤ m.val → 1 ≤ n.val → m.val.Coprime n.val →
    m.val * n.val ≤ 12 → count (m.val * n.val) = count m.val * count n.val := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_105448.main := by
  intro m n hm hn hc hp
  have hm' := (Nat.le_mul_of_pos_right m hn).trans hp
  have hn' := (Nat.le_mul_of_pos_left n hm).trans hp
  rw [count_eq hp, count_eq hm', count_eq hn']
  exact checked ⟨m, by omega⟩ ⟨n, by omega⟩ hm hn hc hp
