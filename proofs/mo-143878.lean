import OMAStatements.S_mo_143878
import Mathlib
open OMA.S_mo_143878
namespace Counter
abbrev M := Matrix (Fin 3) (Fin 3) (ZMod 2)
def w (i : Fin 3) : ℤ := if i = 2 then -1 else 0
def G (n : ℤ) : AddSubgroup M where
  carrier := {x | ∀ i j, w i - w j ≠ n → x i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j h := by simp [hx i j h, hy i j h]
  neg_mem' hx i j h := by simp [hx i j h]
lemma mulG {m n : ℤ} {x y : M} (hx : x ∈ G m) (hy : y ∈ G n) : x*y ∈ G (m+n) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : w i - w k = m
  · rw [hy k j (by omega), mul_zero]
  · rw [hx i k hk, zero_mul]
def e (i j : Fin 3) : M := Matrix.single i j 1
def D := e 1 2
def T := e 2 1
def P := e 0 0
def U := e 0 1
def V := e 1 0
lemma eG (i j : Fin 3) : e i j ∈ G (w i - w j) := by
  intro k l h
  by_cases hk : i = k <;> by_cases hl : j = l <;> simp_all [e, Matrix.single]
lemma hD : D ∈ G 1 := eG 1 2
lemma hT : T ∈ G (-1) := eG 2 1
lemma hP : P ∈ G 0 := eG 0 0
lemma hU : U ∈ G 0 := eG 0 1
lemma hV : V ∈ G 0 := eG 1 0
lemma DD : D*D = 0 := by decide
lemma twice (x : M) : x+x=0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (x i j)

abbrev A : DGA where
  R := M
  G := G
  oneG := by
    intro i j h
    have : i ≠ j := by rintro rfl; simp at h
    simp [this]
  mulG := mulG
  d := fun _ => .mk' (fun x => D*x+x*D) fun x y => by simp only [mul_add, add_mul]; abel
  dG := by intro i x hx; apply (G (i+1)).add_mem _ (mulG hx hD); simpa [add_comm] using mulG hD hx
  dd := by
    intro i x hx
    change D*(D*x+x*D)+(D*x+x*D)*D=0
    rw [mul_add, add_mul, ← mul_assoc D D, mul_assoc x D, DD, zero_mul, mul_zero, zero_add, add_zero, mul_assoc, twice]
  leib := by
    intro i j x y hx hy
    change D*(x*y)+(x*y)*D=(D*x+x*D)*y + (if Even i then x*(D*y+y*D) else -(x*(D*y+y*D)))
    rw [neg_eq_of_add_eq_zero_left (twice _), ite_self]
    simp only [add_mul, mul_add, mul_assoc]
    calc
      _ = (D*(x*y) + x*(y*D)) + (x*(D*y)+x*(D*y)) := by rw [twice, add_zero]
      _ = _ := by abel

lemma notBd : ¬ Boundary A 0 P := by
  rintro ⟨t, ht, eq⟩
  have hh := congrArg (fun z : M => z 0 0) eq
  change (D*t+t*D) 0 0 = P 0 0 at hh
  simp [Matrix.mul_apply, Fin.sum_univ_three, D, P, e, Matrix.single] at hh

end Counter
open Counter
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143878.main) := by
  intro h
  obtain ⟨B,F,hQ,hB⟩ := h A
  let f := F.f 0
  have fm {x y : M} (hx : x ∈ G 0) (hy : y ∈ G 0) : f (x*y) = f x * f y := F.mul hx hy
  have fp := F.graded hP
  have bd : Boundary B 0 (f P-1) := by
    refine ⟨F.f (-1) T,F.graded hT,?_⟩
    have hc := F.chain hT
    have hd : A.d (-1) T = P-1 := by decide
    rw [hd] at hc
    simpa [f, map_sub,F.one] using hc.symm
  obtain ⟨x,hx,hxp,hpx⟩ := (hB _ fp).mpr ⟨1,B.oneG, by simpa using bd, by simpa using bd⟩
  have pp : P*P=P := by decide
  have pp' := fm hP hP
  rw [pp] at pp'
  have hp1 : f P=1 := calc
    f P = (x*f P)*f P := by rw [hxp,one_mul]
    _ = x*f P := by rw [mul_assoc, ← pp']
    _ = 1 := hxp
  have hu : f U = 0 := by
    have := fm hU hP
    rw [show U*P=0 by decide, map_zero, hp1, mul_one] at this
    exact this.symm
  have hz := fm hU hV
  rw [show U*V=P by decide, hu, zero_mul] at hz
  apply notBd
  apply (hQ 0).1 P hP (by decide)
  rw [show F.f 0 P = 0 from hz]
  exact ⟨0,(B.G _).zero_mem,map_zero _⟩
