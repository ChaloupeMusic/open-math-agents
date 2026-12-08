import OMAStatements.S_mo_62543
import Mathlib
open OMA.S_mo_62543
noncomputable section
private theorem geom (x y : ℝ) :
    (∃ a b : ℝ, a^2+b^2=1 ∧ x=2*a+2*a^2-1 ∧ y=2*b-2*a*b) ↔
    (y^2+x^2+12*x+9)^2=4*(2*x+3)^3 := by
  constructor
  · rintro ⟨a,b,h,rfl,rfl⟩
    linear_combination 16*(a-1)^2*(a^4+6*a^3+a^2*b^2+12*a^2-2*a*b^2+8*a+b^2)*h
  · intro h
    obtain ⟨t, ht, hs⟩ : ∃ t : ℝ, t^2 = 2*x+3 ∧ y^2+x^2+12*x+9 = 2*t^3 := by
      generalize y^2+x^2+12*x+9 = s at h ⊢
      generalize 2*x+3 = d at h ⊢
      rcases eq_or_ne d 0 with rfl | hd
      · exact ⟨0, by simp, by simpa using h⟩
      · refine ⟨s/(2*d), ?_, ?_⟩ <;> field_simp
        · linear_combination h
        · linear_combination -s*h
    obtain ⟨a, rfl⟩ : ∃ a, t = 2*a+1 := ⟨(t-1)/2, by ring⟩
    obtain rfl : x = 2*a+2*a^2-1 := by linarith
    have hy : y^2 = 4*(1-a)^2*(1-a^2) := by linear_combination hs
    by_cases ha : a = 1
    · subst ha
      obtain rfl : y = 0 := by simpa using hy
      exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨a, y/(2*(1-a)), ?_, rfl, ?_⟩
      · field_simp [sub_ne_zero.2 (Ne.symm ha)]
        linear_combination hy
      · field_simp [sub_ne_zero.2 (Ne.symm ha)]

theorem OMA.solution : type_of% @OMA.S_mo_62543.main := by
  have mem : ∀ f : R, f ∈ vanishingIdeal ↔ ∀ p ∈ deltoid, MvPolynomial.eval p f = 0 := by
    intro f
    simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]
    exact Subtype.forall
  have zeros : ∀ p, p ∈ deltoid ↔ MvPolynomial.eval p quartic = 0 := by
    intro p
    change (∃ a b : ℝ, a^2+b^2=1 ∧ p 0=2*a+2*a^2-1 ∧ p 1=2*b-2*a*b) ↔ _
    rw [geom]
    simp [quartic]
    constructor <;> intro h <;> linear_combination h
  refine ⟨mem, zeros, (mem _).mpr fun p hp => (zeros p).mp hp, ?_, ?_⟩
  · intro h
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ))) h
    simp only [quartic, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat, map_zero] at he
    norm_num at he
  · intro h
    have hone : (1 : R) ∈ vanishingIdeal := by rw [h]; trivial
    have hh := (mem 1).mp hone (fun i => if i = 0 then 3 else 0)
    have hp : (fun i : Fin 2 => if i = 0 then (3 : ℝ) else 0) ∈ deltoid := by
      refine ⟨1,0,?_,?_,?_⟩ <;> norm_num
    simpa using hh hp
end
