import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Algebra
open scoped ComplexConjugate
abbrev S := Zsqrtd (-3)

lemma low (x : S) (h : x.norm ≤ 2) : x = 0 ∨ x = 1 ∨ x = -1 := by
  obtain ⟨a,b⟩ := x
  change a*a - (-3)*b*b ≤ 2 at h
  have z : b = 0 := by
    by_contra n
    have : 1 ≤ b^2 := by have := sq_pos_of_ne_zero n; omega
    nlinarith [sq_nonneg a]
  subst b
  have u : a ≤ 1 := by nlinarith
  have l : -1 ≤ a := by nlinarith
  interval_cases a <;> decide

lemma units (x : S) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    exact (low x (by rw [(Zsqrtd.norm_eq_one_iff' (by decide) x).mpr h]; decide)).resolve_left h.ne_zero
  · rintro (rfl|rfl) <;> simp

lemma atom {x : S} (h : x.norm = 4) : Irreducible x := by
  refine ⟨fun u => ?_,?_⟩
  · rw [(Zsqrtd.norm_eq_one_iff' (by decide) x).mpr u] at h
    contradiction
  intro a b p
  rw [p,Zsqrtd.norm_mul] at h
  by_cases e : a.norm ≤ 2
  · left
    exact (units a).mpr ((low a e).resolve_left (by intro g; rw [g,Zsqrtd.norm_zero,zero_mul] at h; contradiction))
  · right
    have f : b.norm ≤ 2 := by by_contra! n; nlinarith
    exact (units b).mpr ((low b f).resolve_left (by intro g; rw [g,Zsqrtd.norm_zero,mul_zero] at h; contradiction))

def Claim : Prop :=
  let s : S := ⟨0,1⟩
  let t : ℂ := Complex.I * Real.sqrt 3
  let w := (1+t)/2
  (∀ x : S, x.norm ≠ 2) ∧ (∀ x : S, IsUnit x ↔ x = 1 ∨ x = -1) ∧
  Irreducible (2:S) ∧ Irreducible (1+s) ∧ Irreducible (1-s) ∧
  ¬ Associated 2 (1+s) ∧ ¬ Associated 2 (1-s) ∧
  (2:S)*2 = (1+s)*(1-s) ∧
  w * conj w = 1 ∧ 1+t = 2*w ∧ 1-t = 2*conj w ∧
  conj w = 1-w ∧ IsUnit (⟨w,Subring.subset_closure (Set.mem_singleton w)⟩ : Subring.closure ({w} : Set ℂ))

theorem algebra : Claim := by
  let t : ℂ := Complex.I * Real.sqrt 3
  let w := (1+t)/2
  have v : conj w = (1-t)/2 := by simp [w,t,sub_eq_add_neg,map_ofNat]
  have k : conj w = 1-w := by rw [v]; unfold w; ring
  have e : t^2 = -3 := by
    unfold t
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have p : w * conj w = 1 := by
    rw [v]
    unfold w
    linear_combination -e/4
  refine ⟨?_,units,atom rfl,atom rfl,atom rfl,?_,?_,rfl,p,?_,?_,k,?_⟩
  · intro x h
    rcases low x h.le with rfl|rfl|rfl <;> revert h <;> decide
  · rintro ⟨u,h⟩
    rcases (units _).mp u.isUnit with x|x <;> rw [x] at h <;> revert h <;> decide
  · rintro ⟨u,h⟩
    rcases (units _).mp u.isUnit with x|x <;> rw [x] at h <;> revert h <;> decide
  · change 1+t = 2*((1+t)/2)
    ring
  · change 1-t = 2*conj w
    rw [v]
    ring
  · let R : Subring ℂ := Subring.closure {w}
    have m : w ∈ R := Subring.subset_closure (Set.mem_singleton w)
    have n : conj w ∈ R := k.symm ▸ R.sub_mem R.one_mem m
    exact isUnit_of_dvd_one ⟨⟨conj w,n⟩,Subtype.ext p.symm⟩
end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Algebra
