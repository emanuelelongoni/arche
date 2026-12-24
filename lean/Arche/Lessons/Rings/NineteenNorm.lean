import Arche.Lessons.Rings.UniqueDivision
import Arche.Lessons.Rings.Euclid

namespace Arche.Minus19
open Arche.Lessons.Rings.Euclid QuadraticAlgebra

abbrev R := QuadraticAlgebra ℤ (-5) 1
def θ : R := ⟨0,1⟩
def β : R := ⟨-1,2⟩
def N (z : R) : ℤ := z.re^2 + z.re*z.im + 5*z.im^2

theorem coordinates : θ^2 = θ - 5 ∧ β = 2*θ - 1 ∧ β^2 = -19 := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> norm_num [θ,β,pow_two]

theorem mult (z w : R) : N (z*w) = N z * N w := by
  simp only [N,re_mul,im_mul]
  ring

theorem complete (z : R) : 4*N z = (2*z.re + z.im)^2 + 19*z.im^2 := by
  unfold N
  ring

theorem small (z : R) (h : N z ≤ 4) : z.im = 0 := by
  have sq : z.im ^ 2 ≤ 0 := by
    nlinarith [complete z,sq_nonneg (2*z.re + z.im)]
  exact by_contra fun hn => (sq_pos_of_ne_zero hn).not_ge sq

theorem nz (z : R) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have e := small z (by omega)
    simp [N,e] at h
    ext <;> simp [e,h]
  · rintro rfl
    simp [N]

theorem pos {z : R} (h : z ≠ 0) : 0 < N z := by
  have nn : 0 ≤ N z := by nlinarith [complete z,sq_nonneg (2*z.re + z.im),sq_nonneg z.im]
  exact lt_of_le_of_ne nn (Ne.symm (mt (nz z).mp h))

instance domain : IsDomain R := by
  let : NoZeroDivisors R := ⟨by
    intro x y e
    have h := (nz (x*y)).mpr e
    rwa [mult,mul_eq_zero,nz,nz] at h⟩
  exact NoZeroDivisors.to_isDomain R

theorem low (z : R) (h : N z < 4) : z = 0 ∨ z = 1 ∨ z = -1 := by
  have e := small z (by omega)
  simp [N,e] at h
  have l : -1 ≤ z.re := by nlinarith
  have u : z.re ≤ 1 := by nlinarith
  have cases : z.re = 0 ∨ z.re = 1 ∨ z.re = -1 := by omega
  rcases cases with t|t|t
  · left; ext <;> simp [t,e]
  · right; left; ext <;> simp [t,e]
  · right; right; ext <;> simp [t,e]

theorem units (z : R) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp h
    have wp := pos (show w ≠ 0 from fun e => one_ne_zero (hw.trans (by rw [e,mul_zero])))
    have n : N z * N w = 1 := by rw [← mult,← hw]; simp [N]
    exact (low z (by nlinarith [pos h.ne_zero])).resolve_left h.ne_zero
  · rintro (rfl|rfl) <;> simp

theorem lower {z : R} (h : z ≠ 0) (u : ¬ IsUnit z) : 4 ≤ N z :=
  le_of_not_gt (fun e => u ((units _).mpr ((low z e).resolve_left h)))

theorem irr {z : R} (e : N z = 4 ∨ N z = 9) : Irreducible z := by
  have hn : z ≠ 0 := fun h => by have := (nz z).mpr h; omega
  constructor
  · intro h
    rcases (units _).mp h with rfl|rfl <;> norm_num [N] at e
  intro a b hab
  by_contra! h
  have na := lower (show a ≠ 0 from fun t => hn (by rw [hab,t,zero_mul])) h.1
  have nb := lower (show b ≠ 0 from fun t => hn (by rw [hab,t,mul_zero])) h.2
  rw [hab,mult] at e
  rcases e with e|e <;> nlinarith

theorem arithmetic : (∀ z : R, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    (∀ z : R, N z ≠ 2 ∧ N z ≠ 3) ∧ Irreducible (2 : R) ∧ Irreducible (3 : R) := by
  refine ⟨units, fun z => ?_,irr (by norm_num [N]),irr (by norm_num [N])⟩
  by_cases h : N z < 4
  · rcases low z h with rfl|rfl|rfl <;> norm_num [N]
  omega

abbrev Side (z : R) := Arche.Division.Side z


theorem choices {z : R} (h : Side z) (x : R) : z ∣ x ∨ z ∣ x-1 ∨ z ∣ x+1 := by
  obtain ⟨q,r,e,hr⟩ := h.2.2 x
  rcases hr with rfl|u
  · exact Or.inl ⟨q,by rw [e]; ring⟩
  rcases (units _).mp u with rfl|rfl
  · exact Or.inr (Or.inl ⟨q,by rw [e]; ring⟩)
  · exact Or.inr (Or.inr ⟨q,by rw [e]; ring⟩)

theorem signs {x z : R} (h : Irreducible x) (n : ¬ IsUnit z) (d : z ∣ x) :
    z = x ∨ z = -x := by
  obtain ⟨u,eu⟩ := (h.dvd_iff.mp d).resolve_left n
  rcases (units _).mp u.isUnit with e|e <;> rw [e] at eu <;> simp at eu <;> aesop

theorem noSide : ¬ ∃ z : R, Side z := by
  rintro ⟨z,h⟩
  have hz : (z = 2 ∨ z = -2) ∨ (z = 3 ∨ z = -3) := by
    rcases choices h 2 with e|e|e
    · exact Or.inl (signs arithmetic.2.2.1 h.2.1 e)
    · rw [show (2:R)-1=1 by ring] at e
      exact False.elim (h.2.1 (isUnit_iff_dvd_one.mpr e))
    · rw [show (2:R)+1=3 by ring] at e
      exact Or.inr (signs arithmetic.2.2.2 h.2.1 e)
  have hn : N z = 4 ∨ N z = 9 := by
    rcases hz with (rfl|rfl)|(rfl|rfl) <;> norm_num [N]
  have de : ∀ t : R, z ∣ t → N z ∣ N t := by
    rintro t ⟨q,rfl⟩
    exact ⟨N q,mult _ _⟩
  have hd : N z ∣ 5 ∨ N z ∣ 7 := by
    rcases choices h θ with d|d|d
    · exact Or.inl (by simpa [N,θ] using de θ d)
    · left; have := de _ d; norm_num [N,θ] at this; exact this
    · right; have := de _ d; norm_num [N,θ] at this; exact this
  rcases hn with e|e <;> rw [e] at hd <;> exact absurd hd (by decide)

theorem noEuclidean : ¬ IsEuclideanDomain R := by
  classical
  rintro ⟨d,lowerD,div⟩
  -- The value at zero is irrelevant to both division and minimality.
  let δ : R → ℕ := fun x => if h : x ≠ 0 then d ⟨x,h⟩ else 0
  have pair : Arche.Division.Pair δ := by
    constructor
    · rintro a b ⟨c,rfl⟩ hn
      have ha := left_ne_zero_of_mul hn
      have hc := right_ne_zero_of_mul hn
      simpa only [δ,dite_eq_left ha,dite_eq_left hn] using lowerD ⟨a,ha⟩ ⟨c,hc⟩
    · intro a b ha
      obtain ⟨q,r,e,hr⟩ := div ⟨a,ha⟩ b
      refine ⟨q,r,e,hr.imp_right ?_⟩
      rintro ⟨nr,hlt⟩
      simpa only [δ,dite_eq_left nr,dite_eq_left ha] using hlt
  let P := fun n => ∃ z : R, z ≠ 0 ∧ ¬ IsUnit z ∧ δ z = n
  have two := arithmetic.2.2.1
  have hp : ∃ n, P n := ⟨_,2,two.ne_zero,two.not_isUnit,rfl⟩
  obtain ⟨z,hz,hu,e⟩ := Nat.find_spec hp
  apply noSide
  refine ⟨z,Arche.Division.least pair hz hu ?_⟩
  intro r hr nr
  rw [e]
  exact Nat.find_min' hp ⟨r,hr,nr,rfl⟩

end Arche.Minus19
