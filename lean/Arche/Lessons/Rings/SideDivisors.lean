import Mathlib

namespace Arche.Division
open Polynomial
variable {R : Type*} [CommRing R]

def Small (r : R) := r = 0 ∨ IsUnit r
def Side (a : R) := a ≠ 0 ∧ ¬ IsUnit a ∧ ∀ b, ∃ q r, b = q*a+r ∧ Small r

theorem transfer {a b : R} (ha : Side a) (h : a ∣ b ∧ b ∣ a) : Side b := by
  obtain ⟨v,hv⟩ := h.2
  refine ⟨fun hb => ha.1 (by rw [hv,hb,zero_mul]),fun u => ha.2.1 (isUnit_of_dvd_unit h.1 u),fun x => ?_⟩
  obtain ⟨q,r,e,k⟩ := ha.2.2 x
  exact ⟨q*v,r,by rw [e,hv]; ring,k⟩

theorem irreducible [IsDomain R] {a : R} (ha : Side a) : Irreducible a := by
  refine ⟨ha.2.1,?_⟩
  intro b c e
  obtain ⟨q,r,k,h⟩ := ha.2.2 b
  rcases h with rfl|u
  · right
    have hb : b ≠ 0 := fun h => ha.1 (by rw [e,h,zero_mul])
    apply IsUnit.of_mul_eq_one q
    apply mul_left_cancel₀ hb
    calc b*(c*q) = q*a+0 := by rw [e]; ring
         _ = b*1 := by rw [← k,mul_one]
  · left
    apply isUnit_of_dvd_unit _ u
    exact ⟨1-q*c,by rw [show r = b-q*a by linear_combination -k,e]; ring⟩

theorem six : Side (2 : ZMod 6) ∧ (2 : ZMod 6) = 2*4 ∧ ¬ IsUnit (4 : ZMod 6) ∧
    ¬ Irreducible (2 : ZMod 6) := by
  have n2 : ¬ IsUnit (2 : ZMod 6) := by decide
  have n4 : ¬ IsUnit (4 : ZMod 6) := by decide
  have e : (2 : ZMod 6) = 2*4 := by decide
  refine ⟨⟨by decide,n2,?_⟩,e,n4,fun h => (h.isUnit_or_isUnit e).elim n2 n4⟩
  intro b
  fin_cases b
  · exact ⟨0,0,by rfl,Or.inl rfl⟩
  · exact ⟨0,1,by rfl,Or.inr isUnit_one⟩
  · exact ⟨1,0,by rfl,Or.inl rfl⟩
  · exact ⟨1,1,by rfl,Or.inr isUnit_one⟩
  · exact ⟨2,0,by rfl,Or.inl rfl⟩
  · exact ⟨2,1,by rfl,Or.inr isUnit_one⟩

theorem integers (a : ℤ) : Side a ↔ a = 2 ∨ a = -2 ∨ a = 3 ∨ a = -3 := by
  constructor
  · rintro ⟨h,n,s⟩
    rw [Int.isUnit_iff] at n
    obtain ⟨q,r,e,k⟩ := s 2
    unfold Small at k
    rw [Int.isUnit_iff] at k
    have d : a ∣ 2-r := ⟨q,by linear_combination e⟩
    have := Int.natAbs_le_of_dvd_ne_zero d (by omega)
    omega
  · intro h
    refine ⟨by omega,by rw [Int.isUnit_iff];omega,fun b => ?_⟩
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨b/2,b%2,by omega,by unfold Small;rw [Int.isUnit_iff];omega⟩
    · exact ⟨-(b/2),b%2,by omega,by unfold Small;rw [Int.isUnit_iff];omega⟩
    · exact ⟨(b+1)/3,(b+1)%3-1,by omega,by unfold Small;rw [Int.isUnit_iff];omega⟩
    · exact ⟨-((b+1)/3),(b+1)%3-1,by omega,by unfold Small;rw [Int.isUnit_iff];omega⟩

theorem fields {K : Type*} [Field K] (x : K) : ¬ Side x :=
  fun h => h.2.1 (isUnit_iff_ne_zero.mpr h.1)

theorem constant {K : Type*} [Field K] (p : K[X]) : Small p ↔ p.natDegree = 0 := by
  by_cases h : p = 0
  · simp [h,Small]
  simp [Small,h,Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree h]

theorem linear {K : Type*} [Field K] (p : K[X]) : Side p ↔ p.natDegree = 1 := by
  constructor
  · rintro ⟨hp,u,s⟩
    have pos := mt (constant p).mpr (show ¬ Small p from not_or.mpr ⟨hp,u⟩)
    obtain ⟨q,r,e,k⟩ := s X
    have hq : q ≠ 0 := by
      intro h
      rw [h,zero_mul,zero_add] at e
      rw [← e,constant,natDegree_X] at k
      contradiction
    have le := natDegree_sub_le (X : K[X]) r
    rw [show X-r=q*p by linear_combination e,natDegree_mul hq hp,natDegree_X,(constant r).mp k] at le
    omega
  · intro h
    have n := mt (constant p).mp (by omega)
    refine ⟨fun e => n (Or.inl e),fun u => n (Or.inr u),fun b => ?_⟩
    refine ⟨b/p,b%p,?_,(constant _).mpr ?_⟩
    · rw [mul_comm,add_comm,EuclideanDomain.mod_add_div]
    · have := natDegree_mod_lt b (show p.natDegree ≠ 0 by omega)
      omega
end Arche.Division
