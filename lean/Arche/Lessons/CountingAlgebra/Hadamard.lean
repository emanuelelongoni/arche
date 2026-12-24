import Mathlib

namespace Arche.Lessons.CountingAlgebra.Hadamard
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def Had (H : I → I → ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  ∀ i j, (∑ k, H i k * H j k) = if i = j then (Fintype.card I : ℤ) else 0

def ExistsOrder (n : ℕ) := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
  Fintype.card J = n ∧ ∃ H : J → J → ℤ, Had H

/-- comb.algebraic.hadamard.proof (a). Agreement count and the three-row test. -/
theorem orders (H : I → I → ℤ) (h : Had H) (hn : 1 ≤ Fintype.card I) :
    (∀ i j, i ≠ j → 2 * #{k | H i k = H j k} = Fintype.card I) ∧
    (Fintype.card I = 1 ∨ Fintype.card I = 2 ∨ 4 ∣ Fintype.card I) := by
  constructor
  · intro i j ne
    have e (k) : H i k * H j k = 2 * (if H i k = H j k then (1:ℤ) else 0) - 1 := by
      rcases h.1 i k with a|a <;> rcases h.1 j k with b|b <;> norm_num [a,b]
    have r := h.2 i j
    simp_rw [e,sum_sub_distrib,← mul_sum,sum_boole] at r
    simp [ne] at r
    exact_mod_cast sub_eq_zero.mp r
  by_cases small : Fintype.card I < 3
  · omega
  let f := Fintype.equivFin I
  let u := f.symm ⟨0,by omega⟩
  let v := f.symm ⟨1,by omega⟩
  let w := f.symm ⟨2,by omega⟩
  have uv : u ≠ v := by simp [u,v,Fin.ext_iff]
  have uw : u ≠ w := by simp [u,w,Fin.ext_iff]
  have vw : v ≠ w := by simp [v,w,Fin.ext_iff]
  have e : (∑ k, (H u k + H v k)*(H u k + H w k)) = (Fintype.card I : ℤ) := by
    simp only [add_mul,mul_add,sum_add_distrib,h.2]
    simp [uw,uv.symm,vw]
  right; right
  suffices (4:ℤ) ∣ Fintype.card I by exact_mod_cast this
  rw [← e]
  apply dvd_sum
  intro k _
  rcases h.1 u k with a|a <;> rcases h.1 v k with b|b <;>
    rcases h.1 w k with c|c <;> norm_num [a,b,c]

def twice (H : I → I → ℤ) : I ⊕ I → I ⊕ I → ℤ
  | .inl i, .inl j | .inl i, .inr j | .inr i, .inl j => H i j
  | .inr i, .inr j => -H i j

/-- comb.algebraic.hadamard.proof (b). Block doubling. -/
theorem doubleHad (H : I → I → ℤ) (h : Had H) :
    Had (twice H) ∧ Fintype.card (I ⊕ I) = 2 * Fintype.card I := by
  refine ⟨⟨?_,?_⟩,by simp [two_mul]⟩
  · rintro (i|i) (j|j) <;> rcases h.1 i j with e|e <;> simp [twice,e]
  · rintro (i|i) (j|j) <;> by_cases e : i = j <;>
      simp [Fintype.sum_sum_type,twice,h.2,e]

/-- comb.algebraic.hadamard.proof (b). Start with the one-entry matrix. -/
theorem powers (k : ℕ) : ExistsOrder (2^k) := by
  induction k with
  | zero => exact ⟨Unit,inferInstance,inferInstance,by simp,fun _ _ => 1,by simp [Had]⟩
  | succ k ih =>
    obtain ⟨J,f,d,sz,H,h⟩ := ih
    exact ⟨J ⊕ J,inferInstance,inferInstance,by rw [(doubleHad H h).2,sz,pow_succ'],_,
      (doubleHad H h).1⟩

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

-- Count the two square roots of each nonzero square, summing over fibres.
private lemma balance (hc : ringChar F ≠ 2) : ∑ x, quadraticChar F x = 0 := by
  classical
  have fib (a : F) : (#{x : F | x^2 = a} : ℤ) = quadraticChar F a + 1 := by
    simpa using quadraticChar_card_sqrts hc a
  have count := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := fun x : F => x^2)
    (fun _ _ => mem_univ _)
  have e := congrArg (Nat.cast : ℕ → ℤ) count
  push_cast at e
  simp_rw [fib,sum_add_distrib] at e
  simp at e
  exact e

-- The two sign classes have the same size. A nonsquare translates the
-- nonzero squares bijectively to their complement in the units.
private lemma signs (hc : ringChar F ≠ 2) (x y : F) :
    quadraticChar F (x*y) = quadraticChar F x * quadraticChar F y := by
  let P := univ.filter fun z => quadraticChar F z = 1
  let N := univ.filter fun z => quadraticChar F z = -1
  have equal : #P = #N := by
    have split (z : F) : quadraticChar F z =
        (if quadraticChar F z = 1 then 1 else 0) - (if quadraticChar F z = -1 then 1 else 0) := by
      by_cases hz : z = 0
      · simp [hz]
      rcases quadraticChar_dichotomy hz with e|e <;> norm_num [e]
    have h := balance hc
    rw [sum_congr rfl (fun z _ => split z),sum_sub_distrib,sum_boole,sum_boole] at h
    exact_mod_cast sub_eq_zero.mp h
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hs (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (pu : quadraticChar F u = 1) :
      quadraticChar F (u*v) = quadraticChar F v := by
    have su := (quadraticChar_one_iff_isSquare hu).mp pu
    have iff : IsSquare (u*v) ↔ IsSquare v :=
      ⟨fun h => by simpa [hu] using h.div su, su.mul⟩
    rcases quadraticChar_dichotomy hv with e|e
    · exact ((quadraticChar_one_iff_isSquare (mul_ne_zero hu hv)).mpr
        (iff.mpr ((quadraticChar_one_iff_isSquare hv).mp e))).trans e.symm
    · exact (quadraticChar_neg_one_iff_not_isSquare.mpr
        (mt iff.mp (quadraticChar_neg_one_iff_not_isSquare.mp e))).trans e.symm
  rcases quadraticChar_dichotomy hx with px|nx
  · rw [hs x y hx hy px,px,one_mul]
  rcases quadraticChar_dichotomy hy with py|ny
  · rw [mul_comm x y,hs y x hy hx py,py,mul_one]
  have coset : P.image (x * ·) = N := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have pv := (mem_filter.mp hv).2
      have vn : v ≠ 0 := by intro e; simp [e] at pv
      exact mem_filter.mpr ⟨mem_univ _,by rw [mul_comm,hs v x vn hx pv,nx]⟩
    · rw [card_image_of_injective _ (mul_right_injective₀ hx),equal]
  have mem : y ∈ P.image (x * ·) := coset.symm ▸ (mem_filter.mpr ⟨mem_univ _,ny⟩ : y ∈ N)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
  have pv := (mem_filter.mp hv).2
  have vn : v ≠ 0 := by intro e; simp [e] at pv
  rw [nx,ny,← mul_assoc,hs _ _ (mul_ne_zero hx hx) vn
    ((quadraticChar_one_iff_isSquare (mul_ne_zero hx hx)).mpr (IsSquare.mul_self x)),pv]
  norm_num

private lemma minus (hq : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rintro ⟨x,hx⟩
  have h2 : x^2 = -1 := by rw [sq,hx]
  have hc : ringChar F ≠ 2 := fun e => by
    have := FiniteField.even_card_iff_char_two.mp e
    omega
  have ho : orderOf x = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · simpa [h2] using Ring.neg_one_ne_one_of_char_ne_two hc
    · norm_num; rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2];norm_num
  have hx0 : x ≠ 0 := fun e => by simp [e] at h2
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
  rw [ho] at hd
  omega

private lemma corr (hc : ringChar F ≠ 2) (c : F) (hn : c ≠ 0) :
    ∑ x, quadraticChar F x * quadraticChar F (x+c) = -1 := by
  let e := (Equiv.inv F).trans ((Equiv.mulLeft₀ c hn).trans (Equiv.addLeft 1))
  have eq (x : F) : quadraticChar F x * quadraticChar F (x+c) =
      quadraticChar F (e x) - (if x = 0 then 1 else 0) := by
    change _ = quadraticChar F (1+c*x⁻¹) - _
    by_cases h : x = 0
    · simp [h]
    rw [ite_eq_right h,sub_zero,← signs hc,
      show x*(x+c) = x^2*(1+c*x⁻¹) by field_simp,
      signs hc,quadraticChar_sq_one' h,one_mul]
  simp_rw [eq,sum_sub_distrib]
  rw [Equiv.sum_comp e, balance hc]
  simp

noncomputable def S : Option F → Option F → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some x, some y => quadraticChar F (x-y)

private lemma inner (hq : Fintype.card F % 4 = 3) (i j : Option F) :
    (∑ k, S i k * S j k) = if i = j then (Fintype.card F : ℤ) else 0 := by
  have hc : ringChar F ≠ 2 := fun e => by
    have := FiniteField.even_card_iff_char_two.mp e
    omega
  let shift (x : F) : Equiv.Perm F := ⟨fun y => x-y,fun y => x-y,by intro y; exact sub_sub_cancel x y,by intro y; exact sub_sub_cancel x y⟩
  have row (x : F) : ∑ y, quadraticChar F (x-y) = 0 :=
    (Equiv.sum_comp (shift x) (quadraticChar F)).trans (balance hc)
  rw [Fintype.sum_option]
  cases i <;> cases j
  · simp [-quadraticChar_apply,S]
  · simp [-quadraticChar_apply,S,row]
  · simp [-quadraticChar_apply,S,row]
  case some.some x y =>
    by_cases h : x = y
    · subst y
      have sqr (z : F) : quadraticChar F (x-z) * quadraticChar F (x-z) =
          1 - (if z = x then 1 else 0) := by
        by_cases e : z = x
        · simp [e]
        rw [← sq,quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm e)),ite_eq_right e,sub_zero]
      simp [-quadraticChar_apply,S,sqr,sum_sub_distrib]
    · have cross : ∑ z, quadraticChar F (x-z) * quadraticChar F (y-z) = -1 := by
        have eq := Equiv.sum_comp (shift x)
          (fun u => quadraticChar F u * quadraticChar F (u+(y-x)))
        have H := eq.trans (corr hc (y-x) (sub_ne_zero.mpr (Ne.symm h)))
        simpa [-quadraticChar_apply,shift,show ∀ z, x-z+(y-x) = y-z by intro z; abel] using H
      simp [-quadraticChar_apply,S,h,cross]

/-- comb.algebraic.hadamard.proof (c). The bordered quadratic-character matrix plus I. -/
theorem paley (hq : Fintype.card F % 4 = 3) :
    Had (fun i j : Option F => (if i = j then 1 else 0) + S i j) ∧
    Fintype.card (Option F) = Fintype.card F + 1 := by
  have skew (i j : Option F) : S i j = -S j i := by
    cases i <;> cases j <;> simp [-quadraticChar_apply,S]
    case some.some x y =>
      rw [show x-y = -1*(y-x) by ring,signs (fun e => by have := FiniteField.even_card_iff_char_two.mp e; omega),minus hq,neg_one_mul]
  refine ⟨⟨?_,?_⟩,by simp⟩
  · rintro (_|x) (_|y) <;> simp [S]
    by_cases h : x = y
    · simp [h]
    simpa [h] using quadraticChar_dichotomy (sub_ne_zero.mpr h)
  · intro i j
    simp only [add_mul,mul_add,sum_add_distrib,inner hq,ite_mul,mul_ite,
      zero_mul,mul_zero,one_mul,mul_one,sum_ite_eq,mem_univ,ite_true]
    by_cases e : i = j
    · subst j
      have H := skew i i
      simp
      omega
    · simp [e,skew i j]


/-- comb.algebraic.hadamard.proof. The order restriction and both constructions. -/
theorem hadamard :
    (∀ (J : Type*) [Fintype J] [DecidableEq J] (H : J → J → ℤ), Had H →
      1 ≤ Fintype.card J →
      (∀ i j, i ≠ j → 2 * #{k | H i k = H j k} = Fintype.card J) ∧
      (Fintype.card J = 1 ∨ Fintype.card J = 2 ∨ 4 ∣ Fintype.card J)) ∧
    (∀ (J : Type*) [Fintype J] [DecidableEq J] (H : J → J → ℤ), Had H →
      Had (twice H) ∧ Fintype.card (J ⊕ J) = 2 * Fintype.card J) ∧
    (∀ k, ExistsOrder (2^k)) ∧
    (∀ (L : Type*) [Field L] [Fintype L] [DecidableEq L], Fintype.card L % 4 = 3 →
      Had (fun i j : Option L => (if i = j then 1 else 0) + S i j) ∧
      Fintype.card (Option L) = Fintype.card L + 1) :=
  ⟨fun _ _ _ => orders,fun _ _ _ => doubleHad,powers,fun _ _ _ _ => paley⟩

end Arche.Lessons.CountingAlgebra.Hadamard
