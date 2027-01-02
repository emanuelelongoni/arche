import Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Powers

open Arche.Lessons.CertFour.LinEuclidean HeisenbergGroup
open scoped commutatorElement

variable {R : Type*} [CommRing R]

def Formula (R : Type*) [CommRing R] : Prop :=
  ∀ (a b c : R) (n : ℕ), el a b c ^ n =
    el (n*a) (n*b) (n*c + (n.choose 2 : ℕ)*(a*b))

lemma truncate {A : Type*} [Ring A] (N : A) (h : N^3 = 0) (n : ℕ) :
    (1+N)^n = 1 + n • N + n.choose 2 • N^2 := by
  rcases n with _|_|n
  · simp
  · simp
  rw [add_comm, (Commute.one_right N).add_pow]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 3 ≤ n+2+1))]
  · simp [Finset.sum_range_succ,Nat.cast_comm,nsmul_eq_mul]
    simpa using (Nat.cast_comm (n+1+1) N).symm
  · intro k _ hk
    rw [pow_eq_zero_of_le (by simp at hk; omega : 3 ≤ k) h,zero_mul,zero_mul]

lemma matrixFormula (R : Type*) [CommRing R] : Formula R := by
  intro a b c n
  let N := tri a b c - 1
  have square : N^2 = !![0,0,a*b; 0,0,0; 0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N,pow_two,tri,Matrix.mul_apply,Fin.sum_univ_three]
  have cube : N^3 = 0 := by
    rw [pow_succ,square]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N,tri,Matrix.mul_apply,Fin.sum_univ_three]
  apply ext_el
  rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val,coe_el,coe_el,
    show tri a b c = 1 + N by simp [N], truncate N cube,square]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [N,tri,nsmul_eq_mul]

lemma collect {G : Type*} [Group G] (u v : G)
    (hu : Commute ⁅v,u⁆ u) (hv : Commute ⁅v,u⁆ v) (n : ℕ) :
    (u*v)^n = u^n * v^n * ⁅v,u⁆^(n.choose 2) := by
  have shift (k : ℕ) : v^k*u = ⁅v,u⁆^k * (u*v^k) := by
    rw [hv.symm.commutatorElement_pow_left,commutatorElement_def]
    group
  induction n with
  | zero => simp
  | succ n ih =>
    let w := ⁅v,u⁆
    have t : Commute (w^n) (u*v^n*v) :=
      (((hu.mul_right (hv.pow_right n)).mul_right hv).pow_left _)
    have ch : (n+1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right,add_comm]
    rw [pow_succ,ih,mul_assoc,((hu.mul_right hv).pow_left _).eq,← mul_assoc,
      mul_assoc (u^n),← mul_assoc (v^n),shift, mul_assoc (w^n),t.eq,ch,pow_add,
      pow_succ u,pow_succ v]
    simp [w,mul_assoc,pow_add, (Commute.refl ⁅v,u⁆ |>.pow_pow n (n.choose 2)).eq]

lemma axis (a b c : R) (h : a*b = 0) (n : ℕ) :
    el a b c ^ n = el (n*a) (n*b) (n*c) := by
  induction n with
  | zero => simp [el_one]
  | succ n ih =>
    rw [pow_succ,ih,el_mul,el_inj,mul_assoc _ a b,h]
    simp [add_mul]

lemma centralFormula (R : Type*) [CommRing R] : Formula R := by
  intro a b c n
  let u := el 0 b 0
  let v := el a 0 0
  let z := el 0 0 c
  have d : el a b c = (u*v)*z := by simp [u,v,z,el_mul]
  have cen (t : R) (g : heis R) : Commute (el 0 0 t) g := by
    obtain ⟨x,y,w,rfl⟩ := exists_el g
    exact el_central _ _ _ _
  have hc : ⁅v,u⁆ = el 0 0 (a*b) := by simp [u,v,el_comm]
  rw [d, (cen c (u*v)).symm.mul_pow,collect u v (hc.symm ▸ cen _ u) (hc.symm ▸ cen _ v),hc]
  unfold u v
  rw [axis _ _ _ (zero_mul _),axis _ _ _ (mul_zero _),axis _ _ _ (zero_mul _),
    axis _ _ _ (zero_mul _)]
  simp [el_mul,add_comm]

def Claim : Prop :=
  (∀ n : ℕ, n.choose 2 = n*(n-1)/2) ∧
  (∀ p : ℕ, ∀ [Fact p.Prime], Formula (ZMod p) ∧
    Nat.card (heis (ZMod p)) = p^3 ∧
    (¬ ∀ x y : heis (ZMod p), x*y = y*x) ∧
    (Odd p → (∀ g : heis (ZMod p), g ≠ 1 → orderOf g = p) ∧ Monoid.exponent (heis (ZMod p)) = p)) ∧
  (∀ a b c : ZMod 2, el a b c ^ 2 = el 0 0 (a*b)) ∧
  (∀ a b c : ZMod 2, orderOf (el a b c) = 4 ↔ a = 1 ∧ b = 1) ∧
  (∀ a b c : ZMod 2, orderOf (el a b c) = 2 ↔ a*b = 0 ∧ (a,b,c) ≠ (0,0,0)) ∧
  Nat.card {g : heis (ZMod 2) // orderOf g = 2} = 5 ∧
  Nat.card {g : heis (ZMod 2) // orderOf g = 4} = 2 ∧
  Nonempty (heis (ZMod 2) ≃* DihedralGroup 4)

lemma consequences (f : ∀ p : ℕ, Formula (ZMod p)) : Claim := by
  have sq (a b c : ZMod 2) : el a b c ^ 2 = el 0 0 (a*b) := by
    rw [f 2 a b c 2,el_inj]
    simp [show (2 : ZMod 2) = 0 by decide]
  have two (a b c : ZMod 2) :
      orderOf (el a b c) = 2 ↔ a*b = 0 ∧ (a,b,c) ≠ (0,0,0) := by
    rw [orderOf_eq_prime_iff,sq,el_one,el_inj,Ne,el_inj]
    simp
  have four (a b c : ZMod 2) : orderOf (el a b c) = 4 ↔ a*b ≠ 0 := by
    have h : el a b c ^ 4 = 1 := by
      rw [show 4 = 2*2 by decide,pow_mul,sq,sq,el_one,el_inj]; simp
    constructor
    · intro e hz
      have h2 : el a b c ^ 2 = 1 := by rw [sq,hz,el_one]
      have := orderOf_dvd_of_pow_eq_one h2
      rw [e] at this
      norm_num at this
    · intro ne
      refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ h
      rw [pow_one,sq,el_one,el_inj]
      exact fun e => ne e.2.2
  refine ⟨Nat.choose_two_right,fun p hp => ⟨f p,HeisenbergPowers.card p,
    HeisenbergPowers.not_comm,fun ho => ?_⟩,sq,?_,two,?_,?_,HeisenbergPowers.isoD4⟩
  · have h2 : p ≠ 2 := by rintro rfl; exact absurd ho (by decide)
    have dvd : p ∣ p.choose 2 := by
      obtain ⟨m,hm⟩ := hp.out.even_sub_one h2
      refine ⟨m,?_⟩
      rw [Nat.choose_two_right,hm,← two_mul,mul_left_comm,Nat.mul_div_cancel_left _ two_pos]
    have ord (g : heis (ZMod p)) (hg : g ≠ 1) : orderOf g = p := by
      refine orderOf_eq_prime ?_ hg
      obtain ⟨a,b,c,rfl⟩ := exists_el g
      rw [f p a b c p,el_one,el_inj,(ZMod.natCast_eq_zero_iff _ _).mpr dvd]
      simp
    have ne : el (1 : ZMod p) 0 0 ≠ 1 := by rw [el_one,Ne,el_inj]; simp
    have : Nontrivial (heis (ZMod p)) := ⟨_,_,ne⟩
    exact ⟨ord,(Monoid.exponent_eq_prime_iff hp.out).mpr ord⟩
  · intro a b c
    rw [four]
    revert a b
    decide
  · rw [HeisenbergPowers.count 2 (fun x => x.1*x.2.1 = 0 ∧ x ≠ (0,0,0)) two]
    decide
  · rw [HeisenbergPowers.count 4 (fun x => x.1*x.2.1 ≠ 0) four]
    decide

theorem onePlusNilpotentBinomial : Claim := consequences (fun _ => matrixFormula _)

theorem inductWithACentralCommutator : Claim := consequences (fun _ => centralFormula _)

end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Powers
