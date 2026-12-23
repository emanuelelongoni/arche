import Mathlib
namespace Arche.Lessons.QuadraticIdeals.Five
open QuadraticAlgebra Ideal
open scoped nonZeroDivisors
abbrev R := QuadraticAlgebra ℤ (-5) 0

instance : Fact (¬ IsSquare (discr (-5 : ℤ) 0)) := by
  constructor
  rintro ⟨x,h⟩
  norm_num [discr] at h
  nlinarith [sq_nonneg x]

instance : Fact (Int.IsFundamentalDiscr (discr (-5 : ℤ) 0)) := by
  constructor
  change Int.IsFundamentalDiscr (-20)
  refine ⟨by decide,fun x h => by omega,fun p hp odd dv => ?_⟩
  have t := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow,Int.natAbs_natCast] at t
  change p^2 ∣ 20 at t
  have le := Nat.le_of_dvd (by decide : 0 < 20) t
  have := hp.two_le
  obtain ⟨a,ha⟩ := odd
  have : p ≤ 4 := by nlinarith
  interval_cases p <;> omega

instance : IsDedekindDomain R := by
  let : Ring.DimensionLEOne R := Ring.DimensionLEOne.of_isIntegral ℤ R
  let : IsNoetherianRing R := IsNoetherianRing.of_finite ℤ R
  exact {}

instance : Ring.HasFiniteQuotients R := ⟨fun {I} => finiteQuotientOfFreeOfNeBot I⟩
noncomputable section
abbrev NZ := (Ideal R)⁰
abbrev cl := ClassGroup.mk0 (R:=R)
abbrev size (I : NZ) := absNorm I.val

lemma sameSize {I J : Ideal R} (h : I ≤ J) (e : absNorm I = absNorm J)
    (n : absNorm J ≠ 0) : I = J := by
  obtain ⟨K,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at e
  have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero n) (show absNorm J * absNorm K =
    absNorm J * 1 by simpa using e)
  rw [absNorm_eq_one_iff.mp this]; simp

lemma principalClass (I : NZ) : cl I = 1 ↔ Submodule.IsPrincipal I.val :=
  ClassGroup.mk0_eq_one_iff I.property

lemma factor {I : NZ} {z : R} (hz : z ≠ 0) (m : z ∈ I.val) :
    ∃ J : NZ, cl J = (cl I)⁻¹ ∧ size I * size J = (QuadraticAlgebra.norm z).natAbs := by
  obtain ⟨J,e⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem I.val).mpr m)
  have n : J ≠ 0 := by
    intro h; rw [h,mul_zero] at e; exact hz (span_singleton_eq_bot.mp e)
  refine ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr n⟩,ClassGroup.mk0_eq_mk0_inv_iff.mpr
    ⟨z,hz,by change J*I.val = _; rw [mul_comm,← e]⟩,?_⟩
  change absNorm I.val * absNorm J = _
  rw [← map_mul,← e,absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply]

-- Specialization of the small-ideal bound. Minimize over a class and its
-- inverse. A minimal ideal is primitive, so contains a translate of ω.
lemma smallClass (C : ClassGroup R) :
    ∃ I : NZ, (cl I = C ∨ cl I = C⁻¹) ∧ size I ≤ 2 := by
  classical
  have ex : ∃ n, ∃ I : NZ, (cl I = C ∨ cl I = C⁻¹) ∧ size I = n := by
    obtain ⟨I,h⟩ := ClassGroup.mk0_surjective C
    exact ⟨_,I,.inl h,rfl⟩
  obtain ⟨I,h,e⟩ := Nat.find_spec ex
  have min (J : NZ) (u : cl J = cl I ∨ cl J = (cl I)⁻¹) : size I ≤ size J := by
    rw [e]
    apply Nat.find_min' ex
    exact ⟨J,by rcases u with u|u <;> rw [u] <;> rcases h with h|h <;> simp [h],rfl⟩
  refine ⟨I,h,?_⟩
  let H : Ideal ℤ := {
    carrier := {y | ∃ x, (⟨x,y⟩ : R) ∈ I.val}
    zero_mem' := ⟨0,I.val.zero_mem⟩
    add_mem' := by
      rintro y z ⟨x,hx⟩ ⟨w,g⟩
      exact ⟨x+w,I.val.add_mem hx g⟩
    smul_mem' := by
      rintro r y ⟨x,hx⟩
      exact ⟨r*x,I.val.smul_of_tower_mem r hx⟩ }
  obtain ⟨c,hc⟩ := (IsPrincipalIdealRing.principal H).principal
  have sub : I.val ≤ span {(c:R)} := by
    intro z hz
    have d : z.im ∈ H := ⟨z.re,hz⟩
    have b : ((⟨0,1⟩ : R)*z).im ∈ H := ⟨_,I.val.mul_mem_left _ hz⟩
    simp at b
    rw [hc,mem_span_singleton] at d b
    obtain ⟨x,hx⟩ := b
    obtain ⟨y,hy⟩ := d
    exact mem_span_singleton.mpr ⟨⟨x,y⟩,by ext <;> simp [hx,hy]⟩
  obtain ⟨J,ej⟩ := Ideal.dvd_iff_le.mpr sub
  have ne : span {(c:R)} * J ≠ 0 := by rw [← ej]; exact nonZeroDivisors.ne_zero I.property
  let A : NZ := ⟨span {(c:R)},mem_nonZeroDivisors_iff_ne_zero.mpr (left_ne_zero_of_mul ne)⟩
  let B : NZ := ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr (right_ne_zero_of_mul ne)⟩
  have ab : I = A*B := Subtype.ext ej
  have one : cl A = 1 := (principalClass A).mpr ⟨⟨_,rfl⟩⟩
  have le := min B (.inl (by rw [ab,map_mul,one,one_mul]))
  have mul : size I = size A * size B := by rw [ab]; exact map_mul absNorm _ _
  have pos : 0 < size I := absNorm_pos_of_nonZeroDivisors I
  have au : size A = 1 := by
    have : 0 < size A := absNorm_pos_of_nonZeroDivisors A
    nlinarith
  change absNorm (span {(c:R)}) = 1 at au
  rw [absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply] at au
  simp [norm_def] at au
  have unit : IsUnit c := by
    rw [Int.isUnit_iff]
    have : c*c = 1 := by have := mul_self_nonneg c; omega
    by_cases h1 : c = 1
    · exact .inl h1
    exact .inr (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1)])
  obtain ⟨n,hn⟩ := (show ∃ n, (⟨n,1⟩ : R) ∈ I.val from
    show (1:ℤ) ∈ H by rw [hc,mem_span_singleton]; exact unit.dvd)
  let r := n.bmod (size I)
  have m : (⟨r,1⟩ : R) ∈ I.val := by
    convert I.val.sub_mem hn (I.val.smul_of_tower_mem (n.bdiv (size I)) (absNorm_mem I.val)) using 1
    ext <;> simp [r,size]
    linarith [Int.bmod_add_bdiv n (absNorm I.val)]
  obtain ⟨K,hk,nk⟩ := factor (I:=I) (z:=⟨r,1⟩) (by intro t; simpa using congrArg im t) m
  have l := min K (.inr hk)
  have low : -(size I : ℤ) ≤ 2*r := by have := Int.le_bmod (x:=n) pos; unfold r; omega
  have high : 2*r ≤ (size I : ℤ) := by have := Int.bmod_le (x:=n) pos; unfold r; omega
  have sq : (size I:ℤ)^2 ≤ r*r+5 := by
    have u : size I^2 ≤ size I*size K := by nlinarith
    rw [nk] at u
    simp [norm_def] at u
    have : 0 ≤ r*r+5 := by nlinarith
    have cast : ((size I:ℤ)^2) ≤ (r*r+5).natAbs := by exact_mod_cast u
    omega
  by_contra! big
  have : (3:ℤ) ≤ size I := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

def w : R := ⟨1,1⟩
def T := span ({2,w} : Set R)

lemma ramified : T*T = span {(2:R)} := by
  apply le_antisymm
  · rw [T,span_pair_mul_span_pair]
    apply span_le.mpr
    intro x h
    apply mem_span_singleton.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨⟨-2,1⟩,by decide⟩
  apply (span_singleton_le_iff_mem _).mpr
  have a : (2:R) ∈ T := subset_span (by simp)
  have b : w ∈ T := subset_span (by simp)
  convert (T*T).sub_mem ((T*T).sub_mem (mul_mem_mul a b) (mul_mem_mul b b)) (mul_mem_mul a a) using 1
  decide

lemma two : absNorm T = 2 := by
  have e := congrArg absNorm ramified
  rw [map_mul,absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply] at e
  change absNorm T * absNorm T = 4 at e
  nlinarith

def t : NZ := ⟨T,absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [two]; decide)⟩

lemma uniqueTwo (I : NZ) (h : size I = 2) : I = t := by
  have p := isPrime_of_irreducible_absNorm (I:=I.val)
    (by change Irreducible (size I); rw [h]; exact Nat.prime_two.prime.irreducible)
  have m : (2:R) ∈ I.val := by simpa [show absNorm I.val = 2 from h] using absNorm_mem I.val
  have u : w ∈ I.val := p.mem_of_pow_mem 2 (by
    rw [show w^2 = (2:R)*(⟨-2,1⟩ : R) by decide]; exact I.val.mul_mem_right _ m)
  have s : T ≤ I.val := span_le.mpr (by simp [Set.insert_subset_iff,m,u])
  exact Subtype.ext (sameSize s (two.trans h.symm) (by change size I ≠ 0; omega)).symm

lemma orderTwo : cl t * cl t = 1 ∧ cl t ≠ 1 := by
  constructor
  · rw [← map_mul,principalClass]
    exact ⟨⟨2,ramified⟩⟩
  intro g
  obtain ⟨z,e⟩ := ((principalClass t).mp g).principal
  have h : absNorm t.val = 2 := two
  rw [e,absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply] at h
  simp [norm_def] at h
  have u : z.re*z.re+5*z.im*z.im = 2 := by
    have := mul_self_nonneg z.re
    have := mul_self_nonneg z.im
    rw [mul_assoc 5] at h ⊢
    omega
  by_cases b : z.im = 0
  · rw [b] at u
    have : -1 ≤ z.re := by nlinarith
    have : z.re ≤ 1 := by nlinarith
    interval_cases z.re <;> norm_num at u
  have : 1 ≤ z.im^2 := by have := sq_pos_of_ne_zero b; omega
  nlinarith [sq_nonneg z.re]

/-- nt.ideals.five.proof, step 1. Exactly two ideal classes, represented by 1 and T. -/
theorem classes : cl t ≠ 1 ∧ ∀ C : ClassGroup R, C = 1 ∨ C = cl t := by
  refine ⟨orderTwo.2,fun C => ?_⟩
  obtain ⟨I,h,b⟩ := smallClass C
  have pos : 0 < size I := absNorm_pos_of_nonZeroDivisors I
  rcases (show size I = 1 ∨ size I = 2 by omega) with e|e
  · have u : cl I = 1 := (principalClass I).mpr (by rw [absNorm_eq_one_iff.mp e]; infer_instance)
    left; rcases h with h|h <;> rw [h] at u <;> simpa using u
  rw [uniqueTwo I e] at h
  right
  rcases h with h|h
  · exact h.symm
  exact (inv_eq_iff_eq_inv.mp h.symm).trans (eq_inv_iff_mul_eq_one.mpr orderTwo.1).symm

def A (p : ℕ) := p % 20 = 1 ∨ p % 20 = 9
def B (p : ℕ) := p % 20 = 3 ∨ p % 20 = 7
def Rep (m : ℕ) := ∃ x y : ℤ, (m:ℤ) = x^2+5*y^2

lemma reciprocity (p : ℕ) [hp : Fact p.Prime] (o : p ≠ 2) (f : p ≠ 5) :
    IsSquare (-5 : ZMod p) ↔ A p ∨ B p := by
  have ne : ((-5:ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp f
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have r := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) o
  have h := legendreSym.eq_one_iff p ne
  rw [legendreSym.at_neg o,show (5:ℤ) = ↑(5:ℕ) by decide,r,legendreSym.mod 5,
    ZMod.χ₄_nat_eq_if_mod_four] at h
  push_cast at h
  rw [← h]
  have chk : ∀ i : Fin 20,
      ((if i.val % 2 = 0 then (0:ℤ) else if i.val % 4 = 1 then 1 else -1) *
      legendreSym 5 ((i.val:ℤ) % 5) = 1 ↔ A i.val ∨ B i.val) := by unfold A B; decide
  have g := chk ⟨p%20,by omega⟩
  simp only [A,B,Nat.mod_mod] at g
  rw [show (p%20)%2 = p%2 by omega,show (p%20)%4 = p%4 by omega,
    show ((↑(p%20):ℤ)%5) = (p:ℤ)%5 by omega] at g
  exact g

lemma splitPrime (p : ℕ) [Fact p.Prime] (s : IsSquare (-5 : ZMod p)) :
    ∃ I : NZ, size I = p := by
  obtain ⟨r,h⟩ := s
  let f : R →+* ZMod p := (QuadraticAlgebra.lift (a:=(-5:ℤ)) (b:=0)
    ⟨r,by simp [h]⟩).toRingHom
  have sur : Function.Surjective f := fun x => ⟨x.val,by simp⟩
  have n : absNorm (RingHom.ker f) = p := by
    rw [absNorm_apply]
    change Nat.card (R ⧸ RingHom.ker f) = p
    rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,Nat.card_zmod]
  exact ⟨⟨_,absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (n.symm ▸ Fact.out (p:=p.Prime) |>.ne_zero)⟩,n⟩

lemma normPrime (p : ℕ) [hp : Fact p.Prime] (o : p ≠ 2) (f : p ≠ 5) :
    (∃ I : NZ, size I = p) ↔ A p ∨ B p := by
  rw [← reciprocity p o f]
  refine ⟨?_,splitPrime p⟩
  rintro ⟨I,h⟩
  have n : Nat.card (R ⧸ I.val) = p := by
    change absNorm I.val = p at h
    rw [absNorm_apply] at h
    exact h
  let : Finite (R ⧸ I.val) := Nat.finite_of_card_ne_zero (n.symm ▸ hp.out.ne_zero)
  let : Fintype (R ⧸ I.val) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at n
  let g := (ZMod.ringEquivOfPrime _ hp.out n).symm.toRingHom.comp (Ideal.Quotient.mk I.val)
  let z : R := ⟨0,1⟩
  exact ⟨g z,by rw [← map_mul,show z*z = -5 by decide,map_neg,map_ofNat]⟩

lemma necessary (p k : ℕ) [hp : Fact p.Prime] (o : p ≠ 2) (f : p ≠ 5)
    (hk : k = 1 ∨ k = 2) (rep : Rep (k*p)) : (k = 1 ∧ A p) ∨ (k = 2 ∧ B p) := by
  obtain ⟨x,y,h⟩ := rep
  push_cast at h
  have pp := Int.prime_iff_natAbs_prime.mpr (show (p:ℤ).natAbs.Prime by simpa using hp.out)
  have ny : (y : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨b,hb⟩
    rw [hb] at h
    have dx : (p:ℤ) ∣ x^2 := ⟨k-5*p*b^2,by linear_combination -h⟩
    obtain ⟨a,ha⟩ := pp.dvd_of_dvd_pow dx
    rw [ha] at h
    have d : (p:ℤ) ∣ k := ⟨a^2+5*b^2,by
      apply mul_left_cancel₀ pp.ne_zero; linear_combination h⟩
    have v : p ∣ k := by exact_mod_cast d
    rcases hk with rfl|rfl
    · exact hp.out.not_dvd_one v
    exact o ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp v)
  have s : IsSquare (-5 : ZMod p) := by
    have e := congrArg (Int.castRingHom (ZMod p)) h
    simp at e
    refine ⟨(x:ZMod p)/y,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero ny ny)]
    linear_combination e
  have r := (reciprocity p o f).mp s
  have d : ((k:ℤ)*p)%5 = 0 ∨ ((k:ℤ)*p)%5 = 1 ∨ ((k:ℤ)*p)%5 = 4 := by
    rw [h,Int.add_emod,Int.mul_emod,show (5:ℤ)%5 = 0 by decide]
    simp only [zero_mul,Int.zero_emod,add_zero,Int.emod_emod]
    rw [sq,Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (5:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 5)
    interval_cases x%5 <;> decide
  unfold A B at *
  rcases hk with rfl|rfl <;> norm_num at d <;> omega

lemma generator (I : NZ) (u : cl I = 1) : Rep (size I) := by
  obtain ⟨z,e⟩ := ((principalClass I).mp u).principal
  refine ⟨z.re,z.im,?_⟩
  unfold size
  rw [e,absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply,Int.natCast_natAbs]
  simp [norm_def]
  rw [abs_of_nonneg (by nlinarith [sq_nonneg z.re,sq_nonneg z.im])]
  ring

/-- nt.ideals.five.proof, steps 2 and 3. The two representation criteria. -/
theorem representations (p : ℕ) (hp : p.Prime) (o : p ≠ 2) (f : p ≠ 5) :
    (Rep p ↔ A p) ∧ (Rep (2*p) ↔ B p) := by
  let : Fact p.Prime := ⟨hp⟩
  have left (h : Rep p) : A p := by
    simpa using necessary p 1 o f (.inl rfl) (by simpa)
  have right (h : Rep (2*p)) : B p := by
    simpa using necessary p 2 o f (.inr rfl) h
  have either (h : A p ∨ B p) : Rep p ∨ Rep (2*p) := by
    obtain ⟨I,e⟩ := (normPrime p o f).mpr h
    rcases classes.2 (cl I) with u|u
    · exact .inl (e ▸ generator I u)
    have v := generator (t*I) (by rw [map_mul,u]; exact orderTwo.1)
    have m : size (t*I) = 2*p := by
      change absNorm (t.val*I.val) = _
      rw [map_mul,show absNorm t.val = 2 from two,show absNorm I.val = p from e]
    exact .inr (m ▸ v)
  have dis : ¬ (A p ∧ B p) := by unfold A B; omega
  exact ⟨⟨left,fun h => (either (.inl h)).resolve_right fun r => dis ⟨h,right r⟩⟩,
    ⟨right,fun h => (either (.inr h)).resolve_left fun r => dis ⟨left r,h⟩⟩⟩
/-- nt.ideals.five.proof. The two classes and both prime representation laws. -/
theorem five :
    (cl t ≠ 1 ∧ ∀ C : ClassGroup R, C = 1 ∨ C = cl t) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
      (Rep p ↔ A p) ∧ (Rep (2*p) ↔ B p) := ⟨classes,representations⟩
end
end Arche.Lessons.QuadraticIdeals.Five
