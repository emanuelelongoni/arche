import Mathlib
namespace Arche.Lessons.QuadraticIdeals.TwentyThree
open QuadraticAlgebra Ideal
open scoped nonZeroDivisors
abbrev R := QuadraticAlgebra ℤ (-6) 1

instance : Fact (¬ IsSquare (discr (-6 : ℤ) 1)) := by
  constructor
  rintro ⟨x,h⟩
  norm_num [discr] at h
  nlinarith [sq_nonneg x]

instance : Fact (Int.IsFundamentalDiscr (discr (-6 : ℤ) 1)) := by
  constructor
  change Int.IsFundamentalDiscr (-23)
  refine ⟨by decide,fun x h => by omega,fun p hp odd dv => ?_⟩
  have t := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow,Int.natAbs_natCast] at t
  change p^2 ∣ 23 at t
  have le := Nat.le_of_dvd (by decide : 0 < 23) t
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
    ∃ I : NZ, (cl I = C ∨ cl I = C⁻¹) ∧ size I ≤ 3 := by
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
    have b' : z.re ∈ H := by simpa using H.sub_mem b d
    rw [hc,mem_span_singleton] at d b'
    obtain ⟨x,hx⟩ := b'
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
  have low : -(size I : ℤ) ≤ 2*r+1 := by have := Int.le_bmod (x:=n) pos; unfold r; omega
  have high : 2*r+1 ≤ (size I : ℤ) := by have := Int.bmod_le (x:=n) pos; unfold r; omega
  have sq : (size I:ℤ)^2 ≤ r*r+r+6 := by
    have u : size I^2 ≤ size I*size K := by nlinarith
    rw [nk] at u
    simp [norm_def] at u
    have : 0 ≤ r*r+r+6 := by nlinarith
    have cast : ((size I:ℤ)^2) ≤ (r*r+r+6).natAbs := by exact_mod_cast u
    omega
  by_contra! big
  have : (4:ℤ) ≤ size I := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

def η : R := ⟨0,1⟩

lemma kernel (p : ℕ) [Fact p.Prime] (r : ZMod p) (e : r*r = -6+r) :
    ∃ I : NZ, size I = p ∧ ∃ f : R →+* ZMod p, f η = r ∧ I.val = RingHom.ker f := by
  let f : R →+* ZMod p := (QuadraticAlgebra.lift (a:=(-6:ℤ)) (b:=1)
    ⟨r,by simpa using e⟩).toRingHom
  have sur : Function.Surjective f := fun x => ⟨x.val,by simp⟩
  have n : absNorm (RingHom.ker f) = p := by
    rw [absNorm_apply]
    change Nat.card (R ⧸ RingHom.ker f) = p
    rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,Nat.card_zmod]
  refine ⟨⟨_,absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (n.symm ▸ Fact.out (p:=p.Prime) |>.ne_zero)⟩,
    n,f,?_,rfl⟩
  simp [f,η,QuadraticAlgebra.lift_apply_apply]

structure Split (p : ℕ) where
  A : NZ
  B : NZ
  a : size A = p
  b : size B = p
  left : η ∈ A.val
  right : 1-η ∈ B.val
  prod : A.val*B.val = span {(p:R)}

lemma splitting (p : ℕ) (hp : p.Prime) (d : p ∣ 6) : Nonempty (Split p) := by
  let : Fact p.Prime := ⟨hp⟩
  have z : (6:ZMod p) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd 6 p).mpr (by exact_mod_cast d)
    simpa using this
  obtain ⟨A,a,f,hf,af⟩ := kernel p 0 (by simp [z])
  obtain ⟨B,b,g,hg,bg⟩ := kernel p 1 (by simp [z])
  have l : η ∈ A.val := by rw [af]; exact hf
  have r : 1-η ∈ B.val := by rw [bg,RingHom.mem_ker]; simp [hg]
  have cp := Ideal.isCoprime_iff_exists.mpr ⟨_,l,_,r,by ring⟩
  have le : span {(p:R)} ≤ A.val*B.val := Ideal.dvd_iff_le.mp (cp.mul_dvd
    (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr (by rw [af,RingHom.mem_ker]; simp)))
    (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr (by rw [bg,RingHom.mem_ker]; simp))))
  refine ⟨⟨A,B,a,b,l,r,(sameSize le ?_ ?_).symm⟩⟩
  · rw [absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply,map_mul]
    change _ = size A * size B
    simp [norm_def,a,b,Int.natAbs_mul]
  · rw [map_mul]; change size A * size B ≠ 0; rw [a,b]; exact mul_ne_zero hp.ne_zero hp.ne_zero

lemma options {p : ℕ} (hp : p.Prime) (s : Split p) (I : NZ) (h : size I = p) :
    I = s.A ∨ I = s.B := by
  have ir := Ideal.irreducible_of_irreducible_absNorm (I:=I.val)
    (by change Irreducible (size I); rw [h]; exact hp.prime.irreducible)
  have dv : I.val ∣ s.A.val*s.B.val := by
    rw [s.prod,Ideal.dvd_iff_le,span_singleton_le_iff_mem,← h]
    exact absNorm_mem I.val
  have n : absNorm I.val ≠ 0 := by change size I ≠ 0; rw [h]; exact hp.ne_zero
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp ir).dvd_or_dvd dv with v|v
  · exact .inl (Subtype.ext (sameSize (Ideal.dvd_iff_le.mp v) (s.a.trans h.symm) n).symm)
  exact .inr (Subtype.ext (sameSize (Ideal.dvd_iff_le.mp v) (s.b.trans h.symm) n).symm)


lemma inverse {p : ℕ} (hp : p.Prime) (s : Split p) : cl s.A = (cl s.B)⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨p,by exact_mod_cast hp.ne_zero,s.prod⟩

lemma nonprincipal (I : NZ) (h : size I = 2 ∨ size I = 3) : cl I ≠ 1 := by
  intro u
  obtain ⟨z,e⟩ := ((principalClass I).mp u).principal
  unfold size at h
  rw [e,absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply] at h
  simp [norm_def] at h
  have v : z.im = 0 := by
    by_contra b
    have : 1 ≤ z.im^2 := by have := sq_pos_of_ne_zero b; omega
    have l : z.re*z.re+z.re*z.im+6*z.im*z.im ≤ 3 := by omega
    nlinarith [sq_nonneg (2*z.re+z.im)]
  rw [v] at h
  simp at h
  have u : z.re*z.re ≤ 3 := by omega
  have : -1 ≤ z.re := by nlinarith
  have : z.re ≤ 1 := by nlinarith
  interval_cases z.re <;> norm_num at h

lemma normSix (s : Split 2) (t : Split 3) : cl t.A = (cl s.A)⁻¹ := by
  have cp : IsCoprime t.A.val s.A.val := by
    have a : (3:R) ∈ t.A.val := by simpa [show absNorm t.A.val = 3 from t.a] using absNorm_mem t.A.val
    have b : (2:R) ∈ s.A.val := by simpa [show absNorm s.A.val = 2 from s.a] using absNorm_mem s.A.val
    exact Ideal.isCoprime_iff_exists.mpr ⟨_,a,_,s.A.val.neg_mem b,by ring⟩
  have le : span {η} ≤ t.A.val*s.A.val := Ideal.dvd_iff_le.mp (cp.mul_dvd
    (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr t.left))
    (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr s.left)))
  have norm : absNorm (t.A.val*s.A.val) = 6 := by
    rw [map_mul]; change size t.A * size s.A = _; rw [t.a,s.a]
  refine ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨η,by decide,(sameSize le ?_ (by omega)).symm⟩
  rw [absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply,norm]; decide

lemma normEight (s : Split 2) : cl s.B ^ 3 = 1 := by
  -- 1+η is not a multiple of 2. Equivalently here, the factor
  -- conjugate to 1+η is coprime to B, since (2-η)-(1-η)=1.
  have notTwo : ¬ (2:R) ∣ 1+η := by
    rintro ⟨z,h⟩
    have e := congrArg im h
    simp [η] at e
    omega
  have notBoth : ¬ s.A.val*s.B.val ∣ span {1+η} := by
    rw [s.prod,Ideal.dvd_iff_le,span_singleton_le_iff_mem,mem_span_singleton]
    simpa using notTwo
  have cp : IsCoprime s.B.val (span {2-η}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨_,s.B.val.neg_mem s.right,_,mem_span_singleton_self _,by ring⟩
  have dv : s.B.val^3 ∣ span {1+η} * span {2-η} := by
    rw [span_singleton_mul_span_singleton,show (1+η)*(2-η) = ((2:ℕ):R)^3 by decide,
      ← span_singleton_pow,← s.prod,mul_pow]
    exact dvd_mul_left _ _
  have le := Ideal.dvd_iff_le.mp (cp.pow_left.dvd_of_dvd_mul_right dv)
  have n : absNorm (s.B.val^3) = 8 := by rw [map_pow,show absNorm s.B.val = 2 from s.b]; decide
  rw [← map_pow,principalClass]
  refine ⟨⟨1+η,(sameSize le ?_ (by omega)).symm⟩⟩
  rw [absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply,n]; decide

/-- x.nt.ideals.twenty-three.solution. The three distinct classes and their count. -/
theorem twentyThree : Nat.card (ClassGroup R) = 3 ∧ ∃ s : Split 2,
    Function.Bijective (![1,cl s.A,cl s.B] : Fin 3 → ClassGroup R) := by
  obtain ⟨s⟩ := splitting 2 Nat.prime_two (by decide)
  obtain ⟨t⟩ := splitting 3 Nat.prime_three (by decide)
  have a := inverse Nat.prime_two s
  have b := inverse Nat.prime_three t
  have six := normSix s t
  have ta : cl t.A = cl s.B := by rw [six,a,inv_inv]
  have tb : cl t.B = cl s.A := inv_injective (b.symm.trans six)
  have na := nonprincipal s.A (.inl s.a)
  have nb := nonprincipal s.B (.inl s.b)
  have diff : cl s.A ≠ cl s.B := by
    intro e
    have sq := eq_inv_iff_mul_eq_one.mp (e.symm.trans a)
    have c := normEight s
    rw [pow_succ,pow_two,sq,one_mul] at c
    exact nb c
  let f : Fin 3 → ClassGroup R := ![1,cl s.A,cl s.B]
  have bij : Function.Bijective f := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f,na,nb,diff,Ne.symm na,Ne.symm nb,Ne.symm diff]
    intro C
    obtain ⟨I,h,k⟩ := smallClass C
    have pos : 0 < size I := absNorm_pos_of_nonZeroDivisors I
    have l : cl I = 1 ∨ cl I = cl s.A ∨ cl I = cl s.B := by
      rcases (show size I = 1 ∨ size I = 2 ∨ size I = 3 by omega) with u|u|u
      · exact .inl ((principalClass I).mpr (by rw [absNorm_eq_one_iff.mp u]; infer_instance))
      · rcases options Nat.prime_two s I u with rfl|rfl <;> simp
      rcases options Nat.prime_three t I u with rfl|rfl <;> simp [ta,tb]
    rcases h with h|h
    · rcases l with l|l|l
      · exact ⟨0,l.symm.trans h⟩
      · exact ⟨1,l.symm.trans h⟩
      · exact ⟨2,l.symm.trans h⟩
    rw [h] at l
    rcases l with l|l|l
    · exact ⟨0,(inv_eq_one.mp l).symm⟩
    · exact ⟨2,inv_injective (a.symm.trans l.symm)⟩
    exact ⟨1,a.trans (congrArg Inv.inv l.symm |>.trans (inv_inv C))⟩
  exact ⟨by rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_fin],s,bij⟩

end
end Arche.Lessons.QuadraticIdeals.TwentyThree
