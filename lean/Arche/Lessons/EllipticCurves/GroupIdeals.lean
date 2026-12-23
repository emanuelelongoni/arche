import Mathlib
namespace Arche.Lessons.EllipticCurves.GroupIdeals
open Ideal
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
local notation "ι" => algebraMap K A

def pointIdeal (X Y : A) (x y : K) : Ideal A :=
  span {X-ι x,Y-ι y}

/-- nt.elliptic.group.proof step 1, in any algebra with the cubic relation.
The two constant combinations give the reverse inclusion. -/
theorem opposite {X Y : A} {a b x y : K} (two : (2:K) ≠ 0)
    (disc : 4*a^3+27*b^2 ≠ 0) (h : y^2=x^3+a*x+b)
    (curve : Y^2=X^3+ι a*X+ι b) :
    pointIdeal X Y x y * pointIdeal X Y x (-y) = span {X-ι x} := by
  let d := X-ι x
  let u := Y-ι y
  let v := Y+ι y
  let H := X^2+ι x*X+(ι x)^2+ι a
  have prod : u*v=d*H := by
    have e := congrArg (algebraMap K A) h
    push_cast at e
    unfold u v d H
    linear_combination curve - e
  unfold pointIdeal
  rw [map_neg,sub_neg_eq_add,span_pair_mul_span_pair]
  change span {d*d,d*v,u*d,u*v} = span {d}
  rw [prod]
  let I : Ideal A := span {d*d,d*v,u*d,d*H}
  apply le_antisymm
  · simp only [span_le,Set.insert_subset_iff,Set.singleton_subset_iff,
      SetLike.mem_coe,mem_span_singleton]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_left _ _,dvd_mul_right _ _⟩
  apply (span_singleton_le_iff_mem _).mpr
  have dd : d*d ∈ I := subset_span (by simp)
  have dv : d*v ∈ I := subset_span (by simp)
  have ud : u*d ∈ I := subset_span (by simp)
  have dh : d*H ∈ I := subset_span (by simp)
  have cancel (k : K) (nk : k ≠ 0) (mem : ι k*d ∈ I) : d ∈ I := by
    have m := I.mul_mem_left (ι (k⁻¹)) mem
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ nk,map_one,one_mul] at m
  by_cases z : y=0
  · have nz : 3*x^2+a ≠ 0 := by
      intro e
      subst y
      apply disc
      have ha : a = -3*x^2 := by linear_combination e
      rw [ha] at h ⊢
      have hb : b = 2*x^3 := by linear_combination -h
      rw [hb]
      ring
    apply cancel _ nz
    convert I.sub_mem dh (I.mul_mem_left (X+2*ι x) dd) using 1
    unfold d H
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  · apply cancel _ (mul_ne_zero two z)
    convert I.sub_mem dv ud using 1
    unfold u v d
    simp only [map_mul,map_ofNat]
    ring

/-- nt.elliptic.group.proof step 2, the quotient by the line kills the
product of the three point ideals, including repeated factors. -/
theorem lineContainment (X Y : A) (l m x y z : K)
    (cubic : (X-ι x)*(X-ι y)*(X-ι z) = Y^2-(ι l*X+ι m)^2) :
    pointIdeal X Y x (l*x+m) * pointIdeal X Y y (l*y+m) *
      pointIdeal X Y z (l*z+m) ≤ span {Y-(ι l*X+ι m)} := by
  let I : Ideal A := span {Y-(ι l*X+ι m)}
  let q := Ideal.Quotient.mk I
  have e : q Y = q (ι l*X+ι m) := by
    rw [← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  have pair (t : K) : Ideal.map q (pointIdeal X Y t (l*t+m)) =
      span {q (X-ι t)} := by
    rw [pointIdeal,map_span,Set.image_insert_eq,Set.image_singleton]
    have aux : q (Y-ι (l*t+m)) = q (ι l)*q (X-ι t) := by
      rw [map_sub,e]
      simp only [map_add,map_mul,map_sub]
      ring
    rw [aux,span_insert,sup_eq_left]
    exact (span_singleton_le_iff_mem _).mpr (mem_span_singleton.mpr (dvd_mul_left _ _))
  have vanish : Ideal.map q (pointIdeal X Y x (l*x+m) * pointIdeal X Y y (l*y+m) *
      pointIdeal X Y z (l*z+m)) = ⊥ := by
    rw [Ideal.map_mul,Ideal.map_mul,pair,pair,pair,span_singleton_mul_span_singleton,
      span_singleton_mul_span_singleton,← map_mul,← map_mul,cubic,map_sub,map_pow,e,
      map_pow,sub_self,span_singleton_eq_bot.mpr rfl]
  intro t ht
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  have hq := Ideal.mem_map_of_mem q ht
  rw [vanish] at hq
  exact hq

/-- nt.elliptic.group.proof step 2, multiply by the reflected product
and cancel its principal generator in a domain. -/
theorem lineProduct [IsDomain A] {X Y : A} {a b l m x y z : K}
    (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0)
    (curve : Y^2=X^3+ι a*X+ι b)
    (hx : (l*x+m)^2=x^3+a*x+b) (hy : (l*y+m)^2=y^3+a*y+b)
    (hz : (l*z+m)^2=z^3+a*z+b)
    (cubic : (X-ι x)*(X-ι y)*(X-ι z) = Y^2-(ι l*X+ι m)^2)
    (n : Y+(ι l*X+ι m) ≠ 0) :
    pointIdeal X Y x (l*x+m) * pointIdeal X Y y (l*y+m) *
      pointIdeal X Y z (l*z+m) = span {Y-(ι l*X+ι m)} := by
  let P (t : K) := pointIdeal X Y t (l*t+m)
  let N (t : K) := pointIdeal X Y t (-(l*t+m))
  let I := P x * P y * P z
  let J := N x * N y * N z
  let L := Y-(ι l*X+ι m)
  let M := Y+(ι l*X+ι m)
  have reflected : J ≤ span {M} := by
    have r := lineContainment X Y (-l) (-m) x y z (by
      rw [cubic,map_neg,map_neg]; ring)
    simpa only [J,N,M,neg_mul,← neg_add,map_neg,sub_neg_eq_add] using r
  have product : I*J = span {L*M} := by
    calc
      I*J = (P x*N x)*(P y*N y)*(P z*N z) := by unfold I J; ac_rfl
      _ = _ := by
        unfold P N
        rw [opposite two disc hx curve,opposite two disc hy curve,opposite two disc hz curve,
          span_singleton_mul_span_singleton,span_singleton_mul_span_singleton,cubic]
        unfold L M
        rw [sq_sub_sq, mul_comm]
  refine le_antisymm (lineContainment X Y l m x y z cubic) ?_
  apply (span_singleton_le_iff_mem _).mpr
  have mem : L*M ∈ I * span {M} := by
    apply (show I*J ≤ I*span {M} by gcongr)
    rw [product]
    exact mem_span_singleton_self _
  rw [mul_comm,Ideal.mem_span_singleton_mul] at mem
  obtain ⟨t,ht,eq⟩ := mem
  have et : L=t := mul_right_cancel₀ n (by rw [mul_comm t]; exact eq.symm)
  change L ∈ I
  rwa [et]

end Arche.Lessons.EllipticCurves.GroupIdeals
