import Mathlib

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.Parallelogram

variable {K : Type*} [Field K]


private lemma identities {R : Type*} [CommRing R] (x y u v : R) :
    (x*v-y*(1+u)) - ((x-1)*v-y*(u-1)) = v-2*y ∧
    v*(2*x-1-u) = 2*(x*v-y*(1+u)) -
      (1+u)*((x*v-y*(1+u))-((x-1)*v-y*(u-1))) := by
  constructor <;> ring

/-- ring.groebner.eg-parallelogram. Parametrize the two diagonals, then
use their determinant equations and cancel v only in the nondegenerate case. -/
theorem midpoint (x y u v : K)
    (a : ∃ t, x = t*(1+u) ∧ y = t*v)
    (b : ∃ s, x = 1+s*(u-1) ∧ y = s*v) :
    2*y = v ∧ (v ≠ 0 → 2*x = 1+u) := by
  have ha : x*v-y*(1+u) = 0 := by
    obtain ⟨t,hx,hy⟩ := a
    rw [hx,hy]; ring
  have hb : (x-1)*v-y*(u-1) = 0 := by
    obtain ⟨s,hx,hy⟩ := b
    rw [hx,hy]; ring
  obtain ⟨h,k⟩ := identities x y u v
  rw [ha,hb,sub_zero] at h
  have hy := (sub_eq_zero.mp h.symm).symm
  refine ⟨hy, fun hv => ?_⟩
  rw [ha,hb,sub_zero,mul_zero,mul_zero,sub_zero] at k
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact (mul_eq_zero.mp k).resolve_left hv)


/-- ring.groebner.eg-parallelogram. The two polynomial consequences and
failure of membership after dropping the factor v. -/
theorem membership (K : Type*) [Field K] :
    let x : MvPolynomial (Fin 4) K := X 0
    let y : MvPolynomial (Fin 4) K := X 1
    let u : MvPolynomial (Fin 4) K := X 2
    let v : MvPolynomial (Fin 4) K := X 3
    let I := Ideal.span {x*v-y*(1+u), (x-1)*v-y*(u-1)}
    v-2*y ∈ I ∧ v*(2*x-1-u) ∈ I ∧ 2*x-1-u ∉ I := by
  intro x y u v I
  have a : x*v-y*(1+u) ∈ I := Ideal.subset_span (by simp)
  have b : (x-1)*v-y*(u-1) ∈ I := Ideal.subset_span (by simp)
  obtain ⟨h,k⟩ := identities x y u v
  refine ⟨h ▸ sub_mem a b, k.symm ▸ sub_mem (I.mul_mem_left 2 a)
    (I.mul_mem_left (1+u) (sub_mem a b)), ?_⟩
  let ev := MvPolynomial.eval (fun _ : Fin 4 => (0 : K))
  have ker : I ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    simp [Set.insert_subset_iff,Set.singleton_subset_iff,RingHom.mem_ker,ev,x,y,u,v]
  intro hin
  have hc := RingHom.mem_ker.mp (ker hin)
  simp [ev,x,u] at hc

/-- ring.groebner.eg-parallelogram. Intersection and ideal consequences. -/
theorem parallelogram (F : Type*) [Field F] :
    (∀ x y u v : F, (∃ t, x = t*(1+u) ∧ y = t*v) →
      (∃ s, x = 1+s*(u-1) ∧ y = s*v) → 2*y = v ∧ (v ≠ 0 → 2*x = 1+u)) ∧
    (let x : MvPolynomial (Fin 4) F := X 0
     let y : MvPolynomial (Fin 4) F := X 1
     let u : MvPolynomial (Fin 4) F := X 2
     let v : MvPolynomial (Fin 4) F := X 3
     let I := Ideal.span {x*v-y*(1+u), (x-1)*v-y*(u-1)}
     v-2*y ∈ I ∧ v*(2*x-1-u) ∈ I ∧ 2*x-1-u ∉ I) :=
  ⟨midpoint,membership F⟩
