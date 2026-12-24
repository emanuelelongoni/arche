import Mathlib
import Arche.Lessons.Designs.Fisher
import Arche.Lessons.Designs.FisherVariance

namespace Arche.Lessons.Designs.Symmetric
open Finset Arche.Lessons.Designs.Design
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] {t k l : ℕ}
open Arche.Lessons.Designs.Parameters

open Arche.Lessons.Designs.Fisher Arche.Lessons.Designs.FisherVariance Matrix
open scoped Matrix

lemma determinant (a b : ℚ) (hv : 1 ≤ Fintype.card X) :
    (a • (1 : Matrix X X ℚ) + Matrix.of (fun _ _ => b)).det =
      a ^ (Fintype.card X - 1) * (a + b * Fintype.card X) := by
  let u : X → ℚ := fun _ => -b
  let w : X → ℚ := fun _ => 1
  have eq : a • (1 : Matrix X X ℚ) + Matrix.of (fun _ _ => b) =
      Matrix.scalar X a - vecMulVec u w := by
    ext x y
    by_cases h : x = y <;> simp [Matrix.scalar_apply,vecMulVec,h,u,w,sub_eq_add_neg]
  rw [eq, ← Matrix.eval_charpoly, charpoly_vecMulVec]
  simp [Polynomial.eval_smul, dotProduct,u,w]
  nth_rw 1 [← Nat.sub_add_cancel hv]
  rw [pow_succ]
  ring

lemma square (D : Family X J 2 k l) (hb : Fintype.card J = Fintype.card X)
    (hr : rep X k l = k) (even : Even (Fintype.card X)) : IsSquare (k-l) := by
  have hk := D.middle
  have hv := D.upper
  have hl := strict D
  rw [hr] at hl
  let e := Fintype.equivOfCardEq hb.symm
  let N := incidence D ℚ
  let M := N.submatrix id e
  have eq : M * Mᵀ = N * Nᵀ := by
    ext x y
    simp only [Matrix.mul_apply,transpose_apply, M,submatrix_apply,id_eq]
    exact Equiv.sum_comp e (fun j => N x j * N y j)
  have g : M.det ^ 2 = ((k : ℚ)-l)^(Fintype.card X-1) * (k : ℚ)^2 := by
    have s : M.det ^ 2 = (M * Mᵀ).det := by rw [Matrix.det_mul,det_transpose,sq]
    rw [s,eq]
    change (N * Nᵀ).det = _
    unfold N
    rw [Arche.Lessons.Designs.Fisher.gram,hr,determinant _ _ (by omega)]
    have c := (relations D).2
    rw [hr] at c
    have d := congrArg (Nat.cast : ℕ → ℚ) c
    push_cast [Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ Fintype.card X by omega)] at d
    congr 1
    linarith
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card X-1 = 2*m+1 := by
    obtain ⟨n,hn⟩ := even
    exact ⟨n-1,by omega⟩
  rw [hm,pow_succ _ (2*m),mul_comm 2 m,pow_mul] at g
  have hp : (l : ℚ) < k := by exact_mod_cast hl
  have hn := sub_pos.mpr hp
  have kp : (0 : ℚ) < k := by positivity
  rw [← Rat.isSquare_natCast_iff,Nat.cast_sub hl.le]
  refine ⟨M.det / (((k : ℚ)-l)^m*k), ?_⟩
  rw [← sq,div_pow,g]
  field_simp

/-- comb.designs.symmetric.proof, including the dual family and even-order obstruction. -/
theorem symmetric [DecidableEq J] (D : Family X J 2 k l)
    (hb : Fintype.card J = Fintype.card X) :
    rep X k l = k ∧ (∀ i j, i ≠ j → meet D i j = l) ∧
    (∀ x, through D.block {x} = k) ∧
    (∃ E : Family J X 2 k l, ∀ x, E.block x = univ.filter (fun j => x ∈ D.block j)) ∧
    (Even (Fintype.card X) → IsSquare (k-l)) := by
  have hk := D.middle
  have hv := D.upper
  have a := (relations D).1
  rw [hb] at a
  have hr := Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card X by omega) a.symm
  have inter : ∀ i j, i ≠ j → meet D i j = l :=
    fun i j h => equal D i hb hr j h.symm
  have cnt : ∀ x, through D.block {x} = k := fun x => (point D x).trans hr
  refine ⟨hr,inter,cnt,?_,square D hb hr⟩
  refine ⟨⟨fun x => {j | x ∈ D.block j},by decide,hk,by omega,D.positive,?_,?_⟩,fun _ => rfl⟩
  · intro x
    simpa [through] using cnt x
  · intro T ht
    obtain ⟨i,j,h,rfl⟩ := card_eq_two.mp ht
    refine Eq.trans ?_ (inter i j h)
    unfold meet
    congr 1
    ext x
    simp [insert_subset_iff]

end Arche.Lessons.Designs.Symmetric
