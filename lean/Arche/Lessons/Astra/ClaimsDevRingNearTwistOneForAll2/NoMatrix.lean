import Mathlib
import Arche.Lessons.Next.N1Near.FactorialUntwists

namespace Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll2.NoMatrix
open Arche.Lessons.Next.N1Near.FactorialUntwists
noncomputable section

abbrev R := MvPolynomial (Fin 2) ℚ
def X : R := MvPolynomial.X 0
def Y : R := MvPolynomial.X 1

theorem no_matrix :
    UniqueFactorizationMonoid R ∧ IsRelPrime X Y ∧
    (¬ ∃ g : R, Ideal.span {X,Y} = Ideal.span {g}) ∧
    (∀ c d : R, X+d = 1 → X*d = Y*c → ∃ g : R, Ideal.span {X,Y} = Ideal.span {g}) ∧
    ¬ Y ∣ X*(1-X) ∧
    (¬ ∃ c d : R, X+d = 1 ∧ X*d = Y*c) ∧
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) R,
      M 0 0 = X ∧ M 0 1 = Y ∧ M^2 = M ∧ M.trace = 1 := by
  have px : Prime X := MvPolynomial.prime_X
  have cop : IsRelPrime X Y := by
    intro g hg hy
    by_contra hn
    obtain ⟨t,ht⟩ := hg
    have hu := (px.irreducible.isUnit_or_isUnit ht).resolve_left hn
    have hxy : X ∣ Y := (show X ∣ g by rw [ht]; exact (associated_mul_unit_right g t hu).symm.dvd).trans hy
    exact (by decide : (0 : Fin 2) ≠ 1) (MvPolynomial.X_dvd_X.mp hxy)
  have np : ¬ ∃ g : R, Ideal.span {X,Y} = Ideal.span {g} := by
    rintro ⟨g,e⟩
    have hu := cop (Ideal.mem_span_singleton.mp (e ▸
      (show X ∈ Ideal.span {X,Y} from Ideal.subset_span (by simp)) : X ∈ Ideal.span {g}))
      (Ideal.mem_span_singleton.mp (e ▸
      (show Y ∈ Ideal.span {X,Y} from Ideal.subset_span (by simp)) : Y ∈ Ideal.span {g}))
    have one : (1:R) ∈ Ideal.span {X,Y} := by rw [e,Ideal.mem_span_singleton]; exact hu.dvd
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp one
    have eq := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h
    simp [X,Y] at eq
  have tr := fun c d => fun h k => untwists X Y c d h k (fun z => px.ne_zero z.1)
  have no : ¬ ∃ c d : R, X+d = 1 ∧ X*d = Y*c := by
    rintro ⟨c,d,h,k⟩
    exact np (tr c d h k)
  refine ⟨inferInstance,cop,np,tr,?_,no,?_⟩
  · rintro ⟨q,h⟩
    have eq := congrArg (MvPolynomial.eval (![2,0] : Fin 2 → ℚ)) h
    norm_num [X,Y] at eq
  · rintro ⟨M,hx,hy,hm,ht⟩
    have first := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) hm
    simp only [sq,Matrix.mul_apply,Fin.sum_univ_two,hx,hy] at first
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,hx] at ht
    exact no ⟨M 1 0,M 1 1,ht,by linear_combination X * ht - first⟩

end
end Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll2.NoMatrix
