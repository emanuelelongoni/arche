import Arche.Lessons.Next.N1Circle.Ideals

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.Products
open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Ideals

def single (J : Ideal Trig) := ∃ f : Trig, J = Ideal.span {f}

def atAngle (t : ℝ) : Ideal Trig := I {Complex.exp (t * Complex.I)}

lemma general {J K : Ideal Trig} (j : J ≠ ⊥) (k : K ≠ ⊥)
    (hj : ¬ single J) (hk : ¬ single K) :
    single (J*K) ∧ ¬ single (J^3) ∧ single (J^2) ∧ ¬ single (J+J) ∧
    ∃ D E, Symm D ∧ Symm E ∧ J = I D ∧ K = I E ∧
      Odd (circ D).card ∧ Odd (circ E).card ∧
      J*K = I (D+E) ∧ J+K = I (D ∩ E) ∧
      (single (J+K) ↔ Even (circ (D ∩ E)).card) := by
  obtain ⟨D,d,rfl⟩ := exists_I j
  obtain ⟨E,e,rfl⟩ := exists_I k
  have a : ¬ Even (circ D).card := mt (principal_iff d).mpr hj
  have b : ¬ Even (circ E).card := mt (principal_iff e).mpr hk
  unfold single
  refine ⟨?_,?_,?_,?_,D,E,d,e,rfl,rfl,Nat.not_even_iff_odd.mp a,Nat.not_even_iff_odd.mp b,
    I_mul d e,?_,?_⟩
  · rw [I_mul d e,principal_iff (d.add e),circ_add,Multiset.card_add,Nat.even_add]
    simp [a,b]
  · rw [pow_succ,pow_two,I_mul d d,I_mul (d.add d) d,principal_iff ((d.add d).add d)]
    simp only [circ_add,Multiset.card_add,Nat.even_add]
    tauto
  · rw [pow_two,I_mul d d,principal_iff (d.add d),circ_add,Multiset.card_add]
    exact ⟨_,rfl⟩
  · rw [Ideal.add_eq_sup,sup_idem]
    exact hj
  · rw [Ideal.add_eq_sup,I_sup d e]
  · rw [Ideal.add_eq_sup,I_sup d e,principal_iff (d.inter e)]

lemma onePoint {u : ℂ} (hu : ‖u‖ = 1) : I {u} ≠ ⊥ ∧ ¬ single (I {u}) := by
  have h : Symm {u} := Symm.of_circle (by simpa using hu)
  refine ⟨I_ne_bot h,?_⟩
  unfold single
  rw [principal_iff h]
  simp [circ,Multiset.filter_singleton,hu]

theorem examples :
    let J := atAngle 0
    let K := atAngle Real.pi
    J ≠ ⊥ ∧ K ≠ ⊥ ∧ ¬ single J ∧ ¬ single K ∧
      J+K = ⊤ ∧ J+K = Ideal.span {(1 : Trig)} ∧ ¬ J ≤ K ∧ ¬ K ≤ J := by
  intro J K
  have A : J = I {1} := by simp [J,atAngle]
  have B : K = I {-1} := by simp [K,atAngle,Complex.exp_pi_mul_I]
  obtain ⟨j,hj⟩ := onePoint (u := 1) (by simp)
  obtain ⟨k,hk⟩ := onePoint (u := -1) (by simp)
  rw [A,B]
  have S : I {1} ⊔ I {-1} = ⊤ := by
    have d : Symm {1} := Symm.of_circle (by simp)
    have e : Symm {-1} := Symm.of_circle (by simp)
    have E : ({1} : Multiset ℂ) ∩ {-1} = 0 := by
      rw [Multiset.inter_eq_zero_iff_disjoint]
      norm_num
    rw [I_sup d e,E,I_zero]
  rw [Ideal.add_eq_sup,S]
  refine ⟨j,k,hj,hk,rfl,Ideal.span_singleton_one.symm,?_,?_⟩
  · intro l
    rw [sup_eq_right.mpr l] at S
    exact hk ⟨1,S.trans Ideal.span_singleton_one.symm⟩
  · intro l
    rw [sup_eq_left.mpr l] at S
    exact hj ⟨1,S.trans Ideal.span_singleton_one.symm⟩

theorem products :
    (∀ J K : Ideal Trig, J ≠ ⊥ → K ≠ ⊥ → ¬ single J → ¬ single K →
      single (J*K) ∧ ¬ single (J^3) ∧ single (J^2) ∧ ¬ single (J+J) ∧
      ∃ D E, Symm D ∧ Symm E ∧ J = I D ∧ K = I E ∧
        Odd (circ D).card ∧ Odd (circ E).card ∧
        J*K = I (D+E) ∧ J+K = I (D ∩ E) ∧
        (single (J+K) ↔ Even (circ (D ∩ E)).card)) ∧
    (let J := atAngle 0
     let K := atAngle Real.pi
     J ≠ ⊥ ∧ K ≠ ⊥ ∧ ¬ single J ∧ ¬ single K ∧
       J+K = ⊤ ∧ J+K = Ideal.span {(1 : Trig)} ∧ ¬ J ≤ K ∧ ¬ K ≤ J) :=
  ⟨fun _ _ => general,examples⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.Products
