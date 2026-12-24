import Arche.Lessons.Rings.SplitTower

set_option autoImplicit false
namespace Arche.RootCopy
open Polynomial
noncomputable section
open scoped Classical

theorem gaussian (z : ℂ) :
    z ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) ↔
      ∃ a b : ℚ, z = (a : ℂ) + b*Complex.I := by
  constructor
  · intro h
    induction h using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨0,1,by simp⟩
    | algebraMap a => exact ⟨a,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a+c,b+d,by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      refine ⟨a*c-b*d,a*d+b*c,?_⟩
      apply Complex.ext <;> simp
    | inv x _ hx =>
      obtain ⟨a,b,rfl⟩ := hx
      refine ⟨a/(a*a+b*b),-b/(a*a+b*b),?_⟩
      apply Complex.ext <;>
        simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Complex.ratCast_re,Complex.ratCast_im,Complex.I_re,Complex.I_im,
          Complex.inv_re,Complex.inv_im,Complex.normSq_apply] <;> simp
  · rintro ⟨a,b,rfl⟩
    exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem
      (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp)))

theorem complexSplit (p : ℝ[X]) (hp : 1 < p.natDegree) :
    (p.map Complex.ofRealHom).Splits ∧ ¬ Irreducible (p.map Complex.ofRealHom) := by
  have s := IsAlgClosed.splits (p.map Complex.ofRealHom)
  have d := natDegree_map (p := p) Complex.ofRealHom
  have nz : p.map Complex.ofRealHom ≠ 0 := by intro h; rw [h,natDegree_zero] at d; omega
  obtain ⟨a,ha⟩ := s.exists_eval_eq_zero (by rw [degree_eq_natDegree nz,d]; exact_mod_cast (by omega : p.natDegree ≠ 0))
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (p.map Complex.ofRealHom) a from ha)
  have nq := right_ne_zero_of_mul (hq ▸ nz)
  rw [hq,natDegree_mul (X_sub_C_ne_zero a) nq,natDegree_X_sub_C] at d
  refine ⟨s,fun h => ?_⟩
  exact (h.isUnit_or_isUnit hq).elim
    (not_isUnit_of_natDegree_pos _ (by simp)) (not_isUnit_of_natDegree_pos _ (by omega))

private theorem quadratic (p : ℝ[X]) (d : p.natDegree = 2) (pos : ∀ t, 0 < p.eval t) :
    Irreducible p := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  by_contra hn
  obtain ⟨t,ht⟩ := Multiset.exists_mem_of_ne_zero hn
  have nz : p ≠ 0 := by intro h; simp [h] at d
  exact (pos t).ne' ((mem_roots nz).mp ht)

def first : ℝ[X] := C 2*X^2+1
def second : ℝ[X] := first + C 2*X
def circle : ℝ[X] := X^2+1

theorem separate :
    Irreducible first ∧ Irreducible second ∧ ¬ Associated first second ∧
    ¬ Shared first second ∧
    ∀ z : ℂ, ¬ ((first.map Complex.ofRealHom).eval z = 0 ∧
      (second.map Complex.ofRealHom).eval z = 0) := by
  have d : first.natDegree = 2 := by unfold first; compute_degree!
  have a : Irreducible first := by
    apply quadratic _ d
    intro t
    simp [first]
    nlinarith [sq_nonneg t]
  have b : Irreducible second := by
    apply quadratic _ (by unfold second first; compute_degree!)
    intro t
    simp [second,first]
    nlinarith [sq_nonneg (t+1/2)]
  have na : ¬ Associated first second := by
    intro h
    have low : first ∣ C (2 : ℝ)*X :=
      (dvd_add_right (dvd_refl first)).mp h.dvd
    have bad := natDegree_le_of_dvd low (by simp)
    norm_num [d] at bad
  have t := (irreducibleTest a).2.2 b na
  exact ⟨a,b,na,t.2,exclude t.1 Complex.ofRealHom⟩

private theorem circleIrred : Irreducible circle := by
  apply quadratic _ (by simp [circle])
  intro t
  simp [circle]
  nlinarith [sq_nonneg t]

theorem distinct :
    let q : ℝ[X] := C 2*X^2+C 2
    circle ≠ q ∧ Irreducible circle ∧ Irreducible q ∧ Associated circle q ∧
    (circle.map Complex.ofRealHom).eval Complex.I = 0 ∧
    (q.map Complex.ofRealHom).eval Complex.I = 0 := by
  intro q
  have e : q = C 2 * circle := by unfold circle q; ring
  have ass : Associated circle q := by
    rw [e]
    exact associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map C)
  refine ⟨?_,circleIrred,ass.irreducible_iff.mp circleIrred,ass,?_,?_⟩
  · intro h
    have bad := congrArg (fun p : ℝ[X] => p.eval 0) h
    norm_num [circle,q] at bad
  · simp [circle,Complex.I_sq]
  · norm_num [q,Complex.I_sq]

theorem circleExample :
    letI : Fact (Irreducible circle) := ⟨circleIrred⟩
    let a := AdjoinRoot.root circle
    Irreducible circle ∧ a^2 = -1 ∧ (1+a)*((1-a)/2) = 1 ∧
    circle.map (AdjoinRoot.of circle) = (X-C a)*(X+C a) := by
  let : Fact (Irreducible circle) := ⟨circleIrred⟩
  let a := AdjoinRoot.root circle
  have e := (quotient circle circleIrred).2.2.2.2
  have m : circle.map (AdjoinRoot.of circle) = X^2+1 := by
    unfold circle
    simp
  rw [m] at e
  have sq : a^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [a] using e)
  have two : (2 : AdjoinRoot circle) ≠ 0 := by
    have nz := (AdjoinRoot.of circle).injective.ne (by norm_num : (2:ℝ) ≠ 0)
    simpa only [map_ofNat,map_zero] using nz
  refine ⟨circleIrred,sq,?_,?_⟩
  · rw [← mul_div_assoc,← sq_sub_sq,one_pow,sq]
    convert div_self two using 2
    ring
  · rw [m,mul_comm,← sq_sub_sq,← map_pow,sq,map_neg,map_one,sub_neg_eq_add]

end
end Arche.RootCopy
