import Arche.Lessons.RiemannSurfaces.AlgebraicTrace
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Shared
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Degree
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Trace
noncomputable section
open Filter Polynomial Arche.Lessons.RiemannSurfaces
open Arche.Lessons.RiemannSurfaces.Shared Functions AlgebraicTrace
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X] [Infinite X]
  {f : X → OnePoint ℂ} {d : ℕ}
  (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hd : IsDegree f d)

include hd in
lemma finiteMap : Tendsto (toC ∘ f) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro z
  apply Set.Finite.subset ((hd (z : OnePoint ℂ)).1.union (hd OnePoint.infty).1)
  intro x hx
  change toC (f x) = z at hx
  by_cases e : f x = OnePoint.infty
  · exact Or.inr e
  · exact Or.inl (show f x = (z : OnePoint ℂ) by rw [← hx, coe_toC e])

lemma rationalValue {g : OnePoint ℂ → ℂ} (hg : Mero g) :
    ∃ r : RatFunc ℂ, ∀ᶠ z : ℂ in cofinite, Degree.value r z = g z := by
  obtain ⟨P,Q,hQ,h⟩ := rational hg
  let r := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  refine ⟨r, ?_⟩
  have eq : r.num * Q = P * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl
  filter_upwards [eventually_cofinite.mpr h, r.denom.roots.toFinset.eventually_cofinite_notMem] with z hz hne
  have nz : r.denom.eval z ≠ 0 := fun e => hne (Multiset.mem_toFinset.mpr
    ((mem_roots (RatFunc.denom_ne_zero r)).mpr e))
  have a := congrArg (eval z) eq
  rw [eval_mul,eval_mul,← hz.2] at a
  change r.num.eval z / r.denom.eval z = g z
  exact (div_eq_iff nz).mpr (mul_right_cancel₀ hz.1 (by rw [a]; ring))

def poly (f : X → OnePoint ℂ) (g : X → ℂ) (y : OnePoint ℂ) :=
  ∏ᶠ x ∈ f ⁻¹' {y}, (Polynomial.X - C (g x))

include hf hn hd in
lemma regular (g : X → ℂ) (hg : Mero g) :
    ∀ᶠ x in cofinite, (poly f g (f x)).Monic ∧ (poly f g (f x)).natDegree = d ∧
      (poly f g (f x)).eval (g x) = 0 ∧ (toC (f x) : OnePoint ℂ) = f x := by
  classical
  have t : Tendsto f cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton
    fun y => (hd y).1
  filter_upwards [t.eventually (((bad_finite hf hn hg).image f).eventually_cofinite_notMem),
    t.eventually (eventually_cofinite_ne OnePoint.infty)] with x hx hi
  obtain ⟨fin,deg⟩ := hd (f x)
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at deg
  have h : fin.toFinset.card = d := by
    have one : ∀ p ∈ fin.toFinset, ram f p = 1 := by
      intro p hp
      by_contra e
      exact hx ⟨p,fun a => e a.1,fin.mem_toFinset.mp hp⟩
    rw [← deg, Finset.sum_congr rfl one]
    simp
  rw [poly,finprod_mem_eq_finite_toFinset_prod _ fin]
  refine ⟨monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), ?_, ?_, coe_toC hi⟩
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [h]
  · rw [eval_prod]
    exact Finset.prod_eq_zero (fin.mem_toFinset.mpr (show x ∈ f ⁻¹' {f x} from rfl)) (by simp)

open Finset
include hf hn hd in
lemma equation (g : X → ℂ) (hg : Mero g) :
    ∃ p : (RatFunc ℂ)[X], p.Monic ∧ p.natDegree = d ∧
      ∀ᶠ x in cofinite, (Degree.specialise p (toC (f x))).eval (g x) = 0 := by
  have coeffs (i : ℕ) : ∃ r : RatFunc ℂ, ∀ᶠ z : ℂ in cofinite,
      Degree.value r z = (poly f g z).coeff i :=
    rationalValue (Symm.mero hf hn hg (symm_prod hf hn hd g i))
  choose c hc using coeffs
  let p : (RatFunc ℂ)[X] := Polynomial.X ^ d + ∑ i ∈ range d, C (c i) * Polynomial.X ^ i
  have pc (i : ℕ) : p.coeff i = (if i = d then 1 else 0) + (if i < d then c i else 0) := by
    simp [p,coeff_X_pow,eq_comm]
  have pd : p.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (le_natDegree_of_ne_zero (by simp [pc]))
    simp [pc,hi.ne',not_lt_of_ge hi.le]
  refine ⟨p,by rw [Monic,← coeff_natDegree,pd];simp [pc], pd, ?_⟩
  have ev : ∀ᶠ z : ℂ in cofinite, ∀ i ∈ range d, Degree.value (c i) z = (poly f g z).coeff i :=
    (eventually_all_finset _).mpr fun i _ => hc i
  filter_upwards [regular hf hn hd g hg,(finiteMap hd).eventually ev] with x hx he
  obtain ⟨m,n,e,eq⟩ := hx
  change ∀ i ∈ range d, Degree.value (c i) (toC (f x)) = (poly f g ↑(toC (f x))).coeff i at he
  rw [eq] at he
  suffices Degree.specialise p (toC (f x)) = poly f g (f x) by rw [this,e]
  ext i
  rw [Degree.specialise,coeff_map,Degree.coeffFunctions_coeff]
  change Degree.value (p.coeff i) _ = _
  rcases lt_trichotomy i d with h|rfl|h
  · simpa [pc,h,h.ne] using he i (mem_range.mpr h)
  · rw [pc,ite_eq_left rfl,ite_eq_right (lt_irrefl _),add_zero,← n,coeff_natDegree,m.leadingCoeff]
    exact RatFunc.eval_one _ _
  · rw [coeff_eq_zero_of_natDegree_lt (pd.trans_lt h),coeff_eq_zero_of_natDegree_lt (n.trans_lt h)]
    exact RatFunc.eval_zero _ _

include hf hn hd in
theorem annihilators :
    letI := (Shared.pull (toC ∘ f) (mero_toC hf) (finiteMap hd)).toAlgebra
    ∀ x : Shared.M X, ∃ p : (RatFunc ℂ)[X], p.Monic ∧ p.natDegree = d ∧ aeval x p = 0 := by
  let := (Shared.pull (toC ∘ f) (mero_toC hf) (finiteMap hd)).toAlgebra
  rintro ⟨_,g,hg,rfl⟩
  obtain ⟨p,hm,pd,ev⟩ := equation hf hn hd g hg
  refine ⟨p,hm,pd,?_⟩
  let φ := (Shared.functions X).subtype
  let ψ : (X → ℂ) →+* Shared.Ambient X := Germ.coeRingHom _
  let τ : (ℂ → ℂ) →+* (X → ℂ) := ⟨⟨⟨fun a x => a (toC (f x)), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  have eq : ((Degree.coeffFunctions p).map τ).map ψ =
      p.map (φ.comp (algebraMap (RatFunc ℂ) (Shared.M X))) := by
    ext i
    rw [coeff_map,coeff_map,Degree.coeffFunctions_coeff,coeff_map]
    rfl
  apply Subtype.ext
  change φ (aeval (Shared.mk g hg) p) = 0
  rw [aeval_def,hom_eval₂,eval₂_eq_eval_map,← eq]
  change _root_.Polynomial.eval (ψ g) _ = 0
  rw [eval_map,eval₂_at_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [ev] with x hx
  let π : (X → ℂ) →+* ℂ := Pi.evalRingHom _ x
  change π (((Degree.coeffFunctions p).map τ).eval g) = 0
  rw [← eval₂_at_apply,eval₂_eq_eval_map,Polynomial.map_map]
  exact hx
end
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Trace
