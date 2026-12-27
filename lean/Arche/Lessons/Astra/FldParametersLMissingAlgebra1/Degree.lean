import Mathlib

namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Degree
open Polynomial IntermediateField Module Filter
open scoped IntermediateField Topology

/-- Algebraic half of step 3. The extension itself need not be known finite.
Choose a finite subextension of maximal degree. Each further adjunction
stays finite and the primitive element bound forbids any increase. -/
theorem upper {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] {d : ℕ}
    (h : ∀ x : L, ∃ p : K[X], p.Monic ∧ p.natDegree = d ∧ aeval x p = 0) :
    FiniteDimensional K L ∧ finrank K L ≤ d := by
  classical
  have lin (x : L) : IsIntegral K x ∧ (minpoly K x).natDegree ≤ d := by
    obtain ⟨p,hm,hd,hx⟩ := h x
    exact ⟨⟨p,hm,hx⟩,(natDegree_le_natDegree (minpoly.min K x hm hx)).trans_eq hd⟩
  have bound (E : IntermediateField K L) [FiniteDimensional K E] : finrank K E ≤ d := by
    obtain ⟨x,hx⟩ := Field.exists_primitive_element K E
    have b := (lin (E.val x)).2
    rwa [minpoly.algHom_eq E.val E.val.injective,
      (Field.primitive_element_iff_minpoly_natDegree_eq K x).mp hx] at b
  let P := fun k => ∃ E : IntermediateField K L, FiniteDimensional K E ∧ finrank K E = k
  have start : P (finrank K (⊥ : IntermediateField K L)) := ⟨⊥,inferInstance,rfl⟩
  obtain ⟨E,hE,e⟩ := Nat.findGreatest_spec (bound ⊥) start
  have top : E = ⊤ := by
    apply top_unique
    intro x _
    have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional (lin x).1
    let T := E ⊔ K⟮x⟯
    have hT : FiniteDimensional K T := finiteDimensional_sup E K⟮x⟯
    have l : finrank K T ≤ finrank K E := by
      rw [e]
      exact le_of_not_gt fun hl => Nat.findGreatest_is_greatest hl (bound T) ⟨T,hT,rfl⟩
    have t : E = T := eq_of_le_of_finrank_le le_sup_left l
    exact t.symm ▸ (show x ∈ T from (adjoin_simple_le_iff.mp le_sup_right))
  subst E
  let e' := (topEquiv (F := K) (E := L)).toLinearEquiv
  exact ⟨Module.Finite.of_surjective e'.toLinearMap e'.surjective,
    e'.finrank_eq.symm.le.trans (bound ⊤)⟩

noncomputable section

abbrev R := RatFunc ℂ
abbrev atPoint (s : ℂ) := Germ (𝓝[≠] s) ℂ
def value (r : R) (s : ℂ) := RatFunc.eval (RingHom.id ℂ) s r

/-- Evaluate each coefficient separately. Point evaluation of rational
functions is not a homomorphism on the field. -/
def coeffFunctions (p : R[X]) : (ℂ → ℂ)[X] :=
  ∑ i ∈ p.support, C (value (p.coeff i)) * X ^ i

lemma coeffFunctions_coeff (p : R[X]) (j : ℕ) :
    (coeffFunctions p).coeff j = value (p.coeff j) := by
  simp only [coeffFunctions, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : j ∈ p.support
  · simp [h]
  · have t := notMem_support_iff.mp h
    simp [h,t]
    funext y
    exact (RatFunc.eval_zero _ _).symm

def specialise (p : R[X]) (s : ℂ) : ℂ[X] :=
  (coeffFunctions p).map (Pi.evalRingHom _ s)

lemma specialised_monic {p : R[X]} (m : p.Monic) (s : ℂ) :
    (specialise p s).Monic ∧ (specialise p s).natDegree = p.natDegree := by
  have eq (j : ℕ) : (specialise p s).coeff j = value (p.coeff j) s := by
    rw [specialise, coeff_map, coeffFunctions_coeff]; rfl
  have c : (specialise p s).coeff p.natDegree = 1 := by
    rw [eq, coeff_natDegree,m.leadingCoeff]; exact RatFunc.eval_one _ _
  have d : (specialise p s).natDegree = p.natDegree := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
      (le_natDegree_of_ne_zero (by rw [c]; exact one_ne_zero))
    rw [eq,coeff_eq_zero_of_natDegree_lt hj]; exact RatFunc.eval_zero _ _
  exact ⟨by rw [Monic, ← coeff_natDegree,d,c], d⟩

variable {L : Type*} [Field L] [Algebra R L] {d : ℕ} {s : ℂ} {g : L}

/-- A local inverse branch gives a field evaluation in punctured germs.
This only asserts compatibility on *base* rational functions, not the
vanishing of a specialized minimal polynomial. -/
structure Branch (L : Type*) [Field L] [Algebra R L] (s : ℂ) where
  germ : L →+* atPoint s
  base : ∀ r : R, germ (algebraMap R L r) = Germ.ofFun (value r)

lemma nearby_root (b : Branch L s) {v : ℂ → ℂ} (hv : b.germ g = Germ.ofFun v)
    {p : R[X]} (hp : aeval g p = 0) :
    ∀ᶠ y in 𝓝[≠] s, (specialise p y).IsRoot (v y) := by
  let φ : (ℂ → ℂ) →+* atPoint s := Germ.coeRingHom _
  have eq : (coeffFunctions p).map φ = p.map (b.germ.comp (algebraMap R L)) := by
    ext i
    rw [coeff_map, coeffFunctions_coeff, coeff_map, RingHom.comp_apply, b.base]
    rfl
  have van : φ ((coeffFunctions p).eval v) = 0 := by
    rw [← eval₂_at_apply, eval₂_eq_eval_map, eq, show φ v = b.germ g from hv.symm,
      eval_map, ← hom_eval₂, ← aeval_def, hp, map_zero]
  have t : (coeffFunctions p).eval v =ᶠ[𝓝[≠] s] (fun _ => (0:ℂ)) := Germ.coe_eq.mp van
  filter_upwards [t] with y hy
  let ev : (ℂ → ℂ) →+* ℂ := Pi.evalRingHom _ y
  change ((coeffFunctions p).map ev).eval (ev v) = 0
  rw [eval_map, eval₂_at_apply]
  exact hy

lemma regular_nearby (p : R[X]) (s : ℂ) :
    ∀ᶠ y in 𝓝[≠] s, ∀ i ∈ p.support, ¬ (p.coeff i).denom.IsRoot y := by
  refine (eventually_all_finset p.support).mpr ?_
  intro i _
  apply (nhdsNE_le_cofinite s)
  change {y | ¬ ¬ (p.coeff i).denom.IsRoot y}.Finite
  simpa using finite_setOfPred_isRoot (RatFunc.denom_ne_zero (p.coeff i))

lemma separation {v : Fin d → ℂ → ℂ} (h : ∀ i, ContinuousAt (v i) s)
    (inj : Function.Injective fun i => v i s) :
    ∀ᶠ y in 𝓝[≠] s, Function.Injective fun i => v i y := by
  have e : ∀ᶠ y in 𝓝 s, ∀ i j, i ≠ j → v i y ≠ v j y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    filter_upwards [((h i).sub (h j)).eventually_ne (sub_ne_zero.mpr (inj.ne hij))]
      with y hy
    exact fun _ => sub_ne_zero.mp hy
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with y hy
  exact fun i j eq => Classical.byContradiction fun ne => hy i j ne eq

theorem lower (b : Fin d → Branch L s) (v : Fin d → ℂ → ℂ)
    (hv : ∀ i, (b i).germ g = Germ.ofFun (v i))
    (h : ∀ i, ContinuousAt (v i) s) (inj : Function.Injective fun i => v i s)
    (hg : IsIntegral R g) : d ≤ (minpoly R g).natDegree := by
  classical
  let p := minpoly R g
  have roots : ∀ᶠ y in 𝓝[≠] s, ∀ i, (specialise p y).IsRoot (v i y) :=
    eventually_all.mpr fun i => nearby_root (b i) (hv i) (minpoly.aeval _ _)
  obtain ⟨y, ⟨distinct, r⟩, _regular⟩ :=
    (((separation h inj).and roots).and (regular_nearby p s)).exists
  obtain ⟨m,eq⟩ := specialised_monic (minpoly.monic hg) y
  have size : (Finset.univ (α := Fin d)).card ≤ (specialise p y).roots.toFinset.card :=
    Finset.card_le_card_of_injOn (s := Finset.univ (α := Fin d)) (fun i => v i y)
      (fun i _ => Multiset.mem_toFinset.mpr ((mem_roots m.ne_zero).mpr (r i))) distinct.injOn
  rw [Finset.card_univ,Fintype.card_fin] at size
  exact size.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq eq))

/-- Degree comparison for a field over ℂ(t), with the annihilators from
step 1 and the separating function and its branch values from step 2. -/
theorem degree (ann : ∀ x : L, ∃ p : R[X], p.Monic ∧ p.natDegree = d ∧ aeval x p = 0)
    (b : Fin d → Branch L s) (v : Fin d → ℂ → ℂ)
    (hv : ∀ i, (b i).germ g = Germ.ofFun (v i))
    (h : ∀ i, ContinuousAt (v i) s) (inj : Function.Injective fun i => v i s) :
    FiniteDimensional R L ∧ finrank R L = d ∧ (minpoly R g).natDegree = d ∧ R⟮g⟯ = ⊤ := by
  obtain ⟨fin,le⟩ := upper ann
  obtain ⟨p,hm,_,hp⟩ := ann g
  have low := lower b v hv h inj ⟨p,hm,hp⟩
  have high := minpoly.natDegree_le (A := R) g
  refine ⟨fin,by omega,by omega,(Field.primitive_element_iff_minpoly_natDegree_eq R g).mpr ?_⟩
  omega

end
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Degree
