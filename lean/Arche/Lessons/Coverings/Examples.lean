import Mathlib

namespace Arche.Lessons.Coverings.Examples
open Set Filter Topology
open scoped unitInterval
noncomputable section

-- Local copy of the cited sphere result from Arche/Lessons/Loops/Sphere.lean
-- so this certificate can be checked without importing any other lesson.
namespace Sphere
open scoped unitInterval
open Metric Set NormedSpace Module
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := sphere (0:E n) 1
variable {n : ℕ}
lemma unit (x : S n) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

lemma omitPoint (q : S n) {x y : S n} (a b : Path x y)
    (ha : ∀ s, a s ≠ q) (hb : ∀ s, b s ≠ q) : a.Homotopic b := by
  let f := stereographic (unit q)
  have src (p : S n) (h : p ≠ q) : p ∈ f.source := by
    rw [show f = _ from rfl, stereographic_source]
    exact h
  have ca := f.continuousOn.comp_continuous a.continuous (fun s => src _ (ha s))
  have cb := f.continuousOn.comp_continuous b.continuous (fun s => src _ (hb s))
  have ci : Continuous f.symm := continuousOn_univ.mp (by
    simpa [f, stereographic_target] using f.continuousOn_symm)
  have inv (s) := f.left_inv (src _ (ha s))
  have ix : f.symm (f x) = x := by simpa using inv 0
  have iy : f.symm (f y) = y := by simpa using inv 1
  exact ⟨{
    toFun := fun p => f.symm ((1-p.1.val) • f (a p.2) + p.1.val • f (b p.2))
    continuous_toFun := ci.comp (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (ca.comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).smul (cb.comp continuous_snd)))
    map_zero_left := by intro s; simpa using inv s
    map_one_left := by intro s; simpa using f.left_inv (src _ (hb s))
    prop' := by
      intro t s hs
      rcases hs with rfl | hs
      · simp [← add_smul,ix]
      obtain rfl : s = 1 := hs
      simp [← add_smul,iy] }⟩

def curve (n : ℕ) (t : ℝ) : E n := WithLp.toLp 2 (fun i : Fin n => t ^ i.val)

lemma finitePlane (hn : 3 ≤ n) (x y : E n) :
    {t | curve n t ∈ Submodule.span ℝ ({x,y} : Set (E n))}.Finite := by
  classical
  let P := Submodule.span ℝ ({x,y} : Set (E n))
  have dim : finrank ℝ P ≤ 2 := by
    apply (finrank_span_le_ncard _ (by simp : ({x,y} : Set (E n)).Finite)).trans
    simpa using ncard_insert_le x {y}
  by_contra h
  let g := Set.Infinite.natEmbedding _ h
  let v (i : Fin n) : ℝ := (g i.val).val
  have inj : Function.Injective v := fun i j he => Fin.ext (g.injective (Subtype.ext he))
  let u (i : Fin n) : P := ⟨curve n (v i), (g i.val).property⟩
  let L : P →ₗ[ℝ] (Fin n → ℝ) := (WithLp.linearEquiv 2 ℝ _).toLinearMap.comp P.subtype
  have li : LinearIndependent ℝ (L ∘ u) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  have b := (LinearIndependent.of_comp L li).fintype_card_le_finrank
  rw [Fintype.card_fin] at b
  omega

def avoids (a : I → S n) := ∃ B : Set ℝ, B.Finite ∧
  ∀ t, t ∉ B → ∀ s, normalize (curve n t) ≠ (a s).val

lemma arc (hn : 3 ≤ n) {x y : S n} (a : Path x y) (ha : ∀ s, dist (a s) x < 1) :
    ∃ b : Path x y, a.Homotopic b ∧ avoids b := by
  let q : S n := ⟨-x.val, by simp⟩
  have far : dist q x = 2 := by
    change dist (-x.val) x.val = 2
    rw [dist_eq_norm,neg_sub_left, norm_neg, ← two_smul ℝ, norm_smul,unit]
    norm_num
  have miss (s) : a s ≠ q := by intro h; have := ha s; rw [h,far] at this; norm_num at this
  let l (s : I) := x.val + s.val • (y.val - x.val)
  have near (s) : ‖l s - x.val‖ < 1 := by
    have d := ha 1
    rw [a.target] at d
    change dist y.val x.val < 1 at d
    rw [dist_eq_norm] at d
    simp only [l,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.property.2) d
  have nz (s) : l s ≠ 0 := by intro h; have := near s; simp [h] at this
  let b : Path x y := {
    toFun := fun s => ⟨normalize (l s), by simp [norm_normalize (nz s)]⟩
    continuous_toFun := by unfold NormedSpace.normalize l; fun_prop (disch := exact fun s => norm_ne_zero_iff.mpr (nz s))
    source' := Subtype.ext (by simp [l,normalize_eq_self_of_norm_eq_one (unit x)])
    target' := Subtype.ext (by simp [l,normalize_eq_self_of_norm_eq_one (unit y)]) }
  have mb (s) : b s ≠ q := by
    intro he
    have e : normalize (l s) = -x.val := congrArg Subtype.val he
    have r := norm_smul_normalize (l s)
    rw [e,smul_neg] at r
    have h := near s
    rw [← r,neg_sub_left,norm_neg,add_comm x.val,show ‖l s‖ • x.val + x.val = (‖l s‖+1) • x.val by rw [add_smul,one_smul], norm_smul,unit,Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h
    linarith [norm_nonneg (l s)]
  refine ⟨b,omitPoint q a b miss mb,_,finitePlane hn x.val y.val,?_⟩
  intro t ht s he
  apply ht
  let P := Submodule.span ℝ ({x.val,y.val} : Set (E n))
  have hx : x.val ∈ P := Submodule.subset_span (by simp)
  have hy : y.val ∈ P := Submodule.subset_span (by simp)
  change curve n t ∈ P
  rw [← norm_smul_normalize (curve n t),he]
  exact P.smul_mem _ (P.smul_mem _ (P.add_mem hx (P.smul_mem _ (P.sub_mem hy hx))))

lemma polygon (hn : 3 ≤ n) {x : S n} (a : Path x x) :
    ∃ b : Path x x, a.Homotopic b ∧ avoids b := by
  let U (s : I) := a ⁻¹' ball (a s) (1/2)
  obtain ⟨t,t0,mono,⟨N,hN⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := U)
      (fun _ => isOpen_ball.preimage a.continuous)
      (fun s _ => mem_iUnion.mpr ⟨s,show dist (a s) (a s) < (1:ℝ)/2 by simp⟩)
  have short (k : ℕ) : ∀ s, dist (a.subpath (t k) (t (k+1)) s) (a (t k)) < 1 := by
    intro s
    obtain ⟨i,hi⟩ := small k
    have le := mono (Nat.le_succ k)
    have h : a.subpath (t k) (t (k+1)) s ∈ a '' Icc (t k) (t (k+1)) := by
      rw [← a.range_subpath_of_le _ _ le]
      exact mem_range_self s
    obtain ⟨u,hu,he⟩ := h
    rw [← he]
    have f : dist (a u) (a i) < 1/2 := hi hu
    have g : dist (a (t k)) (a i) < 1/2 := hi (left_mem_Icc.mpr le)
    linarith [dist_triangle_right (a u) (a (t k)) (a i)]
  have build (k : ℕ) : ∃ b : Path (a (t 0)) (a (t k)),
      (a.subpath (t 0) (t k)).Homotopic b ∧ avoids b := by
    induction k with
    | zero =>
      apply arc hn
      simp
    | succ k ih =>
      obtain ⟨b,hb,B,fB,hB⟩ := ih
      obtain ⟨c,hc,C,fC,hC⟩ := arc hn _ (short k)
      refine ⟨b.trans c,(Path.Homotopic.subpath_trans_subpath a _ (t k) _).symm.trans
        (hb.hcomp hc), B ∪ C, fB.union fC, ?_⟩
      intro r hr s
      rw [Path.trans_apply]
      split
      · exact hB r (fun h => hr (.inl h)) _
      · exact hC r (fun h => hr (.inr h)) _
  have final := build N
  rw [t0,hN N le_rfl,Path.subpath_zero_one] at final
  obtain ⟨b,hb,h⟩ := final
  exact ⟨b.cast a.source.symm a.target.symm,hb.pathCast a.source.symm a.target.symm,h⟩

/-- top.loops.sphere.proof, with n the ambient dimension. -/
theorem sphereSimply (hn : 3 ≤ n) : SimplyConnectedSpace (S n) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  have rank : 1 < Module.rank ℝ (E n) := by
    rw [← finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere rank _ zero_le_one),?_⟩
  intro x a
  obtain ⟨b,hb,B,fB,hB⟩ := polygon hn a
  obtain ⟨t,ht⟩ := fB.exists_notMem
  have nz : curve n t ≠ 0 := by
    intro he
    have e := congrArg (fun z : E n => z ⟨0,by omega⟩) he
    simp [curve] at e
  let q : S n := ⟨normalize (curve n t), by simp [norm_normalize nz]⟩
  have miss (s) : b s ≠ q := fun he => hB t ht s (congrArg Subtype.val he.symm)
  exact hb.trans (omitPoint q b _ miss (fun _ => by simpa using miss 0))

end Sphere
open Sphere
-- The orbit quotient identifies precisely antipodal points.
instance signs (n : ℕ) : MulAction ℤˣ (S n) where
  smul u x := if u = 1 then x else -x
  one_smul x := by change (if (1:ℤˣ) = 1 then x else -x) = x; simp
  mul_smul u v x := by
    let act (a : ℤˣ) (z : S n) := if a = 1 then z else -z
    change act (u*v) x = act u (act v x)
    unfold act
    rcases Int.units_eq_one_or u with rfl|rfl <;>
      rcases Int.units_eq_one_or v with rfl|rfl <;> simp

lemma sign_apply {n} (u : ℤˣ) (x : S n) : u • x = if u = 1 then x else -x := rfl

instance signCont (n) : ContinuousConstSMul ℤˣ (S n) where
  continuous_const_smul u := by
    simp only [sign_apply]
    split <;> fun_prop

instance signFree (n) : IsCancelSMul ℤˣ (S n) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro u x h
  by_contra hu
  rw [sign_apply,ite_eq_right hu] at h
  exact ne_neg_of_mem_unit_sphere ℝ x h.symm

abbrev RP (n : ℕ) := Quotient (MulAction.orbitRel ℤˣ (S (n+1)))

open Metric
variable {n : ℕ}

def tor (x : Fin n → ℝ) : Fin n → AddCircle (1 : ℝ) := fun i => x i
local instance lattice : AddAction (Fin n → ℤ) (Fin n → ℝ) where
  vadd k x i := (k i : ℝ) + x i
  zero_vadd x := by funext i; change ((0 : ℤ) : ℝ) + x i = x i; simp
  add_vadd a b x := by
    funext i
    change ((a i + b i : ℤ) : ℝ) + x i = (a i : ℝ) + ((b i : ℝ) + x i)
    simp [add_assoc]

lemma torusCharts : IsAddQuotientCoveringMap (@tor n) (Fin n → ℤ) := by
  have c := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  have opn : IsOpenMap (@tor n) :=
    IsOpenMap.piMap (f := fun _ : Fin n => ((↑) : ℝ → AddCircle (1:ℝ)))
      (fun _ => c.isOpenQuotientMap.isOpenMap) (Filter.Eventually.of_forall fun _ => c.surjective)
  have sur : Function.Surjective (@tor n) := by
    intro y
    choose x hx using fun i => c.surjective (y i)
    exact ⟨x,funext hx⟩
  refine { toIsQuotientMap := opn.isQuotientMap (continuous_pi fun i =>
             c.continuous.comp (continuous_apply i)) sur
           continuous_const_vadd := fun k => continuous_pi fun i =>
             continuous_const.add (continuous_apply i)
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro x y
    have eq (i : Fin n) : tor x i = tor y i ↔ ∃ k : ℤ, (k : ℝ) + y i = x i := by
      rw [← sub_eq_zero]
      unfold tor
      rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
      simp [zsmul_eq_mul,eq_sub_iff_add_eq]
    constructor
    · intro h
      choose k hk using fun i => (eq i).mp (congrFun h i)
      exact ⟨k,funext hk⟩
    · rintro ⟨k,h⟩
      exact funext fun i => (eq i).mpr ⟨k i,congrFun h i⟩
  · intro x
    refine ⟨ball x (1/3),ball_mem_nhds _ (by norm_num),?_⟩
    rintro k ⟨_,⟨y,hy,rfl⟩,hz⟩
    funext i
    have h := (dist_le_pi_dist (k +ᵥ y) y i).trans (dist_triangle_right _ _ x)
    change dist ((k i : ℝ) + y i) (y i) ≤ _ at h
    rw [Real.dist_eq,add_sub_cancel_right] at h
    have small : |(k i : ℝ)| < 1 := by linarith [mem_ball.mp hy,mem_ball.mp hz]
    have : |k i| < 1 := by exact_mod_cast small
    change k i = 0
    have := abs_lt.mp this
    omega

/-- top.coverings.examples (1). Product of period-one circles, sup norm balls. -/
theorem torus (x : Fin n → ℝ) :
    IsCoveringMap (@tor n) ∧ Nonempty (FundamentalGroup _ (tor x) ≃*
      (Multiplicative (Fin n → ℤ))ᵐᵒᵖ) := by
  have c := torusCharts (n := n)
  have : ContractibleSpace (Fin n → ℝ) := inferInstance
  exact ⟨c.isCoveringMap,⟨c.fundamentalGroupEquiv ⟨x,rfl⟩⟩⟩

abbrev antipodal (n : ℕ) := Quotient.mk (MulAction.orbitRel ℤˣ (S (n+1)))

/-- top.coverings.examples (2). The antipodal covering and higher dimensional group. -/
theorem projective (y : RP n) :
    IsCoveringMap (antipodal n) ∧ Nat.card ((antipodal n) ⁻¹' {y}) = 2 ∧
    (2 ≤ n → Nat.card (FundamentalGroup (RP n) y) = 2) := by
  have c : IsQuotientCoveringMap (antipodal n) ℤˣ := by
    refine { toIsQuotientMap := isQuotientMap_quotient_mk'
             toContinuousConstSMul := signCont _
             apply_eq_iff_mem_orbit := Quotient.eq
             disjoint := ?_ }
    intro x
    obtain ⟨U,V,ou,ov,hx,hn,dis⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ x)
    refine ⟨U ∩ (fun z => -z) ⁻¹' V, (ou.inter (ov.preimage (by fun_prop))).mem_nhds
      ⟨hx,hn⟩,?_⟩
    rintro u ⟨_,⟨z,hz,rfl⟩,hu⟩
    by_contra ne
    exact disjoint_left.mp dis hu.1 (by change u • z ∈ V; rw [sign_apply,ite_eq_right ne]; exact hz.2)
  obtain ⟨x,rfl⟩ := c.surjective y
  have two : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨c.isCoveringMap,(Nat.card_congr (c.fiberEquivGroup ⟨x,rfl⟩)).trans two,?_⟩
  intro hn
  have := sphereSimply (n := n+1) (by omega)
  exact (Nat.card_congr (c.fundamentalGroupEquiv ⟨x,rfl⟩).toEquiv).trans
    ((Nat.card_congr MulOpposite.opEquiv.symm).trans two)

attribute [-instance] Units.mulAction' in
/-- top.coverings.examples (3). The power fibres are precisely root-of-unity orbits. -/
theorem powers (n : ℕ) [NeZero n] :
    IsQuotientCoveringMap (fun z : ℂˣ => z^n) (rootsOfUnity n ℂ) ∧
    IsCoveringMap (fun z : ℂˣ => z^n) ∧
    ∀ y : ℂˣ, Nat.card ((fun z : ℂˣ => z^n) ⁻¹' {y}) = n := by
  have sur : Function.Surjective (fun z : ℂ => z^n) :=
    fun z => ⟨_,Complex.cpow_nat_inv_pow z (NeZero.ne n)⟩
  have mq := ((isClosedMap_pow ℂ n).restrictPreimage {0}ᶜ).isQuotientMap
    (by fun_prop) (.restrictPreimage _ sur)
  have q : IsQuotientMap (fun z : ℂˣ => z^n) := by
    let e := unitsHomeomorphNeZero (G₀ := ℂ)
    convert! (e.symm.isQuotientMap.comp mq).comp (e.trans (.ofEqSubtypes _)).isQuotientMap
    · exact (e.left_inv _).symm
    · ext; simp [NeZero.ne]
  have c := q.isQuotientCoveringMap_of_subgroup (rootsOfUnity n ℂ)
    (Set.Finite.isDiscrete <| inferInstanceAs (Finite (rootsOfUnity n ℂ)))
    (by simp [mul_pow,mul_inv_eq_one,eq_comm])
  refine ⟨c,c.isCoveringMap,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := q.surjective y
  exact (Nat.card_congr (c.fiberEquivGroup ⟨x,rfl⟩)).trans (Complex.card_rootsOfUnity n)

/-- top.coverings.examples (3). Transport from the singleton zero fibre to one. -/
theorem branched (n : ℕ) (hn : 2 ≤ n) : ¬ IsCoveringMap (fun z : ℂ => z^n) := by
  intro c
  have : NeZero n := ⟨by omega⟩
  let f := fun z : ℂ => z^n
  have one : Subsingleton ↥(f ⁻¹' {0}) := by
    constructor
    intro x y
    exact Subtype.ext ((eq_zero_of_pow_eq_zero (show x.val^n = 0 from x.property)).trans
      (eq_zero_of_pow_eq_zero (show y.val^n = 0 from y.property)).symm)
  let γ := PathConnectedSpace.somePath (0:ℂ) 1
  have small : Subsingleton ↥(f ⁻¹' {1}) :=
    (c.monodromy_bijective (.mk γ)).surjective.subsingleton
  let embed : ↥(rootsOfUnity n ℂ) → ↥(f ⁻¹' {1}) := fun z =>
    ⟨z.val.val,by
      change z.val.val ^ n = 1
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp z.property]
      rfl⟩
  have inj : Function.Injective embed := fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))
  have := inj.subsingleton
  have bound : Nat.card (rootsOfUnity n ℂ) = 1 := Nat.card_unique
  rw [Complex.card_rootsOfUnity] at bound
  omega

-- In angular coordinates the antipodal quotient doubles the angle.
abbrev A := AddCircle (1 : ℝ)
def twice : C(A,A) := ⟨fun x => (2 : ℕ) • x,by fun_prop⟩

/-- top.coverings.examples (2), dimension one. In period-one coordinates the
double cover induces multiplication by two on winding numbers. -/
theorem doubleCircle (x : ℝ) :
    IsCoveringMap twice ∧ ∀ g : FundamentalGroup A (twice x),
    g ∈ (FundamentalGroup.map twice (x : A)).range ↔ 2 ∣ AddCircle.windingNumber g := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  refine ⟨(AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1:ℝ) 2).isCoveringMap,?_⟩
  let loop (k : ℤ) : FundamentalGroup A x := .of (.mk (AddCircle.zsmulLoop 1 x k))
  have image (k : ℤ) :
      AddCircle.windingNumber (FundamentalGroup.map twice (x : A) (loop k)) = 2*k := by
    let γ := (AddCircle.zsmulLoop 1 x k).map twice.continuous
    let F : C(I,ℝ) := ⟨fun t => (2:ℕ) • (k • (t.val * (1:ℝ)) + x),by fun_prop⟩
    have lifts : ((↑) : ℝ → A) ∘ F = γ := by
      funext t
      change (((2:ℕ) • (k • (t.val * (1:ℝ)) + x) : ℝ) : A) =
        (2:ℕ) • (k • ((t.val * (1:ℝ) : ℝ) : A) + (x : A))
      rw [AddCircle.coe_nsmul,AddCircle.coe_add,AddCircle.coe_zsmul]
    change AddCircle.windingNumber (.of (.mk γ)) = _
    apply Int.cast_injective (α := ℝ)
    rw [AddCircle.windingNumber_eq_div γ F lifts]
    simp [F,zsmul_eq_mul,nsmul_eq_mul]
  intro g
  constructor
  · rintro ⟨h,rfl⟩
    let k := AddCircle.windingNumber h
    have eq : loop k = h := (AddCircle.windingNumberIso _).injective
      (Multiplicative.toAdd.injective (AddCircle.windingNumber_zsmulLoop x k))
    exact ⟨k,by rw [← eq,image]⟩
  · rintro ⟨k,hk⟩
    exact ⟨loop k,(AddCircle.windingNumberIso _).injective
      (Multiplicative.toAdd.injective ((image k).trans hk.symm))⟩

/-- top.coverings.examples (2). The angle-doubling map presents the quotient by
antipodes in the complex unit circle model of the one-sphere. -/
theorem antipodalCircle :
    IsQuotientMap twice ∧
    ∀ x y : A, twice x = twice y ↔
      x = y ∨ AddCircle.toCircle x = -AddCircle.toCircle y := by
  have c := AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1:ℝ) 2
  refine ⟨c.toIsQuotientMap, fun x y => ?_⟩
  have inj := AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
  rw [← inj.eq_iff]
  change AddCircle.toCircle ((2:ℕ) • x) = AddCircle.toCircle ((2:ℕ) • y) ↔ _
  rw [AddCircle.toCircle_nsmul,AddCircle.toCircle_nsmul]
  have square (z w : Circle) : z^2 = w^2 ↔ z = w ∨ z = -w := by
    simp only [← Circle.coe_inj,Circle.coe_pow,Circle.coe_neg,sq_eq_sq_iff_eq_or_eq_neg]
  rw [square,inj.eq_iff]
end
end Arche.Lessons.Coverings.Examples
