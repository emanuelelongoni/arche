import Mathlib

namespace Arche.Lessons.Coverings.CircleMaps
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

variable {Y : Type*} [TopologicalSpace Y]

/-- x.top.coverings.circle-maps.solution. Coordinate lifts give a real vector lift. -/
theorem torus [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {m : ℕ}
    (f : C(Y,Fin m → Circle)) : f.Homotopic (.const Y 1) := by
  let y := Classical.arbitrary Y
  have coord (i : Fin m) : ∃ g : C(Y,ℝ), ∀ z, Circle.exp (g z) = f z i := by
    let r : C(Y,Circle) := ⟨fun z => f z i,(continuous_apply i).comp f.continuous⟩
    obtain ⟨x,hx⟩ := Circle.exp_surjective (r y)
    obtain ⟨g,⟨_,hg⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts r y x hx
    exact ⟨g,congrFun hg⟩
  choose g hg using coord
  refine ⟨{ toFun := fun z i => Circle.exp ((1 - z.1.val) * g i z.2)
            continuous_toFun := continuous_pi fun i => Circle.exp.continuous.comp (by fun_prop)
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    funext i
    simp [hg]
  · intro z
    funext i
    simp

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

lemma noTwoTorsion {z : Circle} (g : FundamentalGroup Circle z) (hg : g * g = 1) : g = 1 := by
  obtain ⟨x,hx⟩ := Circle.exp_surjective z
  let φ := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (x := z) ⟨x,hx⟩
  have eq := congrArg φ hg
  rw [map_mul,map_one] at eq
  let a := (φ g).unop.toAdd
  have ha : a.val + a.val = 0 := congrArg
    (fun b => (MulOpposite.unop b).toAdd.val) eq
  apply φ.injective
  rw [map_one]
  exact MulOpposite.unop_injective (Multiplicative.toAdd.injective
    (Subtype.ext (show a.val = 0 by linarith)))

/-- x.top.coverings.circle-maps.solution. Projective space as the antipodal quotient. -/
theorem projective {n : ℕ} (hn : 2 ≤ n) (r : C(RP n,Circle)) :
    r.Homotopic (.const _ 1) := by
  have := sphereSimply (n := n+1) (by omega)
  have : LocallyPathConnectedSpace (S (n+1)) :=
    ChartedSpace.locallyPathConnectedSpace (E n) _
  let q := Quotient.mk (MulAction.orbitRel ℤˣ (S (n+1)))
  have hq : IsQuotientCoveringMap q ℤˣ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : PathConnectedSpace (RP n) := hq.surjective.pathConnectedSpace hq.continuous
  have : LocallyPathConnectedSpace (RP n) := (hq.isCoveringMap.isQuotientMap hq.surjective).locallyPathConnectedSpace
  let x := Classical.arbitrary (S (n+1))
  let y := q x
  let φ := hq.fundamentalGroupEquiv (x := y) ⟨x,rfl⟩
  have sq (g : FundamentalGroup (RP n) y) : g * g = 1 := by
    apply φ.injective
    rw [map_mul,map_one]
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul,MulOpposite.unop_one]
    rcases Int.units_eq_one_or (φ g).unop with h|h <;> simp [h]
  obtain ⟨a,ha⟩ := Circle.exp_surjective (r y)
  have le : (FundamentalGroup.map r y).range ≤
      (FundamentalGroup.mapOfEq ⟨Circle.exp,Circle.exp.continuous⟩ ha).range := by
    rintro _ ⟨g,rfl⟩
    rw [noTwoTorsion (FundamentalGroup.map r y g) (by rw [← map_mul,sq,map_one])]
    exact Subgroup.one_mem _
  obtain ⟨g,⟨_,hg⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := r) ha le
  refine ⟨{ toFun := fun z => Circle.exp ((1 - z.1.val) * g z.2)
            continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    simpa using congrFun hg z
  · simp
end
end Arche.Lessons.Coverings.CircleMaps
