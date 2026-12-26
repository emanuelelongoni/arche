import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete

open Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Hinge
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.GeoCauchy.Polygon
open Arche.Lessons.Illuminations.ArmAnyChain
open Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening

noncomputable section

variable {P : Set E} {x y a b : Vert P} {K : Set E}

private structure Side (x y a : Vert P) (K : Set E) : Prop where
  facet : Facet P K
  base : x.val ∈ K
  tip : y.val ∈ K
  third : a.val ∈ K
  xa : x.val ≠ a.val
  ya : y.val ≠ a.val
  plane : K ⊆ affineSpan ℝ ({x.val,y.val,a.val} : Set E)

private lemma star (A : Fan x) {i : ℕ} (hi : i < A.n) (a : A.e i = y) :
    Side x y (A.e (nxt A.n i)) (A.H i) ∧
    Side x y (A.e (prv A.n i)) (A.H (prv A.n i)) ∧
    A.H i ≠ A.H (prv A.n i) ∧
    0 < det (y.val - x.val) ((A.e (nxt A.n i)).val - x.val)
      ((A.e (prv A.n i)).val - x.val) := by
  subst y
  have hn := A.three
  have hp : prv A.n i < A.n := by unfold prv; split <;> omega
  have hq : nxt A.n i < A.n := by unfold nxt; split <;> omega
  have rev : nxt A.n (prv A.n i) = i := by unfold nxt prv; split_ifs <;> omega
  have ne : prv A.n i ≠ i := by unfold prv; split <;> omega
  have diff : prv A.n i ≠ nxt A.n i := by unfold prv nxt; split_ifs <;> omega
  have out : (A.e (prv A.n i)).val ∉ A.H i :=
    fun m => (A.only i hi _ hp m).elim ne diff
  obtain ⟨f,hx,hy,ha⟩ := A.facets i hi
  obtain ⟨g,gx,gb,gy⟩ := A.facets _ hp
  have gp := A.plane _ hp
  rw [rev] at gy gp
  rw [Set.pair_comm (A.e (prv A.n i)).val] at gp
  have out' : (A.e (nxt A.n i)).val ∉ A.H (prv A.n i) := by
    intro m
    rcases A.only _ hp _ hq m with h|h
    · exact diff h.symm
    rw [rev] at h
    unfold nxt at h
    split at h <;> omega
  refine ⟨⟨f,hx,hy,ha,(A.adj _ hq).1,fun e => out' (e ▸ gy),A.plane i hi⟩,
    ⟨g,gx,gy,gb,(A.adj _ hp).1,fun e => out (e ▸ hy),gp⟩,
    fun eq => out (eq.symm ▸ gb),?_⟩
  have hd := A.oriented i hi _ hp ne diff
  have factor (u v w : E) :
      det (normalize u) (normalize v) (normalize w) =
        ‖u‖⁻¹ * ‖v‖⁻¹ * ‖w‖⁻¹ * det u v w := by
    simp only [NormedSpace.normalize, det_eq, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold ray at hd
  rw [factor] at hd
  exact pos_of_mul_pos_right hd (by positivity)

/-- The functional exposing the edge drops strictly on both auxiliary vertices. -/
private lemma coords (xy : (edgeGraph P).Adj x y)
    (u : Side x y a K) (v : Side y x b K) :
    ∃ c d : ℝ, 0 < d ∧ b.val - x.val = c • (y.val - x.val) + d • (a.val - x.val) := by
  have mem : b.val ∈ affineSpan ℝ ({x.val,y.val,a.val} : Set E) := u.plane v.third
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
    (mem_affineSpan ℝ (show x.val ∈ ({x.val,y.val,a.val} : Set E) by simp)),
    direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert _ _)] at mem
  simp only [Set.image_insert_eq,Set.image_singleton,vsub_eq_sub,sub_self,
    Submodule.span_insert_zero] at mem
  obtain ⟨c,d,eq⟩ := Submodule.mem_span_pair.mp mem
  refine ⟨c,d,?_,eq.symm⟩
  obtain ⟨_,L,hL⟩ := xy.2
  have l := left_mem_segment ℝ x.val y.val
  have r := right_mem_segment ℝ x.val y.val
  rw [hL] at l r
  have same := le_antisymm (l.2 _ r.1) (r.2 _ l.1)
  have drop (z : Vert P) (xz : x.val ≠ z.val) (yz : y.val ≠ z.val) : L z.val < L x.val := by
    refine lt_of_le_of_ne (l.2 _ z.property.1) ?_
    intro e
    have m : z.val ∈ segment ℝ x.val y.val := by
      rw [hL]
      exact ⟨z.property.1,fun w hw => (l.2 _ hw).trans e.ge⟩
    exact ((mem_extremePoints_iff_forall_segment.mp z.property).2 _ l.1 _ r.1 m).elim xz yz
  have lEq := congrArg L eq
  rw [map_add,map_smul,map_smul,map_sub,map_sub,map_sub,same,sub_self,smul_zero,zero_add,
    smul_eq_mul] at lEq
  by_contra! h
  have m := mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (drop a u.xa u.ya).le)
  linarith [drop b v.ya v.xa]


private lemma eitherFace (A : Fan x) {i : ℕ} (hi : i < A.n) (a : A.e i = y)
    (fk : Facet P K) (hx : x.val ∈ K) (hy : y.val ∈ K) :
    K = A.H i ∨ K = A.H (prv A.n i) := by
  subst y
  obtain ⟨k,hk,rfl⟩ := A.allFaces K fk hx
  rcases A.only k hk i hi hy with h|h
  · exact Or.inl (congrArg A.H h.symm)
  · right
    congr 1
    unfold nxt at h
    unfold prv
    split_ifs at * <;> omega

private lemma reverse_det (x y a b c d : E) (i j k l : ℝ)
    (hc : c - x = i • (y - x) + j • (a - x))
    (hd : d - x = k • (y - x) + l • (b - x)) :
    det (x-y) (c-y) (d-y) = -(j*l) * det (y-x) (a-x) (b-x) := by
  rw [← sub_sub_sub_cancel_right c y x,← sub_sub_sub_cancel_right d y x,hc,hd,← neg_sub y x]
  generalize y - x = Y
  simp only [det_eq,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
  ring

private lemma swap (A : Fan x) (B : Fan y) {i j : ℕ} (hi : i < A.n) (hj : j < B.n)
    (a : A.e i = y) (b : B.e j = x) :
    A.H (prv A.n i) = B.H j ∧ A.H i = B.H (prv B.n j) := by
  have xy : (edgeGraph P).Adj x y := a ▸ A.adj i hi
  obtain ⟨u,v,ne,pos⟩ := star A hi a
  obtain ⟨u',v',ne',pos'⟩ := star B hj b
  have f := eitherFace A hi a u'.facet u'.tip u'.base
  have g := eitherFace A hi a v'.facet v'.tip v'.base
  rcases f with f|f
  · have g := g.resolve_left (fun g => ne' (f.trans g.symm))
    rw [f] at u'
    rw [g] at v'
    obtain ⟨c,d,hd,he⟩ := coords xy u u'
    obtain ⟨r,s,hs,hf⟩ := coords xy v v'
    rw [reverse_det _ _ _ _ _ _ _ _ _ _ he hf] at pos'
    exact False.elim ((mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hd hs)) pos).not_gt pos')
  · exact ⟨f.symm,(g.resolve_right (fun g => ne' (f.trans g.symm))).symm⟩


private lemma transport (u : Side x y a K) (v : Side y x b K)
    (f : Vert P → E) (hf : Preserves f) {c d : ℝ}
    (eq : b.val - x.val = c • (y.val - x.val) + d • (a.val - x.val)) :
    f b - f x = c • (f y - f x) + d • (f a - f x) := by
  have nm (p q : Vert P) (hp : p.val ∈ K) (hq : q.val ∈ K) :
      ‖f p - f q‖ = ‖p.val - q.val‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact hf _ _ ⟨_,u.facet,hp,hq⟩
  have ip (p q : Vert P) (hp : p.val ∈ K) (hq : q.val ∈ K) :
      ⟪f p - f x, f q - f x⟫ = ⟪p.val - x.val,q.val - x.val⟫ := by
    have e := nm p q hp hq
    rw [← sub_sub_sub_cancel_right _ _ (f x),← sub_sub_sub_cancel_right p.val q.val x.val] at e
    have ee := congrArg (fun z : ℝ => z^2) e
    simp only [norm_sub_sq_real,nm p x hp u.base,nm q x hq u.base] at ee
    linarith
  let z := (f b - f x) - (c • (f y - f x) + d • (f a - f x))
  have ortho (p : Vert P) (hp : p.val ∈ K) : ⟪z,f p - f x⟫ = 0 := by
    unfold z
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      ip b p v.third hp,ip y p u.tip hp,ip a p u.third hp,eq,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,sub_self]
  have zero : ⟪z,z⟫ = 0 := by
    change ⟪z, (f b - f x) - (c • (f y - f x) + d • (f a - f x))⟫ = 0
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      ortho b v.third,ortho y u.tip,ortho a u.third]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp zero)

private lemma proportional (xy : (edgeGraph P).Adj x y)
    (u : Side x y a K) (v : Side y x b K) (f : Vert P → E) (hf : Preserves f) :
    ∃ k : ℝ, 0 < k ∧
      projF (normalize (f x - f y)) (normalize (f b - f y)) =
        k • projF (normalize (f y - f x)) (normalize (f a - f x)) := by
  obtain ⟨c,d,hd,eq⟩ := coords xy u v
  have rel := transport u v f hf eq
  have nz (p q : Vert P) (hp : p.val ∈ K) (hq : q.val ∈ K) (ne : q.val ≠ p.val) :
      0 < ‖f p - f q‖ := by
    rw [← dist_eq_norm,hf _ _ ⟨_,u.facet,hp,hq⟩,dist_eq_norm]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  have he := nz y x u.tip u.base xy.1
  have ha := nz a x u.third u.base u.xa
  have hb := nz b y v.third u.tip v.xa
  let e := normalize (f y - f x)
  have unit : ‖e‖ = 1 := norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp he)
  have ip : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  let k := ‖f b - f y‖⁻¹ * d * ‖f a - f x‖
  refine ⟨k,by unfold k; positivity,?_⟩
  have aux : normalize (f b - f y) =
      k • normalize (f a - f x) + (‖f b - f y‖⁻¹ * (c-1) * ‖f y - f x‖) • e := by
    change ‖f b - f y‖⁻¹ • (f b - f y) = _
    have rel' : f b - f y = c • (f y - f x) + d • (f a - f x) - (f y - f x) := by
      rw [← rel,sub_sub_sub_cancel_right]
    unfold k e
    rw [mul_smul,mul_smul (‖f b - f y‖⁻¹ * (c-1)),norm_smul_normalize,norm_smul_normalize]
    conv_lhs => arg 2; rw [rel']
    module
  rw [← neg_sub (f y) (f x),normalize_neg,aux]
  change projF (-e) _ = k • projF e _
  simp only [projF,inner_neg_left,inner_add_right,real_inner_smul_right,ip]
  module

theorem hinge (_hp : IsPolytope P) (_dp : dim P = 3) {x y : Vert P} (A : Fan x) (B : Fan y)
    {i j : ℕ} (hi : i < A.n) (hj : j < B.n) (a : A.e i = y) (b : B.e j = x) :
    A.H (prv A.n i) = B.H j ∧ ∀ f : Vert P → E, Preserves f → dihedral A f i = dihedral B f j := by
  obtain ⟨h,g⟩ := swap A B hi hj a b
  refine ⟨h,?_⟩
  intro f hf
  obtain ⟨u,v,_⟩ := star A hi a
  obtain ⟨u',v',_⟩ := star B hj b
  rw [← h] at u'
  rw [← g] at v'
  have xy : (edgeGraph P).Adj x y := a ▸ A.adj i hi
  obtain ⟨c,hc,ec⟩ := proportional xy u v' f hf
  obtain ⟨d,hd,ed⟩ := proportional xy v u' f hf
  simp only [dihedral,angF,ray,a,b,ec,ed]
  rw [angle_smul_left_of_pos _ _ hd,angle_smul_right_of_pos _ _ hc,angle_comm]

end
end Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Hinge
