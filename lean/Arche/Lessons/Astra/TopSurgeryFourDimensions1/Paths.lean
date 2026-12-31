import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import Mathlib.Tactic

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Paths
noncomputable section

open Set Metric Filter Function CategoryTheory
open scoped Topology FundamentalGroupoid

variable {X Y S B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace B]

abbrev arr {x y : X} (p : Path x y) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

lemma eq_iff {x y : X} {p q : Path x y} :
    arr p = arr q ↔ p.Homotopic q := FundamentalGroupoid.fromPath_eq_iff_homotopic p q

lemma arr_map {x y : X} (p : Path x y) (f : C(X,Y)) :
    arr (p.map f.continuous) = (FundamentalGroupoid.map f).map (arr p) := rfl
lemma arr_trans {x y z : X} (p : Path x y) (q : Path y z) :
    arr (p.trans q) = arr p ≫ arr q := rfl

/-- Two homotopic maps identify the same parallel arrows. -/
lemma move {f g : C(X,Y)} (H : f.Homotopic g) {x y : X} (p q : Path x y)
    (e : arr (p.map g.continuous) = arr (q.map g.continuous)) :
    arr (p.map f.continuous) = arr (q.map f.continuous) := by
  obtain ⟨H⟩ := H
  let A := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  rw [arr_map,arr_map] at e ⊢
  apply (cancel_mono (A.app (FundamentalGroupoid.mk y))).mp
  rw [A.naturality,A.naturality,e]

lemma paired {x y : X} (p q : Path x y) (f : C(X,B)) (g : C(X,S))
    (hf : arr (p.map f.continuous) = arr (q.map f.continuous))
    (hg : arr (p.map g.continuous) = arr (q.map g.continuous)) :
    arr (p.map (f.prodMk g).continuous) = arr (q.map (f.prodMk g).continuous) := by
  obtain ⟨F⟩ := eq_iff.mp hf
  obtain ⟨G⟩ := eq_iff.mp hg
  refine eq_iff.mpr ⟨{ toFun := fun z => (F z,G z)
                       continuous_toFun := F.continuous.prodMk G.continuous
                       map_zero_left := ?_
                       map_one_left := ?_
                       prop' := ?_ }⟩
  · intro t
    exact Prod.ext (F.apply_zero t) (G.apply_zero t)
  · intro t
    exact Prod.ext (F.apply_one t) (G.apply_one t)
  · intro t a ha
    exact Prod.ext (F.eq_fst t ha) (G.eq_fst t ha)

lemma collapse [SimplyConnectedSpace S] {U : Set X} (f : C(U,B)) (g : C(U,S))
    (j : C(B × S,X)) (h : (ContinuousMap.subtypeVal U).Homotopic (j.comp (f.prodMk g)))
    {x y : U} (p q : Path x y)
    (e : arr (p.map f.continuous) = arr (q.map f.continuous)) :
    arr (p.map continuous_subtypeVal) = arr (q.map continuous_subtypeVal) := by
  apply move h p q
  exact eq_iff.mpr ((eq_iff.mp (paired p q f g e
    (eq_iff.mpr (SimplyConnectedSpace.paths_homotopic _ _)))).map j)

lemma track {x y : X} (p : Path x y) (U : Set X) (h : ∀ t, p t ∈ U) :
    x ∈ U ∧ y ∈ U := ⟨p.source ▸ h 0,p.target ▸ h 1⟩


lemma slide {x y a b : X} (p : Path x y) (q : Path a b) (u : Path x a) (v : Path y b)
    (pq : ∀ t, q t = p t) (hu : ∀ t, u t = x) (hv : ∀ t, v t = y) :
    arr (p.trans v) = arr (u.trans q) := by
  have ea := u.target.symm.trans (hu 1)
  have eb := v.target.symm.trans (hv 1)
  subst a b
  rw [show q = p from Path.ext (funext pq),show u = Path.refl x from Path.ext (funext hu),
    show v = Path.refl y from Path.ext (funext hv)]
  exact eq_iff.mpr ((Path.Homotopic.trans_refl p).trans (Path.Homotopic.refl_trans p).symm)

/-- The first coordinate describes every path in this patch after
allowing for the connectors at its endpoints. -/
lemma local_paths [SimplyConnectedSpace S] (r : C(X,X)) (δ : ∀ x : X, Path x (r x))
    {U : Set X} (closed : ∀ x ∈ U, ∀ t, δ x t ∈ U)
    (f : C(U,B)) (g : C(U,S)) (j : C(B × S,X))
    (h : (ContinuousMap.subtypeVal U).Homotopic (j.comp (f.prodMk g)))
    (const : ∀ x : U, ∀ t, f ⟨δ x.val t,closed _ x.property t⟩ = f x)
    {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ U) :
    arr p ≫ arr (δ y) = arr (δ x) ≫ arr (p.map r.continuous) := by
  obtain ⟨hx,hy⟩ := track p U hp
  have stay (a) (ha : a ∈ U) : r a ∈ U := (track _ _ (closed a ha)).2
  let R : C(U,U) := ⟨fun a => ⟨r a,stay a a.property⟩,
    (r.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let D := fun a : U => (δ a.val).codRestrict (x := a) (y := R a) (closed a a.property)
  let a : U := ⟨x,hx⟩
  let b : U := ⟨y,hy⟩
  let u : Path a b := p.codRestrict hp
  let v : Path a (R b) := u.trans (D b)
  let w : Path a (R b) := (D a).trans (u.map R.continuous)
  have e : arr (v.map f.continuous) = arr (w.map f.continuous) := by
    have eR (z : U) : f (R z) = f z := by
      have m : (D z).map f.continuous 1 = f z := const z 1
      exact ((D z).map f.continuous).target.symm.trans m
    dsimp only [v,w]
    rw [Path.map_trans,Path.map_trans]
    exact slide _ _ _ _ (fun t => eR (u t)) (const a) (const b)
  have xh := collapse f g j h v w e
  dsimp only [v,w] at xh
  rw [Path.map_trans,Path.map_trans] at xh
  exact xh

/-- The path-composition part of van Kampen. If a family of paths
is natural on every member of an open cover, it is natural globally. -/
theorem combine {ι : Type*} (U : ι → Set X) (cov : ∀ x, ∃ i, U i ∈ 𝓝 x)
    (r : C(X,X)) (δ : ∀ x : X, Path x (r x))
    (ok : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
      arr p ≫ arr (δ y) = arr (δ x) ≫ arr (p.map r.continuous))
    {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    p ≫ arr (δ y.as) = arr (δ x.as) ≫ (FundamentalGroupoid.map r).map p := by
  let R := FundamentalGroupoid.map r
  let d : ∀ x : FundamentalGroupoid X, x ⟶ R.obj x := fun x => arr (δ x.as)
  refine TauCeti.FundamentalGroupoid.hom_induction cov
    (motive := fun {a b} f => f ≫ d b = d a ≫ R.map f) ?_ ?_ ?_ p
  · intro a b f e
    rw [Groupoid.inv_eq_inv,Functor.map_inv]
    apply (cancel_epi f).mp
    rw [IsIso.hom_inv_id_assoc,← Category.assoc,e,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]
  · intro a b c f g u v
    rw [Category.assoc,v,← Category.assoc,u,Category.assoc,R.map_comp]
  · intro i a b f h
    exact ok i f h

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Paths
