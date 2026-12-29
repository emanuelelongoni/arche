import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Counts

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Pattern
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Projection
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Counts


variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : Solid W}
variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
variable {Q : Solid W'}

/-- Both directions for all vertex subsets, with the dimension fixed. -/
def Carries (φ : Vertex P ≃ Vertex Q) (k : ℕ) : Prop :=
  ∀ s : Set (Vertex P), (∃ e : Face P k, verts e = s) ↔
    ∃ f : Face Q k, verts f = φ '' s

def Preserves (φ : Vertex P ≃ Vertex Q) : Prop :=
  Carries φ 1 ∧ Carries φ 2

def Sends (φ : Vertex P ≃ Vertex Q) (x : Flag P) (y : Flag Q) : Prop :=
  φ x.v = y.v ∧ φ '' verts x.e = verts y.e ∧ φ '' verts x.f = verts y.f

omit [FiniteDimensional ℝ W] in
theorem Sends.unique {φ : Vertex P ≃ Vertex Q} {x : Flag P} {y z : Flag Q}
    (a : Sends φ x y) (b : Sends φ x z) : y = z :=
  Geometry.Flag.ext (a.1.symm.trans b.1) (det (a.2.1.symm.trans b.2.1))
    (det (a.2.2.symm.trans b.2.2))

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem image_inj (φ : Vertex P ≃ Vertex Q) : Injective (fun s : Set (Vertex P) => φ '' s) := by
  intro s t e
  have h := congrArg (preimage φ) e
  simpa only [preimage_image_eq _ φ.injective] using h

theorem Preserves.sends {φ : Vertex P ≃ Vertex Q} (h : Preserves φ) (x : Flag P) :
    ∃ y : Flag Q, Sends φ x y := by
  obtain ⟨e,he⟩ := (h.1 _).mp ⟨x.e,rfl⟩
  obtain ⟨f,hf⟩ := (h.2 _).mp ⟨x.f,rfl⟩
  have m : φ x.v ∈ verts e := he.symm ▸ mem_image_of_mem φ (show x.v ∈ verts x.e from x.ve)
  have sub : verts e ⊆ verts f := by
    rw [he, hf]
    exact image_mono ((reflects x.e x.f).mpr x.ef)
  exact ⟨⟨φ x.v,e,f,m,(reflects e f).mp sub⟩,rfl,he.symm,hf.symm⟩

theorem from_flags (g : Flag P ≃ Flag Q) (mg : Map (flags P) (flags Q) g) :
    ∃ φ : Vertex P ≃ Vertex Q, Preserves φ ∧ ∀ x, Sends φ x (g x) := by
  have mi := Map.inverse mg
  have ev (x y : Flag P) : x.v = y.v ↔ (g x).v = (g y).v := by
    rw [lab_v.labels, lab_v.labels (g x)]
    exact ⟨carry mg.b mg.c, fun e => by simpa using carry mi.b mi.c e⟩
  have ee (x y : Flag P) : x.e = y.e ↔ (g x).e = (g y).e := by
    rw [lab_e.labels, lab_e.labels (g x)]
    exact ⟨carry mg.a mg.c, fun e => by simpa using carry mi.a mi.c e⟩
  have ef (x y : Flag P) : x.f = y.f ↔ (g x).f = (g y).f := by
    rw [lab_f.labels, lab_f.labels (g x)]
    exact ⟨carry mg.a mg.b, fun e => by simpa using carry mi.a mi.b e⟩
  obtain ⟨φ,hφ⟩ := descend onto_v (onto_v.comp g.surjective) ev
  change ∀ x, φ x.v = (g x).v at hφ
  have edge (x : Flag P) : φ '' verts x.e = verts (g x).e := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨y,rfl,ey⟩ := choose_ve u x.e hu
      rw [hφ, ← (ee _ _).mp ey]
      exact (g y).ve
    · intro h
      obtain ⟨y,vy,ey⟩ := choose_ve v (g x).e h
      obtain ⟨z,rfl⟩ := g.surjective y
      exact ⟨z.v, by rw [← (ee _ _).mpr ey]; exact z.ve,(hφ z).trans vy⟩
  have facet (x : Flag P) : φ '' verts x.f = verts (g x).f := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨y,rfl,fy⟩ := choose_vf u x.f hu
      rw [hφ, ← (ef _ _).mp fy]
      exact (g y).vf
    · intro h
      obtain ⟨y,vy,fy⟩ := choose_vf v (g x).f h
      obtain ⟨z,rfl⟩ := g.surjective y
      exact ⟨z.v, by rw [← (ef _ _).mpr fy]; exact z.vf,(hφ z).trans vy⟩
  refine ⟨φ,⟨?_,?_⟩,fun x => ⟨hφ x,edge x,facet x⟩⟩
  · intro s
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨x,rfl⟩ := onto_e e
      exact ⟨(g x).e,(edge x).symm⟩
    · rintro ⟨f,hf⟩
      obtain ⟨x,rfl⟩ := (onto_e.comp g.surjective) f
      exact ⟨x.e,image_inj φ ((edge x).trans hf)⟩
  · intro s
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨x,rfl⟩ := onto_f e
      exact ⟨(g x).f,(facet x).symm⟩
    · rintro ⟨f,hf⟩
      obtain ⟨x,rfl⟩ := (onto_f.comp g.surjective) f
      exact ⟨x.f,image_inj φ ((facet x).trans hf)⟩

/-- A vertex bijection preserving edges and facets commutes with the three
exchanges because each of the three completions has exactly two choices. -/
theorem induce (φ : Vertex P ≃ Vertex Q) (g : Flag P → Flag Q)
    (s : ∀ x, Sends φ x (g x)) : Map (flags P) (flags Q) g := by
  have inj : Injective g := by
    intro x y h
    apply Geometry.Flag.ext
    · exact φ.injective ((s x).1.trans ((congrArg Geometry.Flag.v h).trans (s y).1.symm))
    · exact det (image_inj φ ((s x).2.1.trans
        ((congrArg (fun z => verts z.e) h).trans (s y).2.1.symm)))
    · exact det (image_inj φ ((s x).2.2.trans
        ((congrArg (fun z => verts z.f) h).trans (s y).2.2.symm)))
  constructor
  · intro x
    exact (by_a (g x) (g (a P x))
      (det ((s _).2.1.symm.trans (s x).2.1))
      (det ((s _).2.2.symm.trans (s x).2.2))).resolve_left
        (fun h => (a P).move _ (inj h))
  · intro x
    exact (by_b (g x) (g (b P x))
      ((s _).1.symm.trans (s x).1)
      (det ((s _).2.2.symm.trans (s x).2.2))).resolve_left
        (fun h => (b P).move _ (inj h))
  · intro x
    exact (by_c (g x) (g (c P x))
      ((s _).1.symm.trans (s x).1)
      (det ((s _).2.1.symm.trans (s x).2.1))).resolve_left
        (fun h => (c P).move _ (inj h))

theorem unique {φ ψ : Vertex P ≃ Vertex Q} {x : Flag P} {y : Flag Q}
    (hφ : Preserves φ) (hψ : Preserves ψ) (sφ : Sends φ x y) (sψ : Sends ψ x y) :
    φ = ψ := by
  choose g hg using hφ.sends
  choose j hj using hψ.sends
  have mg := induce φ g hg
  have mj := induce ψ j hj
  let R := fun z => g z = j z
  have step (u : Flip (Flag P)) (v : Flip (Flag Q))
      (h : Semiconj g u.act v.act) (k : Semiconj j u.act v.act) : Holds u R := by
    apply holds
    intro z hz
    exact (h z).trans ((congrArg v.act hz).trans (k z).symm)
  have he : R x := ((hg x).unique sφ).trans ((hj x).unique sψ).symm
  have all (z) := ((flags P).connected R (step _ _ mg.a mj.a)
    (step _ _ mg.b mj.b) (step _ _ mg.c mj.c) x z).mp he
  ext v : 1
  obtain ⟨z,rfl⟩ := onto_v v
  exact (hg z).1.trans ((congrArg Geometry.Flag.v (all z)).trans (hj z).1.symm)

theorem one {p q : ℕ} (u : Kind P p q) (w : Kind Q p q) (x : Flag P) (y : Flag Q) :
    ∃! φ : Vertex P ≃ Vertex Q, Preserves φ ∧ Sends φ x y := by
  obtain ⟨g,mg,hg⟩ := Together.isomorphism (flags P) (flags Q) x y
    (shape u) (shape w) (Counts.euler P) (Counts.euler Q)
  obtain ⟨φ,hφ,s⟩ := from_flags g mg
  have h : Sends φ x y := hg ▸ s x
  exact ⟨φ,⟨hφ,h⟩,fun _ k => unique k.1 hφ k.2 h⟩

abbrev Symmetries (P : Solid W) := {φ : Vertex P ≃ Vertex P // Preserves φ}

theorem symmetries {p q : ℕ} (u : Kind P p q) :
    Nat.card (Symmetries P) = Nat.card (Flag P) := by
  let x := Classical.arbitrary (Flag P)
  choose f hf using fun g : Symmetries P => g.property.sends x
  have inj : Injective f := by
    intro g j eq
    exact Subtype.ext (unique g.property j.property (hf g) (eq.symm ▸ hf j))
  have onto : Surjective f := by
    intro y
    obtain ⟨φ,⟨h,s⟩,-⟩ := one u u x y
    exact ⟨⟨φ,h⟩,(hf ⟨φ,h⟩).unique s⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

/-- geo.polytopes.same-pattern.proof. The conclusion about automorphisms
also holds with just one polytope, by evaluating at any one of its flags. -/
theorem certificate {p q : ℕ} (_hp : 3 ≤ p) (_hq : 3 ≤ q) (u : Kind P p q) :
    (∀ Q : Solid W', Kind Q p q → ∀ (x : Flag P) (y : Flag Q),
      ∃! φ : Vertex P ≃ Vertex Q, Preserves φ ∧ Sends φ x y) ∧
    Nat.card (Symmetries P) = Nat.card (Flag P) :=
  ⟨fun _ h => one u h, symmetries u⟩

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Pattern

