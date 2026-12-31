import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.MatchEdges
import Arche.Lessons.VectorFields.ZeroIndex

/-! Coordinate fields on a strip. All the sums are over the actual zero sets of the global fields. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripFields

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds Shared ChartMetric StripBoundary MatchEdges
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open Arche.Lessons.VectorFields.ZeroIndex
variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]


structure Indexed (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] where
  X : (x : S) → TangentSpace (𝓡 2) x
  Z : Finset S
  N : S → ℤ
  zero : ∀ x, x ∈ Z ↔ X x = 0
  cv : ∀ c : SurfaceChart S, ContinuousOn (loc c X) c.target
  ind : ∀ c : SurfaceChart S, ∀ x ∈ c.source, IsIndex (loc c X) (c x) (N x)

namespace Indexed
variable (V : Indexed S) (T : Sheet S)

def clear := ∀ z ∈ T.s.rim, T.c.symm z ∉ V.Z

lemma in_source : T.closed ⊆ T.c.source := by
  rintro _ ⟨z,hz,rfl⟩
  exact mem_source T.c (T.target hz)

lemma coordinates_iff {z : ℂ} (hz : z ∈ T.c.target) :
    loc T.c V.X z = 0 ↔ T.c.symm z ∈ V.Z := by
  rw [V.zero,loc]
  exact ⟨fun h => d_inj _ (mem_source _ hz) (h.trans (map_zero _).symm),
    fun h => by rw [h]; exact map_zero (d T.c _)⟩

def portion := V.Z.filter (· ∈ T.closed)
def coords := (V.portion T).image T.c

lemma in_coords (z : ℂ) : z ∈ V.coords T ↔ z ∈ T.s.region ∧ loc T.c V.X z = 0 := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx,u,hu,rfl⟩ := Finset.mem_filter.mp hp
    rw [right_inv T.c (T.target hu),coordinates_iff V T (T.target hu)]
    exact ⟨hu,hx⟩
  · rintro ⟨hz,hv⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
      ⟨(V.coordinates_iff T (T.target hz)).mp hv,⟨z,hz,rfl⟩⟩,right_inv T.c (T.target hz)⟩

def field (h : V.clear T) : T.s.Field where
  v := loc T.c V.X
  cv := (V.cv T.c).mono T.target
  Z := V.coords T
  zeros := V.in_coords T
  interior := by
    intro z hz
    obtain ⟨m,e⟩ := (V.in_coords T z).mp hz
    exact by_contra fun a => h z ⟨m,a⟩ ((V.coordinates_iff T (T.target m)).mp e)
  N := fun z => V.N (T.c.symm z)
  index := by
    intro z hz
    have hz' := T.target ((V.in_coords T z).mp hz).1
    have e := V.ind T.c _ (mem_source T.c hz')
    rw [right_inv T.c hz'] at e
    exact e

lemma partial_sum (h : V.clear T) :
    (∑ z ∈ (V.field T h).Z, (V.field T h).N z) =
      ∑ x ∈ V.Z, if x ∈ T.closed then (V.N x : ℝ) else 0 := by
  have source {x} (hx : x ∈ V.portion T) : x ∈ T.c.source :=
    in_source T (Finset.mem_filter.mp hx).2
  have inj : Set.InjOn T.c (V.portion T : Set S) := by
    intro x hx y hy e
    rw [← left_inv T.c (source hx),e,left_inv T.c (source hy)]
  change (∑ z ∈ (V.portion T).image T.c, (V.N (T.c.symm z) : ℝ)) = _
  rw [Finset.sum_image inj, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun x hx => by rw [left_inv T.c (source hx)]

lemma total_sum {ι : Type} [Fintype ι] (A : ι → Sheet S) (h : ∀ i, V.clear (A i))
    (cover : ∀ x ∈ V.Z, ∃! i, x ∈ (A i).closed) :
    ∑ i, ∑ z ∈ (V.field (A i) (h i)).Z, (V.field (A i) (h i)).N z =
      ((∑ x ∈ V.Z, V.N x : ℤ) : ℝ) := by
  simp_rw [partial_sum]
  rw [Finset.sum_comm,Int.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i,hi,unique⟩ := cover x hx
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left hi
  · intro j _ ne
    exact ite_eq_right fun h' => ne (unique _ h')
  · simp
end Indexed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Immersion (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  F : S → E
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ F
  inj : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ,E) F x)

def data (H : Immersion S E) (V W : Indexed S) (T : Sheet S)
    (v : V.clear T) (w : W.clear T) : Data T.s where
  v := V.field T v
  w := W.field T w
  G := metric ∘ derivIn T.c H.F
  cg := metric_cont.comp_continuousOn ((deriv_cont T.c T.c.open_target Subset.rfl
    (fun z _ => H.smooth (T.c.symm z))).mono T.target)
  pg := fun _ hz => metric_pos (deriv_inj T.c (T.target hz) (H.inj _))

lemma reads (H : Immersion S E) (V W : Indexed S) (T : Sheet S)
    (v : V.clear T) (w : W.clear T) :
    Sheet.Reads T H.F V.X W.X (data H V W T v w) := ⟨rfl,rfl,rfl⟩


/-- Indexing by the edge of the net. The cardinality on the *faces* is
the conclusion of Links.step6, while injectivity is the once-only condition
on a single border in strips, Step 8. -/
theorem twins {ι K : Type} {J : ι → Type} (k : ∀ i, J i → K)
    (inj : ∀ i, Injective (k i))
    (two : ∀ i (x : J i), {j | k i x ∈ range (k j)}.ncard = 2) :
    ∃ swap : Equiv.Perm (Σ i, J i), Involutive swap ∧ ∀ u, u.1 ≠ (swap u).1 ∧ k u.1 u.2 = k (swap u).1 (swap u).2 := by
  let label := fun u : Σ i, J i => k u.1 u.2
  have separate {u v : Σ i, J i} (h : label u = label v) (e : u.1 = v.1) : u = v := by
    rcases u with ⟨i,x⟩
    rcases v with ⟨j,y⟩
    change i = j at e
    subst j
    exact congrArg (Sigma.mk i) (inj i h)
  have ex (u : Σ i, J i) : ∃! v, label v = label u ∧ v ≠ u := by
    let A := {v | label v = label u}
    have eq : Sigma.fst '' A = {j | k u.1 u.2 ∈ range (k j)} := by
      ext j
      constructor
      · rintro ⟨⟨j,x⟩,h,rfl⟩
        exact ⟨x,h⟩
      · rintro ⟨x,h⟩
        exact ⟨⟨j,x⟩,h,rfl⟩
    have hi : InjOn Sigma.fst A := fun _ h _ g => separate (Eq.trans h (Eq.symm g))
    have cnt : A.ncard = 2 := by rw [← hi.ncard_image,eq]; exact two _ _
    obtain ⟨x,y,ne,he⟩ := Set.ncard_eq_two.mp cnt
    have mem : u ∈ A := rfl
    change ∃! v, v ∈ A ∧ v ≠ u
    rw [he] at mem ⊢
    simp only [mem_insert_iff,mem_singleton_iff] at mem ⊢
    rcases mem with e|e
    · exact ⟨y,⟨Or.inr rfl,by grind⟩,fun _ h => by grind⟩
    · exact ⟨x,⟨Or.inl rfl,by grind⟩,fun _ h => by grind⟩
  let flip := fun u => (ex u).choose
  have prop (u) : label (flip u) = label u ∧ flip u ≠ u := (ex u).choose_spec.1
  have inv : Involutive flip := fun u =>
    (ex (flip u)).unique (prop _) ⟨(prop _).1.symm,(prop _).2.symm⟩
  exact ⟨Involutive.toPerm flip inv,inv,fun u =>
    ⟨fun e => (prop u).2 (separate (prop u).1 e.symm),(prop u).1.symm⟩⟩

/-- Assemble the comparison along a finite family of chart strips. -/
theorem compare {ι K : Type} [Fintype ι] (H : Immersion S E)
    (V W : Indexed S) (A : ι → Sheet S) (C : ∀ i, (A i).s.Cuts)
    (v : ∀ i, V.clear (A i)) (w : ∀ i, W.clear (A i))
    (cover : ∀ x ∈ V.Z ∪ W.Z, ∃! i, x ∈ (A i).closed)
    (dis : ∀ i j, i ≠ j → Disjoint (A i).interior (A j).interior)
    (k : ∀ i, (A i).s.Occ (C i) → K)
    (inj : ∀ i, Injective (k i))
    (two : ∀ i x, {j | k i x ∈ range (k j)}.ncard = 2)
    (agree : ∀ i j x y, k i x = k j y →
      (A i).edge ((A i).s.part (C i) x) = (A j).edge ((A j).s.part (C j) y)) :
    ∑ x ∈ V.Z, V.N x = ∑ x ∈ W.Z, W.N x := by
  let D := fun i => data H V W (A i) (v i) (w i)
  let a := fun e : Σ i, (A i).s.Occ (C i) =>
    (D e.1).arc ((A e.1).s.part (C e.1) e.2)
  obtain ⟨sw,_,opp⟩ := twins k inj two
  have pair (e) : Paired (a e) (a (sw e)) :=
    Sheet.pair (reads _ _ _ _ _ _) (reads _ _ _ _ _ _)
      (agree _ _ _ _ (opp e).2) (dis _ _ (opp e).1)
  have h := cancel a sw pair
  rw [Fintype.sum_sigma] at h
  have local_eq (i : ι) :
      ∑ j : (A i).s.Occ (C i), rot (a ⟨i,j⟩).Q (a ⟨i,j⟩).a (a ⟨i,j⟩).b =
      (∑ z ∈ (D i).v.Z, (D i).v.N z) - ∑ z ∈ (D i).w.Z, (D i).w.N z :=
    (D i).face_sum (C i)
  simp_rw [local_eq] at h
  rw [Finset.sum_sub_distrib] at h
  have l := V.total_sum A v fun x hx => cover x (Finset.mem_union.mpr (.inl hx))
  have r := W.total_sum A w fun x hx => cover x (Finset.mem_union.mpr (.inr hx))
  exact_mod_cast l.symm.trans ((sub_eq_zero.mp h).trans r)

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripFields
