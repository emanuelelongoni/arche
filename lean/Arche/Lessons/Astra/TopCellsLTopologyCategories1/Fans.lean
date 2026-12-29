import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Cones

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Fans

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Faces Cones

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable (j : Fin (n+2)) (f : Fin (n+2) → Disk x (n+1))

/-- The maps on the faces agree because each sends its boundary to x. -/
theorem on_horn : ∃ U : C(Horn j,X), ∀ i, ∀ h : i ≠ j, ∀ y, U ⟨face i y,i,h,at_miss i y⟩ =
    (f i).1 y := by
  obtain ⟨b,hb⟩ := paste {i | i ≠ j} (fun i => (f i).1) (by
    intro i _ l _ y ei el
    by_cases e : l = i
    · subst l; rfl
    exact ((f i).2 _ (erase_mem e y ei el)).trans
      ((f l).2 _ (erase_mem (Ne.symm e) y el ei)).symm)
  exact ⟨b,fun i h y => (hb i h ⟨_,i,h,at_miss i y⟩ (at_miss _ _)).trans
    (congrArg (f i).1 (erase_face i y))⟩

lemma exists_fan : ∃ F : Disk x (n+1), ∀ i, i ≠ j → ∀ y, F.1 (tile j i y) = (f i).1 y := by
  obtain ⟨b,hb⟩ := on_horn j f
  let F := b.comp (chart j).symm.toContinuousMap
  have e (i) (m : i ≠ j) (y) : F (tile j i y) = (f i).1 y :=
    (congrArg b (Subtype.ext (up_tile j m y))).trans (hb i m y)
  refine ⟨⟨F,?_⟩,e⟩
  intro y m
  obtain ⟨i,h,z,rfl⟩ := tcover j y
  rw [e i h]
  apply (f i).2
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq h.symm
  have l := (up_tile j h z).symm.trans (up_edge j _ m)
  refine ⟨a,?_⟩
  rw [← at_left i z a,ha,l,at_miss]

def fan := (exists_fan j f).choose

lemma fan_tile {i : Fin (n+2)} (m : i ≠ j) (y) :
    (fan j f).1 (tile j i y) = (f i).1 y := (exists_fan j f).choose_spec i m y

lemma ext {g h : Disk x (n+1)}
    (e : ∀ i, i ≠ j → ∀ y, g.1 (tile j i y) = h.1 (tile j i y)) : g = h := by
  refine Subtype.ext (ContinuousMap.ext fun y => ?_)
  obtain ⟨i,m,z,rfl⟩ := tcover j y
  exact e i m z

lemma fan_same (g : Fin (n+2) → Disk x (n+1))
    (h : ∀ i, i ≠ j → f i = g i) : fan j f = fan j g := by
  apply ext j
  intro i e z
  rw [fan_tile _ _ e,fan_tile _ _ e,h i e]

lemma fan_null (h : ∀ i, i ≠ j → f i = emptyDisk x _) : fan j f = emptyDisk x _ := by
  apply ext j
  intro i e z
  rw [fan_tile _ _ e,h i e]
  rfl

lemma fan_deform (g : Fin (n+2) → Disk x (n+1))
    (h : ∀ i, (f i).1.HomotopicRel (g i).1 (rim (n+1))) :
    (fan j f).1.HomotopicRel (fan j g).1 (rim (n+1)) := by
  let H := fun i => (h i).some
  let a := ContinuousMap.const I x
  let p (i) : Disk a (n+1) :=
    ⟨(⟨fun z => H i (z.2,z.1),by fun_prop⟩ : C(Δ (n+1) × I,X)).curry,fun y m =>
      ContinuousMap.ext fun t => ((H i).eq_fst t m).trans ((f i).2 _ m)⟩
  let K := (fan j p).1
  refine ⟨⟨⟨⟨fun q => K q.2 q.1, by fun_prop⟩,fun y => ?_,fun y => ?_⟩,
    fun t y m => (DFunLike.congr_fun ((fan j p).2 _ m) t).trans ((fan j f).2 _ m).symm⟩⟩
  · obtain ⟨i,m,z,rfl⟩ := tcover j y
    change (fan j p).1 (tile j i z) 0 = _
    rw [fan_tile _ _ m,fan_tile _ _ m]
    exact (H i).apply_zero z
  · obtain ⟨i,m,z,rfl⟩ := tcover j y
    change (fan j p).1 (tile j i z) 1 = _
    rw [fan_tile _ _ m,fan_tile _ _ m]
    exact (H i).apply_one z

/-- Straight lines between inclusion and the coning map fix the rim. -/
theorem coning (τ : C(Δ (n+2),X)) (faces : ∀ i, τ.comp (face i) = (f i).1) :
    (f j).1.HomotopicRel (fan j f).1 (rim (n+1)) := by
  let u (p : I × Δ (n+1)) : Δ (n+2) :=
    ⟨(1-(p.1:ℝ)) • (face j p.2).1 + (p.1:ℝ) • (up j p.2).1,
      convex_splx _ (face j p.2).2 (up j p.2).2
        (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  have a (y) : u (0,y) = face j y := Subtype.ext (by simp [u])
  have b (y) : u (1,y) = up j y := Subtype.ext (by simp [u])
  refine ⟨⟨⟨⟨fun p => τ (u p),by unfold u;fun_prop⟩,
    fun y => (congrArg τ (a y)).trans (DFunLike.congr_fun (faces j) _),
    fun y => (congrArg τ (b y)).trans ?_⟩,fun t y m => ?_⟩⟩
  · obtain ⟨i,h,z,rfl⟩ := tcover j y
    rw [up_tile _ h,fan_tile _ _ h]
    exact DFunLike.congr_fun (faces i) z
  · have e : u (t,y) = face j y := by
      apply Subtype.ext
      change (1-(t:ℝ)) • (face j y).1 + (t:ℝ) • (up j y).1 = _
      rw [up_edge j y m,← add_smul,sub_add_cancel,one_smul]
    exact (congrArg τ e).trans (DFunLike.congr_fun (faces j) _)

/-- Filling a horn by the projection from a point outside the simplex. -/
theorem fill_horn : ∃ τ : C(Δ (n+2),X), ∀ i, i ≠ j → τ.comp (face i) = (f i).1 := by
  obtain ⟨U,h⟩ := on_horn j f
  obtain ⟨r,e⟩ := Arche.Lessons.SimplicialSets.Realisation.exists_retraction j
  let p : C(Δ (n+2),Horn j) := r
  refine ⟨U.comp p,fun i h' => ContinuousMap.ext fun z => ?_⟩
  have w : p (face i z) = ⟨_,i,h',at_miss i z⟩ := e ⟨_,i,h',at_miss i z⟩
  exact (congrArg U w).trans (h i h' z)
