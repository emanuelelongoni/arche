import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Face
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Collar
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Paths

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Core
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open CategoryTheory Rims Borders Round Equation Rays Paths

open scoped Classical in
/-- Retract the square collars to their ends on the core. -/
def squeeze (x : unitInterval × P n) : Plane :=
  if h : ∃ i : Rim n, coreGap i x.2.val < 0 then
    Collar.slide h.choose 1 x.1 x.2.val
  else x.2.val

lemma squeeze_core (x : unitInterval × P n) (h : x.2.val ∈ core n) : squeeze x = x.2.val := by
  have ne : ¬∃ i : Rim n, coreGap i x.2.val < 0 := by
    rintro ⟨i,hi⟩
    exact (h i).not_gt hi
  rw [squeeze,dite_eq_right ne]

lemma squeeze_ring (x : unitInterval × P n) (i : Rim n) (h : coreGap i x.2.val ≤ 0) :
    squeeze x = Collar.slide i 1 x.1 x.2.val := by
  unfold squeeze
  split
  next e =>
    have eq : e.choose = i := by
      by_contra ne
      exact h.not_gt (separated _ ne e.choose_spec.le)
    rw [eq]
  next ne =>
    have z := h.antisymm (le_of_not_gt fun l => ne ⟨i,l⟩)
    exact (Collar.keep_core i x.1 z).symm

lemma squeeze_cont (n : ℕ) : Continuous (squeeze (n := n)) := by
  let W : Option (Rim n) → Set (unitInterval × P n) := fun j =>
    j.elim {x | x.2.val ∈ core n} fun i => {x | coreGap i x.2.val ≤ 0}
  refine (locallyFinite_of_finite W).continuous ?_ ?_ ?_
  · apply eq_univ_iff_forall.mpr
    intro x
    apply mem_iUnion.mpr
    by_cases h : x.2.val ∈ core n
    · exact ⟨none,h⟩
    change ¬∀ i : Rim n, 0 ≤ coreGap i x.2.val at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨some i,hi.le⟩
  · intro j
    cases j with
    | none => exact (core_closed n).preimage (continuous_subtypeVal.comp continuous_snd)
    | some i =>
      exact isClosed_le (by fun_prop : Continuous (fun x : unitInterval × P n =>
        coreGap i x.2.val)) continuous_const
  · intro j
    cases j with
    | none =>
      have c : Continuous (fun x : unitInterval × P n => x.2.val) := by fun_prop
      exact c.continuousOn.congr (fun x hx => squeeze_core x hx)
    | some i =>
      refine ContinuousOn.congr (f := fun x : unitInterval × P n =>
        Collar.slide i 1 x.1 x.2.val) ?_ (fun x hx => squeeze_ring x i hx)
      intro x hx
      have nz := (Collar.rho_pos i x.2.property hx).ne'
      apply ContinuousAt.continuousWithinAt
      unfold Collar.slide
      fun_prop (disch := exact nz)

lemma squeeze_mem (x : unitInterval × P n) : squeeze x ∈ P n := by
  unfold squeeze
  split
  next h => exact Collar.slide_mem _ _ _ x.2.property h.choose_spec.le
  next => exact x.2.property

lemma squeeze_init (q : P n) : squeeze (0,q) = q.val := by
  unfold squeeze
  split
  · exact Collar.slide_init _ _ _
  · rfl

lemma squeeze_last (q : P n) : squeeze (1,q) ∈ core n := by
  unfold squeeze
  split
  next h => exact Collar.to_core _ q.property h.choose_spec.le
  next h => exact fun i => le_of_not_gt fun e => h ⟨i,e⟩

def shrink (n : ℕ) : C(P n,core n) :=
  ⟨fun q => ⟨_,squeeze_last q⟩,((squeeze_cont n).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def insertCore (n : ℕ) : C(core n,P n) := ContinuousMap.inclusion (core_P n)
def start (n : ℕ) : core n := ⟨base,Face.base_core n⟩

lemma shrink_insert (q : core n) : shrink n (insertCore n q) = q :=
  Subtype.ext (squeeze_core _ q.property)

lemma insert_shrink : (ContinuousMap.id (P n)).Homotopic ((insertCore n).comp (shrink n)) :=
  ⟨{ toFun := fun x => ⟨squeeze x,squeeze_mem x⟩
     continuous_toFun := (squeeze_cont n).subtype_mk _
     map_zero_left := fun q => Subtype.ext (squeeze_init q)
     map_one_left := fun _ => rfl }⟩

section Retraction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma represent {x : X} (g : FundamentalGroup X x) :
    ∃ p : Path x x, FundamentalGroup.fromArrow (arr p) = g := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  exact ⟨p,congrArg FundamentalGroup.fromPath hp⟩

/-- A based deformation retraction identifies the groups by the
actual inclusion, including the representative paths of the generators. -/
theorem retract_group (f : C(X,Y)) (r : C(Y,X)) (left : ∀ x, r (f x) = x)
    (H : (ContinuousMap.id Y).Homotopy (f.comp r)) (x : X) (fix : ∀ t, H (t,f x) = f x) :
    Bijective (FundamentalGroup.map f x) := by
  constructor
  · intro a b eq
    obtain ⟨p,rfl⟩ := represent a
    obtain ⟨q,rfl⟩ := represent b
    have e : arr (p.map f.continuous) = arr (q.map f.continuous) :=
      congrArg FundamentalGroup.toArrow eq
    have id : ContinuousMap.id X = r.comp f := ContinuousMap.ext fun y => (left y).symm
    have h : (ContinuousMap.id X).Homotopic (r.comp f) := id ▸ ContinuousMap.Homotopic.refl _
    have c := move h p q (eq_iff.mpr ((eq_iff.mp e).map r))
    exact congrArg FundamentalGroup.fromArrow c
  · intro b
    obtain ⟨p,rfl⟩ := represent b
    let q := (p.map r.continuous).cast (left x).symm (left x).symm
    refine ⟨FundamentalGroup.fromArrow (arr q),?_⟩
    have h : p.Homotopic (q.map f.continuous) := by
      refine ⟨{ toFun := fun z => H (z.1,p z.2)
                continuous_toFun := by fun_prop
                map_zero_left := fun t => H.apply_zero (p t)
                map_one_left := fun t => H.apply_one (p t)
                prop' := ?_ }⟩
      intro t a ha
      rcases ha with h|h
      · change a = 0 at h
        subst a
        simp [fix]
      · change a = 1 at h
        subst a
        simp [fix]
    exact congrArg FundamentalGroup.fromArrow (eq_iff.mpr h.symm)

end Retraction

def coreEquiv (n : ℕ) :
    FundamentalGroup (core n) (start n) ≃* FundamentalGroup (P n) (insertCore n (start n)) :=
  MulEquiv.ofBijective _ (retract_group (insertCore n) (shrink n) shrink_insert
    { toFun := fun x => ⟨squeeze x,squeeze_mem x⟩
      continuous_toFun := (squeeze_cont n).subtype_mk _
      map_zero_left := fun q => Subtype.ext (squeeze_init q)
      map_one_left := fun _ => rfl } (start n)
      (fun t => Subtype.ext (squeeze_core (t,insertCore n (start n)) (start n).property)))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Core
