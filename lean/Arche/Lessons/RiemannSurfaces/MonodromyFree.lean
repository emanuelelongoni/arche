import Arche.Lessons.RiemannSurfaces.MonodromyTwo
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! A space that is the union of two simply connected open sets, whose intersection has `k + 1`
simply ordered pieces, has a free fundamental group on `k` loops. That they are free is seen from a
covering with the free group as the fibre, glued from the two sets. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyFree
noncomputable section
open Set Topology Filter FundamentalGroup Path.Homotopic.Quotient MonodromyTwo
open scoped unitInterval
set_option linter.unusedSectionVars false

section Bundle
variable {B : Type*} [TopologicalSpace B] {x y : B} {J : Type*} [Nonempty J] {U V : Set B}
  {S : J → Set B} (T : Strips U V S) {F : Type*} [TopologicalSpace F] [DiscreteTopology F]
  (g : J → Equiv.Perm F)

/-- The piece of the intersection that contains the point. -/
def idx (S : J → Set B) (x : B) : J := Classical.epsilon fun j => x ∈ S j

include T in
lemma idx_eq {j : J} (h : x ∈ S j) : idx S x = j :=
  T.disj _ _ x (Classical.epsilon_spec (p := fun j => x ∈ S j) ⟨j, h⟩) h

open Classical in
/-- The bundle with the fibre `F`, glued on the piece `S j` by the permutation `g j`. -/
def core : FiberBundleCore Bool B F where
  baseSet i := if i then U else V
  isOpen_baseSet i := by cases i <;> simp [T.oU, T.oV]
  indexAt x := decide (x ∈ U)
  mem_baseSet_at x := by
    by_cases h : x ∈ U
    · simp [h]
    · simpa [h] using (T.cover x).resolve_left h
  coordChange i j x w := if i = j then w else if i then g (idx S x) w else (g (idx S x)).symm w
  coordChange_self i x _ w := by simp
  continuousOn_coordChange i j := by
    by_cases h : i = j
    · simp only [h, ite_true]; exact continuous_snd.continuousOn
    · simp only [h, ite_false]
      rintro ⟨x, w⟩ ⟨hx, -⟩
      have m : x ∈ U ∧ x ∈ V := by
        cases i <;> cases j <;> simp_all
      obtain ⟨l, hl⟩ := T.inter x m.1 m.2
      have near : ∀ᶠ p : B × F in 𝓝 (x, w), p.1 ∈ S l :=
        continuous_fst.continuousAt.eventually ((T.oS l).mem_nhds hl)
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr
        (f := fun p : B × F => if i then g l p.2 else (g l).symm p.2) ?_ ?_)
      · cases i
        · exact (continuous_of_discreteTopology.comp continuous_snd).continuousAt
        · exact (continuous_of_discreteTopology.comp continuous_snd).continuousAt
      · filter_upwards [near] with p hp
        simp only [idx_eq T hp]
  coordChange_comp i j k x _ w := by
    cases i <;> cases j <;> cases k <;> simp

/-- The covering. -/
abbrev Tot := (core T g).TotalSpace

lemma cov : IsCoveringMap (core T g).proj :=
  FiberBundle.isCoveringMap (F := F) (E := (core T g).Fiber)

/-- The point over `x` with the coordinate `w` in the part over `U` (`i = true`) or `V`. -/
def point (i : Bool) (x : B) (w : F) : (core T g).proj ⁻¹' {x} :=
  ⟨⟨x, (core T g).coordChange i ((core T g).indexAt x) x w⟩, rfl⟩

lemma point_inj {i : Bool} (hx : x ∈ (core T g).baseSet i) {w w' : F}
    (h : point T g i x w = point T g i x w') : w = w' := by
  have h1 : (core T g).coordChange i ((core T g).indexAt x) x w =
      (core T g).coordChange i ((core T g).indexAt x) x w' := by
    have := congrArg Subtype.val h
    exact eq_of_heq (Bundle.TotalSpace.mk.inj this).2
  have m := (core T g).mem_baseSet_at x
  have := congrArg ((core T g).coordChange ((core T g).indexAt x) i x) h1
  rwa [(core T g).coordChange_comp _ _ _ x ⟨⟨hx, m⟩, hx⟩,
    (core T g).coordChange_comp _ _ _ x ⟨⟨hx, m⟩, hx⟩, (core T g).coordChange_self _ _ hx,
    (core T g).coordChange_self _ _ hx] at this

/-- Along a path in one of the sets the coordinate does not change. -/
lemma mono_within {i : Bool} {q : Path.Homotopic.Quotient x y}
    (h : Within ((core T g).baseSet i) q) (w : F) :
    (cov T g).monodromy q (point T g i x w) = point T g i y w := by
  obtain ⟨γ, hγ, rfl⟩ := h
  let e := (core T g).localTriv i
  have c : Continuous fun t => e.toOpenPartialHomeomorph.symm (γ t, w) := by
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop) fun t => ?_
    exact e.mem_target.mpr (hγ t)
  let Γ : C(I, Tot T g) := ⟨_, c⟩
  have hΓ (t : I) : Γ t = (point T g i (γ t) w).1 := rfl
  apply Subtype.ext
  rw [(cov T g).monodromy_eq_apply_one (γ := γ) (Γ := Γ) rfl (by rw [hΓ, γ.source]), hΓ, γ.target]

/-- On the piece `S j` the coordinates are related by `g j`. -/
lemma point_change {j : J} (h : x ∈ S j) (w : F) : point T g true x w = point T g false x (g j w) := by
  have hU := (T.sub j h).1
  apply Subtype.ext
  simp only [point, core, hU, decide_true, idx_eq T h]
  simp

/-- The effect of crossing the piece `S j`. -/
lemma mono_cross {j : J} {q : Path.Homotopic.Quotient x y} (h : Cross U V S j q) (w : F) :
    (cov T g).monodromy q (point T g true x w) = point T g false y (g j w) := by
  obtain ⟨m, hm, a, b, ha, hb, rfl⟩ := h
  rw [(cov T g).monodromy_trans_apply, mono_within T g (i := true) ha,
    point_change T g hm, mono_within T g (i := false) hb]

lemma mono_symm {q : Path.Homotopic.Quotient x y} {a : (core T g).proj ⁻¹' {x}}
    {b : (core T g).proj ⁻¹' {y}} (h : (cov T g).monodromy q a = b) :
    (cov T g).monodromy q.symm b = a := by
  rw [← h, ← (cov T g).monodromy_trans_apply, trans_symm, (cov T g).monodromy_refl]
  rfl

end Bundle

section
variable {B : Type*} [TopologicalSpace B] {u v : B} {U V : Set B} {k : ℕ} {S : Fin (k + 1) → Set B} (T : Strips U V S)
  {e : Fin (k + 1) → Path.Homotopic.Quotient u v} (he : ∀ j, Cross U V S j (e j))

/-- The loop that goes down through the piece `i + 1` and up through the piece `i`. -/
def turnLoop (e : Fin (k + 1) → Path.Homotopic.Quotient u v) (i : Fin k) : FundamentalGroup B u :=
  fromPath ((e i.succ).trans (e i.castSucc).symm)

/-- The product of all the loops, in the order of Mathlib. -/
lemma prod_loops (e : Fin (k + 1) → Path.Homotopic.Quotient u v) :
    (List.ofFn (turnLoop e)).prod = fromPath ((e (Fin.last k)).trans (e 0).symm) := by
  induction k with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; exact congrArg fromPath (trans_symm _).symm
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    have := ih fun j => e j.castSucc
    rw [show (List.ofFn fun i : Fin k => turnLoop e i.castSucc).prod = _ from this]
    refine congrArg fromPath ?_
    change ((e _).trans (e _).symm).trans ((e _).trans (e _).symm) = _
    rw [trans_assoc, ← trans_assoc (Path.Homotopic.Quotient.symm _)]
    rw [show (Fin.last k).castSucc = (Fin.last k).castSucc from rfl, symm_trans, refl_trans]
    rfl

include T he in
/-- The loops generate the group freely. -/
theorem free (hu : u ∈ U) (hv : v ∈ V) : Function.Bijective (FreeGroup.lift (turnLoop e)) := by
  constructor
  · -- the covering with the free group as the fibre
    let _ : TopologicalSpace (FreeGroup (Fin k)) := ⊥
    have : DiscreteTopology (FreeGroup (Fin k)) := ⟨rfl⟩
    let g : Fin (k + 1) → Equiv.Perm (FreeGroup (Fin k)) := fun j =>
      Equiv.mulLeft (Fin.partialProd FreeGroup.of j)
    have gen (i : Fin k) (a) : (cov T g).monodromyPerm u (turnLoop e i) (point T g true u a) =
        point T g true u (FreeGroup.of i * a) := by
      have h1 := mono_cross T g (he i.succ) a
      have h2 := mono_symm T g (mono_cross T g (he i.castSucc) (FreeGroup.of i * a))
      have h3 : g i.castSucc (FreeGroup.of i * a) = g i.succ a := by
        simp only [g, Equiv.coe_mulLeft, Fin.partialProd_succ, mul_assoc]
      rw [h3] at h2
      rw [IsCoveringMap.coe_monodromyPerm]
      exact ((cov T g).monodromy_trans_apply _ _ _).trans ((congrArg _ h1).trans h2)
    have all (w a : FreeGroup (Fin k)) : (cov T g).monodromyPerm u (FreeGroup.lift (turnLoop e) w)
        (point T g true u a) = point T g true u (w * a) := by
      induction w using FreeGroup.induction_on generalizing a with
      | one => simp
      | of i => rw [FreeGroup.lift_apply_of]; exact gen i a
      | inv_of i _ =>
        rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, FreeGroup.lift_apply_of, gen, mul_inv_cancel_left]
      | mul x y hx hy => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
    rw [injective_iff_map_eq_one]
    intro w hw
    have := all w 1
    rw [hw, map_one, Equiv.Perm.one_apply, mul_one] at this
    exact (point_inj T g (i := true) hu this).symm
  · rw [← MonoidHom.range_eq_top]
    refine generate T hu hv he (fun i j => ?_) 0
    -- each loop through two pieces is a product of the given loops
    have zero (i : Fin (k + 1)) : fromPath ((e i).trans (e 0).symm) ∈ (FreeGroup.lift (turnLoop e)).range := by
      induction i using Fin.induction with
      | zero => rw [trans_symm]; exact Subgroup.one_mem _
      | succ i ih =>
        have m : fromPath ((e i.succ).trans (e i.castSucc).symm) ∈
            (FreeGroup.lift (turnLoop e)).range := ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
        have := mem_trans m ih
        convert this using 2
        rw [trans_assoc, ← trans_assoc (Path.Homotopic.Quotient.symm _), symm_trans, refl_trans]
    have := mem_trans (zero i) (Subgroup.inv_mem _ (zero j))
    convert this using 2
    change _ = Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.symm _)
    have s : ((e j).trans (e 0).symm).symm = (e 0).trans (e j).symm := by
      generalize e j = a; generalize e 0 = b
      obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
      exact congrArg Path.Homotopic.Quotient.mk (by simp)
    rw [s, trans_assoc, ← trans_assoc (Path.Homotopic.Quotient.symm _), symm_trans, refl_trans]

end

end
end Arche.Lessons.RiemannSurfaces.MonodromyFree
