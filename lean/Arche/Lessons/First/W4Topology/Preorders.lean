import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Topologies closed under all intersections are the same as preorders. -/

namespace Arche.Lessons.First.W4Topology.Preorders

open Set Topology

variable {X Y : Type*}

/-- A reflexive and transitive relation. -/
def IsPre (r : X → X → Prop) : Prop :=
  (∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r x z

/-- An up-set of a relation. -/
def IsUp (r : X → X → Prop) (U : Set X) : Prop :=
  ∀ x y, x ∈ U → r x y → y ∈ U

/-- `x ≼ y`: every open set that contains `x` contains `y`. -/
def Spec (t : TopologicalSpace X) (x y : X) : Prop :=
  ∀ U : Set X, IsOpen[t] U → x ∈ U → y ∈ U

/-- The intersection of every family of open sets is open. -/
def InterClosed (t : TopologicalSpace X) : Prop :=
  ∀ S : Set (Set X), (∀ U ∈ S, IsOpen[t] U) → IsOpen[t] (⋂₀ S)

/-- Step 1: `≼` is reflexive and transitive in every space. -/
theorem spec_isPre (t : TopologicalSpace X) : IsPre (Spec t) :=
  ⟨fun _ _ _ hx => hx, fun _ _ _ hxy hyz U hU hx => hyz U hU (hxy U hU hx)⟩

/-- Step 1: `x ≼ y` says that `x` lies in the closure of `{y}`. -/
theorem spec_iff_mem_closure (t : TopologicalSpace X) (x y : X) :
    Spec t x y ↔ x ∈ @closure X t {y} := by
  rw [@mem_closure_iff X t]
  constructor
  · intro h U hU hx
    exact ⟨y, h U hU hx, rfl⟩
  · intro h U hU hx
    obtain ⟨z, hz, rfl⟩ := h U hU hx
    exact hz

/-- Step 2: an intersection of up-sets is an up-set. -/
theorem isUp_sInter (r : X → X → Prop) (S : Set (Set X)) (h : ∀ U ∈ S, IsUp r U) :
    IsUp r (⋂₀ S) :=
  fun x y hx hxy U hU => h U hU x y (hx U hU) hxy

/-- Step 2: the up-sets form a topology. -/
@[instance_reducible]
def upTop (r : X → X → Prop) : TopologicalSpace X where
  IsOpen := IsUp r
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ hU hV x y hx hxy => ⟨hU x y hx.1 hxy, hV x y hx.2 hxy⟩
  isOpen_sUnion := fun _ h x y ⟨U, hU, hx⟩ hxy => ⟨U, hU, h U hU x y hx hxy⟩

theorem upTop_interClosed (r : X → X → Prop) : InterClosed (upTop r) :=
  isUp_sInter r

/-- Step 2: the specialisation preorder of the up-set topology is the given preorder. -/
theorem spec_upTop {r : X → X → Prop} (hr : IsPre r) : Spec (upTop r) = r := by
  funext x y
  apply propext
  constructor
  · intro h
    have hup : IsUp r {z | r x z} := fun a b ha hab => hr.2 x a b ha hab
    exact h {z | r x z} hup (hr.1 x)
  · intro hxy U hU hx
    exact hU x y hx hxy

/-- Step 3: in every space an open set is an up-set of `≼`. -/
theorem isUp_of_isOpen (t : TopologicalSpace X) {U : Set X} (hU : IsOpen[t] U) :
    IsUp (Spec t) U :=
  fun _ _ hx hxy => hxy U hU hx

/-- The intersection of all open sets that contain `x`. -/
def smallest (t : TopologicalSpace X) (x : X) : Set X :=
  ⋂₀ {U | IsOpen[t] U ∧ x ∈ U}

theorem mem_smallest (t : TopologicalSpace X) (x y : X) :
    y ∈ smallest t x ↔ Spec t x y :=
  ⟨fun h U hU hx => h U ⟨hU, hx⟩, fun h U hU => h U hU.1 hU.2⟩

theorem isOpen_smallest {t : TopologicalSpace X} (ht : InterClosed t) (x : X) :
    IsOpen[t] (smallest t x) :=
  ht _ fun _ hU => hU.1

/-- Step 3: with all intersections open, the open sets are the up-sets of `≼`. -/
theorem isOpen_iff_isUp {t : TopologicalSpace X} (ht : InterClosed t) (U : Set X) :
    IsOpen[t] U ↔ IsUp (Spec t) U := by
  refine ⟨isUp_of_isOpen t, fun hU => ?_⟩
  have hsub : ∀ x ∈ U, smallest t x ⊆ U :=
    fun x hx y hy => hU x y hx ((mem_smallest t x y).1 hy)
  have hunion : U = ⋃₀ (smallest t '' U) := by
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, (mem_smallest t y y).2 ((spec_isPre t).1 y)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact hsub x hx hy
  rw [hunion]
  apply @isOpen_sUnion X t
  rintro _ ⟨x, _, rfl⟩
  exact isOpen_smallest ht x

theorem upTop_spec {t : TopologicalSpace X} (ht : InterClosed t) : upTop (Spec t) = t := by
  apply TopologicalSpace.ext
  funext U
  exact propext (isOpen_iff_isUp ht U).symm

/-- Preorders on `X` correspond one to one to the topologies closed under all intersections. -/
def preorderEquiv (X : Type*) :
    {r : X → X → Prop // IsPre r} ≃ {t : TopologicalSpace X // InterClosed t} where
  toFun r := ⟨upTop r.1, upTop_interClosed r.1⟩
  invFun t := ⟨Spec t.1, spec_isPre t.1⟩
  left_inv r := Subtype.ext (spec_upTop r.2)
  right_inv t := Subtype.ext (upTop_spec t.2)

/-- On a finite set every intersection of open sets is an intersection of finitely many. -/
theorem interClosed_of_finite [Finite X] (t : TopologicalSpace X) : InterClosed t := by
  intro S hS
  exact @Set.Finite.isOpen_sInter X t S (Set.toFinite S) hS

/-- Step 4: a continuous map between any two spaces is monotone. -/
theorem monotone_of_continuous (t : TopologicalSpace X) (s : TopologicalSpace Y) {f : X → Y}
    (hf : Continuous[t, s] f) (x y : X) (hxy : Spec t x y) : Spec s (f x) (f y) :=
  fun V hV hx => hxy (f ⁻¹' V) (hf.isOpen_preimage V hV) hx

/-- Step 4: between spaces with all intersections a monotone map is continuous. -/
theorem continuous_of_monotone {t : TopologicalSpace X} {s : TopologicalSpace Y}
    (ht : InterClosed t) {f : X → Y}
    (hf : ∀ x y, Spec t x y → Spec s (f x) (f y)) : Continuous[t, s] f := by
  refine @Continuous.mk X Y t s f fun V hV => ?_
  have hup : IsUp (Spec t) (f ⁻¹' V) :=
    fun x y hx hxy => isUp_of_isOpen s hV (f x) (f y) hx (hf x y hxy)
  exact (isOpen_iff_isUp ht _).2 hup

/-- Step 5: `x ≼ y` and `y ≼ x` hold together exactly if no open set contains exactly one. -/
theorem spec_both_iff (t : TopologicalSpace X) (x y : X) :
    (Spec t x y ∧ Spec t y x) ↔ ¬ ∃ U, IsOpen[t] U ∧ Xor (x ∈ U) (y ∈ U) := by
  constructor
  · rintro ⟨h, h'⟩ ⟨U, hU, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact hy (h U hU hx)
    · exact hx (h' U hU hy)
  · intro h
    refine ⟨fun U hU hx => ?_, fun U hU hy => ?_⟩
    · by_contra hy
      exact h ⟨U, hU, Or.inl ⟨hx, hy⟩⟩
    · by_contra hx
      exact h ⟨U, hU, Or.inr ⟨hy, hx⟩⟩

/-- Step 5: a space is `T₀` if and only if `≼` is antisymmetric. -/
theorem t0_iff (t : TopologicalSpace X) :
    @T0Space X t ↔ ∀ x y, Spec t x y → Spec t y x → x = y := by
  rw [@t0Space_iff_exists_isOpen_xor_mem X t]
  constructor
  · intro h x y hxy hyx
    by_contra hne
    exact (spec_both_iff t x y).1 ⟨hxy, hyx⟩ (h hne)
  · intro h x y hne
    by_contra hno
    obtain ⟨hxy, hyx⟩ := (spec_both_iff t x y).2 hno
    exact hne (h x y hxy hyx)

/-- Certifies `top.nearness.preorders.proof`: the preorder of a space and its reading by closures,
parts (a) to (d), the one-to-one correspondence, and the remark on finite sets. -/
theorem preorders (X : Type*) :
    (∀ t : TopologicalSpace X, IsPre (Spec t) ∧
      ∀ x y, Spec t x y ↔ x ∈ @closure X t {y}) ∧
    (∀ r : X → X → Prop, IsPre r → ∃ t : TopologicalSpace X,
      (∀ U, IsOpen[t] U ↔ IsUp r U) ∧ InterClosed t ∧ Spec t = r) ∧
    (∀ t : TopologicalSpace X, InterClosed t → ∀ U, IsOpen[t] U ↔ IsUp (Spec t) U) ∧
    (∃ e : {r : X → X → Prop // IsPre r} ≃ {t : TopologicalSpace X // InterClosed t},
      (∀ r U, IsOpen[(e r).1] U ↔ IsUp r.1 U) ∧ ∀ t, (e.symm t).1 = Spec t.1) ∧
    (Finite X → ∀ t : TopologicalSpace X, InterClosed t) ∧
    (∀ (Y : Type*) (t : TopologicalSpace X) (s : TopologicalSpace Y) (f : X → Y),
      (Continuous[t, s] f → ∀ x y, Spec t x y → Spec s (f x) (f y)) ∧
      (InterClosed t → InterClosed s →
        (Continuous[t, s] f ↔ ∀ x y, Spec t x y → Spec s (f x) (f y)))) ∧
    (∀ t : TopologicalSpace X, @T0Space X t ↔ ∀ x y, Spec t x y → Spec t y x → x = y) :=
  ⟨fun t => ⟨spec_isPre t, spec_iff_mem_closure t⟩,
    fun r hr => ⟨upTop r, fun _ => Iff.rfl, upTop_interClosed r, spec_upTop hr⟩,
    fun _ ht => isOpen_iff_isUp ht,
    ⟨preorderEquiv X, fun _ _ => Iff.rfl, fun _ => rfl⟩,
    fun _ t => interClosed_of_finite t,
    fun _ t s _ => ⟨monotone_of_continuous t s,
      fun ht _ => ⟨monotone_of_continuous t s, continuous_of_monotone ht⟩⟩,
    t0_iff⟩

/-! ### The refuted claim -/

/-- The usual topology of the real line. -/
abbrev usual : TopologicalSpace ℝ := inferInstance

/-- If each point can be separated from each other point by an open set around the first, then
`≼` is equality. -/
theorem spec_iff_eq_of_separated (t : TopologicalSpace X)
    (h : ∀ x y : X, x ≠ y → ∃ U, IsOpen[t] U ∧ x ∈ U ∧ y ∉ U) (x y : X) :
    Spec t x y ↔ x = y := by
  constructor
  · intro hxy
    by_contra hne
    obtain ⟨U, hU, hx, hy⟩ := h x y hne
    exact hy (hxy U hU hx)
  · rintro rfl
    exact (spec_isPre t).1 x

theorem usual_spec (x y : ℝ) : Spec usual x y ↔ x = y := by
  refine spec_iff_eq_of_separated usual (fun x y hne => ?_) x y
  refine ⟨Metric.ball x (dist y x), Metric.isOpen_ball,
    Metric.mem_ball_self (dist_pos.2 hne.symm), ?_⟩
  simp

theorem discrete_spec (x y : ℝ) : Spec ⊥ x y ↔ x = y :=
  spec_iff_eq_of_separated ⊥ (fun x _ hne => ⟨{x}, trivial, rfl, fun h => hne h.symm⟩) x y

theorem not_isOpen_zero : ¬ IsOpen[usual] ({0} : Set ℝ) := by
  intro h
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 h 0 rfl
  have : e / 2 ∈ ({0} : Set ℝ) := hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h0 : e / 2 = 0 := this
  linarith

/-- Certifies `top.nearness.false-specialisation.witness`: the usual and the discrete topology on
the real line have the same preorder, namely equality, and `{0}` is open only in the second. The
intersection of all usual open sets around `0` is `{0}`, whereas in a finite space the set of all
`y` with `x ≼ y` is open and is contained in each open set around `x`. The last clause is the
corrected claim. -/
theorem false_specialisation :
    (¬ ∀ (X : Type) (t s : TopologicalSpace X), Spec t = Spec s → t = s) ∧
    (∀ x y : ℝ, (Spec usual x y ↔ x = y) ∧ (Spec ⊥ x y ↔ x = y)) ∧
    IsOpen[⊥] ({0} : Set ℝ) ∧ ¬ IsOpen[usual] ({0} : Set ℝ) ∧
    ⋂₀ {U : Set ℝ | IsOpen[usual] U ∧ 0 ∈ U} = {0} ∧
    (∀ (X : Type*) [Finite X] (t : TopologicalSpace X) (x : X), IsOpen[t] {y | Spec t x y} ∧
      x ∈ {y | Spec t x y} ∧ ∀ U, IsOpen[t] U → x ∈ U → {y | Spec t x y} ⊆ U) ∧
    (∀ (X : Type*) (t s : TopologicalSpace X), (Finite X ∨ InterClosed t ∧ InterClosed s) →
      Spec t = Spec s → t = s) := by
  refine ⟨fun h => ?_, fun x y => ⟨usual_spec x y, discrete_spec x y⟩, trivial, not_isOpen_zero,
    ?_, ?_, ?_⟩
  · have heq : usual = ⊥ := h ℝ usual ⊥ (by
      funext x y
      exact propext ((usual_spec x y).trans (discrete_spec x y).symm))
    apply not_isOpen_zero
    rw [heq]
    trivial
  · ext y
    exact (mem_smallest usual 0 y).trans ((usual_spec 0 y).trans eq_comm)
  · intro X _ t x
    refine ⟨?_, (spec_isPre t).1 x, fun U hU hx y hy => hy U hU hx⟩
    have : {y | Spec t x y} = smallest t x := by
      ext y
      exact (mem_smallest t x y).symm
    rw [this]
    exact isOpen_smallest (interClosed_of_finite t) x
  · intro X t s h hts
    have h' : InterClosed t ∧ InterClosed s :=
      h.elim (fun _ => ⟨interClosed_of_finite t, interClosed_of_finite s⟩) id
    rw [← upTop_spec h'.1, ← upTop_spec h'.2, hts]

end Arche.Lessons.First.W4Topology.Preorders
