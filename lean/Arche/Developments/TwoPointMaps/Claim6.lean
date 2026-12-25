import Arche.Developments.TwoPointMaps.Claim3

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.TwoPointMaps

/-!
Certificate for the claim `m6` of `dev.top.sierpinski.restore.two-point-maps`: the two problems.
-/

/-- The space `D`: the points 0 and 1, and all four subsets are open. -/
abbrev D : TopologicalSpace (Fin 2) := ⊥

theorem continuous_D {X : Type*} [t : TopologicalSpace X] (f : X → Fin 2) :
    Continuous[t, D] f ↔ IsOpen {x | f x = 1} ∧ IsClosed {x | f x = 1} := by
  rw [← isOpen_compl_iff, ← zeros_eq]
  constructor
  · intro h
    have := (@continuous_def _ _ t D f).1 h
    exact ⟨this {1} trivial, this {0} trivial⟩
  · rintro ⟨h1, h0⟩
    refine (@continuous_def _ _ t D f).2 fun V _ => ?_
    have : f ⁻¹' V = {x | f x = 1 ∧ 1 ∈ V} ∪ {x | f x = 0 ∧ 0 ∈ V} := by
      ext x
      obtain h | h : f x = 1 ∨ f x = 0 := by omega
      all_goals simp [h]
    rw [this]
    exact (h1.and isOpen_const).union (h0.and isOpen_const)

/-- The real numbers, where only the empty set and the whole are open and closed. -/
theorem line_maps (t : TopologicalSpace ℝ)
    (h : ∀ U : Set ℝ, IsOpen[t] U ∧ IsClosed[t] U ↔ U = ∅ ∨ U = univ) (f : ℝ → Fin 2) :
    Continuous[t, D] f ↔ f = (fun _ => 0) ∨ f = fun _ => 1 := by
  rw [@continuous_D _ t, h]
  refine or_congr ⟨fun k => funext fun x => ?_, ?_⟩ ⟨fun k => funext fun x => ?_, ?_⟩
  · have : ¬ f x = 1 := fun e => (k ▸ e : x ∈ (∅ : Set ℝ))
    omega
  · rintro rfl
    simp
  · exact (k ▸ mem_univ x : x ∈ {x | f x = 1})
  · rintro rfl
    simp

theorem line_clopen (U : Set ℝ) : IsOpen U ∧ IsClosed U ↔ U = ∅ ∨ U = univ :=
  and_comm.trans isClopen_iff

theorem top_clopen (U : Set ℝ) : IsOpen[⊤] U ∧ IsClosed[⊤] U ↔ U = ∅ ∨ U = univ := by
  rw [← @isOpen_compl_iff _ _ ⊤, TopologicalSpace.isOpen_top_iff, TopologicalSpace.isOpen_top_iff,
    compl_empty_iff, compl_univ_iff]
  tauto

section Orders
variable {X : Type*} (r : X → X → Prop)

/-- A map to 0 and 1 is rising if `x ≤ y` implies `f x ≤ f y`. -/
def Rising (f : X → Fin 2) : Prop := ∀ x y, r x y → f x ≤ f y

/-- The set contains with a point every larger one. -/
def Upward (U : Set X) : Prop := ∀ x ∈ U, ∀ y, r x y → y ∈ U

theorem rising_iff (f : X → Fin 2) : Rising r f ↔ Upward r {x | f x = 1} := by
  constructor
  · intro h x hx y k
    have := h x y k
    change f x = 1 at hx
    change f y = 1
    omega
  · intro h x y k
    have : f x = 1 → f y = 1 := fun hx => h x hx y k
    omega

/-- The sets that contain with a point every larger one are the open sets of a topology. -/
@[instance_reducible]
def upward : TopologicalSpace X where
  IsOpen := Upward r
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ hU hV x hx y k := ⟨hU x hx.1 y k, hV x hx.2 y k⟩
  isOpen_sUnion _ hF := by
    rintro x ⟨U, hU, hx⟩ y k
    exact ⟨U, hU, hF U hU x hx y k⟩

end Orders

theorem Claim6.certificate :
    -- (1) all four subsets of `D` are open
    ((∀ V : Set (Fin 2), IsOpen[D] V) ∧
      (∀ (X : Type*) [t : TopologicalSpace X], BijOn (fun f : X → Fin 2 => {x | f x = 1})
        {f | Continuous[t, D] f} {U | IsOpen U ∧ IsClosed U}) ∧
      -- the line, and the real numbers with two open sets only
      (∀ U : Set ℝ, IsOpen U ∧ IsClosed U ↔ U = ∅ ∨ U = univ) ∧
      (∀ f : ℝ → Fin 2, Continuous[inferInstance, D] f ↔ f = (fun _ => 0) ∨ f = fun _ => 1) ∧
      (∃ t : TopologicalSpace ℝ, (∀ U : Set ℝ, IsOpen[t] U ↔ U = ∅ ∨ U = univ) ∧
        (∀ f : ℝ → Fin 2, Continuous[t, D] f ↔ f = (fun _ => 0) ∨ f = fun _ => 1)) ∧
      -- the line has more open sets
      (∃ U : Set ℝ, IsOpen U ∧ U ≠ ∅ ∧ U ≠ univ) ∧
      -- all subsets of `X` are open
      ∀ (X : Type*) [t : TopologicalSpace X], (∀ U : Set X, IsOpen U) →
        (∀ f : X → Fin 2, Continuous[t, D] f) ∧
        (∀ U : Set X, ∃ f : X → Fin 2, Continuous[t, D] f ∧ {x | f x = 1} = U) ∧
        ∀ s : TopologicalSpace X, (∀ f : X → Fin 2, Continuous[s, D] f ↔ Continuous[t, D] f) →
          s = t) ∧
    -- (2) orders
    (∀ (X : Type*) (r : X → X → Prop), (∀ x, r x x) → (∀ x y z, r x y → r y z → r x z) →
      (∀ x y, r x y ↔ ∀ f, Rising r f → f x ≤ f y) ∧
      BijOn (fun f : X → Fin 2 => {x | f x = 1}) {f | Rising r f} {U | Upward r U} ∧
      ∃ t : TopologicalSpace X, (∀ U, IsOpen[t] U ↔ Upward r U) ∧
        ∀ F : Set (Set X), (∀ U ∈ F, IsOpen[t] U) → IsOpen[t] (⋂₀ F)) := by
  refine ⟨⟨fun _ => trivial, fun X t => ⟨fun f => (continuous_D f).1, fun f _ g _ => ones_inj,
      fun U hU => ⟨mark U, (continuous_D _).2 (by rwa [ones_mark]), ones_mark U⟩⟩, line_clopen,
      line_maps _ line_clopen, ⟨⊤, TopologicalSpace.isOpen_top_iff, line_maps ⊤ top_clopen⟩,
      ⟨Ioi 0, isOpen_Ioi, nonempty_Ioi.ne_empty, fun h =>
        lt_irrefl (0 : ℝ) (mem_Ioi.1 (h ▸ mem_univ (0 : ℝ)))⟩, fun X t h => ?_⟩, fun X r refl trans => ⟨fun x y =>
      ⟨fun k f hf => hf x y k, fun k => ?_⟩, ⟨fun f => (rising_iff r f).1, fun f _ g _ => ones_inj,
      fun U hU => ⟨mark U, (rising_iff r _).2 (by rwa [ones_mark]), ones_mark U⟩⟩, upward r,
      fun U => Iff.rfl, fun F hF x hx y k U hU => hF U hU x (hx U hU) y k⟩⟩
  · have all (f : X → Fin 2) : Continuous[t, D] f :=
      (continuous_D f).2 ⟨h _, isOpen_compl_iff.1 (h _)⟩
    refine ⟨all, fun U => ⟨mark U, all _, ones_mark U⟩, fun s hs =>
      TopologicalSpace.ext_iff.2 fun U => ⟨fun _ => h U, fun _ => ?_⟩⟩
    have := ((@continuous_D X s _).1 ((hs (mark U)).2 (all _))).1
    rwa [ones_mark] at this
  · -- the map that is 1 at all points above `x`
    have hf : Rising r (mark {z | r x z}) := (rising_iff r _).2 (by
      rw [ones_mark]
      exact fun y hy z hz => trans x y z hy hz)
    have := k _ hf
    have h1 : mark {z | r x z} x = 1 := (mark_one _ x).2 (refl x)
    exact (mark_one {z | r x z} y).1 (by omega)

end Arche.Developments.TwoPointMaps
