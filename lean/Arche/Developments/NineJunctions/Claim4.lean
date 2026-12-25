import Arche.Lessons.First.W2Sequences.Networks

set_option autoImplicit false

namespace Arche.Developments.NineJunctions.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.sequences.graph.nine-junctions`, stated in the section
"Which wires may one choose?".

A network is a pair of maps `s t : E → V`. A set `T` of wires is a spanning tree if one can go from
each junction to each other one along wires of `T`, and no loop runs in `T`. The lemmas on removing
wires also serve the drills of the reading.
-/

open Finsupp Arche.Lessons.First.W2Sequences.Graph Arche.Lessons.First.W2Sequences.Networks

section Defs

variable {V E : Type*} (s t : E → V)

/-- One can go from `v` to `w` along wires of `S`, in either direction. -/
def Joined (S : Set E) (v w : V) : Prop := ∃ l, IsWalk s t v l w ∧ ∀ x ∈ l, x.1 ∈ S

/-- The network with all its junctions and only the wires of `S` is in one piece: there is a
junction, and one can go from each junction to each other one. -/
def OnePiece (S : Set E) : Prop := Nonempty V ∧ ∀ v w, Joined s t S v w

/-- A loop that uses only wires of `S`. -/
def HasLoop (S : Set E) : Prop := ∃ l, IsLoop s t l ∧ ∀ x ∈ l, x.1 ∈ S

/-- A spanning tree: it joins all junctions and contains no loop. -/
def IsTree (T : Set E) : Prop := OnePiece s t T ∧ ¬ HasLoop s t T

/-- The beginnings of the wires of `S`. -/
abbrev rs (S : Set E) : S → V := fun e => s e

end Defs

section Sub

variable {V E : Type*} {s t : E → V}

/-- Forget that a step runs in `S`. -/
def up {S : Set E} (x : S × Bool) : E × Bool := (x.1.1, x.2)

theorem walk_up {S : Set E} {l : List (S × Bool)} {v w : V} :
    IsWalk s t v (l.map up) w ↔ IsWalk (rs s S) (rs t S) v l w := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih => exact and_congr Iff.rfl ih

theorem exists_up {S : Set E} (l : List (E × Bool)) (h : ∀ x ∈ l, x.1 ∈ S) :
    ∃ l' : List (S × Bool), l'.map up = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨l', rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨(⟨x.1, h x List.mem_cons_self⟩, x.2) :: l', rfl⟩

theorem up_mem {S : Set E} (l : List (S × Bool)) : ∀ x ∈ l.map up, x.1 ∈ S := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact y.1.2

/-- Being joined along `S` is lying in the same piece of the network with the wires of `S`. -/
theorem joined_iff {S : Set E} {v w : V} : Joined s t S v w ↔
    Quotient.mk (comp (rs s S) (rs t S)) v = Quotient.mk (comp (rs s S) (rs t S)) w := by
  rw [same_component]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨l', rfl⟩ := exists_up l h
    exact ⟨l', walk_up.1 hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨l.map up, walk_up.2 hl, up_mem l⟩

/-- One piece means: the number of pieces is `1`. -/
theorem onePiece_iff {S : Set E} :
    OnePiece s t S ↔ Nat.card (Comp (rs s S) (rs t S)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨⟨v⟩, h⟩
    refine ⟨⟨?_⟩, ⟨Quotient.mk _ v⟩⟩
    rintro ⟨a⟩ ⟨b⟩
    exact joined_iff.1 (h a b)
  · rintro ⟨h, ⟨q⟩⟩
    exact ⟨⟨q.out⟩, fun v w => joined_iff.2 (Subsingleton.elim _ _)⟩

theorem hasLoop_iff {S : Set E} : HasLoop s t S ↔ ∃ l, IsLoop (rs s S) (rs t S) l := by
  have key (l : List (S × Bool)) : IsLoop s t (l.map up) ↔ IsLoop (rs s S) (rs t S) l := by
    have h1 : (l.map up).map Prod.fst = (l.map Prod.fst).map Subtype.val := by
      simp [List.map_map, Function.comp_def, up]
    unfold IsLoop
    rw [h1, List.nodup_map_iff Subtype.val_injective]
    simp only [walk_up, ne_eq, List.map_eq_nil_iff]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨l', rfl⟩ := exists_up l h
    exact ⟨l', (key l').1 hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨l.map up, (key l).2 hl, up_mem l⟩

theorem Joined.mono {S S' : Set E} (h : S ⊆ S') {v w : V} : Joined s t S v w → Joined s t S' v w :=
  fun ⟨l, hl, hs⟩ => ⟨l, hl, fun x hx => h (hs x hx)⟩

theorem OnePiece.mono {S S' : Set E} (h : S ⊆ S') (hS : OnePiece s t S) : OnePiece s t S' :=
  ⟨hS.1, fun v w => (hS.2 v w).mono h⟩

variable (k : Type*) [Field k]

/-- A current on the wires of `S` is a current on all wires, with `0` in the others. -/
theorem d_sub (S : Set E) (y : S →₀ k) :
    d s t k (y.mapDomain Subtype.val) = d (rs s S) (rs t S) k y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single e a => rw [mapDomain_single, d_single, d_single]

variable {k}

/-- If no loop runs in `S`, a current without piling up that is `0` outside `S` is `0`. -/
theorem zero_of_off [Finite V] [Finite E] {S : Set E} (hS : ¬ HasLoop s t S) {z : E →₀ k}
    (hz : z ∈ LinearMap.ker (d s t k)) (h : ∀ e, e ∉ S → z e = 0) : z = 0 := by
  classical
  have := Fintype.ofFinite S
  have hbot : H1 (rs s S) (rs t S) k = ⊥ := by
    by_contra h'
    exact hS (hasLoop_iff.2 (exists_loop h'))
  have hy : (z.comapDomain Subtype.val Subtype.val_injective.injOn).mapDomain
      (Subtype.val : S → E) = z := by
    refine mapDomain_comapDomain _ Subtype.val_injective _ fun e he => ?_
    rw [Subtype.range_coe]
    by_contra h'
    exact (Finsupp.mem_support_iff.1 he) (h e h')
  have h0 : z.comapDomain (Subtype.val : S → E) Subtype.val_injective.injOn ∈
      H1 (rs s S) (rs t S) k := by
    rw [LinearMap.mem_ker, ← d_sub, hy]
    exact hz
  rw [hbot, Submodule.mem_bot] at h0
  rw [← hy, h0, mapDomain_zero]

/-- If one piece remains and a current without piling up in the wires of `S` is not `0` in `e`, then
`e` can be removed from `S`. -/
theorem remove {S : Set E} (hS : OnePiece s t S) {z : E →₀ k}
    (hz : z ∈ LinearMap.ker (d s t k)) (h : ∀ e, e ∉ S → z e = 0) {e : E} (he : z e ≠ 0) :
    OnePiece s t (S \ {e}) := by
  classical
  set S' : Set E := S \ {e}
  -- send each junction to its piece in the network without `e`
  let q : V → Comp (rs s S') (rs t S') := Quotient.mk _
  let φ : (V →₀ k) →ₗ[k] (Comp (rs s S') (rs t S') →₀ k) :=
    linearCombination k fun v => single (q v) 1
  have hq (f : E) (hf : f ∈ S') : q (s f) = q (t f) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨⟨f, hf⟩, rfl, rfl⟩)
  have h1 : φ (d s t k z) = z e • (single (q (t e)) 1 - single (q (s e)) 1) := by
    rw [d, apply_linearCombination, linearCombination_apply, Finsupp.sum,
      Finset.sum_eq_single_of_mem e (Finsupp.mem_support_iff.2 he)]
    · simp [φ]
    · intro f hf hfe
      have hfS : f ∈ S := by
        by_contra h'
        exact (Finsupp.mem_support_iff.1 hf) (h f h')
      have := hq f ⟨hfS, hfe⟩
      simp [φ, this]
  have h2 : q (s e) = q (t e) := by
    rw [LinearMap.mem_ker.1 hz, map_zero, eq_comm, smul_eq_zero, sub_eq_zero] at h1
    exact ((Finsupp.single_left_inj one_ne_zero).1 (h1.resolve_left he)).symm
  have h3 (f : E) (hf : f ∈ S) : q (s f) = q (t f) := by
    by_cases hfe : f = e
    · rw [hfe, h2]
    · exact hq f ⟨hf, hfe⟩
  refine ⟨hS.1, fun v w => joined_iff.2 ?_⟩
  obtain ⟨l, hl, hs⟩ := hS.2 v w
  change q v = q w
  induction l generalizing v with
  | nil => cases hl; rfl
  | cons x l ih =>
    rw [← ih _ hl.2 fun y hy => hs y (List.mem_cons_of_mem _ hy), ← hl.1]
    have := h3 x.1 (hs x List.mem_cons_self)
    unfold src tgt
    split_ifs
    exacts [this, this.symm]

/-- From a loop one can take away any of its wires. -/
theorem remove_loop {S : Set E} (hS : OnePiece s t S) {l : List (E × Bool)} (hl : IsLoop s t l)
    (hs : ∀ x ∈ l, x.1 ∈ S) {x : E × Bool} (hx : x ∈ l) : OnePiece s t (S \ {x.1}) := by
  obtain ⟨-, ⟨v, hv⟩, hn⟩ := hl
  refine remove (k := ℚ) hS (walkSum_mem_H1 ℚ hv) (fun e he => walkSum_of_notMem ℚ fun h' => ?_)
    (walkSum_ne_zero_of_mem ℚ hn hx)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
  exact he (hs y hy)

/-- If no wire can be removed any more, a tree is left. -/
theorem tree_of_minimal {S : Set E} (hS : OnePiece s t S)
    (h : ∀ e ∈ S, ¬ OnePiece s t (S \ {e})) : IsTree s t S := by
  refine ⟨hS, fun ⟨l, hl, hs⟩ => ?_⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl.1
  exact h x.1 (hs x hx) (remove_loop hS hl hs hx)

/-- A tree has one wire less than there are junctions. -/
theorem card_tree [Fintype V] [Finite E] {T : Set E} (hT : IsTree s t T) :
    Nat.card T + 1 = Fintype.card V := by
  have := Fintype.ofFinite T
  have h1 := finrank_H1 (s := rs s T) (t := rs t T) ℚ
  have h2 : H1 (rs s T) (rs t T) ℚ = ⊥ := by
    by_contra h'
    exact hT.2 (hasLoop_iff.2 (exists_loop h'))
  rw [h2, finrank_bot, onePiece_iff.1 hT.1] at h1
  rw [Nat.card_eq_fintype_card]
  push_cast at h1
  omega

/-- A network in one piece, with all its wires. -/
theorem card_comp_univ (h : OnePiece s t Set.univ) : Nat.card (Comp s t) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  obtain ⟨⟨v⟩, h⟩ := h
  refine ⟨⟨?_⟩, ⟨Quotient.mk _ v⟩⟩
  rintro ⟨a⟩ ⟨b⟩
  obtain ⟨l, hl, -⟩ := h a b
  exact same_component.2 ⟨l, hl⟩

end Sub

/-- A linear map that kills only `0`, from a space of dimension `n` to the lists of `n` numbers, is
surjective. -/
theorem onto_of_injective {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype ι] (ρ : W →ₗ[k] (ι → k)) (hρ : Function.Injective ρ)
    (h : Module.finrank k W = Fintype.card ι) : Function.Surjective ρ :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.trans (Module.finrank_fintype_fun_eq_card k).symm)).1 hρ

/-- The map that reads the values of a current in the wires outside `T`. -/
def readOff {k E : Type*} [Field k] (W : Submodule k (E →₀ k)) (T : Set E) :
    W →ₗ[k] ({e // e ∉ T} → k) where
  toFun z e := (z : E →₀ k) e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Let `W` be a space of currents of dimension `n`, and let a current of `W` be known from its values
in `n` chosen wires. Then these values can be prescribed at will: the map that reads them goes from a
space of dimension `n` to a space of dimension `n` and kills only `0`. -/
theorem read_bijective {k E : Type*} [Field k] [Finite E] (W : Submodule k (E →₀ k)) (T : Set E)
    (inj : ∀ z ∈ W, ∀ z' ∈ W, (∀ e, e ∉ T → z e = z' e) → z = z')
    (hc : Nat.card {e // e ∉ T} = Module.finrank k W) :
    Function.Bijective (fun (z : W) (e : {e // e ∉ T}) => (z : E →₀ k) e) := by
  have := Fintype.ofFinite {e // e ∉ T}
  have hρ : Function.Injective (readOff W T) := fun z z' h =>
    Subtype.ext (inj z z.2 z' z'.2 fun e he => congrFun h ⟨e, he⟩)
  exact ⟨hρ, onto_of_injective (W := W) (ι := {e // e ∉ T}) (readOff W T) hρ
    (hc.symm.trans Nat.card_eq_fintype_card)⟩

/-- The claim `m4`, over any field `k`; the page has the real numbers. -/
theorem certificate (k V E : Type*) [Field k] [Fintype V] [Fintype E] (s t : E → V)
    (h1 : OnePiece s t Set.univ) :
    -- as long as there is a loop, a wire of it can be removed, and one piece remains
    (∀ S : Set E, OnePiece s t S → ∀ l, IsLoop s t l → (∀ x ∈ l, x.1 ∈ S) → ∀ x ∈ l,
      OnePiece s t (S \ {x.1})) ∧
    -- when no wire can be removed any more, a spanning tree is left; and there is one
    (∀ S : Set E, OnePiece s t S → (∀ e ∈ S, ¬ OnePiece s t (S \ {e})) → IsTree s t S) ∧
    (∃ T : Set E, IsTree s t T) ∧
    -- let `T` be a spanning tree
    ∀ T : Set E, IsTree s t T →
      -- it has `V - 1` wires, and `E - V + 1 = dim ker d` wires lie outside
      (Nat.card T + 1 = Fintype.card V ∧
        Nat.card {e // e ∉ T} = Module.finrank k (LinearMap.ker (d s t k))) ∧
      -- two currents without piling up that agree outside `T` are equal
      (∀ z ∈ LinearMap.ker (d s t k), ∀ z' ∈ LinearMap.ker (d s t k),
        (∀ e, e ∉ T → z e = z' e) → z = z') ∧
      -- reading the values outside `T` is a bijection from `ker d` to all assignments of numbers
      Function.Bijective
        (fun (z : LinearMap.ker (d s t k)) (e : {e // e ∉ T}) => (z : E →₀ k) e) := by
  classical
  refine ⟨fun S hS l hl hs x hx => remove_loop hS hl hs hx, fun S => tree_of_minimal, ?_, ?_⟩
  · obtain ⟨T, hT, hmin⟩ := (Set.toFinite {S : Set E | OnePiece s t S}).exists_minimal ⟨_, h1⟩
    refine ⟨T, tree_of_minimal hT fun e he h => ?_⟩
    exact (hmin h Set.sdiff_subset he).2 rfl
  · intro T hT
    have inj : ∀ z ∈ LinearMap.ker (d s t k), ∀ z' ∈ LinearMap.ker (d s t k),
        (∀ e, e ∉ T → z e = z' e) → z = z' := fun z hz z' hz' h =>
      sub_eq_zero.1 (zero_of_off hT.2 (sub_mem hz hz') fun e he => by simp [h e he])
    have hc : Nat.card {e // e ∉ T} = Module.finrank k (LinearMap.ker (d s t k)) := by
      have h2 := finrank_H1 (s := s) (t := t) k
      rw [card_comp_univ h1] at h2
      have h3 := card_tree hT
      have h4 := Fintype.card_subtype_compl (fun e => e ∈ T)
      have h5 := Fintype.card_subtype_le (fun e => e ∈ T)
      rw [Nat.card_eq_fintype_card] at h3 ⊢
      change _ = Module.finrank k (H1 s t k)
      have h6 : Fintype.card {e // e ∈ T} = Fintype.card T := rfl
      push_cast at h2
      omega
    refine ⟨⟨card_tree hT, hc⟩, inj, read_bijective _ T inj hc⟩

end Arche.Developments.NineJunctions.Claim4
