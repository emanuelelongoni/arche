import Arche.Lessons.Next.N12Walks.TreeLayers
import TauCeti.Algebra.Cluster.ExchangeGraph

/-!
# A new street can make a return more likely

A blind alley at home. The tree with three streets at every corner is the graph of the reduced words
in three letters, `TauCeti.Mutation.mutationTree (Fin 3)`; that it is a tree is proved in TauCeti.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.MoreStreets
open MeasureTheory Set GraphWalk FewerStreets

/-- `G'` arises from `G` by one new edge, which begins at a vertex `x` of `G` and ends at `y`; every
vertex of `G'` other than `y` is a vertex of `G`. So `y` may be new. -/
def AddsStreet {V V' : Type*} (G : SimpleGraph V) (G' : SimpleGraph V') (φ : V ↪ V') : Prop :=
  ∃ (x : V) (y : V'), G'.edgeSet = insert s(φ x, y) (Sym2.map φ '' G.edgeSet) ∧
    s(φ x, y) ∉ Sym2.map φ '' G.edgeSet ∧ ∀ v, v ∈ range φ ∨ v = y

/-- The claim `prob.walks.false-more-streets`: the chance to return to `a` is after the addition of a
street at most as large as before. -/
def Claim : Prop :=
  ∀ (V V' : Type) [Infinite V] (G : SimpleGraph V) (G' : SimpleGraph V') [LF G] [LF G']
    (φ : V ↪ V') (a : V), G.Connected → G'.Connected → AddsStreet G G' φ →
    ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
      (X : ℕ → Ω → V) (Y : ℕ → Ω' → V'), IsWalk G a P X → IsWalk G' (φ a) Q Y →
      Q.real (returns Y (φ a)) ≤ P.real (returns X a)

variable {V : Type*}

/-- The graph `G` with a new vertex `none`, which is connected with `a` only. -/
def alley (G : SimpleGraph V) (a : V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | some x, none => x = a
    | none, some y => y = a
    | none, none => False
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by rintro (_ | x) h <;> first | exact h | exact G.loopless.irrefl _ h⟩

variable (G : SimpleGraph V) (a : V)

instance [LF G] : LF (alley G a) := ⟨fun x => by
  cases x with
  | none => exact (Set.finite_singleton (some a)).subset (by
      rintro (_ | y) h
      · exact h.elim
      · exact congrArg some h)
  | some x => exact ((Set.finite_singleton none).union ((LF.fin (G := G) x).image some)).subset (by
      rintro (_ | y) h
      · exact Or.inl rfl
      · exact Or.inr ⟨y, h, rfl⟩)⟩

lemma alley_adds : AddsStreet G (alley G a) Function.Embedding.some := by
  refine ⟨a, none, ?_, ?_, ?_⟩
  · ext e
    induction e with | _ x y => ?_
    constructor
    · intro h
      rcases x with _ | x <;> rcases y with _ | y
      · exact h.elim
      · obtain rfl : y = a := h
        exact Or.inl Sym2.eq_swap
      · obtain rfl : x = a := h
        exact Or.inl rfl
      · exact Or.inr ⟨s(x, y), h, rfl⟩
    · rintro (h | ⟨e, he, h⟩)
      · rw [h]; exact (rfl : a = a)
      · induction e with | _ u v => rw [← h]; exact he
  · rintro ⟨e, -, h⟩
    induction e with | _ u v => rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · rintro (_ | x)
    · exact Or.inr rfl
    · exact Or.inl ⟨x, rfl⟩

lemma alley_connected (conn : G.Connected) : (alley G a).Connected := by
  let f : G →g alley G a := ⟨some, fun h => h⟩
  have home (x : Option V) : (alley G a).Reachable x (some a) := by
    cases x with
    | none => exact SimpleGraph.Adj.reachable (show (alley G a).Adj none (some a) from rfl)
    | some x => exact (conn x a).map f
  exact (SimpleGraph.connected_iff _).2
    ⟨fun x y => (home x).trans (home y).symm, ⟨some a⟩⟩

variable [LF G]

lemma nb_away {x : V} (h : x ≠ a) :
    nb (alley G a) (some x) = (nb G x).map Function.Embedding.some := by
  ext y
  rw [mem_nb, Finset.mem_map]
  cases y with
  | none => exact ⟨fun h' => (h h').elim, by rintro ⟨_, _, h⟩; cases h⟩
  | some y => exact ⟨fun h => ⟨y, mem_nb.2 h, rfl⟩, by
      rintro ⟨z, hz, h⟩; cases h; exact (mem_nb (G := G)).1 hz⟩

lemma nb_home : nb (alley G a) (some a) =
    Finset.cons none ((nb G a).map Function.Embedding.some) (by simp) := by
  ext y
  rw [mem_nb, Finset.mem_cons, Finset.mem_map]
  cases y with
  | none => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | some y => exact ⟨fun h => Or.inr ⟨y, mem_nb.2 h, rfl⟩, by
      rintro (h | ⟨z, hz, h⟩)
      · cases h
      · cases h; exact (mem_nb (G := G)).1 hz⟩

/-- Until the return the walk uses only edges of `G`, so from an old vertex the chance to reach `a`
is as before. -/
lemma w_old (n : ℕ) (x : V) : w (alley G a) {some a} ∅ n (some x) = w G {a} ∅ n x := by
  induction n generalizing x with
  | zero => by_cases h : x = a <;> simp [w, h]
  | succ n ih =>
    by_cases h : x = a
    · simp [w, h]
    · simp only [w, mem_empty_iff_false, mem_singleton_iff, Option.some.injEq, h, ite_false,
        deg, nb_away G a h, Finset.sum_map, Finset.card_map]
      simp only [Function.Embedding.some_apply, ih]

/-- From the end of the blind alley the walker is back at `a` after one step. -/
lemma W_end : W (alley G a) {some a} ∅ none = 1 := by
  have e : nb (alley G a) none = {some a} := by
    ext y
    rw [mem_nb, Finset.mem_singleton]
    cases y with
    | none => exact ⟨fun h => h.elim, fun h => by cases h⟩
    | some y => exact ⟨fun h => congrArg some h, fun h => by cases h; exact rfl⟩
  rw [W_avg (by simp) (notMem_empty _), deg, e, Finset.sum_singleton, Finset.card_singleton,
    W_A rfl (notMem_empty _)]
  norm_num

/-- With the chance `1/(deg a + 1)` the walker enters the blind alley and comes back at once, and
otherwise the chance of a return is as before. -/
lemma returns_alley [Nontrivial V] (conn : G.Connected) {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {X : ℕ → Ω → V} {Y : ℕ → Ω' → Option V}
    (walk : IsWalk G a P X) (walk' : IsWalk (alley G a) (some a) Q Y) :
    deg (alley G a) (some a) = deg G a + 1 ∧ Q.real (returns Y (some a)) =
      1 / (deg G a + 1) * 1 + deg G a / (deg G a + 1) * P.real (returns X a) := by
  have := countable conn a
  have pos := deg_pos conn
  have d : (deg G a : ℝ) ≠ 0 := by exact_mod_cast (pos a).ne'
  have hd : deg (alley G a) (some a) = deg G a + 1 := by
    rw [deg, nb_home, Finset.card_cons, Finset.card_map]; rfl
  refine ⟨hd, ?_⟩
  have old (y : V) : W (alley G a) {some a} ∅ (some y) = W G {a} ∅ y :=
    tendsto_nhds_unique (w_lim _) ((w_lim y).congr fun n => (w_old G a n y).symm)
  rw [walk'.returns_eq (deg_pos (alley_connected G a conn)), walk.returns_eq pos, hd, nb_home,
    Finset.sum_cons, Finset.sum_map, W_end]
  simp only [Function.Embedding.some_apply, old]
  push_cast
  field_simp

variable {G}

/-- The numbers of the example, for every tree with three streets at every corner. -/
lemma values (hT : G.IsTree) (reg : ∀ v, (G.neighborSet v).ncard = 3) {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {X : ℕ → Ω → V}
    {Y : ℕ → Ω' → Option V} (walk : IsWalk G a P X)
    (walk' : IsWalk (alley G a) (some a) Q Y) :
    P.real (returns X a) = 1 / 2 ∧ Q.real (returns Y (some a)) = 1 / 4 * 1 + 3 / 4 * (1 / 2) ∧
    Q.real (returns Y (some a)) = 5 / 8 ∧
    deg G a * (1 - P.real (returns X a)) = 3 / 2 ∧
    deg (alley G a) (some a) * (1 - Q.real (returns Y (some a))) = 3 / 2 := by
  have reg' := TreeLayers.deg_eq reg
  have := TreeLayers.infinite hT (by omega) reg'
  have F : P.real (returns X a) = 1 / 2 := by
    refine ((Tree.tree G hT 3 (by omega) reg a).1 P X walk).trans ?_
    norm_num
  obtain ⟨hd, F'⟩ := returns_alley G a hT.connected walk walk'
  rw [reg' a, F] at F'
  rw [hd, reg' a, F, F']
  norm_num

open TauCeti.Mutation LinearAlgebra.FreeProduct in
/-- There is a tree with three streets at every corner. -/
lemma three : ∃ (V : Type) (G : SimpleGraph V), G.IsTree ∧ ∀ v, (G.neighborSet v).ncard = 3 := by
  refine ⟨ReducedWord (Fin 3), mutationTree (Fin 3), mutationTree_isTree, fun v => ?_⟩
  have e := ReducedWord.neighborSetEquiv (K := Fin 3) v
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `prob.walks.false-more-streets.witness`. In the infinite tree `G` with three neighbours at every
vertex a blind alley is added at `a`. For every walk from `a` the chance of a return is `1/2` before
and `1/4 · 1 + 3/4 · 1/2 = 5/8` after, and the number of streets at `a` times the chance never to come
back is `3/2` before and after. Such a tree, and walks on both graphs, exist. So the claim is false. -/
theorem more_streets :
    (∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V) (_ : LF G) (a : V), G.IsTree ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ (alley G a).Connected ∧
      AddsStreet G (alley G a) Function.Embedding.some ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → V), IsWalk G a P X) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (Y : ℕ → Ω → Option V),
        IsWalk (alley G a) (some a) Q Y) ∧
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
        (X : ℕ → Ω → V) (Y : ℕ → Ω' → Option V), IsWalk G a P X →
        IsWalk (alley G a) (some a) Q Y →
        P.real (returns X a) = 1 / 2 ∧
        Q.real (returns Y (some a)) = 1 / 4 * 1 + 3 / 4 * (1 / 2) ∧
        Q.real (returns Y (some a)) = 5 / 8 ∧
        deg G a * (1 - P.real (returns X a)) = 3 / 2 ∧
        deg (alley G a) (some a) * (1 - Q.real (returns Y (some a))) = 3 / 2) ∧
    ¬ Claim := by
  obtain ⟨V, G, hT, reg⟩ := three
  have : LF G := ⟨fun v => Set.finite_of_ncard_ne_zero (by rw [reg v]; omega)⟩
  have inf := TreeLayers.infinite hT (by omega) (TreeLayers.deg_eq reg)
  obtain ⟨a⟩ := hT.connected.nonempty
  have := countable hT.connected a
  have conn' := alley_connected G a hT.connected
  obtain ⟨_, P, walk⟩ := exists_walk G (deg_pos hT.connected) a
  obtain ⟨_, Q, walk'⟩ := exists_walk (alley G a) (deg_pos conn') (some a)
  refine ⟨⟨V, inf, G, inferInstance, a, hT, reg, conn', alley_adds G a, ⟨_, _, P, _, walk⟩,
    ⟨_, _, Q, _, walk'⟩, fun Ω Ω' _ _ P Q X Y h h' => values a hT reg h h'⟩, fun claim => ?_⟩
  have le := claim V (Option V) G (alley G a) Function.Embedding.some a hT.connected conn'
    (alley_adds G a) _ _ P Q _ _ walk walk'
  have v := values a hT reg walk walk'
  have v2 : Q.real (returns (fun n (ω : ℕ → Option V) => ω n)
    ((Function.Embedding.some : V ↪ Option V) a)) = 5 / 8 := v.2.2.1
  rw [v.1, v2] at le
  norm_num at le

end Arche.Lessons.Next.N12Walks.MoreStreets
