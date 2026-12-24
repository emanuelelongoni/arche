import Arche.Lessons.Symbolic.EdgeShifts

/-! The three descriptions of sofic shifts: factors of shifts of finite type, labelled graphs,
finitely many sets of futures. -/

open Set
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Graph Arche.Lessons.Symbolic.Hedlund
open Arche.Lessons.Symbolic.EdgeShifts
namespace Arche.Lessons.Symbolic.Sofic

variable {A : Type}

/-- The futures `F(w) = {v : wv ∈ L(X)}`. -/
def futures (X : Set (Seq A)) (w : List A) : Set (List A) := {v | w ++ v ∈ L X}

/-- The labels of the doubly infinite walks in the graph `b, t` with the labels `ℓ`. -/
def labels {E I : Type} (b t : E → I) (ℓ : E → A) : Set (Seq A) :=
  {x | ∃ e ∈ walks b t, x = fun k => ℓ (e k)}

/-- (a): a factor of a shift of finite type. -/
def IsFactorOfFiniteType (X : Set (Seq A)) : Prop :=
  ∃ (B : Type) (_ : Finite B) (Z : Set (Seq B)), IsFiniteType Z ∧ IsFactor X Z

/-- (b): the labels of the walks in a finite graph. -/
def IsLabelled (X : Set (Seq A)) : Prop :=
  ∃ (I E : Type) (_ : Finite I) (_ : Finite E) (b t : E → I) (ℓ : E → A), X = labels b t ℓ

/-- (c): finitely many different sets of futures. -/
def FinitelyManyFutures (X : Set (Seq A)) : Prop := (futures X '' L X).Finite

lemma word_map {E : Type} (ℓ : E → A) (e : Seq E) (i : ℤ) (n : ℕ) :
    word (fun k => ℓ (e k) : Seq A) i n = (word e i n).map ℓ := by
  change List.ofFn _ = (List.ofFn _).map ℓ
  rw [List.map_ofFn]
  rfl

/-- Step 1: (a) implies (b). -/
theorem labelled_of_factor [Finite A] {X : Set (Seq A)} (hX : IsSubshift X)
    (h : IsFactorOfFiniteType X) : IsLabelled X := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · -- the empty graph
    refine ⟨Empty, Empty, inferInstance, inferInstance, id, id, Empty.elim, ?_⟩
    exact (eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨e, -⟩ := hx
      exact (e 0).elim).symm
  obtain ⟨B, _, Z, hZ, fac⟩ := h
  obtain ⟨I, _, M, con⟩ := toEdgeShift hZ
  have hM : IsSubshift (edgeShift M) := walks_isSubshift _ _
  obtain ⟨φ, cont, sur, comm⟩ := fac.trans hZ.isSubshift (con.symm hZ.isSubshift).isFactor
  obtain ⟨r, Φ, hΦ⟩ := ((hedlund hM hX).1 φ).mpr ⟨cont, comm⟩
  rcases r.eq_zero_or_pos with rfl | hr
  · -- windows of length one: the graph of `X_M`; edges that occur in no walk get any label
    classical
    let ℓ : Edge M → A := fun e => if h : [e] ∈ Ln (edgeShift M) 1 then Φ ⟨[e], h⟩ else x₀ 0
    have key (z : edgeShift M) : (φ z).1 = fun k => ℓ (z.1 k) := by
      funext k
      have e : word z.1 k 1 = [z.1 k] := by simp [word_succ]
      have m : [z.1 k] ∈ Ln (edgeShift M) 1 := e ▸ word_mem z.2 k 1
      simp only [ℓ, dite_eq_left m]
      rw [hΦ]
      refine congrArg Φ (Subtype.ext ?_)
      simpa using e
    refine ⟨I, Edge M, inferInstance, inferInstance, fun e => e.1.1, fun e => e.1.2, ℓ, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := sur ⟨x, hx⟩
      exact ⟨z.1, z.2, (congrArg Subtype.val hz).symm.trans (key z)⟩
    · rintro ⟨e, he, rfl⟩
      exact key ⟨e, he⟩ ▸ (φ ⟨e, he⟩).2
  · -- windows of length `2r+1`: the graph of the overlapping words
    have hm (x : Seq (Edge M)) :
        x ∈ edgeShift M ↔ ∀ i, word x i (2 * r + 1) ∈ L (edgeShift M) := by
      refine ⟨fun hx i => (word_mem hx _ _).1, fun hx k => ?_⟩
      obtain ⟨y, hy, i, o⟩ := part_mem (n := 2) (hx k) le_rfl (by push_cast; omega)
      rw [length_word] at o
      have o0 := word_eq_iff.mp o 0 (by omega)
      have o1 := word_eq_iff.mp o 1 (by omega)
      simp only [Nat.cast_zero, add_zero, Nat.cast_one] at o0 o1
      rw [← o0, ← o1]
      exact hy i
    have := (finite_Ln (edgeShift M) (2 * r + 1)).to_subtype
    have : Finite {w : List (Edge M) // w.length = 2 * r} := (finite_length _).to_subtype
    refine ⟨_, _, this, inferInstance, first (edgeShift M) (2 * r), last (edgeShift M) (2 * r),
      Φ, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := sur ⟨x, hx⟩
      refine ⟨_, windows_mem (2 * r) ⟨Subshift.translate (-r) z.1, translate_mem hM z.2 _⟩, ?_⟩
      funext k
      rw [← show (φ z).1 = x from congrArg Subtype.val hz, hΦ]
      exact congrArg Φ (Subtype.ext (word_translate _ _ _ _).symm)
    · rintro ⟨e, he, rfl⟩
      obtain ⟨z, hz⟩ := walk_eq (2 * r) he
      have mem : z ∈ edgeShift M := (hm z).mpr fun i => hz i ▸ (e i).2.1
      have : (fun k => Φ (e k)) = (φ ⟨Subshift.translate r z, translate_mem hM mem _⟩).1 := by
        funext k
        rw [hΦ]
        exact congrArg Φ (Subtype.ext ((hz k).trans
          (word_eq_iff.mpr fun j _ => congrArg z (by ring))))
      exact this ▸ (φ _).2

/-- Step 2: the labelling is a factor map from the walks. -/
theorem labels_factor {E I : Type} (b t : E → I) (ℓ : E → A) :
    IsFactor (labels b t ℓ) (walks b t) := by
  refine ⟨fun e => ⟨fun k => ℓ (e.1 k), e.1, e.2, rfl⟩, ?_, ?_, fun _ _ => rfl⟩
  · exact continuous_of_window 0 fun x y i h => congrArg ℓ (h i (by simp) (by simp))
  · rintro ⟨x, e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

/-- Step 2: (b) implies (a). -/
theorem factor_of_labelled {X : Set (Seq A)} (h : IsLabelled X) : IsFactorOfFiniteType X := by
  obtain ⟨I, E, _, _, b, t, ℓ, rfl⟩ := h
  exact ⟨E, inferInstance, walks b t, walks_isFiniteType b t, labels_factor b t ℓ⟩

/-- The labels of the walks in a finite graph form a subshift. -/
theorem labels_isSubshift {E I : Type} [Finite E] (b t : E → I) (ℓ : E → A) :
    IsSubshift (labels b t ℓ) := by
  constructor
  · obtain ⟨φ, cont, sur, -⟩ := labels_factor b t ℓ
    have : CompactSpace (walks b t) :=
      isCompact_iff_compactSpace.mp (walks_isSubshift b t).1.isCompact
    have := isCompact_range (continuous_subtypeVal.comp cont)
    rw [range_comp, sur.range_eq, image_univ, Subtype.range_coe] at this
    exact this.isClosed
  · ext x
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨shift e, shift_mem (walks_isSubshift b t) he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨fun k => ℓ (Subshift.translate (-1) e k),
        ⟨_, translate_mem (walks_isSubshift b t) he (-1), rfl⟩, funext fun k => ?_⟩
      exact congrArg (fun j => ℓ (e j)) (by ring)

/-- Step 3: the edges that occur in a doubly infinite walk give the same labels, and each of them
has a predecessor and a successor. -/
lemma trim {E I : Type} (b t : E → I) (ℓ : E → A) : ∃ (E' : Type) (b' t' : E' → I) (ℓ' : E' → A),
    labels b t ℓ = labels b' t' ℓ' ∧ (∀ e, ∃ f, t' f = b' e) ∧ ∀ e, ∃ f, b' f = t' e := by
  let P (e : E) : Prop := ∃ x ∈ walks b t, ∃ k, x k = e
  refine ⟨{e // P e}, fun e => b e.1, fun e => t e.1, fun e => ℓ e.1, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨fun k => ⟨e k, e, he, k, rfl⟩, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨fun k => (e k).1, he, rfl⟩
  · rintro ⟨_, x, hx, k, rfl⟩
    refine ⟨⟨x (k - 1), x, hx, _, rfl⟩, ?_⟩
    have := hx (k - 1)
    rwa [sub_add_cancel] at this
  · rintro ⟨_, x, hx, k, rfl⟩
    exact ⟨⟨x (k + 1), x, hx, _, rfl⟩, (hx k).symm⟩

/-- Step 3: (b) implies (c). -/
theorem futures_of_labelled {X : Set (Seq A)} (h : IsLabelled X) : FinitelyManyFutures X := by
  obtain ⟨I, E₀, _, _, b₀, t₀, ℓ₀, rfl⟩ := h
  obtain ⟨E, b, t, ℓ, eq, hin, hout⟩ := trim b₀ t₀ ℓ₀
  rw [eq]
  -- the vertices at which a path with the label `w` ends
  let ends (w : List A) : Set I := {j | ∃ i p, IsPath b t i j p ∧ p.map ℓ = w}
  -- the labels of the paths that begin in a set of vertices
  let G (S : Set I) : Set (List A) := {v | ∃ i ∈ S, ∃ j q, IsPath b t i j q ∧ q.map ℓ = v}
  have key (w : List A) (hw : w ∈ L (labels b t ℓ)) : futures (labels b t ℓ) w = G (ends w) := by
    ext v
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, i, o⟩
      rw [word_map, List.length_append, word_add, List.map_append] at o
      obtain ⟨o1, o2⟩ := List.append_inj o (by simp)
      exact ⟨_, ⟨_, _, isPath_word he i _, o1⟩, _, _, isPath_word he _ _, o2⟩
    · rintro ⟨k, ⟨i, p, hp, rfl⟩, j, q, hq, rfl⟩
      rcases Nat.eq_zero_or_pos (p ++ q).length with z | pos
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (List.length_eq_zero_iff.mp z)
        exact hw
      · obtain ⟨e, he, o⟩ := exists_walk hin hout pos (isPath_append.mpr ⟨k, hp, hq⟩)
        refine ⟨_, ⟨e, he, rfl⟩, 0, ?_⟩
        rw [word_map, ← List.map_append, List.length_map, o]
  refine (finite_range G).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨ends w, (key w hw).symm⟩

section Futures
variable (X : Set (Seq A))

/-- The vertices: the sets of futures. -/
abbrev Vertex := {S : Set (List A) // S ∈ futures X '' L X}

/-- The edges: a set `F(w)` and a letter `a ∈ F(w)`. -/
abbrev Arc := {p : Vertex X × A // [p.2] ∈ p.1.1}

/-- `F(wa) = {v : av ∈ F(w)}`. -/
lemma futures_append (w : List A) (a : A) :
    futures X (w ++ [a]) = {v | a :: v ∈ futures X w} := by
  ext v
  simp [futures]

def arcBegin (e : Arc X) : Vertex X := e.1.1

/-- The edge from `F(w)` with the letter `a` goes to `F(wa)`. -/
def arcEnd (e : Arc X) : Vertex X := ⟨{v | e.1.2 :: v ∈ e.1.1.1}, by
  obtain ⟨⟨⟨_, w, hw, rfl⟩, a⟩, h⟩ := e
  exact ⟨w ++ [a], h, futures_append X w a⟩⟩

def arcLabel (e : Arc X) : A := e.1.2

/-- A path with the label `v` that begins at `F(w)` exists exactly if `wv ∈ L(X)`. -/
lemma path_iff (S : Vertex X) (v : List A) (hv : v ≠ []) :
    (∃ j p, IsPath (arcBegin X) (arcEnd X) S j p ∧ p.map (arcLabel X) = v) ↔ v ∈ S.1 := by
  induction v generalizing S with
  | nil => exact absurd rfl hv
  | cons a v ih =>
    have one (h : [a] ∈ S.1) : (∃ j p, IsPath (arcBegin X) (arcEnd X) S j p ∧
        p.map (arcLabel X) = a :: v) ↔ ∃ j p, IsPath (arcBegin X) (arcEnd X)
          (arcEnd X ⟨(S, a), h⟩) j p ∧ p.map (arcLabel X) = v := by
      constructor
      · rintro ⟨j, _ | ⟨e, p⟩, hp, o⟩
        · simp at o
        · obtain ⟨o1, o2⟩ := List.cons.inj o
          have : e = ⟨(S, a), h⟩ := Subtype.ext (Prod.ext hp.1 o1)
          exact ⟨j, p, this ▸ hp.2, o2⟩
      · rintro ⟨j, p, hp, o⟩
        exact ⟨j, ⟨(S, a), h⟩ :: p, ⟨rfl, hp⟩, by rw [List.map_cons, o]; rfl⟩
    have first (h : a :: v ∈ S.1) : [a] ∈ S.1 := by
      obtain ⟨_, w, hw, rfl⟩ := S
      change w ++ a :: v ∈ L X at h
      change w ++ [a] ∈ L X
      exact L_of_append (u := []) (w := v) (by simpa using h)
    have first' : (∃ j p, IsPath (arcBegin X) (arcEnd X) S j p ∧
        p.map (arcLabel X) = a :: v) → [a] ∈ S.1 := by
      rintro ⟨j, _ | ⟨e, p⟩, hp, o⟩
      · simp at o
      · obtain ⟨o1, -⟩ := List.cons.inj o
        have m := e.2
        rw [show e.1.1 = S from hp.1, show e.1.2 = a from o1] at m
        exact m
    by_cases h : [a] ∈ S.1
    · rw [one h]
      rcases eq_or_ne v [] with rfl | ne
      · exact ⟨fun _ => h, fun _ => ⟨_, [], rfl, rfl⟩⟩
      · exact ih _ ne
    · exact ⟨fun p => absurd (first' p) h, fun p => absurd (first p) h⟩

end Futures

/-- Step 4: (c) implies (b). -/
theorem labelled_of_futures [Finite A] {X : Set (Seq A)} (hX : IsSubshift X)
    (h : FinitelyManyFutures X) : IsLabelled X := by
  have : Finite (Vertex X) := h.to_subtype
  refine ⟨Vertex X, Arc X, inferInstance, inferInstance, arcBegin X, arcEnd X, arcLabel X, ?_⟩
  ext x
  constructor
  · intro hx
    -- a path with the label `x_{[-n,n]}` that begins at the futures of the empty word
    have empty : [] ∈ L X := ⟨x, hx, 0, rfl⟩
    let S : Vertex X := ⟨futures X [], [], empty, rfl⟩
    have paths (n : ℕ) : ∃ u : Seq (Arc X), ∀ i : ℤ, -n ≤ i → i ≤ n →
        arcLabel X (u i) = x i ∧ (i < n → arcEnd X (u i) = arcBegin X (u (i + 1))) := by
      obtain ⟨j, p, hp, o⟩ := (path_iff X S (word x (-n) (2 * n + 1))
        (by rw [word_succ]; simp)).mpr (word_mem hx _ _).1
      have l : p.length = 2 * n + 1 := by simpa using congrArg List.length o
      have pos : 0 < p.length := by omega
      let u : Seq (Arc X) := fun i => if h : (i + n).toNat < p.length then p[(i + n).toNat] else p[0]
      have hu (i : ℤ) (a : -n ≤ i) (b : i ≤ n) : u i = p[(i + n).toNat] := by
        simp only [u]
        rw [dite_eq_left]
      refine ⟨u, fun i a b => ⟨?_, fun c => ?_⟩⟩
      · have := List.getElem_of_eq o (i := (i + n).toNat) (by rw [List.length_map]; omega)
        rw [List.getElem_map, getElem_word] at this
        rw [hu i a b, this]
        exact congrArg x (by omega)
      · rw [hu i a b, hu (i + 1) (by omega) (by omega),
          ((isPath_iff pos).mp hp).2.1 _ (by omega)]
        congr 2
        omega
    choose u hu using paths
    -- a walk that agrees on each window with one of these paths
    obtain ⟨z, hz⟩ := exists_limit u
    refine ⟨z, fun k => ?_, funext fun k => ?_⟩
    · obtain ⟨m, hm, ag⟩ := hz (k.natAbs + 1)
      rw [ag k (by omega) (by omega), ag (k + 1) (by omega) (by omega)]
      exact (hu m k (by omega) (by omega)).2 (by omega)
    · obtain ⟨m, hm, ag⟩ := hz k.natAbs
      rw [ag k (by omega) (by omega)]
      exact (hu m k (by omega) (by omega)).1.symm
  · rintro ⟨e, he, rfl⟩
    refine Language.mem_of_windows hX fun n => ?_
    -- labels of paths lie in the language
    rw [word_map]
    have m := (path_iff X _ ((word e (-n) (2 * n + 1)).map (arcLabel X))
      (by rw [word_succ]; simp)).mp ⟨_, _, isPath_word he _ _, rfl⟩
    obtain ⟨w, -, eq⟩ := (arcBegin X (e (-n))).2
    rw [← eq] at m
    change w ++ _ ∈ L X at m
    exact L_of_append (u := w) (w := []) (by simpa using m)

/-- top.symbolic.sofic.proof: the three conditions are equivalent. -/
theorem sofic [Finite A] (X : Set (Seq A)) (hX : IsSubshift X) :
    List.TFAE [
      ∃ (B : Type) (_ : Finite B) (Z : Set (Seq B)), IsFiniteType Z ∧ IsFactor X Z,
      ∃ (I E : Type) (_ : Finite I) (_ : Finite E) (b t : E → I) (ℓ : E → A),
        X = {x | ∃ e ∈ walks b t, x = fun k => ℓ (e k)},
      {S | ∃ w ∈ L X, S = {v | w ++ v ∈ L X}}.Finite] := by
  have e : {S | ∃ w ∈ L X, S = {v | w ++ v ∈ L X}} = futures X '' L X := by
    ext S
    exact ⟨fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩, fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩⟩
  rw [e]
  tfae_have 1 → 2 := labelled_of_factor hX
  tfae_have 2 → 1 := factor_of_labelled
  tfae_have 2 → 3 := futures_of_labelled
  tfae_have 3 → 2 := labelled_of_futures hX
  tfae_finish

end Arche.Lessons.Symbolic.Sofic
