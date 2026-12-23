import Arche.Lessons.Forcing.Shared

/-! The order `Fn(I, J)` of finite partial functions of `logic.forcing.order`, with the auxiliary
lemmas that the files on dense sets, on the chain condition and on Martin's axiom share. -/

namespace Arche.Lessons.Forcing.FiniteFunctions

open Set

universe u v

/-- `Fn(I, J)`: the partial functions from `I` to `J` with finite domain. -/
@[ext] structure Fn (I : Type u) (J : Type v) where
  val : I → Option J
  finite : {i | ∃ j, val i = some j}.Finite

variable {I : Type u} {J : Type v}

namespace Fn

/-- The domain of a condition. -/
def dom (p : Fn I J) : Set I := {i | ∃ j, p.val i = some j}

/-- `q ≤ p` means that `q` extends `p`. -/
instance : PartialOrder (Fn I J) where
  le q p := ∀ i j, p.val i = some j → q.val i = some j
  le_refl _ _ _ h := h
  le_trans _ _ _ h k i j e := h i j (k i j e)
  le_antisymm p q h k := by
    ext i j
    exact ⟨k i j, h i j⟩

lemma le_def {p q : Fn I J} : q ≤ p ↔ ∀ i j, p.val i = some j → q.val i = some j := Iff.rfl

/-- The empty condition. -/
def empty : Fn I J := ⟨fun _ => none, by simp⟩

instance : Nonempty (Fn I J) := ⟨empty⟩

open Classical in
/-- The condition `p` with the value `j` written at `i`. -/
noncomputable def extend (p : Fn I J) (i : I) (j : J) : Fn I J where
  val := Function.update p.val i (some j)
  finite := by
    apply (p.finite.insert i).subset
    rintro k ⟨l, hl⟩
    by_cases h : k = i
    · exact Or.inl h
    · right
      exact ⟨l, by simpa [Function.update_of_ne h] using hl⟩

lemma extend_self (p : Fn I J) (i : I) (j : J) : (p.extend i j).val i = some j := by
  simp [extend]

lemma extend_of_ne (p : Fn I J) {i k : I} (j : J) (h : k ≠ i) :
    (p.extend i j).val k = p.val k := by
  classical
  exact Function.update_of_ne h _ _

/-- Writing a value at a new place gives a stronger condition. -/
lemma extend_le {p : Fn I J} {i : I} (h : i ∉ p.dom) (j : J) : p.extend i j ≤ p := by
  intro k l hk
  rw [extend_of_ne]
  · exact hk
  · rintro rfl
    exact h ⟨l, hk⟩

/-- A condition on an infinite set leaves a place free. -/
lemma exists_new [Infinite I] (p : Fn I J) : ∃ i, i ∉ p.dom :=
  p.finite.exists_notMem

/-- The condition can be made to be defined at a given place. -/
lemma dense_dom [Nonempty J] (i : I) : IsDense {p : Fn I J | i ∈ p.dom} := by
  intro p
  by_cases h : i ∈ p.dom
  · exact ⟨p, h, le_rfl⟩
  · exact ⟨p.extend i (Classical.arbitrary J), ⟨_, extend_self ..⟩, extend_le h _⟩

/-- Compatible conditions agree where both are defined. -/
lemma agree {p q : Fn I J} (h : Compatible p q) {i : I} {j k : J}
    (hp : p.val i = some j) (hq : q.val i = some k) : j = k := by
  obtain ⟨r, hrp, hrq⟩ := h
  exact Option.some.inj ((hrp i j hp).symm.trans (hrq i k hq))

/-- If two conditions agree where both are defined, then their union is a condition. -/
lemma compatible_of_agree {p q : Fn I J}
    (h : ∀ i j k, p.val i = some j → q.val i = some k → j = k) : Compatible p q := by
  refine ⟨⟨fun i => (p.val i).or (q.val i), ?_⟩, ?_, ?_⟩
  · apply (p.finite.union q.finite).subset
    rintro i ⟨j, hj⟩
    rcases Option.or_eq_some_iff.mp hj with hj | ⟨_, hj⟩
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨j, hj⟩
  · intro i j hj
    simp [hj]
  · intro i j hj
    rcases hp : p.val i with _ | k
    · simp [hp, hj]
    · simp [hp, h i k j hp hj]

/-- The union `⋃ G` of a set of conditions, as a set of pairs. -/
def union (G : Set (Fn I J)) : Set (I × J) := {x | ∃ p ∈ G, p.val x.1 = some x.2}

/-- The total function `g` is the union of `G`. -/
def IsUnion (G : Set (Fn I J)) (g : I → J) : Prop := union G = {x | g x.1 = x.2}

/-- The union of a filter is a partial function. -/
lemma union_unique {G : Set (Fn I J)} (hG : IsFilter G) {i : I} {j k : J}
    (hj : (i, j) ∈ union G) (hk : (i, k) ∈ union G) : j = k := by
  obtain ⟨p, hp, hpj⟩ := hj
  obtain ⟨q, hq, hqk⟩ := hk
  obtain ⟨r, -, h⟩ := hG.down hp hq
  exact agree ⟨r, h⟩ hpj hqk

/-- A filter that meets the sets `{p | i ∈ dom p}` has a total function as its union. -/
lemma exists_isUnion {G : Set (Fn I J)} (hG : IsFilter G)
    (h : ∀ i, (G ∩ {p | i ∈ p.dom}).Nonempty) : ∃ g, IsUnion G g := by
  have ex (i : I) : ∃ j, (i, j) ∈ union G := by
    obtain ⟨p, hp, j, hj⟩ := h i
    exact ⟨j, p, hp, hj⟩
  choose g hg using ex
  refine ⟨g, ?_⟩
  ext ⟨i, j⟩
  constructor
  · exact fun hx => union_unique hG (hg i) hx
  · intro e
    have e : g i = j := e
    exact e ▸ hg i

lemma IsUnion.apply {G : Set (Fn I J)} {g : I → J} (h : IsUnion G g) {p : Fn I J} (hp : p ∈ G)
    {i : I} {j : J} (e : p.val i = some j) : g i = j := by
  have : (i, j) ∈ union G := ⟨p, hp, e⟩
  rw [h] at this
  exact this

end Fn

end Arche.Lessons.Forcing.FiniteFunctions
