import Arche.Lessons.Forcing.OrderTools

namespace Arche.Lessons.Forcing.Dominate

open Set Cardinal

/-- Step 1. The countable case, without Martin's axiom: `g n = max (f₁ n, …, fₙ n)`. -/
theorem countable_case {F : Set (ℕ → ℕ)} (hF : F.Countable) :
    ∃ g : ℕ → ℕ, ∀ f ∈ F, {n | ¬ f n ≤ g n}.Finite := by
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ => 0, by simp⟩
  obtain ⟨e, rfl⟩ := hF.exists_eq_range ne
  let f (k : ℕ) : ℕ → ℕ := e (k - 1)
  refine ⟨fun n => (Finset.Icc 1 n).sup fun k => f k n, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine (finite_Iio (k + 1)).subset fun n hn => ?_
  by_contra l
  refine hn ?_
  have h : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, not_lt.mp l⟩
  exact Finset.le_sup (f := fun k => f k n) h

/-- A finite beginning, and finitely many functions that must be reached from now on. -/
@[ext] structure Cond (F : Set (ℕ → ℕ)) where
  s : List ℕ
  E : Finset (ℕ → ℕ)
  sub : ↑E ⊆ F

variable {F : Set (ℕ → ℕ)}

theorem place {s t : List ℕ} (h : s <+: t) {n v : ℕ} (hn : s[n]? = some v) : t[n]? = some v := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.mp hn
  rw [List.getElem?_append_left l, hn]

theorem place_back {s t : List ℕ} (h : s <+: t) {n v : ℕ} (l : n < s.length)
    (hn : t[n]? = some v) : s[n]? = some v := by
  obtain ⟨u, rfl⟩ := h
  rwa [List.getElem?_append_left l] at hn

/-- Step 2, the order: `s'` continues `s`, `E ⊆ E'`, and the new places keep the promises. -/
instance : PartialOrder (Cond F) where
  le q p := p.s <+: q.s ∧ p.E ⊆ q.E ∧
    ∀ f ∈ p.E, ∀ n v, p.s.length ≤ n → q.s[n]? = some v → f n ≤ v
  le_refl p := ⟨List.prefix_rfl, Finset.Subset.refl _, fun f _ n v l h => by
    rw [List.getElem?_eq_none l] at h
    cases h⟩
  le_trans r q p := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    refine ⟨a'.trans a, b'.trans b, fun f hf n v l h => ?_⟩
    rcases lt_or_ge n q.s.length with k | k
    · exact c' f hf n v l (place_back a k h)
    · exact c f (b' hf) n v k h
  le_antisymm p q := by
    rintro ⟨a, b, _⟩ ⟨a', b', _⟩
    exact Cond.ext (a'.eq_of_length (le_antisymm a'.length_le a.length_le)) (b'.antisymm b)

/-- Step 2, the chain condition: conditions with the same `s` are compatible. -/
theorem ccc : CCC (Cond F) := by
  classical
  refine ccc_of_label Cond.s fun p q e => ?_
  refine ⟨⟨p.s, p.E ∪ q.E, by simpa using ⟨p.sub, q.sub⟩⟩, ?_, ?_⟩
  · refine ⟨List.prefix_rfl, Finset.subset_union_left, fun f _ n v l h => ?_⟩
    rw [List.getElem?_eq_none l] at h
    cases h
  · refine ⟨e ▸ List.prefix_rfl, Finset.subset_union_right, fun f _ n v l h => ?_⟩
    rw [List.getElem?_eq_none (e ▸ l)] at h
    cases h

/-- Step 3: `s` can be continued by numbers that are large enough for all `f ∈ E`. -/
theorem dense_length (m : ℕ) : IsDense {p : Cond F | m ≤ p.s.length} := by
  intro p
  let t := (List.range m).map fun i => p.E.sup fun f => f (p.s.length + i)
  refine ⟨⟨p.s ++ t, p.E, p.sub⟩, by simp [t], List.prefix_append _ _, Finset.Subset.refl _, ?_⟩
  intro f hf n v l h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [List.getElem?_append_right l, Nat.add_sub_cancel_left] at h
  simp only [t, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_range]
  exact Finset.le_sup (f := fun f : ℕ → ℕ => f (p.s.length + i)) hf

/-- Step 3: a promise can be added. -/
theorem dense_promise {f : ℕ → ℕ} (hf : f ∈ F) : IsDense {p : Cond F | f ∈ p.E} := by
  classical
  intro p
  refine ⟨⟨p.s, insert f p.E, by simpa [insert_subset_iff] using ⟨hf, p.sub⟩⟩,
    Finset.mem_insert_self _ _, List.prefix_rfl, Finset.subset_insert _ _, fun _ _ n v l h => ?_⟩
  rw [List.getElem?_eq_none l] at h
  cases h

/-- `x.logic.forcing.dominate.solution`. Under `MAκ` any `κ` functions are eventually bounded by
one function; for countably many functions this is proved without the axiom. -/
theorem dominate :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → MartinAt.{0} κ → ∀ F : Set (ℕ → ℕ), #F ≤ κ →
      ∃ g : ℕ → ℕ, ∀ f ∈ F, {n | ¬ f n ≤ g n}.Finite) ∧
    ∀ F : Set (ℕ → ℕ), F.Countable → ∃ g : ℕ → ℕ, ∀ f ∈ F, {n | ¬ f n ≤ g n}.Finite := by
  refine ⟨fun κ inf ma F hF => ?_, fun F => countable_case⟩
  have : Nonempty (Cond F) := ⟨⟨[], ∅, by simp⟩⟩
  obtain ⟨G, hG, meets⟩ := ma (Cond F) ccc (ℕ ⊕ F)
    (Sum.elim (fun m => {p | m ≤ p.s.length}) fun f => {p | f.1 ∈ p.E})
    (by simpa using add_le_of_le inf inf hF)
    (by rintro (m | f); exacts [dense_length m, dense_promise f.2])
  have value (n : ℕ) : ∃ v, ∃ p ∈ G, p.s[n]? = some v := by
    obtain ⟨p, hp, l⟩ := meets (Sum.inl (n + 1))
    exact ⟨_, p, hp, List.getElem?_eq_getElem (show n < p.s.length from l)⟩
  choose g c hc hg using value
  -- `g` is the union of all beginnings in the filter
  have union {p} (hp : p ∈ G) {n v} (h : p.s[n]? = some v) : g n = v := by
    obtain ⟨r, _, a, b⟩ := hG.down hp (hc n)
    exact Option.some.inj ((place b.1 (hg n)).symm.trans (place a.1 h))
  refine ⟨g, fun f hf => ?_⟩
  obtain ⟨p, hp, fE⟩ := meets (Sum.inr ⟨f, hf⟩)
  refine (finite_Iio p.s.length).subset fun n hn => ?_
  by_contra l
  refine hn ?_
  obtain ⟨r, hr, a, b⟩ := hG.down hp (hc n)
  exact a.2.2 f fE n (g n) (not_lt.mp l) (place b.1 (hg n))

end Arche.Lessons.Forcing.Dominate
