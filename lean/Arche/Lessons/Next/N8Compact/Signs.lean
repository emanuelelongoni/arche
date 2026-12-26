import Arche.Lessons.Next.N8Compact.FiniteChoices
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.RelClasses

namespace Arche.Lessons.Next.N8Compact.Signs

open FiniteChoices
universe u
variable {G : Type u} [Group G]

/-- `x < y` always implies `g x < g y` and `x g < y g`. -/
def Compatible (G : Type u) [Group G] [LinearOrder G] : Prop :=
  ∀ g x y : G, x < y → g * x < g * y ∧ x * g < y * g

/-- The group has a total order of this kind. -/
def Orderable (G : Type u) [Group G] : Prop := ∃ _ : LinearOrder G, Compatible G

/-- The product of the factors `x h_i x⁻¹` for the pairs `(x, i)` in a list. -/
def word {ι : Type*} (h : ι → G) (l : List (G × ι)) : G :=
  (l.map fun p => p.1 * h p.2 * p.1⁻¹).prod

/-- `P(h_1, …, h_k)`: all products of one or more factors of the form `x h_i x⁻¹`. -/
def P {ι : Type*} (h : ι → G) : Set G := {p | ∃ l : List (G × ι), l ≠ [] ∧ word h l = p}

/-- `P` becomes smaller if elements are left out. -/
theorem P_mono {ι κ : Type*} {h : ι → G} {h' : κ → G} (j : ι → κ) (e : ∀ i, h i = h' (j i)) :
    P h ⊆ P h' := by
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨l.map fun p => (p.1, j p.2), by simpa using hl, ?_⟩
  simp [word, Function.comp_def, e]

/-- Step 1: products of conjugates of elements larger than `1` are larger than `1`. -/
theorem one_lt_of_mem_P [LinearOrder G] (hG : Compatible G) {ι : Type*} {h : ι → G}
    (pos : ∀ i, 1 < h i) {p : G} (hp : p ∈ P h) : 1 < p := by
  obtain ⟨l, hl, rfl⟩ := hp
  have conj (x : G) (i : ι) : 1 < x * h i * x⁻¹ := by
    have := (hG x⁻¹ _ _ (hG x _ _ (pos i)).1).2
    rwa [mul_one, mul_inv_cancel] at this
  have mul {a b : G} (ha : 1 < a) (hb : 1 < b) : 1 < a * b := by
    have := (hG a _ _ hb).1
    rw [mul_one] at this
    exact ha.trans this
  induction l with
  | nil => exact absurd rfl hl
  | cons p l ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · simpa [word] using conj p.1 p.2
    · simpa [word] using mul (conj p.1 p.2) (ih hl')

/-- Step 1: if `g ≠ 1`, then `g > 1` or `g⁻¹ > 1`. -/
theorem sign_exists [LinearOrder G] (hG : Compatible G) {g : G} (hg : g ≠ 1) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 1 < g ^ e := by
  rcases lt_or_gt_of_ne hg with h | h
  · refine ⟨-1, .inr rfl, ?_⟩
    simpa using (hG g⁻¹ _ _ h).1
  · exact ⟨1, .inl rfl, by simpa using h⟩

/-- The condition of the statement. -/
def SignCondition (G : Type u) [Group G] : Prop :=
  ∀ (k : ℕ) (g : Fin k → G), (∀ i, g i ≠ 1) →
    ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ 1 ∉ P fun i => g i ^ e i

/-- The elements that get a sign. -/
abbrev Places (G : Type u) [Group G] := {g : G // g ≠ 1}

/-- Step 2: signs for all elements at once, by `logic.compact.finite-choices`. -/
theorem all_signs (h : SignCondition G) :
    ∃ e : Places G → ℤ, (∀ g, e g = 1 ∨ e g = -1) ∧
      ∀ s : Finset (Places G), 1 ∉ P fun g : s => g.1.1 ^ e g.1 := by
  classical
  -- one condition for each finite set of elements `≠ 1`
  obtain ⟨e, he, hP⟩ := finite_choices (V := Places G) (fun _ => ({1, -1} : Set ℤ))
    (fun _ => Set.toFinite _) (fun _ => ⟨1, .inl rfl⟩)
    (fun (s : Finset (Places G)) e => 1 ∉ P fun g : s => g.1.1 ^ e g.1)
    (fun s => ⟨s, fun f f' _ _ hff' => by
      have : (fun g : s => g.1.1 ^ f g.1) = fun g : s => g.1.1 ^ f' g.1 :=
        funext fun g => by rw [hff' g.1 g.2]
      simp only [this]⟩)
    (by
      intro t
      -- all elements that occur in the finitely many conditions
      let U : Finset (Places G) := t.biUnion id
      let n := U.equivFin
      obtain ⟨e, he, hP⟩ := h U.card (fun i => (n.symm i).1.1) fun i => (n.symm i).1.2
      refine ⟨fun g => if hg : g ∈ U then e (n ⟨g, hg⟩) else 1, fun g => ?_, fun s hs => ?_⟩
      · dsimp only
        split
        · exact he _
        · exact .inl rfl
      · have sub (g : s) : g.1 ∈ U := Finset.mem_biUnion.mpr ⟨s, hs, g.2⟩
        exact fun h1 => hP (P_mono (fun g : s => n ⟨g.1, sub g⟩) (fun g => by simp [sub g]) h1))
  exact ⟨e, he, hP⟩

/-- Step 3: signs for all elements give an order. -/
theorem orderable_of_signs (e : Places G → ℤ) (he : ∀ g, e g = 1 ∨ e g = -1)
    (hP : ∀ s : Finset (Places G), 1 ∉ P fun g : s => g.1.1 ^ e g.1) : Orderable G := by
  classical
  -- no list of conjugates of chosen elements has the product `1`
  have forbidden (l : List (G × Places G)) (hl : l ≠ []) :
      word (fun g : Places G => g.1 ^ e g) l ≠ 1 := by
    intro h1
    let s := (l.map Prod.snd).toFinset
    refine hP s ⟨l.attach.map fun p => (p.1.1, ⟨p.1.2, ?_⟩), by simpa using hl, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem p.2)
    · refine Eq.trans ?_ h1
      simp only [word, List.map_map, Function.comp_def]
      exact congrArg List.prod (List.attach_map_val (l := l)
        (f := fun p : G × Places G => p.1 * p.2.1 ^ e p.2 * p.1⁻¹))
  let Pos : Set G := {g | ∃ h : g ≠ 1, e ⟨g, h⟩ = 1}
  have neg {g : G} (h : g ≠ 1) (hn : g ∉ Pos) : e ⟨g, h⟩ = -1 :=
    (he ⟨g, h⟩).resolve_left fun h' => hn ⟨h, h'⟩
  have not_both {g : G} (h : g ∈ Pos) : g⁻¹ ∉ Pos := by
    rintro ⟨h', e'⟩
    obtain ⟨h, e⟩ := h
    exact forbidden [(1, ⟨g, h⟩), (1, ⟨g⁻¹, h'⟩)] (by simp) (by simp [word, e, e'])
  have one_of {g : G} (h : g ≠ 1) : g ∈ Pos ∨ g⁻¹ ∈ Pos := by
    by_contra! hn
    have h' : g⁻¹ ≠ 1 := inv_ne_one.mpr h
    exact forbidden [(1, ⟨g, h⟩), (1, ⟨g⁻¹, h'⟩)] (by simp)
      (by simp [word, neg h hn.1, neg h' hn.2])
  have mul {g h : G} (hg : g ∈ Pos) (hh : h ∈ Pos) : g * h ∈ Pos := by
    obtain ⟨g1, eg⟩ := hg
    obtain ⟨h1, eh⟩ := hh
    have ne : g * h ≠ 1 := by
      simpa [word, eg, eh] using forbidden [(1, ⟨g, g1⟩), (1, ⟨h, h1⟩)] (by simp)
    by_contra hn
    refine forbidden [(1, ⟨g * h, ne⟩), (1, ⟨g, g1⟩), (1, ⟨h, h1⟩)] (by simp) ?_
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, neg ne hn, eg, eh]
    group
  have conj {g : G} (x : G) (hg : g ∈ Pos) : x * g * x⁻¹ ∈ Pos := by
    obtain ⟨g1, eg⟩ := hg
    have ne : x * g * x⁻¹ ≠ 1 := by rwa [Ne, conj_eq_one_iff]
    by_contra hn
    refine forbidden [(1, ⟨x * g * x⁻¹, ne⟩), (x, ⟨g, g1⟩)] (by simp) ?_
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, neg ne hn, eg]
    group
  -- `x < y` if `x⁻¹ y` is in `Pos`
  let r : G → G → Prop := fun x y => x⁻¹ * y ∈ Pos
  have tri (x y : G) (hxy : x ≠ y) : r x y ∨ r y x := by
    have := one_of (g := x⁻¹ * y) (by rwa [Ne, inv_mul_eq_one])
    simpa [r] using this
  have irr (x : G) : ¬ r x x := fun ⟨h, _⟩ => h (inv_mul_cancel x)
  have tr (x y z : G) (h : r x y) (h' : r y z) : r x z := by
    have := mul h h'
    rwa [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at this
  have : IsStrictTotalOrder G r :=
    { irrefl := irr
      trans := tr
      trichotomous := fun x y h h' => by
        by_contra hxy
        exact (tri x y hxy).elim h h' }
  refine ⟨linearOrderOfSTO r, fun g x y hxy => ⟨?_, ?_⟩⟩
  · change (g * x)⁻¹ * (g * y) ∈ Pos
    rw [show (g * x)⁻¹ * (g * y) = x⁻¹ * y by group]
    exact hxy
  · change (x * g)⁻¹ * (y * g) ∈ Pos
    rw [show (x * g)⁻¹ * (y * g) = g⁻¹ * (x⁻¹ * y) * g⁻¹⁻¹ by group]
    exact conj g⁻¹ hxy

/-- logic.compact.signs.proof. A group has a total order that is compatible with multiplication on
both sides if and only if any finitely many elements `≠ 1` have signs such that `1` is no product
of conjugates of the elements with these signs. -/
theorem signs (G : Type u) [Group G] : Orderable G ↔ SignCondition G := by
  constructor
  · rintro ⟨_, hG⟩ k g hg
    choose e he pos using fun i => sign_exists hG (hg i)
    exact ⟨e, he, fun h1 => lt_irrefl _ (one_lt_of_mem_P hG pos h1)⟩
  · intro h
    obtain ⟨e, he, hP⟩ := all_signs h
    exact orderable_of_signs e he hP

end Arche.Lessons.Next.N8Compact.Signs
