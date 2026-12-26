import Arche.Lessons.Ramsey.Hypergraph
import Arche.Lessons.Ramsey.Six

/-! Tables of every finite size, and sets of one colour at least as large as their smallest
element. -/

namespace Arche.Lessons.Next.N7Ramsey.Infinite
open Finset Relation
open Ramsey.Hypergraph (Uniform)

/-! ## Tables with one, two, three and more people -/

/-- The people: at the table `n` there are `n + 1` seats. -/
abbrev People := Σ n : ℕ, Fin (n + 1)

/-- A pair is red if both sit at the same table. -/
def Red (x y : People) : Prop := x.1 = y.1

/-- The people at the table with `n + 1` seats. -/
def table (n : ℕ) : Finset People := univ.map (Function.Embedding.sigmaMk n)

lemma mem_table {n : ℕ} {x : People} : x ∈ table n ↔ x.1 = n := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := mem_map.mp h
    rfl
  · rintro rfl
    exact mem_map.mpr ⟨x.2, mem_univ _, rfl⟩

/-- If all pairs of a set are red, all its members sit at one table, and the set is finite. -/
lemma red_finite {S : Set People} (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Red x y) :
    (∃ n, S ⊆ table n) ∧ S.Finite := by
  have one : ∃ n, S ⊆ table n := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, Set.empty_subset _⟩
    refine ⟨x.1, fun y hy => mem_coe.mpr (mem_table.mpr ?_)⟩
    by_cases e : y = x
    · rw [e]
    · exact h y hy x hx e
  obtain ⟨n, hn⟩ := one
  exact ⟨⟨n, hn⟩, (table n).finite_toSet.subset hn⟩

/-- **comb.disorder.false-all-sizes.witness.** -/
theorem all_sizes :
    -- the claim is false
    (¬ ∀ (X : Type) (red : X → X → Prop), Infinite X → (∀ x y, red x y → red y x) →
      (∀ n ≥ 1, ∃ S : Finset X, S.card = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → red x y) →
      ∃ Y : Set X, Y.Infinite ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → red x y) ∧
    -- the example
    (Infinite People ∧ (∀ x y, Red x y → Red y x) ∧
      (∀ n, (table n).card = n + 1 ∧ ∀ x ∈ table n, ∀ y ∈ table n, Red x y) ∧
      ∀ S : Set People, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Red x y) → (∃ n, S ⊆ table n) ∧ S.Finite) ∧
    -- where the argument breaks: different tables have nobody in common, and one person from each
    -- table gives an infinite set with only blue pairs
    (∀ m n, m ≠ n → Disjoint (table m) (table n)) ∧
    ∃ Y : Set People, Y.Infinite ∧ (∀ n, ∃! x, x ∈ Y ∧ x ∈ table n) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ Red x y := by
  have inf : Infinite People := Infinite.of_injective (fun n => (⟨n, 0⟩ : People))
    fun a b e => congrArg Sigma.fst e
  have sym (x y : People) (h : Red x y) : Red y x := h.symm
  have size (n : ℕ) : (table n).card = n + 1 ∧ ∀ x ∈ table n, ∀ y ∈ table n, Red x y :=
    ⟨by simp [table], fun x hx y hy => (mem_table.mp hx).trans (mem_table.mp hy).symm⟩
  refine ⟨fun claim => ?_, ⟨inf, sym, size, fun S h => red_finite h⟩, fun m n ne => ?_,
    Set.range fun n => (⟨n, 0⟩ : People), Set.infinite_range_of_injective
      fun a b e => congrArg Sigma.fst e, fun n => ⟨⟨n, 0⟩, ⟨⟨n, rfl⟩, mem_table.mpr rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨Y, big, h⟩ := claim People Red inf sym fun n hn =>
      ⟨table (n - 1), by rw [(size _).1]; omega, fun x hx y hy _ => (size _).2 x hx y hy⟩
    exact big (red_finite h).2
  · rw [disjoint_left]
    exact fun x hx hy => ne ((mem_table.mp hx).symm.trans (mem_table.mp hy))
  · rintro _ ⟨⟨m, rfl⟩, h⟩
    obtain rfl : m = n := mem_table.mp h
    rfl
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ne h
    obtain rfl : m = n := h
    exact ne rfl

/-! ## A set at least as large as its smallest element -/

section Large
variable {C : Type}

/-- The set `Y ⊆ {1, …, N}` that part (a) asks for. -/
def Large (r m N : ℕ) (f : Finset ℕ → C) : Prop :=
  ∃ Y ⊆ Icc 1 N, m ≤ Y.card ∧ (∃ h : Y.Nonempty, Y.min' h ≤ Y.card) ∧ ∃ c, Uniform f r (Y : Set ℕ) c

/-- The subsets with `r` elements of `{1, …, N}`. -/
abbrev Dom (r N : ℕ) := {s : Finset ℕ // s ∈ (Icc 1 N).powersetCard r}

/-- A colouring of these subsets is bad if there is no set as described. (`Large` reads colourings
of all finite sets, so this is said for each of them that agrees with `g` on `Dom r N`.) -/
def Bad (r m N : ℕ) (g : Dom r N → C) : Prop :=
  ∀ f : Finset ℕ → C, (∀ s : Dom r N, f s = g s) → ¬ Large r m N f

/-- Only the colours of subsets of `{1, …, N}` matter. -/
lemma Large.congr {r m N : ℕ} {f g : Finset ℕ → C}
    (h : ∀ s ∈ (Icc 1 N).powersetCard r, f s = g s) (l : Large r m N f) : Large r m N g := by
  obtain ⟨Y, sub, hm, low, c, mono⟩ := l
  refine ⟨Y, sub, hm, low, c, fun s hs card => ?_⟩
  rw [← h s (mem_powersetCard.mpr ⟨(coe_subset.mp hs).trans sub, card⟩)]
  exact mono s hs card

lemma Large.mono {r m M N : ℕ} (le : M ≤ N) {f : Finset ℕ → C} (l : Large r m M f) :
    Large r m N f := by
  obtain ⟨Y, sub, rest⟩ := l
  exact ⟨Y, sub.trans (Icc_subset_Icc_right le), rest⟩

/-- The vertices of the tree: a number `N` and a bad colouring for it. -/
abbrev Node (C : Type) (r m : ℕ) := Σ N : ℕ, {g : Dom r N → C // Bad r m N g}

/-- The children of a colouring for `N` are its bad continuations to `N + 1`. -/
def Child {r m : ℕ} (v w : Node C r m) : Prop :=
  w.1 = v.1 + 1 ∧ ∀ s hv hw, w.2.1 ⟨s, hw⟩ = v.2.1 ⟨s, hv⟩

/-- A bad colouring for `N`, cut out of a colouring of all sets. -/
def cut {r m : ℕ} (N : ℕ) (f : Finset ℕ → C) (h : ¬ Large r m N f) : Node C r m :=
  ⟨N, fun s => f s, fun _ e l => h (l.congr fun s hs => e ⟨s, hs⟩)⟩

lemma exists_cut [Inhabited C] {r m : ℕ} (v : Node C r m) :
    ∃ f h, v = cut v.1 f h := by
  classical
  obtain ⟨N, g, bad⟩ := v
  let f : Finset ℕ → C := fun s => if h : s ∈ (Icc 1 N).powersetCard r then g ⟨s, h⟩ else default
  have e (s : Dom r N) : f s = g s := dite_eq_left s.2
  refine ⟨f, bad f e, ?_⟩
  simp only [cut, Sigma.mk.injEq, heq_eq_eq, true_and]
  exact Subtype.ext (funext fun s => (e s).symm)

/-- Step 1: if there are bad colourings for every `N`, one colouring is bad for every `N`. -/
lemma infinite_bad [Finite C] [Inhabited C] {r m : ℕ} (hr : 1 ≤ r)
    (bad : ∀ N, ∃ f : Finset ℕ → C, ¬ Large r m N f) :
    ∃ F : Finset ℕ → C, ∀ N, ¬ Large r m N F := by
  classical
  let : Infinite (Node C r m) := Infinite.of_surjective Sigma.fst fun N =>
    ⟨cut N _ (bad N).choose_spec, rfl⟩
  let root : Node C r m := cut 0 _ (bad 0).choose_spec
  -- a bad colouring stays bad if it is restricted, so every vertex is reached from the root
  have reach (N : ℕ) : ∀ (f : Finset ℕ → C) (h : ¬ Large r m N f),
      ReflTransGen Child root (cut N f h) := by
    induction N with
    | zero =>
      intro f h
      have : IsEmpty (Dom r 0) := ⟨fun s => by
        obtain ⟨sub, card⟩ := mem_powersetCard.mp s.2
        have := card_le_card sub
        simp at this
        simp [this] at card
        omega⟩
      have e : root = cut 0 f h := by
        simp only [root, cut, Sigma.mk.injEq, heq_eq_eq, true_and]
        exact Subtype.ext (Subsingleton.elim _ _)
      rw [e]
    | succ N ih =>
      intro f h
      exact (ih f fun l => h (l.mono N.le_succ)).tail ⟨rfl, fun _ _ _ => rfl⟩
  -- each colouring has only finitely many children
  have few (v : Node C r m) : {w | Child v w}.Finite := by
    refine (Set.finite_range (Sigma.mk (v.1 + 1) : _ → Node C r m)).subset ?_
    rintro ⟨N, g⟩ ⟨e, -⟩
    obtain rfl : N = v.1 + 1 := e
    exact ⟨g, rfl⟩
  obtain ⟨p, p0, step⟩ := Ramsey.Konig.path Child root
    (fun v => by obtain ⟨f, h, e⟩ := exists_cut v; rw [e]; exact reach _ f h) few
  have level (i : ℕ) : (p i).1 = i := by
    induction i with
    | zero => rw [p0]; rfl
    | succ i ih => rw [(step i).1, ih]
  -- the path gives the colouring
  have stable (i j : ℕ) (le : i ≤ j) (s) (hi : s ∈ (Icc 1 (p i).1).powersetCard r)
      (hj : s ∈ (Icc 1 (p j).1).powersetCard r) : (p j).2.1 ⟨s, hj⟩ = (p i).2.1 ⟨s, hi⟩ := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      have mid : s ∈ (Icc 1 (p j).1).powersetCard r := by
        refine powersetCard_mono (Icc_subset_Icc_right ?_) hi
        rw [level, level]; exact le
      exact ((step j).2 s mid hj).trans (ih mid)
  let F : Finset ℕ → C := fun s =>
    if h : ∃ i, s ∈ (Icc 1 (p i).1).powersetCard r then (p h.choose).2.1 ⟨s, h.choose_spec⟩
    else default
  refine ⟨F, fun N => ?_⟩
  have := (p N).2.2 F fun ⟨s, hs⟩ => by
    have h : ∃ i, s ∈ (Icc 1 (p i).1).powersetCard r := ⟨N, hs⟩
    rw [show F s = _ from dite_eq_left h]
    rcases le_total h.choose N with le | le
    · exact (stable _ _ le s h.choose_spec hs).symm
    · exact stable _ _ le s hs h.choose_spec
  rwa [level] at this

/-- Step 2: a long beginning of an infinite set of one colour. -/
lemma long_piece [Finite C] {r m : ℕ} (hr : 1 ≤ r) (F : Finset ℕ → C) :
    ∃ N, Large r m N F := by
  obtain ⟨H, pos, inf, c, mono⟩ :=
    Ramsey.Hypergraph.infinitePart r hr (Set.Ici 1) (Set.Ici_infinite 1) F
  obtain ⟨a, ha⟩ : ∃ a, IsLeast H a := ⟨_, Nat.sInf_mem inf.nonempty, fun _ h => Nat.sInf_le h⟩
  -- the smallest elements of `H`, as many as the larger one of `m` and `min H`
  let q : ℕ → ℕ := Nat.nth (· ∈ H)
  have qH (i) : q i ∈ H := Nat.nth_mem_of_infinite (p := (· ∈ H)) inf i
  have qm : StrictMono q := Nat.nth_strictMono (p := (· ∈ H)) inf
  have q0 : q 0 = a := by
    refine le_antisymm ?_ (ha.2 (qH 0))
    obtain ⟨i, hi⟩ : a ∈ Set.range q := by
      rw [Nat.range_nth_of_infinite (p := (· ∈ H)) inf]; exact ha.1
    exact hi ▸ qm.monotone (Nat.zero_le i)
  let t := max m a
  have a1 : 1 ≤ a := pos ha.1
  have t0 : 0 < t := lt_of_lt_of_le a1 (le_max_right _ _)
  let Y := (range t).image q
  have size : Y.card = t := (card_image_of_injective _ qm.injective).trans (card_range t)
  have aY : a ∈ Y := mem_image.mpr ⟨0, mem_range.mpr t0, q0⟩
  have YH : (Y : Set ℕ) ⊆ H := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact qH i
  refine ⟨Y.sup id, Y, fun y hy => mem_Icc.mpr ⟨pos (YH hy), le_sup (f := id) hy⟩, ?_,
    ⟨⟨a, aY⟩, ?_⟩, c, fun s hs => mono s (hs.trans YH)⟩
  · rw [size]; exact le_max_left _ _
  · rw [size]; exact (min'_le _ _ aY).trans (le_max_right _ _)

/-- Part (a). -/
lemma large_exists [Finite C] [Inhabited C] {r m : ℕ} (hr : 1 ≤ r) :
    ∃ N, ∀ f : Finset ℕ → C, Large r m N f := by
  by_contra! bad
  obtain ⟨F, hF⟩ := infinite_bad hr bad
  obtain ⟨N, h⟩ := long_piece (m := m) hr F
  exact hF N h

end Large

/-- Three elements of a set, in their order. -/
lemma three_of {Y : Finset ℕ} (h : 3 ≤ Y.card) :
    ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, a < b ∧ b < c := by
  let e := Y.orderEmbOfFin rfl
  exact ⟨e ⟨0, by omega⟩, orderEmbOfFin_mem .., e ⟨1, by omega⟩, orderEmbOfFin_mem ..,
    e ⟨2, by omega⟩, orderEmbOfFin_mem .., e.strictMono (Fin.mk_lt_mk.mpr (by decide)),
    e.strictMono (Fin.mk_lt_mk.mpr (by decide))⟩

/-- Step 3, five points: the colouring of `comb.ramsey.six`, read on the numbers `1, …, 5`. -/
lemma five_bad (N : ℕ) (hN : N ≤ 5) : ∃ f : Finset ℕ → Bool, ¬ Large 2 3 N f := by
  classical
  obtain ⟨c, free⟩ := Ramsey.Six.onePoint.2
  let f (s : Finset ℕ) : Bool :=
    decide (∃ i j : Fin 5, i < j ∧ s = {i.val + 1, j.val + 1} ∧ c i j = true)
  have same : ∀ i j a b : Fin 5, i < j → a < b →
      ({i.val + 1, j.val + 1} : Finset ℕ) = {a.val + 1, b.val + 1} → i = a ∧ j = b := by
    decide +kernel
  have val (i j : Fin 5) (ij : i < j) : f {i.val + 1, j.val + 1} = c i j := by
    rw [Bool.eq_iff_iff]
    simp only [f, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, ab, e, h⟩
      obtain ⟨rfl, rfl⟩ := same i j a b ij ab e
      exact h
    · exact fun h => ⟨i, j, ij, rfl, h⟩
  refine ⟨f, ?_⟩
  rintro ⟨Y, sub, hm, -, col, mono⟩
  obtain ⟨x, hx, y, hy, z, hz, xy, yz⟩ := three_of hm
  have name {x} (hx : x ∈ Y) : ∃ i : Fin 5, x = i.val + 1 := by
    have := mem_Icc.mp (sub hx)
    exact ⟨⟨x - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨i, rfl⟩ := name hx
  obtain ⟨j, rfl⟩ := name hy
  obtain ⟨k, rfl⟩ := name hz
  have ij : i < j := by omega
  have jk : j < k := by omega
  have pair {u v : Fin 5} (hu : u.val + 1 ∈ Y) (hv : v.val + 1 ∈ Y) (uv : u < v) : c u v = col := by
    rw [← val u v uv]
    apply mono
    · rw [coe_subset, insert_subset_iff, singleton_subset_iff]
      exact ⟨hu, hv⟩
    · exact card_pair (by omega)
  refine free ⟨i, j, k, ij, jk, ?_⟩
  simp [Ramsey.Six.mono, pair hx hy ij, pair hx hz (ij.trans jk), pair hy hz jk]

/-- Step 3, six points: of two triangles of one colour one has its smallest element at most `3`. -/
lemma six_good (f : Finset ℕ → Bool) : Large 2 3 6 f := by
  classical
  let c (i j : Fin 6) : Bool := f {i.val + 1, j.val + 1}
  obtain ⟨-, nodup, two⟩ := Ramsey.Six.byAngles.1 c
  let L := Ramsey.Six.triples6.filter (Ramsey.Six.mono c)
  obtain ⟨⟨i, j, k⟩, mem, ne⟩ := exists_mem_ne
    (show 1 < L.toFinset.card by rw [List.toFinset_card_of_nodup (nodup.filter _)]; exact two)
    (3, 4, 5)
  obtain ⟨ml, col⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
  -- only the triangle `4, 5, 6` has a smallest element larger than `3`
  have table : ∀ t ∈ Ramsey.Six.triples6, t ≠ (3, 4, 5) →
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧ t.1.val + 1 ≤ 3 := by decide +kernel
  obtain ⟨ij, jk, small⟩ := table _ ml ne
  simp only at ij jk small
  simp only [Ramsey.Six.mono, Bool.and_eq_true, beq_iff_eq] at col
  have size : ({i.val + 1, j.val + 1, k.val + 1} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  refine ⟨{i.val + 1, j.val + 1, k.val + 1}, ?_, size.ge, ⟨insert_nonempty _ _, ?_⟩, c i j, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Icc]
    omega
  · rw [size]
    exact (min'_le _ _ (mem_insert_self _ _)).trans small
  · intro s sub card
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp card
    have hx := sub (show x ∈ _ by simp)
    have hy := sub (show y ∈ _ by simp)
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact (xy rfl).elim
      | rfl
      | exact col.1.symm
      | exact col.2.symm
      | (refine (congrArg f (pair_comm _ _)).trans ?_; first | rfl | exact col.1.symm | exact col.2.symm)

/-- **comb.disorder.large-sets.proof.** -/
theorem large_sets :
    (∀ r c m : ℕ, 1 ≤ r → 1 ≤ c → r ≤ m → ∃ N, ∀ f : Finset ℕ → Fin c, Large r m N f) ∧
    IsLeast {N | ∀ f : Finset ℕ → Bool, Large 2 3 N f} 6 := by
  refine ⟨fun r c m hr hc _ => ?_, six_good, fun N hN => ?_⟩
  · let : Inhabited (Fin c) := ⟨⟨0, hc⟩⟩
    exact large_exists hr
  · by_contra! lt
    obtain ⟨f, bad⟩ := five_bad N (by omega)
    exact bad (hN f)

end Arche.Lessons.Next.N7Ramsey.Infinite
