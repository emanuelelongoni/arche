import Arche.Lessons.Category.CartesianClosedLaws
import Arche.Lessons.Category.NumbersObjects
import Mathlib.CategoryTheory.Products.Basic

/-!
Certificates for the numerals, the predecessor arrow and the missing natural numbers object of finite sets
(issue 525). In Lean, `f ≫ g` is the prose `g ∘ f`, and `place z s n` is the numeral `[n]`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.InfiniteNumbers

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules TerminalObjects PointsAndProbes
  NumbersObjects ProductArrows

universe v u v' u' w

section General

variable {C : Type u} [Category.{v} C] {T N P : C} {z : T ⟶ N} {s : N ⟶ N}

/-! ### cat.numbers.predecessor -/

/-- cat.numbers.predecessor.proof. Only one product is used, and not that `T` is terminal. -/
theorem predecessor (h : Naturals z s) {p₁ p₂ : P ⟶ N} (hP : Product p₁ p₂) :
    ∃ p : N ⟶ N, (z ≫ p = z ∧ s ≫ p = 𝟙 N) ∧
      ∀ p' : N ⟶ N, z ≫ p' = z ∧ s ≫ p' = 𝟙 N → p' = p := by
  -- Step 1. The sequence of pairs.
  let w : P ⟶ P := pairing hP (p₁ ≫ s) p₁
  have w₁ : w ≫ p₁ = p₁ ≫ s := pairing_fst hP _ _
  have w₂ : w ≫ p₂ = p₁ := pairing_snd hP _ _
  let zz : T ⟶ P := pairing hP z z
  obtain ⟨u, ⟨start, step⟩, only⟩ := h P zz w
  -- Step 2. The first entry is the number itself.
  have first : u ≫ p₁ = 𝟙 N := by
    apply (h N z s).unique _ (identityMaps z s)
    constructor
    · rw [← Category.assoc, start]
      exact pairing_fst hP _ _
    · calc
        s ≫ u ≫ p₁ = u ≫ w ≫ p₁ := by rw [← Category.assoc, step, Category.assoc]
        _ = (u ≫ p₁) ≫ s := by rw [w₁, Category.assoc]
  refine ⟨u ≫ p₂, ⟨?_, ?_⟩, ?_⟩
  -- Step 3. The second entry is the predecessor.
  · rw [← Category.assoc, start]
    exact pairing_snd hP _ _
  · rw [← Category.assoc, step, Category.assoc, w₂, first]
  -- Step 4. There is no other.
  · rintro p' ⟨hz, hs⟩
    let x : N ⟶ P := pairing hP (𝟙 N) p'
    have x₁ : x ≫ p₁ = 𝟙 N := pairing_fst hP _ _
    have x₂ : x ≫ p₂ = p' := pairing_snd hP _ _
    have same : x = u := by
      apply only
      constructor
      · apply Arche.PairCodes.sameReadings hP
        · rw [Category.assoc, x₁, Category.comp_id]
          exact (pairing_fst hP _ _).symm
        · rw [Category.assoc, x₂, hz]
          exact (pairing_snd hP _ _).symm
      · apply Arche.PairCodes.sameReadings hP
        · rw [Category.assoc, x₁, Category.assoc, w₁, ← Category.assoc, x₁, Category.comp_id,
            Category.id_comp]
        · rw [Category.assoc, x₂, hs, Category.assoc, w₂, x₁]
    rw [← x₂, same]

/-- cat.numbers.predecessor, the values in sets. -/
theorem predecessorValues (p : ℕ → ℕ) :
    (p 0 = 0 ∧ ∀ n, p (n + 1) = n) ↔ p = fun n => n - 1 := by
  constructor
  · rintro ⟨h0, hs⟩
    funext n
    cases n with
    | zero => exact h0
    | succ n => exact hs n
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

/-! ### cat.numbers.infinite -/

/-- Step 1. An arrow that separates zero from the successors. -/
theorem separate (one : Terminal T) (h : Naturals z s) :
    ∃ c : N ⟶ N, z ≫ c = place z s 1 ∧ ∀ x : T ⟶ N, (x ≫ s) ≫ c = z := by
  obtain ⟨b, _⟩ := one N
  obtain ⟨c, ⟨start, step⟩, _⟩ := h N (place z s 1) (b ≫ z)
  have jump : s ≫ c = b ≫ z := by
    calc
      s ≫ c = (c ≫ b) ≫ z := by rw [step, Category.assoc]
      _ = b ≫ z := by rw [sameInto one (c ≫ b) b]
  refine ⟨c, start, fun x => ?_⟩
  rw [Category.assoc, jump, ← Category.assoc, afterPoint one, Category.id_comp]

theorem one_eq (z : T ⟶ N) (s : N ⟶ N) : place z s 1 = z ≫ s := by rw [place_succ, place_zero]

/-- Step 1. Clause 1. -/
theorem zeroNotSuccessor (one : Terminal T) (h : Naturals z s) (move : z ≫ s ≠ z) :
    ¬ ∃ x : T ⟶ N, x ≫ s = z := by
  rintro ⟨x, hx⟩
  obtain ⟨c, start, jump⟩ := separate one h
  apply move
  calc
    z ≫ s = place z s 1 := (one_eq z s).symm
    _ = z ≫ c := start.symm
    _ = (x ≫ s) ≫ c := by rw [hx]
    _ = z := jump x

/-- Step 2. Arrows that replace every numeral above `[r]` by `[r]`. -/
theorem cutOff (one : Terminal T) (h : Naturals z s) (r : ℕ) :
    ∃ t : N ⟶ N, ∀ n, place z s n ≫ t = place z s (min n r) := by
  induction r with
  | zero =>
    obtain ⟨b, _⟩ := one N
    refine ⟨b ≫ z, fun n => ?_⟩
    rw [← Category.assoc, afterPoint one, Category.id_comp, Nat.min_zero, place_zero]
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ⟨start, step⟩, _⟩ := h N z (t ≫ s)
    refine ⟨t', fun n => ?_⟩
    induction n with
    | zero => rw [Nat.zero_min, place_zero, start]
    | succ n ih => calc
        place z s (n + 1) ≫ t' = (place z s n ≫ t') ≫ t ≫ s := by
          rw [place_succ, Category.assoc, step, Category.assoc]
        _ = place z s (min (min n (r + 1)) r) ≫ s := by rw [ih, ← Category.assoc, ht]
        _ = place z s (min n r) ≫ s := by rw [show min (min n (r + 1)) r = min n r by omega]
        _ = place z s (min (n + 1) (r + 1)) := by
          rw [← place_succ, show min (n + 1) (r + 1) = min n r + 1 by omega]

/-- Step 3. An arrow that tells even places from odd ones. -/
theorem parity (one : Terminal T) (h : Naturals z s) :
    ∃ q : N ⟶ N, ∀ n, (Even n → place z s n ≫ q = place z s 0) ∧
      (Odd n → place z s n ≫ q = place z s 1) := by
  obtain ⟨c, start, jump⟩ := separate one h
  have c0 : place z s 0 ≫ c = place z s 1 := by rw [place_zero, start]
  have c1 : place z s 1 ≫ c = place z s 0 := by rw [one_eq, jump, place_zero]
  obtain ⟨q, ⟨q0, qs⟩, _⟩ := h N z c
  have next (n : ℕ) : place z s (n + 1) ≫ q = (place z s n ≫ q) ≫ c := by
    rw [place_succ, Category.assoc, qs, Category.assoc]
  refine ⟨q, fun n => ?_⟩
  induction n with
  | zero => exact ⟨fun _ => by rw [place_zero, q0], fun odd => absurd odd (by decide)⟩
  | succ n ih =>
    constructor
    · intro even
      have odd : Odd n := by rcases Nat.even_or_odd n with e | o
                             · exact absurd even (Nat.not_even_iff_odd.mpr e.add_one)
                             · exact o
      rw [next, ih.2 odd, c1]
    · intro odd
      have even : Even n := by rcases Nat.even_or_odd n with e | o
                               · exact e
                               · exact absurd o.add_one (Nat.not_even_iff_odd.mpr odd)
      rw [next, ih.1 even, c0]

/-- Step 4. A repetition becomes a repetition of neighbours, and then `[0] = [1]`. -/
theorem noRepetition (one : Terminal T) (h : Naturals z s) (move : z ≫ s ≠ z) {m n : ℕ} (lt : m < n) :
    place z s m ≠ place z s n := by
  intro same
  obtain ⟨t, ht⟩ := cutOff one h (m + 1)
  have neighbours : place z s m = place z s (m + 1) := by
    have cut := (ht m).symm.trans ((congrArg (· ≫ t) same).trans (ht n))
    rwa [show min m (m + 1) = m by omega, show min n (m + 1) = m + 1 by omega] at cut
  obtain ⟨q, hq⟩ := parity one h
  have images : place z s m ≫ q = place z s (m + 1) ≫ q := by rw [neighbours]
  have clash : place z s 0 = place z s 1 := by
    rcases Nat.even_or_odd m with e | o
    · rw [← (hq m).1 e, images, (hq (m + 1)).2 e.add_one]
    · rw [← (hq (m + 1)).1 o.add_one, ← images, (hq m).2 o]
  rw [place_zero, one_eq] at clash
  exact move clash.symm

theorem different (one : Terminal T) (h : Naturals z s) (move : z ≫ s ≠ z) {m n : ℕ} (ne : m ≠ n) :
    place z s m ≠ place z s n := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact noRepetition one h move lt
  · exact fun same => noRepetition one h move gt same.symm

/-- cat.numbers.infinite.proof. The category has a terminal object. Nothing else is assumed for clauses 1
and 2. Clause 3 assumes one product. -/
theorem infinite (one : Terminal T) (h : Naturals z s) (move : z ≫ s ≠ z) :
    -- The numerals.
    (place z s 0 = z ∧ ∀ n, place z s n = z ≫ power s n ∧ place z s n ≫ s = place z s (n + 1)) ∧
    -- 1.
    (¬ ∃ x : T ⟶ N, x ≫ s = z) ∧
    -- 2.
    ((∀ m n, m ≠ n → place z s m ≠ place z s n) ∧ PointInfinite T N) ∧
    -- 3.
    ∀ {P : C} {p₁ p₂ : P ⟶ N}, Product p₁ p₂ →
      PointInjective T s ∧ ¬ PointSurjective T s ∧ DedekindInfinite T N := by
  have missed := zeroNotSuccessor one h move
  have all : ∀ m n, m ≠ n → place z s m ≠ place z s n := fun _ _ => different one h move
  refine ⟨⟨place_zero z s, fun n => ⟨rfl, (place_succ z s n).symm⟩⟩, missed, ⟨all, _, all⟩, fun hP => ?_⟩
  -- Step 5.
  obtain ⟨p, ⟨_, cancel⟩, _⟩ := predecessor h hP
  have inj : PointInjective T s := fun x y same => by
    calc
      x = (x ≫ s) ≫ p := by rw [Category.assoc, cancel, Category.comp_id]
      _ = (y ≫ s) ≫ p := by rw [same]
      _ = y := by rw [Category.assoc, cancel, Category.comp_id]
  have not : ¬ PointSurjective T s := fun onto => missed (onto z)
  exact ⟨inj, not, s, inj, not⟩

/-- cat.numbers.infinite, the trivial case. Every numeral is zero, so clauses 1 and 2 fail. -/
theorem trivialCase (same : z ≫ s = z) : (∀ n, place z s n = z) ∧ ∃ x : T ⟶ N, x ≫ s = z := by
  refine ⟨fun n => ?_, z, same⟩
  induction n with
  | zero => exact place_zero z s
  | succ n ih => rw [place_succ, ih, same]

/-! ### cat.numbers.infinite-with-product

The route by the predecessor. None of the lemmas of the section above is used. -/

/-- Step 4. If `p` cancels `s` and zero is not a successor, then stepping back separates the numerals. -/
theorem stepBack {p : N ⟶ N} (cancel : s ≫ p = 𝟙 N) (missed : ¬ ∃ x : T ⟶ N, x ≫ s = z) {m n : ℕ}
    (lt : m < n) : place z s m ≠ place z s n := by
  have back (k : ℕ) : place z s (k + 1) ≫ p = place z s k := by
    rw [place_succ, Category.assoc, cancel, Category.comp_id]
  intro same
  -- Apply `p` to both sides `m` times.
  have down : ∀ j, j ≤ m → place z s (m - j) = place z s (n - j) := by
    intro j
    induction j with
    | zero => exact fun _ => same
    | succ j ih =>
      intro le
      have step : place z s (m - j) ≫ p = place z s (n - j) ≫ p := by rw [ih (by omega)]
      rwa [show m - j = m - (j + 1) + 1 by omega, show n - j = n - (j + 1) + 1 by omega, back, back] at step
  have zero := down m le_rfl
  rw [Nat.sub_self, place_zero, show n - m = n - m - 1 + 1 by omega, place_succ] at zero
  exact missed ⟨_, zero.symm⟩

/-- cat.numbers.infinite-with-product.proof. One arrow `p` with `z ≫ p = z` and `s ≫ p = 𝟙` gives
everything. That `T` is terminal is not used. -/
theorem infiniteWithProduct (h : Naturals z s) (move : z ≫ s ≠ z) {p₁ p₂ : P ⟶ N}
    (hP : Product p₁ p₂) :
    -- 1.
    (PointInjective T s ∧ ¬ (∃ x : T ⟶ N, x ≫ s = z) ∧ ¬ PointSurjective T s ∧ DedekindInfinite T N) ∧
    -- 2.
    (∀ m n, m ≠ n → place z s m ≠ place z s n) ∧ PointInfinite T N := by
  -- Step 1. The predecessor.
  obtain ⟨p, ⟨start, cancel⟩, _⟩ := predecessor h hP
  have back (x : T ⟶ N) : (x ≫ s) ≫ p = x := by rw [Category.assoc, cancel, Category.comp_id]
  -- Step 2. Point-injective.
  have inj : PointInjective T s := fun x y same => by rw [← back x, same, back y]
  -- Step 3. If `z` were the successor of `x`, then `x` would be `z`.
  have missed : ¬ ∃ x : T ⟶ N, x ≫ s = z := by
    rintro ⟨x, hx⟩
    have zero : x = z := by rw [← back x, hx, start]
    exact move (zero ▸ hx)
  have not : ¬ PointSurjective T s := fun onto => missed (onto z)
  -- Step 4. The numerals.
  have all : ∀ m n, m ≠ n → place z s m ≠ place z s n := by
    intro m n ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact stepBack cancel missed lt
    · exact fun same => stepBack cancel missed gt same.symm
  exact ⟨⟨inj, missed, not, s, inj, not⟩, all, _, all⟩

end General

/-! ### The remark on pairs of sets -/

section Pairs

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Natural numbers objects side by side. -/
theorem sideBySide {T N : C} {T' N' : D} {z : T ⟶ N} {s : N ⟶ N} {z' : T' ⟶ N'} {s' : N' ⟶ N'}
    (h : Naturals z s) (h' : Naturals z' s') :
    Naturals (C := C × D) (T := (T, T')) (N := (N, N')) (Prod.mkHom z z') (Prod.mkHom s s') := by
  intro Y j g
  obtain ⟨a, ⟨a0, as⟩, onlyA⟩ := h Y.1 j.1 g.1
  obtain ⟨b, ⟨b0, bs⟩, onlyB⟩ := h' Y.2 j.2 g.2
  refine ⟨(a, b), ⟨Prod.ext a0 b0, Prod.ext as bs⟩, fun w hw => ?_⟩
  exact Prod.ext (onlyA w.1 ⟨congrArg Prod.fst hw.1, congrArg Prod.fst hw.2⟩)
    (onlyB w.2 ⟨congrArg Prod.snd hw.1, congrArg Prod.snd hw.2⟩)

/-- cat.numbers.infinite, the last paragraph. The points are all pairs, the numerals are the pairs `(n, n)`. -/
theorem pairsOfSets :
    let zero : ((One, One) : Type u × Type u) ⟶ (Nums, Nums) := Prod.mkHom (pick One ⟨0⟩) (pick One ⟨0⟩)
    let succ : ((Nums, Nums) : Type u × Type u) ⟶ (Nums, Nums) := Prod.mkHom next next
    let pair (m n : ℕ) : ((One, One) : Type u × Type u) ⟶ (Nums, Nums) :=
      Prod.mkHom (pick One ⟨m⟩) (pick One ⟨n⟩)
    Terminal ((One, One) : Type u × Type u) ∧ Naturals zero succ ∧ NonTrivial zero succ ∧
      (∀ x, ∃ m n, x = pair m n) ∧ (∀ m n m' n', pair m n = pair m' n' → m = m' ∧ n = n') ∧
      (∀ n, place zero succ n = pair n n) ∧ ∀ n, place zero succ n ≠ pair 0 1 := by
  intro zero succ pair
  have value {m n : ℕ} (h : pick One (⟨m⟩ : Nums.{u}) = pick One ⟨n⟩) : m = n :=
    congrArg ULift.down (types_congr_hom h .unit)
  have inj : ∀ m n m' n', pair m n = pair m' n' → m = m' ∧ n = n' := fun m n m' n' h =>
    ⟨value (congrArg Prod.fst h), value (congrArg Prod.snd h)⟩
  have numerals : ∀ n, place zero succ n = pair n n := by
    intro n
    induction n with
    | zero => exact place_zero _ _
    | succ n ih => rw [place_succ, ih]; rfl
  refine ⟨fun X => ?_, sideBySide ordinary ordinary, fun h => ?_, fun x => ?_, inj, numerals, fun n h => ?_⟩
  · obtain ⟨a, ha⟩ := oneTerminal X.1
    obtain ⟨b, hb⟩ := oneTerminal X.2
    exact ⟨(a, b), fun g => Prod.ext (ha g.1) (hb g.2)⟩
  · have := (inj 1 1 0 0 h).1
    omega
  · exact ⟨(x.1 .unit).down, (x.2 .unit).down, Prod.ext ((members (fun _ => rfl)).2 x.1)
      ((members (fun _ => rfl)).2 x.2)⟩
  · rw [numerals] at h
    have := inj _ _ _ _ h
    omega

end Pairs

/-! ### cat.numbers.predecessor-always -/

section Witness

/-- Two objects. -/
inductive Ob
  | one
  | num

/-- The sets `{∗}` and `ℕ`. -/
def Ob.carrier : Ob → Type
  | .one => Unit
  | .num => ℕ

/-- Injective, or with only finitely many values. -/
def Good {X Y : Type} (f : X → Y) : Prop := Function.Injective f ∨ (Set.range f).Finite

/-- If one of the two sets is `{∗}`, every function qualifies. -/
theorem allGood {X Y : Ob} (h : X = .one ∨ Y = .one) (f : X.carrier → Y.carrier) : Good f := by
  right
  rcases h with rfl | rfl
  · have : Finite (Ob.one.carrier) := inferInstanceAs (Finite Unit)
    exact Set.finite_range f
  · have : Finite (Ob.one.carrier) := inferInstanceAs (Finite Unit)
    exact Set.toFinite _

/-- Step 1. Composites. -/
theorem goodComp {X Y Z : Type} {f : X → Y} {g : Y → Z} (hf : Good f) (hg : Good g) : Good (g ∘ f) := by
  rcases hf with fi | ff
  · rcases hg with gi | gf
    · exact Or.inl (gi.comp fi)
    · exact Or.inr (gf.subset (Set.range_comp_subset_range f g))
  · right
    rw [Set.range_comp]
    exact ff.image g

/-- Step 1. The category. Between `ℕ` and `ℕ` the condition on `Good` selects the arrows. If one of the
objects is `{∗}`, it holds for all functions by `allGood`. -/
instance few : Category.{0} Ob where
  Hom X Y := {f : X.carrier → Y.carrier // Good f}
  id X := ⟨id, Or.inl Function.injective_id⟩
  comp f g := ⟨g.1 ∘ f.1, goodComp f.2 g.2⟩

def zero : Ob.one ⟶ Ob.num := ⟨fun _ => (0 : ℕ), allGood (X := .one) (Y := .num) (Or.inl rfl) _⟩
def succ : Ob.num ⟶ Ob.num := ⟨Nat.succ, Or.inl Nat.succ_injective⟩

theorem oneIsTerminal : Terminal Ob.one := fun _ =>
  ⟨⟨fun _ => (), allGood (Or.inr rfl) _⟩, fun _ => Subtype.ext (funext fun _ => rfl)⟩

/-- Step 2. If two values agree, the sequence has at most `n` values. -/
theorem fewValues {Y : Type} {u : ℕ → Y} {g : Y → Y} (hu : ∀ k, u (k + 1) = g (u k)) {m n : ℕ} (lt : m < n)
    (same : u m = u n) : Set.range u = u '' Set.Iio n := by
  -- From place `n` on, the values from place `m` on come again.
  have repeats : ∀ i, u (n + i) = u (m + i) := by
    intro i
    induction i with
    | zero => exact same.symm
    | succ i ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hu, hu, ih]
  apply Set.Subset.antisymm _ (Set.image_subset_range _ _)
  rintro _ ⟨k, rfl⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases small : k < n
    · exact ⟨k, small, rfl⟩
    · have move := repeats (k - n)
      rw [show n + (k - n) = k by omega] at move
      rw [move]
      exact ih _ (by omega)

/-- Step 2. A natural numbers object. -/
theorem zero_succ : Naturals zero succ := by
  intro Y j g
  obtain ⟨u, ⟨u0, us⟩, only⟩ := Arche.Recursion.iterator (j.1 ()) g.1
  have good : Good u := by
    by_cases inj : Function.Injective u
    · exact Or.inl inj
    · right
      obtain ⟨m, n, same, ne⟩ : ∃ m n, u m = u n ∧ m ≠ n := by
        simpa only [Function.Injective, not_forall, exists_prop] using inj
      rcases lt_or_gt_of_ne ne with lt | gt
      · rw [fewValues us lt same]
        exact (Set.finite_Iio n).image u
      · rw [fewValues us gt same.symm]
        exact (Set.finite_Iio m).image u
  refine ⟨⟨u, good⟩, ⟨Subtype.ext (funext fun _ => u0), Subtype.ext (funext us)⟩, fun w hw => ?_⟩
  exact Subtype.ext (only w.1 ⟨congrFun (congrArg Subtype.val hw.1) (),
    fun n => congrFun (congrArg Subtype.val hw.2) n⟩)

/-- Step 4. No arrow undoes the successor. -/
theorem noPredecessor : ¬ ∃ p : Ob.num ⟶ Ob.num, succ ≫ p = 𝟙 Ob.num := by
  rintro ⟨⟨p, good⟩, hp⟩
  change ℕ → ℕ at p
  have value (n : ℕ) : p (n + 1) = n := congrFun (congrArg Subtype.val hp) n
  rcases good with inj | fin
  · exact absurd (inj (value (p 0)).symm) (Nat.succ_ne_zero _).symm
  · have all : Set.range p = Set.univ := Set.eq_univ_of_forall fun n => ⟨n + 1, value n⟩
    exact Set.infinite_univ (α := ℕ) (all ▸ (fin : (Set.range (α := ℕ) p).Finite))

/-- cat.numbers.predecessor-always.witness. -/
theorem withoutProduct :
    -- Step 1. The arrows and the terminal object.
    ((∀ (X Y : Ob) (f : X.carrier → Y.carrier), X = .one ∨ Y = .one → ∃ a : X ⟶ Y, a.1 = f) ∧
      (∀ f : ℕ → ℕ, (∃ a : Ob.num ⟶ Ob.num, a.1 = f) ↔ Function.Injective f ∨ (Set.range f).Finite) ∧
      Terminal Ob.one) ∧
    -- Steps 2 and 3.
    Naturals zero succ ∧ NonTrivial zero succ ∧
    -- Step 4.
    (¬ ∃ p : Ob.num ⟶ Ob.num, succ ≫ p = 𝟙 Ob.num) ∧
    -- The last paragraph.
    ¬ ∃ (P : Ob) (p₁ p₂ : P ⟶ Ob.num), Product p₁ p₂ := by
  refine ⟨⟨fun X Y f h => ⟨⟨f, allGood h f⟩, rfl⟩, fun f => ⟨?_, fun h => ⟨⟨f, h⟩, rfl⟩⟩, oneIsTerminal⟩,
    zero_succ, fun h => ?_, noPredecessor, ?_⟩
  · rintro ⟨a, rfl⟩
    exact a.2
  · exact Nat.one_ne_zero (congrFun (congrArg Subtype.val h) ())
  · rintro ⟨P, p₁, p₂, hP⟩
    obtain ⟨p, ⟨_, hp⟩, _⟩ := predecessor zero_succ hP
    exact noPredecessor ⟨p, hp⟩

/-- cat.numbers.predecessor-always. The claim without a product is false. -/
theorem predecessorAlways : ¬ ∀ (C : Type) [Category.{0} C] (T N : C) (z : T ⟶ N) (s : N ⟶ N), Terminal T →
    Naturals z s → NonTrivial z s → ∃ p : N ⟶ N, z ≫ p = z ∧ s ≫ p = 𝟙 N := fun claim => by
  obtain ⟨p, _, hp⟩ := claim Ob .one .num zero succ oneIsTerminal zero_succ withoutProduct.2.2.1
  exact noPredecessor ⟨p, hp⟩

end Witness

/-! ### x.cat.numbers.finite-sets -/

section FiniteSets

open SetsWithProperty

/-- Its terminal objects, for instance `{∗}`. -/
def single : FinSets.{u} := ⟨PUnit, inferInstance⟩

theorem single_terminal : Terminal single.{u} := fun _ =>
  ⟨arrow fun _ => PUnit.unit, fun _ => arrow_eq fun _ => rfl⟩

theorem finPlace {X : FinSets.{u}} (i : single ⟶ X) (f : X ⟶ X) (n : ℕ) :
    fn (place i f n) .unit = (fn f)^[n] (fn i .unit) := by
  induction n with
  | zero => rw [place_zero]; rfl
  | succ n ih =>
    rw [place_succ, Function.iterate_succ_apply', ← ih]
    rfl

/-- The sequence of step 2: from `y` to `y + 1`, and from the last member to itself. -/
def climb (k : ℕ) (y : Fin (k + 1)) : Fin (k + 1) := ⟨min (y.1 + 1) k, by omega⟩

theorem climb_iterate (k n : ℕ) (le : n ≤ k) : ((climb k)^[n] 0).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change min (((climb k)^[n] 0).1 + 1) k = n + 1
    rw [ih (by omega)]
    exact Nat.min_eq_left le

/-- x.cat.numbers.finite-sets.solution, part (a), and the example of part (b). -/
theorem finiteSets :
    -- 1. A repetition.
    (∀ {N : Type u} (k : ℕ), Nonempty (N ≃ Fin k) → ∀ (z : N) (s : N → N),
      ∃ m n, m < n ∧ n ≤ k ∧ s^[m] z = s^[n] z) ∧
    -- 2. A longer sequence.
    (∀ k m n, m ≤ k → n ≤ k → (climb k)^[m] 0 = (climb k)^[n] 0 → m = n) ∧
    -- 3. No natural numbers object, whichever terminal object is used.
    (∀ {T N : FinSets.{u}}, Terminal T → ∀ (z : T ⟶ N) (s : N ⟶ N), ¬ Naturals z s) ∧
    -- (b). Among the one-element set alone, it is a natural numbers object.
    let O : Some (fun X : Type u => X = PUnit) := ⟨PUnit, rfl⟩
    (∀ X, X = O) ∧ (∀ f : O ⟶ O, f = 𝟙 O) ∧ Terminal O ∧ Naturals (𝟙 O) (𝟙 O) := by
  have repetition : ∀ {N : Type u} (k : ℕ), Nonempty (N ≃ Fin k) → ∀ (z : N) (s : N → N),
      ∃ m n, m < n ∧ n ≤ k ∧ s^[m] z = s^[n] z := by
    rintro N k ⟨e⟩ z s
    obtain ⟨a, b, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (k + 1) => e (s^[i.1] z)) (by simp)
    have same := e.injective same
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨a, b, lt, by omega, same⟩
    · exact ⟨b, a, gt, by omega, same.symm⟩
  have longer : ∀ k m n, m ≤ k → n ≤ k → (climb k)^[m] 0 = (climb k)^[n] 0 → m = n := by
    intro k m n hm hn same
    rw [← climb_iterate k m hm, same, climb_iterate k n hn]
  refine ⟨repetition, longer, fun {T N} hT z s h => ?_, ?_⟩
  · -- Read the start as a member of `N`, by way of a member of `T`.
    have : Finite N.1 := N.2
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin N.1
    obtain ⟨t, _⟩ := hT single
    let i : single ⟶ N := t ≫ z
    obtain ⟨m, n, lt, le, same⟩ := repetition k ⟨e⟩ (fn i .unit) (fn s)
    let Y : FinSets.{u} := ⟨ULift (Fin (k + 1)), inferInstance⟩
    let g : Y ⟶ Y := arrow fun y => ⟨climb k y.down⟩
    let j : T ⟶ Y := arrow fun _ => ⟨0⟩
    obtain ⟨u, hu, _⟩ := h Y j g
    -- Step 3. The arrow carries the repetition over.
    have from1 : Maps i s (t ≫ j) g u := ⟨by rw [Category.assoc, hu.1], hu.2⟩
    have back : place i s m = place i s n := arrow_eq fun _ =>
      (finPlace i s m).trans (same.trans (finPlace i s n).symm)
    have carried : (fn g)^[m] (fn (t ≫ j) .unit) = (fn g)^[n] (fn (t ≫ j) .unit) :=
      (finPlace (t ≫ j) g m).symm.trans ((congrArg (fun f : single ⟶ Y => fn f PUnit.unit)
        (coincidence from1 back)).trans (finPlace (t ≫ j) g n))
    have down (r : ℕ) : ((fn g)^[r] ⟨0⟩ : ULift.{u} (Fin (k + 1))).down = (climb k)^[r] 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    have values := (down m).symm.trans ((congrArg ULift.down carried).trans (down n))
    have := longer k m n (by omega) le values
    omega
  · intro O
    have same {X : Some (fun X : Type u => X = PUnit)} (f g : X ⟶ O) : f = g := arrow_eq fun _ => rfl
    have objects : ∀ X, X = O := fun X => Subtype.ext X.2
    have top : Terminal O := fun X => ⟨arrow fun _ => PUnit.unit, fun _ => same _ _⟩
    refine ⟨objects, fun f => same _ _, top, (oneNaturals top).mpr fun X x y => ?_⟩
    obtain rfl := objects X
    exact same _ _

end FiniteSets

end Arche.Lessons.Category.InfiniteNumbers
