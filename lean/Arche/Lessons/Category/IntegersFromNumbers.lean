import Arche.Lessons.Category.CartesianClosedLaws
import Arche.Lessons.Category.Coequalisers
import Arche.Lessons.Category.NumbersObjects
import Arche.Lessons.Category.ProductArrows
import Arche.Lessons.Category.QuotientSchemes

/-!
Certificates for the integers made from a natural numbers object (issue 526). In Lean, `f ≫ g` is the
prose `g ∘ f`. The products `N × N` and `(N × N) × (N × N)` are given with their projections.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.IntegersFromNumbers

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules TerminalObjects PointsAndProbes
  NumbersObjects ProductArrows Arche.SetQuotients QuotientSchemes

universe v u w

section General

variable {C : Type u} [Category.{v} C] {T N P Q E I : C} {z : T ⟶ N} {s : N ⟶ N} {π₁ π₂ : P ⟶ N}
  {ρ₁ ρ₂ : Q ⟶ P}

/-- cat.recursion.numbers. The two equations of the addition arrow. -/
def Adds (hP : Product π₁ π₂) (z : T ⟶ N) (s : N ⟶ N) (add : P ⟶ N) : Prop :=
  (∀ b : N ⟶ T, pairing hP (𝟙 N) (b ≫ z) ≫ add = 𝟙 N) ∧ times hP hP (𝟙 N) s ≫ add = add ≫ s

/-- Step 1 of the construction, the arrow `f`. In sets `m₁ + n₂`. -/
noncomputable def outer (hP : Product π₁ π₂) (hQ : Product ρ₁ ρ₂) (add : P ⟶ N) : Q ⟶ N :=
  times hQ hP π₁ π₂ ≫ add

/-- Step 1 of the construction, the arrow `g`. In sets `n₁ + m₂`. -/
noncomputable def inner (hP : Product π₁ π₂) (hQ : Product ρ₁ ρ₂) (add : P ⟶ N) : Q ⟶ N :=
  times hQ hP π₂ π₁ ≫ add

/-- cat.numbers.integers, steps 2 and 3. An equaliser, and a coequaliser of `p` and `q`. -/
structure Integers (hP : Product π₁ π₂) (hQ : Product ρ₁ ρ₂) (add : P ⟶ N) (e : E ⟶ Q) (i : P ⟶ I) :
    Prop where
  related : Equaliser e (outer hP hQ add) (inner hP hQ add)
  identified : Coequaliser (e ≫ ρ₁) (e ≫ ρ₂) i

/-- cat.numbers.integers, the sentence on other choices of `E` and `I`. -/
theorem choices {hP : Product π₁ π₂} {hQ : Product ρ₁ ρ₂} {add : P ⟶ N} {E' I' : C} {e : E ⟶ Q}
    {i : P ⟶ I} {e' : E' ⟶ Q} {i' : P ⟶ I'} (h : Integers hP hQ add e i) (h' : Integers hP hQ add e' i') :
    ∃ a : I ⟶ I', i ≫ a = i' ∧ IsIso a ∧ Nonempty (I ≅ I') := by
  -- Each equaliser factors through the other, so `i` and `i'` identify the same pairs.
  have fork {F J F' J' : C} {d : F ⟶ Q} {j : P ⟶ J} {d' : F' ⟶ Q} {j' : P ⟶ J'}
      (k : Integers hP hQ add d j) (k' : Integers hP hQ add d' j') :
      (d ≫ ρ₁) ≫ j' = (d ≫ ρ₂) ≫ j' := by
    obtain ⟨u, hu, _⟩ := k'.related.mediate F d k.related.fork
    calc
      (d ≫ ρ₁) ≫ j' = u ≫ (d' ≫ ρ₁) ≫ j' := by rw [← hu]; simp only [Category.assoc]
      _ = u ≫ (d' ≫ ρ₂) ≫ j' := by rw [k'.identified.fork]
      _ = (d ≫ ρ₂) ≫ j' := by rw [← hu]; simp only [Category.assoc]
  obtain ⟨a, ha, _⟩ := h.identified.mediate I' i' (fork h h')
  obtain ⟨b, hb, _⟩ := h'.identified.mediate I i (fork h' h)
  have left : a ≫ b = 𝟙 I := (h.identified.mediate I i h.identified.fork).unique
    (by rw [← Category.assoc, ha, hb]) (Category.comp_id i)
  have right : b ≫ a = 𝟙 I' := (h'.identified.mediate I' i' h'.identified.fork).unique
    (by rw [← Category.assoc, hb, ha]) (Category.comp_id i')
  exact ⟨a, ha, (isIso_iff a).mpr ⟨b, left, right⟩, ⟨⟨a, b, left, right⟩⟩⟩

/-- cat.recursion.numbers for a given product: addition on numerals is the ordinary sum. -/
theorem numeralSum (one : Terminal T) {hP : Product π₁ π₂} {add : P ⟶ N} (h : Adds hP z s add) (m n : ℕ) :
    pairing hP (place z s m) (place z s n) ≫ add = place z s (m + n) := by
  induction n with
  | zero =>
    obtain ⟨b, _⟩ := one N
    have shape : pairing hP (place z s m) (place z s 0) = place z s m ≫ pairing hP (𝟙 N) (b ≫ z) := by
      rw [precompose, Category.comp_id, ← Category.assoc, afterPoint one, Category.id_comp, place_zero]
    rw [shape, Category.assoc, h.1, Category.comp_id, Nat.add_zero]
  | succ n ih =>
    have shape : pairing hP (place z s m) (place z s (n + 1)) =
        pairing hP (place z s m) (place z s n) ≫ times hP hP (𝟙 N) s := by
      rw [timesAfterPair, Category.comp_id, place_succ]
    rw [shape, Category.assoc, h.2, ← Category.assoc, ih, ← Nat.add_assoc, place_succ]

/-- cat.numbers.integers-in-sets.proof, step 1, clause 1. -/
theorem onNumerals (one : Terminal T) (hP : Product π₁ π₂) (hQ : Product ρ₁ ρ₂) {add : P ⟶ N}
    (h : Adds hP z s add) (m₁ n₁ m₂ n₂ : ℕ) :
    let x := pairing hQ (pairing hP (place z s m₁) (place z s n₁)) (pairing hP (place z s m₂) (place z s n₂))
    x ≫ outer hP hQ add = place z s (m₁ + n₂) ∧ x ≫ inner hP hQ add = place z s (m₂ + n₁) := by
  intro x
  -- Move the arrow inside the pair.
  have first : x ≫ times hQ hP π₁ π₂ = pairing hP (place z s m₁) (place z s n₂) := by
    rw [timesAfterPair, pairing_fst, pairing_snd]
  have second : x ≫ times hQ hP π₂ π₁ = pairing hP (place z s n₁) (place z s m₂) := by
    rw [timesAfterPair, pairing_snd, pairing_fst]
  constructor
  · rw [outer, ← Category.assoc, first, numeralSum one h]
  · rw [inner, ← Category.assoc, second, numeralSum one h, Nat.add_comm]

end General

/-! ### The addition arrow exists, from cat.recursion.numbers -/

section Exists

open CategoryTheory.Limits

variable {D : Type u} [Category.{v} D] [HasTerminal D] [HasBinaryProducts D] {N E : D}

omit [HasTerminal D] in
/-- The chosen products satisfy the definition used here. -/
theorem chosen (X Y : D) : Product (prod.fst : X ⨯ Y ⟶ X) prod.snd := fun S a b =>
  ⟨prod.lift a b, ⟨prod.lift_fst a b, prod.lift_snd a b⟩, fun u hu => by
    apply prod.hom_ext
    · rw [hu.1, prod.lift_fst]
    · rw [hu.2, prod.lift_snd]⟩

/-- cat.numbers.integers. With binary products and one exponential there is exactly one addition arrow. -/
theorem addition {z : ⊤_ D ⟶ N} {s : N ⟶ N} (h : Naturals z s) (ev : E ⨯ N ⟶ N)
    (exp : Arche.Recursion.Reads ev) : ∃! add : N ⨯ N ⟶ N, Adds (chosen N N) z s add := by
  have pair {S X Y : D} (a : S ⟶ X) (b : S ⟶ Y) : pairing (chosen X Y) a b = prod.lift a b :=
    (recognise (chosen X Y) (prod.lift_fst a b) (prod.lift_snd a b)).symm
  have same (add : N ⨯ N ⟶ N) : Adds (chosen N N) z s add ↔
      prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ add = 𝟙 N ∧ prod.map (𝟙 N) s ≫ add = add ≫ s := by
    have cross : times (chosen N N) (chosen N N) (𝟙 N) s = prod.map (𝟙 N) s := by
      rw [times, pair]
      exact Limits.prod.hom_ext (by simp) (by simp)
    rw [Adds, cross, ← pair]
    refine and_congr_left fun _ => ⟨fun k => k _, fun k b => ?_⟩
    rwa [Subsingleton.elim b (terminal.from N)]
  obtain ⟨add, hadd, only⟩ := (Arche.Recursion.numbers ev exp h).1
  exact ⟨add, (same add).mpr hadd, fun a ha => only a ((same a).mp ha)⟩

end Exists

section Closed

open CategoryTheory.Limits

/-- cat.numbers.integers. A Cartesian closed category with a natural numbers object, all equalisers and
all coequalisers has the products, the addition arrow and the object of integers. -/
theorem available {D : Type u} [Category.{v} D] (closed : Transposes.CartesianClosed D)
    (equalisers : Equalisers.HasEqualisers D) (coequalisers : Coequalisers.HasCoequalisers D) {T N : D}
    (one : Terminal T) {z : T ⟶ N} {s : N ⟶ N} (h : Naturals z s) :
    ∃ (P Q : D) (π₁ π₂ : P ⟶ N) (ρ₁ ρ₂ : Q ⟶ P) (hP : Product π₁ π₂) (hQ : Product ρ₁ ρ₂) (add : P ⟶ N),
      Adds hP z s add ∧ (∀ a, Adds hP z s a → a = add) ∧
      ∃ (E I : D) (e : E ⟶ Q) (i : P ⟶ I), Integers hP hQ add e i := by
  obtain ⟨_, products, powers⟩ := CartesianClosedLaws.closed_iff.mp closed
  -- Mathlib's choices of 1 and of the products.
  have isOne : IsTerminal T :=
    IsTerminal.ofUniqueHom (fun X => (one X).choose) fun X m => (one X).choose_spec m
  have : HasTerminal D := isOne.hasTerminal
  have : HasBinaryProducts D := by
    have each (X Y : D) : HasLimit (pair X Y) := by
      obtain ⟨P, p, q, hP⟩ := products X Y
      exact HasLimit.mk ⟨BinaryFan.mk p q, BinaryFan.isLimitMk (fun c => (hP _ c.fst c.snd).choose)
        (fun c => (hP _ c.fst c.snd).choose_spec.1.1) (fun c => (hP _ c.fst c.snd).choose_spec.1.2)
        fun c m h₁ h₂ => (hP _ c.fst c.snd).choose_spec.2 m ⟨h₁, h₂⟩⟩
    exact hasBinaryProducts_of_hasLimit_pair D
  let t : ⊤_ D ⟶ T := (one _).choose
  have tt : terminal.from T ≫ t = 𝟙 T := sameInto one _ _
  have move : Naturals (t ≫ z) s := by
    intro Y j g
    obtain ⟨u, ⟨start, step⟩, only⟩ := h Y (terminal.from T ≫ j) g
    refine ⟨u, ⟨?_, step⟩, fun w hw => only w ⟨?_, hw.2⟩⟩
    · rw [Category.assoc, start, ← Category.assoc, Subsingleton.elim (t ≫ terminal.from T) (𝟙 _), Category.id_comp]
    · rw [← hw.1, ← Category.assoc, ← Category.assoc, tt, Category.id_comp]
  -- The exponential for these products.
  obtain ⟨E, R, q₁, q₂, ev, hE⟩ := powers N N
  obtain ⟨θ, ⟨θ₁, θ₂⟩, _⟩ := hE.product (E ⨯ N) prod.fst prod.snd
  have reads : Arche.Recursion.Reads (θ ≫ ev) := by
    intro X f
    obtain ⟨r, hr, only⟩ := hE.transpose _ _ (chosen X N) f
    have shape (r : X ⟶ E) : Arche.Recursion.chart (θ ≫ ev) r = (prod.map r (𝟙 N) ≫ θ) ≫ ev :=
      (Category.assoc _ _ _).symm
    have first (r : X ⟶ E) : (prod.map r (𝟙 N) ≫ θ) ≫ q₁ = prod.fst ≫ r := by
      rw [Category.assoc, θ₁, prod.map_fst]
    have second (r : X ⟶ E) : (prod.map r (𝟙 N) ≫ θ) ≫ q₂ = prod.snd := by
      rw [Category.assoc, θ₂, prod.map_snd, Category.comp_id]
    refine ⟨r, (shape r).trans (hr _ (first r) (second r)), fun w hw => only w fun m m₁ m₂ => ?_⟩
    rw [(hE.product _ _ _).unique ⟨m₁, m₂⟩ ⟨first w, second w⟩, ← shape, hw]
  obtain ⟨add, hadd, only⟩ := addition move (θ ≫ ev) reads
  have same (a : N ⨯ N ⟶ N) : Adds (chosen N N) (t ≫ z) s a ↔ Adds (chosen N N) z s a := by
    refine and_congr_left fun _ => ⟨fun k b => ?_, fun k b => ?_⟩
    · have := k (b ≫ terminal.from T)
      rwa [Category.assoc, ← Category.assoc (terminal.from T), tt, Category.id_comp] at this
    · rw [← Category.assoc]
      exact k (b ≫ t)
  obtain ⟨E', e, he⟩ := equalisers _ _ (outer (chosen N N) (chosen (N ⨯ N) (N ⨯ N)) add) (inner (chosen N N) (chosen (N ⨯ N) (N ⨯ N)) add)
  obtain ⟨I, i, hi⟩ := coequalisers _ _ (e ≫ prod.fst) (e ≫ prod.snd)
  exact ⟨_, _, _, _, _, _, chosen N N, chosen (N ⨯ N) (N ⨯ N), add, (same add).mp hadd,
    fun a ha => only a ((same a).mpr ha), E', I, e, i, he, hi⟩

end Closed

/-! ### Sets -/

section Sets

/-- Pairs of numbers, and pairs of pairs. -/
abbrev Two : Type := ℕ × ℕ
abbrev Four : Type := Two × Two

theorem two : Product (C := Type) (P := Two) (↾Prod.fst) (↾Prod.snd) := setBinary ℕ ℕ
theorem four : Product (C := Type) (P := Four) (↾Prod.fst) (↾Prod.snd) := setBinary Two Two

/-- The successor of sets, as an arrow. -/
def after : (ℕ : Type) ⟶ ℕ := ↾Nat.succ

/-- cat.recursion.addition. In sets the addition arrow is ordinary addition. -/
theorem ordinarySum {add : Two ⟶ ℕ} (h : Adds two (pick One 0) after add) (m n : ℕ) : add (m, n) = m + n := by
  have first : ∀ a, add (a, 0) = a := fun a => by
    have value := types_congr_hom (h.1 (↾fun _ => .unit)) a
    have shape : pairing two (𝟙 ℕ) ((↾fun _ => PUnit.unit) ≫ pick One 0) a = (a, 0) := setPairing _ _ a
    exact (congrArg add shape).symm.trans value
  have advance : ∀ a b, add (a, b.succ) = (add (a, b)).succ := fun a b => by
    have value := types_congr_hom h.2 (a, b)
    have shape : times two two (𝟙 ℕ) after (a, b) = (a, b.succ) := setTimes _ _ a b
    exact (congrArg add shape).symm.trans value
  exact (Arche.Recursion.addition.2 (fun p => add p) first advance).1 m n

/-- The arrow `add` of the category of sets exists: ordinary addition has the two equations. -/
theorem ordinaryAdds : Adds two (pick One 0) after (↾fun p : Two => p.1 + p.2) := by
  refine ⟨fun b => ConcreteCategory.hom_ext _ _ fun a => ?_, ConcreteCategory.hom_ext _ _ fun p => ?_⟩
  · have shape : pairing two (𝟙 ℕ) (b ≫ pick One 0) a = (a, 0) := setPairing _ _ a
    exact congrArg (fun p : Two => p.1 + p.2) shape
  · obtain ⟨a, b⟩ := p
    have shape : times two two (𝟙 ℕ) after (a, b) = (a, b.succ) := setTimes _ _ a b
    exact congrArg (fun p : Two => p.1 + p.2) shape

/-- cat.numbers.integers-in-sets.proof, step 2. The values of the two functions. -/
theorem values {add : Two ⟶ ℕ} (h : Adds two (pick One 0) after add) (m₁ n₁ m₂ n₂ : ℕ) :
    outer two four add ((m₁, n₁), (m₂, n₂)) = m₁ + n₂ ∧ inner two four add ((m₁, n₁), (m₂, n₂)) = n₁ + m₂ := by
  have first : times four two (↾Prod.fst) (↾Prod.snd) ((m₁, n₁), (m₂, n₂)) = (m₁, n₂) := setTimes _ _ _ _
  have second : times four two (↾Prod.snd) (↾Prod.fst) ((m₁, n₁), (m₂, n₂)) = (n₁, m₂) := setTimes _ _ _ _
  exact ⟨(congrArg add first).trans (ordinarySum h _ _), (congrArg add second).trans (ordinarySum h _ _)⟩

/-- The relation of pairs with the same difference. -/
def Related (a b : Two) : Prop := a.1 + b.2 = b.1 + a.2

/-- Step 3. The difference decides. -/
theorem difference (a b : Two) : Related a b ↔ (a.1 - a.2 : ℤ) = b.1 - b.2 := by
  unfold Related
  omega

/-- Step 3. To have the same value under a function is an equivalence relation. -/
def relation : Setoid Two where
  r := Related
  iseqv := ⟨fun a => (difference a a).mpr rfl, fun h => (difference _ _).mpr ((difference _ _).mp h).symm,
    fun h k => (difference _ _).mpr (((difference _ _).mp h).trans ((difference _ _).mp k))⟩

/-- The last paragraph of the proof, and the solution of the problem, part (b). Cancel in `ℕ`. -/
theorem transitive {a b c : Two} (h : Related a b) (k : Related b c) : Related a c := by
  have sum : (a.1 + c.2) + (b.1 + b.2) = (c.1 + a.2) + (b.1 + b.2) := by
    calc
      (a.1 + c.2) + (b.1 + b.2) = (a.1 + b.2) + (b.1 + c.2) := by ac_rfl
      _ = (b.1 + a.2) + (c.1 + b.2) := by rw [show a.1 + b.2 = b.1 + a.2 from h, show b.1 + c.2 = c.1 + b.2 from k]
      _ = (c.1 + a.2) + (b.1 + b.2) := by ac_rfl
  exact Nat.add_right_cancel sum

/-- The set `E` of the pairs of pairs on which two functions agree, with its two maps. -/
abbrev Agree (f g : Four ⟶ ℕ) : Type := {x : Four // f x = g x}

def left (f g : Four ⟶ ℕ) : Agree f g → Two := fun x => x.1.1
def right (f g : Four ⟶ ℕ) : Agree f g → Two := fun x => x.1.2

/-- Step 4. If agreement is the relation, the closure adds nothing and the classes are a coequaliser. -/
theorem quotient {f g : Four ⟶ ℕ} (agree : ∀ a b, f (a, b) = g (a, b) ↔ Related a b) :
    (∀ a b, Arche.Forks.row (left f g) (right f g) a b ↔ Related a b) ∧
    Arche.Forks.generated (left f g) (right f g) = relation ∧
    IsCoequaliser.{0, 0, w, 0} (left f g) (right f g) (project relation) := by
  obtain ⟨_, closure, _, fork, factor⟩ := kernelPair.{0, w} relation
  -- The members of `E` are the related pairs.
  let there : Agree f g → Pairs relation := fun x => ⟨x.1, (agree _ _).mp x.2⟩
  let back : Pairs relation → Agree f g := fun x => ⟨x.1, (agree _ _).mpr x.2⟩
  have rows : ∀ a b, Arche.Forks.row (left f g) (right f g) a b ↔ Related a b := by
    intro a b
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact (agree _ _).mp x.2
    · exact fun h => ⟨⟨(a, b), (agree a b).mpr h⟩, rfl, rfl⟩
  refine ⟨rows, ?_, funext fun x => congrFun fork (there x), fun Z k hk => ?_⟩
  · rw [← closure]
    apply Setoid.ext
    intro a b
    have same : Arche.Forks.row (left f g) (right f g) =
        Arche.Forks.row (first relation) (second relation) := by
      funext c d
      exact propext ((rows c d).trans ((kernelPair.{0, 0} relation).1 c d).symm)
    rw [Arche.Forks.generated, Arche.Forks.generated, same]
  · exact factor Z k (funext fun x => congrFun hk (back x))

/-- Step 5. The integers. -/
theorem integers : ∃ u : Classes relation → ℤ, (∀ m n : ℕ, u (project relation (m, n)) = (m : ℤ) - n) ∧
    Function.Bijective u := by
  obtain ⟨u, hu, _⟩ := classLaw relation (fun a : Two => (a.1 - a.2 : ℤ)) fun a b h => (difference a b).mp h
  have value : ∀ a, u (project relation a) = (a.1 - a.2 : ℤ) := congrFun hu
  refine ⟨u, fun m n => value (m, n), fun x y same => ?_, fun k => ?_⟩
  · obtain ⟨a, rfl⟩ := classOnto relation x
    obtain ⟨b, rfl⟩ := classOnto relation y
    rw [value, value] at same
    exact (classTest relation a b).mpr ((difference a b).mpr same)
  · rcases le_total 0 k with pos | neg
    · exact ⟨project relation (k.toNat, 0), by rw [value]; simp only; omega⟩
    · exact ⟨project relation (0, (-k).toNat), by rw [value]; simp only; omega⟩

/-- In the category of sets the set where two functions agree is an equaliser, and a coequaliser for
functions is one for arrows. -/
theorem construction {add : Two ⟶ ℕ} (h : Adds two (pick One 0) after add) :
    Integers (C := Type) (E := Agree (outer two four add) (inner two four add)) (I := Classes relation)
      two four add (↾Subtype.val) (↾project relation) := by
  have agree : ∀ a b, outer two four add (a, b) = inner two four add (a, b) ↔ Related a b := fun a b => by
    rw [(values h a.1 a.2 b.1 b.2).1, (values h a.1 a.2 b.1 b.2).2, Nat.add_comm a.2]
    rfl
  obtain ⟨_, _, fork, factor⟩ := quotient.{0} agree
  have equal := Arche.Forks.equaliser (fun x => outer two four add x) (fun x => inner two four add x)
  refine ⟨⟨ConcreteCategory.hom_ext _ _ fun x => x.2, fun S k hk => ?_⟩,
    ⟨ConcreteCategory.hom_ext _ _ fun x => congrFun fork x, fun S k hk => ?_⟩⟩
  · obtain ⟨v, hv, only⟩ := equal.2 S (fun x => k x) (funext fun x => types_congr_hom hk x)
    exact ⟨↾v, ConcreteCategory.hom_ext _ _ (congrFun hv), fun y hy =>
      ConcreteCategory.hom_ext _ _ (congrFun (only (fun x => y x) (funext fun x => types_congr_hom hy x)))⟩
  · obtain ⟨v, hv, only⟩ := factor S (fun x => k x) (funext fun x => types_congr_hom hk x)
    exact ⟨↾v, ConcreteCategory.hom_ext _ _ (congrFun hv), fun y hy =>
      ConcreteCategory.hom_ext _ _ (congrFun (only (fun x => y x) (funext fun x => types_congr_hom hy x)))⟩

/-- cat.numbers.integers-in-sets.proof, all clauses. -/
theorem integersInSets :
    -- 1. In every category, for given products.
    (∀ {C : Type u} [Category.{v} C] {T N P Q : C} {z : T ⟶ N} {s : N ⟶ N} {π₁ π₂ : P ⟶ N} {ρ₁ ρ₂ : Q ⟶ P},
      Terminal T → ∀ (hP : Product π₁ π₂) (hQ : Product ρ₁ ρ₂) {add : P ⟶ N}, Adds hP z s add →
      ∀ m₁ n₁ m₂ n₂ : ℕ,
        pairing hQ (pairing hP (place z s m₁) (place z s n₁)) (pairing hP (place z s m₂) (place z s n₂)) ≫
          outer hP hQ add = place z s (m₁ + n₂) ∧
        pairing hQ (pairing hP (place z s m₁) (place z s n₁)) (pairing hP (place z s m₂) (place z s n₂)) ≫
          inner hP hQ add = place z s (m₂ + n₁)) ∧
    Naturals (pick One (0 : ℕ)) after ∧
    ∀ {add : Two ⟶ ℕ}, Adds two (pick One 0) after add →
      let f := outer two four add
      let g := inner two four add
      -- 2.
      (∀ m₁ n₁ m₂ n₂, f ((m₁, n₁), (m₂, n₂)) = g ((m₁, n₁), (m₂, n₂)) ↔ m₁ + n₂ = m₂ + n₁) ∧
      (∀ a b, relation.r a b ↔ a.1 + b.2 = b.1 + a.2) ∧
      (∀ a b, (∃ x : Agree f g, left f g x = a ∧ right f g x = b) ↔ relation.r a b) ∧
      -- 3.
      Arche.Forks.generated (left f g) (right f g) = relation ∧
      IsCoequaliser.{0, 0, w, 0} (left f g) (right f g) (project relation) ∧
      Integers (C := Type) (E := Agree f g) (I := Classes relation) two four add (↾Subtype.val)
        (↾project relation) ∧
      -- 4.
      ∃ u : Classes relation → ℤ, (∀ m n : ℕ, u (project relation (m, n)) = (m : ℤ) - n) ∧
        Function.Bijective u := by
  refine ⟨fun {_ _ _ _ _ _ _ _ _ _ _ _} one hP hQ {_} h => onNumerals one hP hQ h, ?_, fun {add} h => ?_⟩
  · exact (setNaturals 0 Nat.succ).mpr fun _ j g => Arche.Recursion.iterator j g
  · intro f g
    have agree : ∀ a b, f (a, b) = g (a, b) ↔ Related a b := fun a b => by
      rw [(values h a.1 a.2 b.1 b.2).1, (values h a.1 a.2 b.1 b.2).2, Nat.add_comm a.2]
      rfl
    obtain ⟨rows, closure, coequaliser⟩ := quotient.{w} agree
    exact ⟨fun _ _ _ _ => agree _ _, fun _ _ => Iff.rfl, rows, closure, coequaliser, construction h,
      integers⟩

/-- cat.numbers.integers, the example. -/
theorem fourPairs : Related (2, 5) (0, 3) ∧ (2 - 5 : ℤ) = -3 ∧ (0 - 3 : ℤ) = -3 ∧ ¬ Related (2, 5) (1, 3) := by
  refine ⟨rfl, by norm_num, by norm_num, ?_⟩
  unfold Related
  decide

/-- x.cat.numbers.integers.solution. -/
theorem solution {add : Two ⟶ ℕ} (h : Adds two (pick One 0) after add) :
    let f := outer two four add
    let g := inner two four add
    -- (a)
    (f ((4, 1), (5, 2)) = 6 ∧ g ((4, 1), (5, 2)) = 6 ∧ f ((4, 1), (1, 4)) = 8 ∧ g ((4, 1), (1, 4)) = 2) ∧
    -- (b)
    ((∀ a, Related a a) ∧ (∀ a b, Related a b → Related b a) ∧
      (∀ a b c, Related a b → Related b c → Related a c) ∧
      (∀ a b, Arche.Forks.row (left f g) (right f g) a b ↔ Related a b) ∧
      ∀ a b, (Arche.Forks.generated (left f g) (right f g)).r a b ↔ Related a b) ∧
    -- (c)
    (IsCoequaliser.{0, 0, w, 0} (left f g) (right f g) (project relation) ∧
      (∀ a b, project relation a = project relation b ↔ (a.1 - a.2 : ℤ) = b.1 - b.2) ∧
      (∀ k : ℤ, ∃ a : Two, (a.1 - a.2 : ℤ) = k) ∧
      (∀ m n, project relation (m, n) = project relation (0, 0) ↔ m = n) ∧
      ∀ m n, project relation (m, n) = project relation (0, 2) ↔ n = m + 2) := by
  intro f g
  have agree : ∀ a b, f (a, b) = g (a, b) ↔ Related a b := fun a b => by
    rw [(values h a.1 a.2 b.1 b.2).1, (values h a.1 a.2 b.1 b.2).2, Nat.add_comm a.2]
    rfl
  obtain ⟨rows, _, coequaliser⟩ := quotient.{w} agree
  let kept : Setoid Two := ⟨Related, fun a => rfl, fun h => h.symm, fun h k => transitive h k⟩
  have test (a b : Two) : project relation a = project relation b ↔ Related a b := classTest relation a b
  refine ⟨⟨(values h 4 1 5 2).1, (values h 4 1 5 2).2, (values h 4 1 1 4).1, (values h 4 1 1 4).2⟩,
    ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h k => transitive h k, rows, fun a b => ⟨?_, ?_⟩⟩,
    coequaliser, fun a b => (test a b).trans (difference a b), fun k => ?_, fun m n => ?_, fun m n => ?_⟩
  · -- The closure lies in every equivalence relation that contains the rows, so in this one.
    exact fun hab => hab kept fun c d => (rows c d).mp
  · exact fun hab => Arche.Forks.contains ((rows a b).mpr hab)
  · rcases le_total 0 k with pos | neg
    · exact ⟨(k.toNat, 0), by simp only; omega⟩
    · exact ⟨(0, (-k).toNat), by simp only; omega⟩
  · rw [test, Related]
    simp only
    omega
  · rw [test, Related]
    simp only
    omega

end Sets

end Arche.Lessons.Category.IntegersFromNumbers
