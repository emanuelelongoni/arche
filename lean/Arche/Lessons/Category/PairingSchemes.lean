import Arche.Lessons.Category.PairCodes
import Arche.Lessons.Category.QuotientSchemes
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
Certificates for pairing schemes, and for groups built from any scheme for pairs or for quotients
(issue 488). Pairing functions take two arguments, so no scheme presupposes ordered pairs.
Mathlib's pairing of natural numbers and its quotient groups are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PairingSchemes

universe u v w t s

/-- cat.pairing.scheme. Rules (I) and (II). -/
structure IsScheme {X : Type u} {Y : Type v} {O : Type w} (pr : X → Y → O) (π₁ : O → X)
    (π₂ : O → Y) : Prop where
  left : ∀ x y, π₁ (pr x y) = x
  right : ∀ x y, π₂ (pr x y) = y
  code : ∀ o, pr (π₁ o) (π₂ o) = o

section General

variable {X : Type u} {Y : Type v} {O : Type w} {O' : Type t}
variable {pr : X → Y → O} {π₁ : O → X} {π₂ : O → Y}
variable {pr' : X → Y → O'} {π₁' : O' → X} {π₂' : O' → Y}

/-- cat.pairing.scheme. Ordered pairs, the dial with four stops, and the empty case. -/
theorem examples :
    IsScheme (fun (x : X) (y : Y) => (x, y)) Prod.fst Prod.snd ∧
    IsScheme (fun l r => Arche.PairCodes.turn (l, r)) (fun d => (Arche.PairCodes.lamps d).1)
      (fun d => (Arche.PairCodes.lamps d).2) ∧
    (IsScheme pr π₁ π₂ → IsEmpty X ∨ IsEmpty Y → IsEmpty O) := by
  obtain ⟨_, _, _, _, decode, encode⟩ := Arche.PairCodes.table
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨fun l r => congrArg Prod.fst (decode (l, r)), fun l r => congrArg Prod.snd (decode (l, r)),
      encode⟩, fun _ => ?_⟩
  rintro (h | h)
  · exact ⟨fun o => h.false (π₁ o)⟩
  · exact ⟨fun o => h.false (π₂ o)⟩

/-- cat.pairing.scheme-laws.proof, clause 1. -/
theorem codesDiffer (h : IsScheme pr π₁ π₂) (x x' : X) (y y' : Y) :
    pr x y = pr x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro same
    exact ⟨(h.left x y).symm.trans ((congrArg π₁ same).trans (h.left x' y')),
      (h.right x y).symm.trans ((congrArg π₂ same).trans (h.right x' y'))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- cat.pairing.scheme-laws.proof, clause 2, with the empty case. -/
theorem onto (h : IsScheme pr π₁ π₂) :
    (∀ o, ∃ x y, pr x y = o) ∧ (Nonempty Y → Function.Surjective π₁) ∧
    (Nonempty X → Function.Surjective π₂) ∧
    (IsEmpty Y → IsEmpty O ∧ (Function.Surjective π₁ ↔ IsEmpty X)) := by
  refine ⟨fun o => ⟨π₁ o, π₂ o, h.code o⟩, fun ⟨y⟩ x => ⟨pr x y, h.left x y⟩,
    fun ⟨x⟩ y => ⟨pr x y, h.right x y⟩, fun none => ?_⟩
  have empty : IsEmpty O := ⟨fun o => none.false (π₂ o)⟩
  refine ⟨empty, fun surj => ⟨fun x => ?_⟩, fun noX x => (noX.false x).elim⟩
  obtain ⟨o, _⟩ := surj x
  exact empty.false o

/-- cat.pairing.scheme-laws.proof, clause 3. -/
theorem projectionsForced {ρ₁ : O → X} {ρ₂ : O → Y} (h : IsScheme pr π₁ π₂)
    (h' : IsScheme pr ρ₁ ρ₂) : ρ₁ = π₁ ∧ ρ₂ = π₂ := by
  have both (o : O) : ρ₁ o = π₁ o ∧ ρ₂ o = π₂ o := by
    obtain ⟨x, y, rfl⟩ := (onto h).1 o
    exact ⟨(h'.left x y).trans (h.left x y).symm, (h'.right x y).trans (h.right x y).symm⟩
  exact ⟨funext fun o => (both o).1, funext fun o => (both o).2⟩

/-- cat.pairing.scheme-laws.proof, clause 4. -/
theorem pairingForced {pr₂ : X → Y → O} (h : IsScheme pr π₁ π₂) (h' : IsScheme pr₂ π₁ π₂) :
    pr₂ = pr := by
  funext x y
  calc
    pr₂ x y = pr₂ (π₁ (pr x y)) (π₂ (pr x y)) := by rw [h.left, h.right]
    _ = pr x y := h'.code (pr x y)

/-- The set of values of a coding. -/
abbrev Values {Z : Type s} (c : X → Y → Z) : Type s := {z : Z // ∃ x y, c x y = z}

/-- The coding, regarded as a function onto its set of values. -/
def encode {Z : Type s} (c : X → Y → Z) (x : X) (y : Y) : Values c := ⟨c x y, x, y, rfl⟩

/-- cat.pairing.scheme-laws.proof, clause 5. -/
theorem faithful {Z : Type s} (c : X → Y → Z)
    (inj : ∀ x y x' y', c x y = c x' y' → x = x' ∧ y = y') :
    ∃! π : (Values c → X) × (Values c → Y), IsScheme (encode c) π.1 π.2 := by
  -- Each value determines its two entries.
  have entry (o : Values c) : ∃ x y, encode c x y = o := by
    obtain ⟨_, x, y, rfl⟩ := o
    exact ⟨x, y, rfl⟩
  choose π₁ π₂ code using entry
  have read (x : X) (y : Y) : π₁ (encode c x y) = x ∧ π₂ (encode c x y) = y :=
    inj _ _ _ _ (congrArg Subtype.val (code (encode c x y)))
  have scheme : IsScheme (encode c) π₁ π₂ :=
    ⟨fun x y => (read x y).1, fun x y => (read x y).2, code⟩
  refine ⟨(π₁, π₂), scheme, ?_⟩
  rintro ⟨ρ₁, ρ₂⟩ h'
  obtain ⟨one, two⟩ := projectionsForced scheme h'
  exact Prod.ext one two

/-- cat.pairing.scheme-laws.proof. All five clauses. -/
theorem schemeLaws (h : IsScheme pr π₁ π₂) :
    (∀ x x' y y', pr x y = pr x' y' ↔ x = x' ∧ y = y') ∧
    ((∀ o, ∃ x y, pr x y = o) ∧ (Nonempty Y → Function.Surjective π₁) ∧
      (Nonempty X → Function.Surjective π₂) ∧
      (IsEmpty Y → IsEmpty O ∧ (Function.Surjective π₁ ↔ IsEmpty X))) ∧
    (∀ ρ₁ ρ₂, IsScheme pr ρ₁ ρ₂ → ρ₁ = π₁ ∧ ρ₂ = π₂) ∧
    (∀ pr₂, IsScheme pr₂ π₁ π₂ → pr₂ = pr) ∧
    (∀ {Z : Type s} (c : X → Y → Z), (∀ x y x' y', c x y = c x' y' → x = x' ∧ y = y') →
      ∃! π : (Values c → X) × (Values c → Y), IsScheme (encode c) π.1 π.2) :=
  ⟨codesDiffer h, onto h, fun _ _ => projectionsForced h, fun _ => pairingForced h, faithful⟩

/-- cat.pairing.scheme-comparison.proof. The inverse is named and both round trips are checked. -/
theorem schemeComparison (h : IsScheme pr π₁ π₂) (h' : IsScheme pr' π₁' π₂') :
    ∃ f : O ≃ O', (∀ o, f o = pr' (π₁ o) (π₂ o)) ∧ (∀ o', f.symm o' = pr (π₁' o') (π₂' o')) ∧
      (∀ x y, f (pr x y) = pr' x y) ∧ (∀ o, π₁' (f o) = π₁ o ∧ π₂' (f o) = π₂ o) ∧
      (∀ k : O → O', (∀ x y, k (pr x y) = pr' x y) → k = f) := by
  -- Step 1. The translation.
  let f (o : O) : O' := pr' (π₁ o) (π₂ o)
  have respects (x : X) (y : Y) : f (pr x y) = pr' x y := by
    change pr' (π₁ (pr x y)) (π₂ (pr x y)) = pr' x y
    rw [h.left, h.right]
  have reads (o : O) : π₁' (f o) = π₁ o ∧ π₂' (f o) = π₂ o := ⟨h'.left _ _, h'.right _ _⟩
  -- Step 2. The translation back.
  let g (o' : O') : O := pr (π₁' o') (π₂' o')
  have there (o : O) : g (f o) = o := by
    change pr (π₁' (f o)) (π₂' (f o)) = o
    rw [(reads o).1, (reads o).2, h.code]
  have back (o' : O') : f (g o') = o' := by
    change pr' (π₁ (pr (π₁' o') (π₂' o'))) (π₂ (pr (π₁' o') (π₂' o'))) = o'
    rw [h.left, h.right, h'.code]
  -- Step 3. There is no other.
  refine ⟨⟨f, g, there, back⟩, fun _ => rfl, fun _ => rfl, respects, reads, fun k hk => ?_⟩
  funext o
  calc
    k o = k (pr (π₁ o) (π₂ o)) := by rw [h.code]
    _ = pr' (π₁ o) (π₂ o) := hk _ _

/-- cat.pairing.product-of-sets, condition (C). -/
def UniqueCodes (π₁ : O → X) (π₂ : O → Y) : Prop := ∀ x y, ∃! o, π₁ o = x ∧ π₂ o = y

/-- cat.pairing.scheme-test.proof. Round (a), (b), (c), and the two functions agree. -/
theorem schemeTest (π₁ : O → X) (π₂ : O → Y) :
    ((∃ pr, IsScheme pr π₁ π₂) ↔ UniqueCodes π₁ π₂) ∧
    (UniqueCodes π₁ π₂ ↔
      ∃! pr : X → Y → O, ∀ x y, π₁ (pr x y) = x ∧ π₂ (pr x y) = y) ∧
    (∀ pr pr' : X → Y → O, IsScheme pr π₁ π₂ →
      (∀ x y, π₁ (pr' x y) = x ∧ π₂ (pr' x y) = y) → pr' = pr) := by
  -- (a) implies (b). Uniqueness is rule (II).
  have ab : (∃ pr, IsScheme pr π₁ π₂) → UniqueCodes π₁ π₂ := by
    rintro ⟨pr, h⟩ x y
    refine ⟨pr x y, ⟨h.left x y, h.right x y⟩, ?_⟩
    rintro o ⟨rfl, rfl⟩
    exact (h.code o).symm
  -- (b) implies (c).
  have bc : UniqueCodes π₁ π₂ →
      ∃! pr : X → Y → O, ∀ x y, π₁ (pr x y) = x ∧ π₂ (pr x y) = y := by
    intro h
    choose pr rule only using h
    exact ⟨pr, rule, fun other hother => funext fun x => funext fun y =>
      only x y (other x y) (hother x y)⟩
  -- (c) implies (a).
  have ca : (∃! pr : X → Y → O, ∀ x y, π₁ (pr x y) = x ∧ π₂ (pr x y) = y) →
      ∃ pr, IsScheme pr π₁ π₂ := by
    classical
    rintro ⟨pr, rule, only⟩
    -- Step 1. A member that is no code would allow a change at one pair.
    have codes (o : O) : ∃ x y, pr x y = o := by
      by_contra escaped
      let star (x : X) (y : Y) : O := if x = π₁ o ∧ y = π₂ o then o else pr x y
      have special : star (π₁ o) (π₂ o) = o := ite_eq_left ⟨rfl, rfl⟩
      have again (x : X) (y : Y) : π₁ (star x y) = x ∧ π₂ (star x y) = y := by
        by_cases here : x = π₁ o ∧ y = π₂ o
        · obtain ⟨rfl, rfl⟩ := here
          rw [special]
          exact ⟨rfl, rfl⟩
        · have unchanged : star x y = pr x y := ite_eq_right here
          rw [unchanged]
          exact rule x y
      have same : star = pr := only star again
      exact escaped ⟨π₁ o, π₂ o, by rw [← same, special]⟩
    -- Step 2. Rule (II).
    refine ⟨pr, fun x y => (rule x y).1, fun x y => (rule x y).2, fun o => ?_⟩
    obtain ⟨x, y, rfl⟩ := codes o
    rw [(rule x y).1, (rule x y).2]
  refine ⟨⟨ab, fun h => ca (bc h)⟩, ⟨bc, fun h => ab (ca h)⟩, fun pr pr' h h' => ?_⟩
  -- The pairing function of a scheme has property (I), so it is the only one.
  exact (bc (ab ⟨pr, h⟩)).unique h' (fun x y => ⟨h.left x y, h.right x y⟩)

open CategoryTheory in
/-- cat.pairing.product-of-sets. Condition (C) agrees with the product property in sets. -/
theorem uniqueCodesBinary {X Y O : Type u} (π₁ : O ⟶ X) (π₂ : O ⟶ Y) :
    UniqueCodes (fun o => π₁ o) (fun o => π₂ o) ↔ Arche.PairCodes.Binary π₁ π₂ := by
  constructor
  · intro h S a b
    choose pr rule only using h
    refine ⟨↾(fun s => pr (a s) (b s)), ⟨?_, ?_⟩, ?_⟩
    · exact ConcreteCategory.hom_ext _ _ fun s => (rule (a s) (b s)).1
    · exact ConcreteCategory.hom_ext _ _ fun s => (rule (a s) (b s)).2
    · rintro z ⟨h₁, h₂⟩
      exact ConcreteCategory.hom_ext _ _ fun s =>
        only (a s) (b s) (z s) ⟨types_congr_hom h₁ s, types_congr_hom h₂ s⟩
  · intro h x y
    obtain ⟨z, ⟨h₁, h₂⟩, only⟩ := h PUnit.{u+1} (↾(fun _ => x)) (↾(fun _ => y))
    refine ⟨z .unit, ⟨types_congr_hom h₁ .unit, types_congr_hom h₂ .unit⟩, ?_⟩
    rintro o ⟨rfl, rfl⟩
    exact types_congr_hom (only (↾(fun _ => o)) ⟨rfl, rfl⟩) .unit

end General

/-! ### Groups of codes -/

/-- The group laws for a product, an identity and an inversion. -/
structure Laws {A : Type u} (op : A → A → A) (e : A) (inv : A → A) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  oneLeft : ∀ a, op e a = a
  oneRight : ∀ a, op a e = a
  invRight : ∀ a, op a (inv a) = e
  invLeft : ∀ a, op (inv a) a = e

/-- The group with these operations. -/
@[reducible] def Laws.group {A : Type u} {op : A → A → A} {e : A} {inv : A → A}
    (h : Laws op e inv) : Group A where
  mul := op
  one := e
  inv := inv
  mul_assoc := h.assoc
  one_mul := h.oneLeft
  mul_one := h.oneRight
  inv_mul_cancel := h.invLeft

section Product

variable {G : Type u} {H : Type v} [Group G] [Group H] {O : Type w} {O' : Type t}

/-- cat.pairing.group-product. Multiply codes entry by entry. -/
def diamond (pr : G → H → O) (π₁ : O → G) (π₂ : O → H) (o o' : O) : O :=
  pr (π₁ o * π₁ o') (π₂ o * π₂ o')

/-- The inverse of a code. -/
def flip (pr : G → H → O) (π₁ : O → G) (π₂ : O → H) (o : O) : O := pr (π₁ o)⁻¹ (π₂ o)⁻¹

variable {pr : G → H → O} {π₁ : O → G} {π₂ : O → H}
variable {pr' : G → H → O'} {π₁' : O' → G} {π₂' : O' → H}

omit [Group G] [Group H] in
/-- Step 1. Readings decide equality. -/
theorem detect (h : IsScheme pr π₁ π₂) {o o' : O} (l : π₁ o = π₁ o') (r : π₂ o = π₂ o') :
    o = o' := by
  rw [← h.code o, l, r, h.code]

/-- Step 2. The product of two codes. -/
theorem diamondCodes (h : IsScheme pr π₁ π₂) (x x' : G) (y y' : H) :
    diamond pr π₁ π₂ (pr x y) (pr x' y') = pr (x * x') (y * y') := by
  unfold diamond
  rw [h.left, h.left, h.right, h.right]

/-- Step 3. The group laws, reading by reading. -/
theorem productLaws (h : IsScheme pr π₁ π₂) :
    Laws (diamond pr π₁ π₂) (pr 1 1) (flip pr π₁ π₂) := by
  have first (o o' : O) : π₁ (diamond pr π₁ π₂ o o') = π₁ o * π₁ o' := h.left _ _
  have second (o o' : O) : π₂ (diamond pr π₁ π₂ o o') = π₂ o * π₂ o' := h.right _ _
  have flip₁ (o : O) : π₁ (flip pr π₁ π₂ o) = (π₁ o)⁻¹ := h.left _ _
  have flip₂ (o : O) : π₂ (flip pr π₁ π₂ o) = (π₂ o)⁻¹ := h.right _ _
  refine ⟨fun a b c => detect h ?_ ?_, fun a => detect h ?_ ?_, fun a => detect h ?_ ?_,
    fun a => detect h ?_ ?_, fun a => detect h ?_ ?_⟩
  · rw [first, first, first, first, mul_assoc]
  · rw [second, second, second, second, mul_assoc]
  · rw [first, h.left, one_mul]
  · rw [second, h.right, one_mul]
  · rw [first, h.left, mul_one]
  · rw [second, h.right, mul_one]
  · rw [first, flip₁, h.left, mul_inv_cancel]
  · rw [second, flip₂, h.right, mul_inv_cancel]
  · rw [first, flip₁, h.left, inv_mul_cancel]
  · rw [second, flip₂, h.right, inv_mul_cancel]

/-- cat.pairing.group-product.proof. Parts 1 and 2. -/
theorem groupProduct (h : IsScheme pr π₁ π₂) :
    (∀ x x' y y', diamond pr π₁ π₂ (pr x y) (pr x' y') = pr (x * x') (y * y')) ∧
    Laws (diamond pr π₁ π₂) (pr 1 1) (flip pr π₁ π₂) ∧
    (∀ x y, flip pr π₁ π₂ (pr x y) = pr x⁻¹ y⁻¹) ∧
    (letI := (productLaws h).group
     (∃ φ : O →* G, ∀ o, φ o = π₁ o) ∧ ∃ ψ : O →* H, ∀ o, ψ o = π₂ o) ∧
    (∀ h' : IsScheme pr' π₁' π₂',
      letI := (productLaws h).group
      letI := (productLaws h').group
      ∃ f : O ≃* O', (∀ x y, f (pr x y) = pr' x y) ∧
        ∀ k : O → O', (∀ x y, k (pr x y) = pr' x y) → k = f) := by
  refine ⟨diamondCodes h, productLaws h, fun x y => ?_, ⟨?_, ?_⟩, fun h' => ?_⟩
  · unfold flip
    rw [h.left, h.right]
  · let _ := (productLaws h).group
    exact ⟨⟨⟨π₁, h.left 1 1⟩, fun o o' => h.left _ _⟩, fun _ => rfl⟩
  · let _ := (productLaws h).group
    exact ⟨⟨⟨π₂, h.right 1 1⟩, fun o o' => h.right _ _⟩, fun _ => rfl⟩
  · -- Step 4. The comparison preserves products of codes, and every member is a code.
    let _ := (productLaws h).group
    let _ := (productLaws h').group
    obtain ⟨f, _, _, respects, _, only⟩ := schemeComparison h h'
    have preserves (o o' : O) :
        f (diamond pr π₁ π₂ o o') = diamond pr' π₁' π₂' (f o) (f o') := by
      obtain ⟨x, y, rfl⟩ := (onto h).1 o
      obtain ⟨x', y', rfl⟩ := (onto h).1 o'
      calc
        f (diamond pr π₁ π₂ (pr x y) (pr x' y')) = f (pr (x * x') (y * y')) := by
          rw [diamondCodes h]
        _ = pr' (x * x') (y * y') := respects _ _
        _ = diamond pr' π₁' π₂' (pr' x y) (pr' x' y') := (diamondCodes h' _ _ _ _).symm
        _ = _ := by rw [respects, respects]
    exact ⟨⟨f, preserves⟩, respects, only⟩

end Product

/-! ### Groups of quotient objects -/

section Quotient

open Arche.Lessons.Category.QuotientSchemes

variable {G : Type u} [Group G] {R : Setoid G} {Q : Type v} {Q' : Type w} {q : G → Q} {q' : G → Q'}

/-- grp.order.well-defined-operation. The relation respects products in both arguments. -/
def Congruence (R : Setoid G) : Prop :=
  ∀ x x' y y', R.r x x' → R.r y y' → R.r (x * y) (x' * y')

/-- cat.forks.scheme-law for a test set in any universe. -/
theorem factor {Y : Type u} {R : Setoid Y} {Q : Type v} {q : Y → Q} (h : Scheme R q)
    {Z : Type w} (k : Y → Z) (hk : ∀ a b, R.r a b → k a = k b) : ∃! j : Q → Z, j ∘ q = k := by
  obtain ⟨j, hj, only⟩ := ((schemeLaw.{u, v, w} R q).mp h).2 (ULift.{u} Z) (fun y => ⟨k y⟩)
    (fun a b r => congrArg ULift.up (hk a b r))
  refine ⟨fun c => (j c).down, funext fun y => congrArg ULift.down (congrFun hj y), ?_⟩
  intro i hi
  have same := only (fun c => ⟨i c⟩) (funext fun y => congrArg ULift.up (congrFun hi y))
  funext c
  exact congrArg ULift.down (congrFun same c)

/-- cat.forks.scheme-group.proof, step 1. -/
theorem quotientOperation (cong : Congruence R) (h : Scheme R q) :
    ∃! op : Q → Q → Q, ∀ x y, op (q x) (q y) = q (x * y) := by
  -- Representatives may be changed.
  have change (x x' y y' : G) (hx : q x = q x') (hy : q y = q y') : q (x * y) = q (x' * y') :=
    h.respects _ _ (cong _ _ _ _ (h.separates _ _ hx) (h.separates _ _ hy))
  -- Every member has a representative.
  choose rep hrep using h.onto
  refine ⟨fun c d => q (rep c * rep d), fun x y => change _ _ _ _ (hrep _) (hrep _), ?_⟩
  intro op hop
  funext c d
  obtain ⟨x, rfl⟩ := h.onto c
  obtain ⟨y, rfl⟩ := h.onto d
  exact (hop x y).trans (change _ _ _ _ (hrep _) (hrep _)).symm

/-- cat.forks.scheme-group.proof, step 2. Any operation with the rule satisfies the group laws. -/
theorem quotientLaws (cong : Congruence R) (h : Scheme R q) {op : Q → Q → Q}
    (rule : ∀ x y, op (q x) (q y) = q (x * y)) :
    ∃ inv : Q → Q, (∀ x, inv (q x) = q x⁻¹) ∧ Laws op (q 1) inv := by
  -- The class of an inverse does not depend on the representative.
  have inverse (x x' : G) (hx : q x = q x') : q x⁻¹ = q x'⁻¹ := by
    have r := cong _ _ _ _ (cong _ _ _ _ (R.refl x⁻¹) (h.separates _ _ hx)) (R.refl x'⁻¹)
    rw [inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one] at r
    exact (h.respects _ _ r).symm
  choose rep hrep using h.onto
  refine ⟨fun c => q (rep c)⁻¹, fun x => inverse _ _ (hrep _), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    obtain ⟨x, rfl⟩ := h.onto a
    obtain ⟨y, rfl⟩ := h.onto b
    obtain ⟨z, rfl⟩ := h.onto c
    rw [rule, rule, rule, rule, mul_assoc]
  all_goals
    intro a
    obtain ⟨x, rfl⟩ := h.onto a
  · rw [rule, one_mul]
  · rw [rule, mul_one]
  · rw [inverse _ x (hrep _), rule, mul_inv_cancel]
  · rw [inverse _ x (hrep _), rule, inv_mul_cancel]

/-- cat.forks.scheme-group.proof. Parts 1, 2 and 3. -/
theorem schemeGroup (cong : Congruence R) (h : Scheme R q) :
    (∃! op : Q → Q → Q, ∀ x y, op (q x) (q y) = q (x * y)) ∧
    (∀ op : Q → Q → Q, (∀ x y, op (q x) (q y) = q (x * y)) →
      ∃ (inv : Q → Q) (laws : Laws op (q 1) inv), (∀ x, inv (q x) = q x⁻¹) ∧
        (letI := laws.group; ∃ φ : G →* Q, (∀ x, φ x = q x) ∧ Function.Surjective φ)) ∧
    (∀ x y, q x = q y ↔ R.r x y) ∧
    (Scheme R q' → ∀ (op : Q → Q → Q) (op' : Q' → Q' → Q'),
      (∀ x y, op (q x) (q y) = q (x * y)) → (∀ x y, op' (q' x) (q' y) = q' (x * y)) →
      (∃! j : Q → Q', j ∘ q = q') ∧
      letI : Mul Q := ⟨op⟩
      letI : Mul Q' := ⟨op'⟩
      ∃ f : Q ≃* Q', ∀ x, f (q x) = q' x) := by
  refine ⟨quotientOperation cong h, fun op rule => ?_,
    fun x y => ⟨h.separates x y, h.respects x y⟩, fun h' op op' rule rule' => ?_⟩
  · obtain ⟨inv, hinv, laws⟩ := quotientLaws cong h rule
    refine ⟨inv, laws, hinv, ?_⟩
    let _ := laws.group
    exact ⟨⟨⟨q, rfl⟩, fun x y => (rule x y).symm⟩, fun _ => rfl, h.onto⟩
  · -- Step 3. The comparison map and its inverse.
    obtain ⟨j, hj, only⟩ := factor h q' h'.respects
    obtain ⟨i, hi, _⟩ := factor h' q h.respects
    have there : i ∘ j = id := by
      refine (factor h q h.respects).unique ?_ rfl
      change i ∘ (j ∘ q) = q
      rw [hj, hi]
    have back : j ∘ i = id := by
      refine (factor h' q' h'.respects).unique ?_ rfl
      change j ∘ (i ∘ q') = q'
      rw [hi, hj]
    -- Step 4. It preserves products.
    have preserves (a b : Q) : j (op a b) = op' (j a) (j b) := by
      obtain ⟨x, rfl⟩ := h.onto a
      obtain ⟨y, rfl⟩ := h.onto b
      have at' (z : G) : j (q z) = q' z := congrFun hj z
      rw [rule, at', at', at', rule']
    refine ⟨⟨j, hj, only⟩, ?_⟩
    let _ : Mul Q := ⟨op⟩
    let _ : Mul Q' := ⟨op'⟩
    exact ⟨⟨⟨j, i, congrFun there, congrFun back⟩, preserves⟩, congrFun hj⟩

/-- x.cat.pairing.groups-by-schemes.solution. Part (a) works with codes, part (b) with
representatives. -/
theorem groupsBySchemes {H : Type v} [Group H] {O : Type w} {pr : G → H → O} {π₁ : O → G}
    {π₂ : O → H} (s : IsScheme pr π₁ π₂) {K : Type t} {k : G → K} (cong : Congruence R)
    (h : Scheme R k) :
    ((∀ o, ∃! p : G × H, pr p.1 p.2 = o) ∧
      (∃! op : O → O → O, ∀ x y x' y', op (pr x y) (pr x' y') = pr (x * x') (y * y')) ∧
      ∀ op : O → O → O, (∀ x y x' y', op (pr x y) (pr x' y') = pr (x * x') (y * y')) →
        ∃ inv : O → O, (∀ x y, inv (pr x y) = pr x⁻¹ y⁻¹) ∧ Laws op (pr 1 1) inv) ∧
    ((∀ x x' y y', k x = k x' → k y = k y' → k (x * y) = k (x' * y')) ∧
      (∃! op : K → K → K, ∀ x y, op (k x) (k y) = k (x * y)) ∧
      ∀ op : K → K → K, (∀ x y, op (k x) (k y) = k (x * y)) →
        ∃ inv : K → K, (∀ x, inv (k x) = k x⁻¹) ∧ Laws op (k 1) inv) := by
  constructor
  · -- (a) Every member is a code of exactly one pair.
    have code (o : O) : ∃! p : G × H, pr p.1 p.2 = o :=
      ⟨(π₁ o, π₂ o), s.code o, fun p hp => by
        rw [← hp, s.left, s.right]⟩
    refine ⟨code, ⟨diamond pr π₁ π₂, fun x y x' y' => diamondCodes s x x' y y', ?_⟩, ?_⟩
    · intro op rule
      funext a b
      obtain ⟨⟨x, y⟩, rfl, _⟩ := code a
      obtain ⟨⟨x', y'⟩, rfl, _⟩ := code b
      exact (rule x y x' y').trans (diamondCodes s x x' y y').symm
    · intro op rule
      have inverse (x : G) (y : H) : flip pr π₁ π₂ (pr x y) = pr x⁻¹ y⁻¹ := by
        unfold flip
        rw [s.left, s.right]
      refine ⟨flip pr π₁ π₂, inverse, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b c
        obtain ⟨⟨x, y⟩, rfl, _⟩ := code a
        obtain ⟨⟨x', y'⟩, rfl, _⟩ := code b
        obtain ⟨⟨x'', y''⟩, rfl, _⟩ := code c
        rw [rule, rule, rule, rule, mul_assoc, mul_assoc]
      all_goals
        intro a
        obtain ⟨⟨x, y⟩, rfl, _⟩ := code a
      · rw [rule, one_mul, one_mul]
      · rw [rule, mul_one, mul_one]
      · rw [inverse, rule, mul_inv_cancel, mul_inv_cancel]
      · rw [inverse, rule, inv_mul_cancel, inv_mul_cancel]
  · -- (b) Change representatives, then push the laws forward.
    exact ⟨fun x x' y y' hx hy =>
      h.respects _ _ (cong _ _ _ _ (h.separates _ _ hx) (h.separates _ _ hy)),
      quotientOperation cong h, fun op rule => quotientLaws cong h rule⟩

/-! #### Remainders -/

/-- The eight remainders, as integers. -/
abbrev Remainder : Type := {c : ℤ // 0 ≤ c ∧ c ≤ 7}

/-- The remainder on division by 8. The source is the additive group of integers. -/
def remainder (x : Multiplicative ℤ) : Remainder :=
  ⟨x.toAdd % 8, by omega⟩

/-- The difference is divisible by 8. -/
def modEight : Setoid (Multiplicative ℤ) where
  r x y := (8 : ℤ) ∣ x.toAdd - y.toAdd
  iseqv := ⟨fun x => by rw [sub_self]; exact dvd_zero _, fun {x y} h => by omega,
    fun {x y z} h k => by omega⟩

/-- cat.forks.remainders. The scheme, its operation, one value, and the comparison with classes. -/
theorem remainders :
    Scheme modEight remainder ∧ Congruence modEight ∧
    (∀ op : Remainder → Remainder → Remainder,
      (∀ x y, op (remainder x) (remainder y) = remainder (x * y)) →
      (∀ a b : Remainder, (op a b).val = (a.val + b.val) % 8) ∧
      op ⟨5, by decide⟩ ⟨6, by decide⟩ = ⟨3, by decide⟩ ∧
      ∀ op' : Arche.SetQuotients.Classes modEight → Arche.SetQuotients.Classes modEight →
          Arche.SetQuotients.Classes modEight,
        (∀ x y, op' (Arche.SetQuotients.project modEight x)
          (Arche.SetQuotients.project modEight y) =
            Arche.SetQuotients.project modEight (x * y)) →
        letI : Mul Remainder := ⟨op⟩
        letI : Mul (Arche.SetQuotients.Classes modEight) := ⟨op'⟩
        ∃ f : Remainder ≃* Arche.SetQuotients.Classes modEight,
          ∀ c : Remainder, f c =
            Arche.SetQuotients.project modEight (Multiplicative.ofAdd c.val)) := by
  -- The two division equations.
  have divide (x : ℤ) : x = 8 * (x / 8) + x % 8 := (Int.mul_ediv_add_emod x 8).symm
  have itself (c : Remainder) : remainder (Multiplicative.ofAdd c.val) = c := by
    apply Subtype.ext
    change c.val % 8 = c.val
    have := c.property
    omega
  have scheme : Scheme modEight remainder := by
    refine ⟨fun x y h => ?_, fun x y h => ?_, fun c => ⟨_, itself c⟩⟩
    · -- 8 divides a difference between -7 and 7.
      apply Subtype.ext
      change x.toAdd % 8 = y.toAdd % 8
      have h' : (8 : ℤ) ∣ x.toAdd - y.toAdd := h
      have split : x.toAdd - y.toAdd =
          8 * (x.toAdd / 8 - y.toAdd / 8) + (x.toAdd % 8 - y.toAdd % 8) := by
        have := divide x.toAdd
        have := divide y.toAdd
        omega
      have small : (8 : ℤ) ∣ x.toAdd % 8 - y.toAdd % 8 := by
        rw [split] at h'
        exact (Int.dvd_add_right (Dvd.intro _ rfl)).mp h'
      omega
    · have same : x.toAdd % 8 = y.toAdd % 8 := congrArg Subtype.val h
      refine ⟨x.toAdd / 8 - y.toAdd / 8, ?_⟩
      have := divide x.toAdd
      have := divide y.toAdd
      omega
  have cong : Congruence modEight := by
    intro x x' y y' h k
    have h' : (8 : ℤ) ∣ x.toAdd - x'.toAdd := h
    have k' : (8 : ℤ) ∣ y.toAdd - y'.toAdd := k
    change (8 : ℤ) ∣ (x.toAdd + y.toAdd) - (x'.toAdd + y'.toAdd)
    omega
  refine ⟨scheme, cong, fun op rule => ?_⟩
  have formula (a b : Remainder) : (op a b).val = (a.val + b.val) % 8 := by
    have := rule (Multiplicative.ofAdd a.val) (Multiplicative.ofAdd b.val)
    rw [itself, itself] at this
    exact congrArg Subtype.val this
  refine ⟨formula, Subtype.ext ((formula _ _).trans (by decide)), fun op' rule' => ?_⟩
  obtain ⟨_, f, hf⟩ := (schemeGroup (q' := Arche.SetQuotients.project modEight) cong scheme).2.2.2
    (classScheme modEight) op op' rule rule'
  refine ⟨f, fun c => ?_⟩
  exact (congrArg f (itself c)).symm.trans (hf _)

end Quotient

/-! ### Codes by numbers and by sets -/

/-- `2^m 3^n`. -/
def powers (m n : ℕ) : ℕ := 2 ^ m * 3 ^ n

/-- cat.pairing.number-codes. Different pairs of numbers have different codes. -/
theorem powersFaithful (m n m' n' : ℕ) (h : powers m n = powers m' n') : m = m' ∧ n = n' := by
  -- The case m ≤ m'. Divide by 2^m and compare parity.
  have ordered (m n m' n' : ℕ) (le : m ≤ m') (h : powers m n = powers m' n') :
      m = m' ∧ n = n' := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    have divided : 3 ^ n = 2 ^ d * 3 ^ n' := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m)
      rw [← mul_assoc, ← pow_add]
      exact h
    have odd : Odd (3 ^ n) := (by decide : Odd 3).pow
    have zero : d = 0 := by
      by_contra ne
      have even : Even (3 ^ n) := by
        rw [divided]
        exact ((by decide : Even 2).pow_of_ne_zero ne).mul_right _
      exact Nat.not_even_iff_odd.mpr odd even
    subst zero
    rw [pow_zero, one_mul] at divided
    exact ⟨rfl, Nat.pow_right_injective (by decide) divided⟩
  rcases le_total m m' with le | le
  · exact ordered m n m' n' le h
  · obtain ⟨one, two⟩ := ordered m' n' m n le h.symm
    exact ⟨one.symm, two.symm⟩

section Kuratowski

variable {A : Type u}

/-- Kuratowski's set `{{x}, {x, y}}`. -/
def kuratowski (x y : A) : Set (Set A) := {{x}, {x, y}}

/-- The entry x belongs to every member, and the two entries are the objects in some member. -/
theorem kuratowskiReadings (x y a : A) :
    ((∀ S ∈ kuratowski x y, a ∈ S) ↔ a = x) ∧ ((∃ S ∈ kuratowski x y, a ∈ S) ↔ a = x ∨ a = y) := by
  constructor
  · constructor
    · exact fun h => h {x} (Or.inl rfl)
    · rintro rfl S (rfl | rfl)
      · exact rfl
      · exact Or.inl rfl
  · constructor
    · rintro ⟨S, rfl | rfl, h⟩
      · exact Or.inl h
      · exact h
    · exact fun h => ⟨{x, y}, Or.inr rfl, h⟩

/-- cat.pairing.number-codes. Kuratowski's set determines both entries. -/
theorem kuratowskiFaithful (x y x' y' : A) (h : kuratowski x y = kuratowski x' y') :
    x = x' ∧ y = y' := by
  have first : x = x' := by
    apply (kuratowskiReadings x' y' x).1.mp
    rw [← h]
    exact (kuratowskiReadings x y x).1.mpr rfl
  subst first
  -- The objects that belong to some member are the same on both sides.
  have some (a : A) : (a = x ∨ a = y) ↔ (a = x ∨ a = y') := by
    rw [← (kuratowskiReadings x y a).2, h, (kuratowskiReadings x y' a).2]
  refine ⟨rfl, ?_⟩
  by_cases other : ∃ a, (a = x ∨ a = y) ∧ a ≠ x
  · obtain ⟨a, ha, ne⟩ := other
    exact (ha.resolve_left ne).symm.trans (((some a).mp ha).resolve_left ne)
  · have back (b : A) (hb : b = x ∨ b = y) : b = x :=
      Classical.byContradiction fun ne => other ⟨b, hb, ne⟩
    exact (back y (Or.inr rfl)).trans (back y' ((some y').mpr (Or.inr rfl))).symm

end Kuratowski

/-- cat.pairing.number-codes. Both codings give schemes on their sets of values, the exponents are
the projections of the first, and one bijection between the codes of numbers respects pairing. -/
theorem numberCodes :
    (∃ π₁ π₂ : Values powers → ℕ, IsScheme (encode powers) π₁ π₂ ∧
      (∀ o, π₁ o = o.val.factorization 2) ∧ (∀ o, π₂ o = o.val.factorization 3)) ∧
    powers 3 2 = 72 ∧ (¬ ∃ m n, powers m n = 5) ∧
    (∀ {A : Type u} (X Y : Set A), ∃! π : (Values (fun (x : X) (y : Y) => kuratowski x.1 y.1) → X) ×
        (Values (fun (x : X) (y : Y) => kuratowski x.1 y.1) → Y),
      IsScheme (encode fun (x : X) (y : Y) => kuratowski x.1 y.1) π.1 π.2) ∧
    (∀ {A : Type u} (x : A), kuratowski x x = {{x}}) ∧
    (∃! f : Values powers ≃ Values (kuratowski (A := ℕ)),
      ∀ m n, f (encode powers m n) = encode kuratowski m n) := by
  obtain ⟨⟨π₁, π₂⟩, scheme, _⟩ := faithful powers powersFaithful
  obtain ⟨⟨ρ₁, ρ₂⟩, scheme', _⟩ := faithful (kuratowski (A := ℕ)) kuratowskiFaithful
  have exponents (m n : ℕ) :
      (powers m n).factorization 2 = m ∧ (powers m n).factorization 3 = n := by
    have h2 : (2 : ℕ) ^ m ≠ 0 := pow_ne_zero _ (by decide)
    have h3 : (3 : ℕ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
    unfold powers
    rw [Nat.factorization_mul h2 h3, Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp
  refine ⟨⟨π₁, π₂, scheme, fun o => ?_, fun o => ?_⟩, rfl, ?_, fun {A} X Y => ?_, fun x => ?_, ?_⟩
  · obtain ⟨m, n, rfl⟩ := (onto scheme).1 o
    exact (scheme.left m n).trans (exponents m n).1.symm
  · obtain ⟨m, n, rfl⟩ := (onto scheme).1 o
    exact (scheme.right m n).trans (exponents m n).2.symm
  · -- 5 is odd and not a power of 3.
    rintro ⟨m, n, h⟩
    unfold powers at h
    rcases m with _ | m
    · rcases n with _ | _ | n
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rw [pow_zero, one_mul, pow_add] at h
        have := Nat.pow_pos (n := n) (show 0 < 3 by decide)
        omega
    · rw [pow_succ] at h
      have : 2 ∣ 5 := ⟨2 ^ m * 3 ^ n, by rw [← h]; ring⟩
      exact absurd this (by decide)
  · apply faithful
    intro x y x' y' h
    obtain ⟨one, two⟩ := kuratowskiFaithful _ _ _ _ h
    exact ⟨Subtype.ext one, Subtype.ext two⟩
  · unfold kuratowski
    rw [Set.pair_eq_singleton, Set.pair_eq_singleton]
  · obtain ⟨f, _, _, respects, _, only⟩ := schemeComparison scheme scheme'
    exact ⟨f, respects, fun g hg => Equiv.ext (congrFun (only g hg))⟩

/-! ### Cantor's coding -/

/-- cat.pairing.cantor. The formula, with division in the natural numbers. -/
def cantor (m n : ℕ) : ℕ := ((m + n) ^ 2 + 3 * m + n) / 2

/-- The triangular number `d (d + 1) / 2`. -/
def triangle (d : ℕ) : ℕ := d * (d + 1) / 2

/-- cat.pairing.cantor.proof. The divisions are exact, every number has exactly one pair, and the
decoding by blocks gives a scheme on all natural numbers. -/
theorem cantorScheme :
    (∀ m n, 2 * cantor m n = (m + n) ^ 2 + 3 * m + n) ∧
    (∀ m n, cantor m n = triangle (m + n) + m) ∧
    (∀ N, ∃! p : ℕ × ℕ, cantor p.1 p.2 = N) ∧
    (∃ π₁ π₂ : ℕ → ℕ, IsScheme cantor π₁ π₂ ∧
      ∀ N d, triangle d ≤ N → N < triangle (d + 1) →
        π₁ N = N - triangle d ∧ π₂ N = d - (N - triangle d)) ∧
    (cantor 0 0 = 0 ∧ cantor 0 1 = 1 ∧ cantor 1 0 = 2 ∧ cantor 0 2 = 3 ∧ cantor 1 1 = 4 ∧
      cantor 2 0 = 5) ∧
    (triangle 5 = 15 ∧ triangle 6 = 21 ∧ cantor 2 3 = 17) := by
  -- Step 1. Rewrite. One of d and d + 1 is even.
  have whole (d : ℕ) : 2 * triangle d = d * (d + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have numerator (m n : ℕ) : (m + n) ^ 2 + 3 * m + n = 2 * (triangle (m + n) + m) := by
    rw [mul_add, whole]
    ring
  have rewrite (m n : ℕ) : cantor m n = triangle (m + n) + m := by
    unfold cantor
    rw [numerator, Nat.mul_div_cancel_left _ (by decide)]
  -- Step 2. One block for each diagonal, and the next block starts where this one ends.
  have next (d : ℕ) : triangle (d + 1) = triangle d + d + 1 := by
    have a := whole d
    have b := whole (d + 1)
    have c : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
    omega
  have block (d m : ℕ) (le : m ≤ d) : cantor m (d - m) = triangle d + m := by
    rw [rewrite, Nat.add_sub_cancel' le]
  -- Step 3. The blocks fill the natural numbers.
  have start : triangle 0 = 0 := rfl
  have increasing : StrictMono triangle := strictMono_nat_of_lt_succ fun d => by
    have := next d
    omega
  have fill (N : ℕ) : ∃! d, triangle d ≤ N ∧ N < triangle (d + 1) := by
    have exist : ∃ d, triangle d ≤ N ∧ N < triangle (d + 1) := by
      induction N with
      | zero => exact ⟨0, le_rfl, by decide⟩
      | succ N ih =>
        obtain ⟨d, low, high⟩ := ih
        by_cases inside : N + 1 < triangle (d + 1)
        · exact ⟨d, by omega, inside⟩
        · refine ⟨d + 1, by omega, ?_⟩
          have := next (d + 1)
          omega
    obtain ⟨d, low, high⟩ := exist
    refine ⟨d, ⟨low, high⟩, ?_⟩
    rintro d' ⟨low', high'⟩
    have one : d' < d + 1 := increasing.lt_iff_lt.mp (low'.trans_lt high)
    have two : d < d' + 1 := increasing.lt_iff_lt.mp (low.trans_lt high')
    omega
  -- Step 4. Decode.
  have decode (N d : ℕ) (low : triangle d ≤ N) (high : N < triangle (d + 1)) :
      cantor (N - triangle d) (d - (N - triangle d)) = N ∧
      ∀ m n, cantor m n = N → m = N - triangle d ∧ n = d - (N - triangle d) := by
    constructor
    · have := next d
      rw [block d _ (by omega)]
      omega
    · intro m n h
      rw [rewrite] at h
      have place : m + n = d := by
        refine (fill N).unique ⟨by omega, ?_⟩ ⟨low, high⟩
        have := next (m + n)
        omega
      rw [place] at h
      omega
  have unique (N : ℕ) : ∃! p : ℕ × ℕ, cantor p.1 p.2 = N := by
    obtain ⟨d, ⟨low, high⟩, _⟩ := fill N
    obtain ⟨value, only⟩ := decode N d low high
    exact ⟨(N - triangle d, d - (N - triangle d)), value,
      fun p hp => Prod.ext (only p.1 p.2 hp).1 (only p.1 p.2 hp).2⟩
  -- Step 5. The scheme.
  choose d hd _ using fill
  have scheme : IsScheme cantor (fun N => N - triangle (d N))
      (fun N => d N - (N - triangle (d N))) := by
    refine ⟨fun m n => ?_, fun m n => ?_, fun N => (decode N (d N) (hd N).1 (hd N).2).1⟩
    · exact ((decode _ _ (hd (cantor m n)).1 (hd (cantor m n)).2).2 m n rfl).1.symm
    · exact ((decode _ _ (hd (cantor m n)).1 (hd (cantor m n)).2).2 m n rfl).2.symm
  refine ⟨fun m n => ?_, rewrite, unique, ⟨_, _, scheme, fun N e low high => ?_⟩, by decide,
    by decide⟩
  · rw [rewrite, numerator]
  · have same := (decode N e low high).2 _ _ (scheme.code N)
    exact same

/-! ### Multiplication tables -/

section Tables

variable {L : Type w} {G : Type u} {H : Type v} [Group G] [Group H]

/-- grp.foundations.same-table. The group interprets the table by the bijection. -/
def Interprets (op : L → L → L) (s : L ≃ G) : Prop := ∀ a b, s (op a b) = s a * s b

/-- Part 1. Join two interpretations through the labels. -/
theorem throughLabels {op : L → L → L} {s : L ≃ G} {t : L ≃ H} (hs : Interprets op s)
    (ht : Interprets op t) : ∃ f : G ≃* H, ∀ x, f x = t (s.symm x) := by
  refine ⟨⟨s.symm.trans t, fun x y => ?_⟩, fun _ => rfl⟩
  -- The label of a product is the table entry of the labels.
  have label : s.symm (x * y) = op (s.symm x) (s.symm y) := by
    rw [Equiv.symm_apply_eq, hs, s.apply_symm_apply, s.apply_symm_apply]
  calc
    t (s.symm (x * y)) = t (op (s.symm x) (s.symm y)) := by rw [label]
    _ = t (s.symm x) * t (s.symm y) := ht _ _

/-- grp.foundations.same-table.proof. -/
theorem sameTable :
    (∀ {L : Type w} {op : L → L → L} {s : L ≃ G} {t : L ≃ H}, Interprets op s → Interprets op t →
      ∃ f : G ≃* H, ∀ x, f x = t (s.symm x)) ∧
    (∀ {L : Type w} {op : L → L → L} {s : L ≃ G} (f : G ≃* H), Interprets op s →
      Interprets op (s.trans f.toEquiv)) ∧
    (Nonempty (G ≃* H) ↔
      ∃ (L : Type u) (op : L → L → L) (s : L ≃ G) (t : L ≃ H), Interprets op s ∧ Interprets op t) ∧
    (∀ {L : Type w} {op : L → L → L} {s : L ≃ G}, Interprets op s →
      ∃ K : Group L, ∀ a b, K.mul a b = op a b) := by
  have rename {L : Type _} {op : L → L → L} {s : L ≃ G} (f : G ≃* H) (hs : Interprets op s) :
      Interprets op (s.trans f.toEquiv) := fun a b =>
    (congrArg f (hs a b)).trans (f.map_mul (s a) (s b))
  refine ⟨fun hs ht => throughLabels hs ht, fun f hs a b =>
    (congrArg f (hs a b)).trans (f.map_mul _ _), ⟨?_, ?_⟩, fun {L op s} hs => ?_⟩
  · -- Every group interprets its own table.
    rintro ⟨f⟩
    have own : Interprets (fun x y : G => x * y) (Equiv.refl G) := fun _ _ => rfl
    exact ⟨G, fun x y => x * y, Equiv.refl G, _, own, rename f own⟩
  · rintro ⟨L, op, s, t, hs, ht⟩
    obtain ⟨f, _⟩ := throughLabels hs ht
    exact ⟨f⟩
  · -- Carry the group laws back along s.
    have laws : Laws op (s.symm 1) (fun a => s.symm (s a)⁻¹) := by
      refine ⟨fun a b c => s.injective ?_, fun a => s.injective ?_, fun a => s.injective ?_,
        fun a => s.injective ?_, fun a => s.injective ?_⟩
      · rw [hs, hs, hs, hs, mul_assoc]
      · rw [hs, s.apply_symm_apply, one_mul]
      · rw [hs, s.apply_symm_apply, mul_one]
      · rw [hs, s.apply_symm_apply, s.apply_symm_apply, mul_inv_cancel]
      · rw [hs, s.apply_symm_apply, s.apply_symm_apply, inv_mul_cancel]
    exact ⟨laws.group, fun _ _ => rfl⟩

end Tables

end Arche.Lessons.Category.PairingSchemes
