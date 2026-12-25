import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.PNat.Factors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

open CategoryTheory

universe u v

namespace Arche.Drills.Items.ProductByArrows

/-!
Certificates for the drills of
`library/drills/dev.cat.products.comparison.known-by-arrows.yaml`.

A product is defined as in the reading, by its property: `IsSetProduct` with elements, for sets;
`IsMapProduct` with maps, for sets; `IsProduct` with arrows, in any category; and `IsOrderProduct`
where an arrow from `a` to `b` means that a relation holds, so that there is at most one.
`isSetProduct_iff_isMapProduct` and `isProduct_iff_of_thin` say how they agree. In Mathlib
`f ≫ g` is `f` followed by `g`, which the reading writes `g ∘ f`.
-/

/-- `P` with `p` and `q` is a product of the sets `X` and `Y`: for all `x` and `y` exactly one element
of `P` has `p = x` and `q = y`. -/
def IsSetProduct {X Y P : Type*} (p : P → X) (q : P → Y) : Prop :=
  ∀ x y, ∃! t, p t = x ∧ q t = y

/-- The same with maps: for every set `S` and all maps `a : S → X`, `b : S → Y` there is exactly one
map `u : S → P` with `p ∘ u = a` and `q ∘ u = b`. -/
def IsMapProduct {X Y P : Type} (p : P → X) (q : P → Y) : Prop :=
  ∀ (S : Type) (a : S → X) (b : S → Y), ∃! u : S → P, p ∘ u = a ∧ q ∘ u = b

/-- `P` with the arrows `p` and `q` is a product of `X` and `Y` in the category `C`. -/
def IsProduct {C : Type*} [Category C] {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y), ∃! u : S ⟶ P, u ≫ p = a ∧ u ≫ q = b

/-- `P` is a product of `x` and `y` when an arrow from `a` to `b` means `R a b`: `P` has an arrow to
`x` and one to `y`, and whatever has both has an arrow to `P`. -/
def IsOrderProduct {A : Type*} (R : A → A → Prop) (x y P : A) : Prop :=
  (R P x ∧ R P y) ∧ ∀ S, R S x → R S y → R S P

/-- For sets the definition by elements and the definition by maps agree. -/
theorem isSetProduct_iff_isMapProduct {X Y P : Type} (p : P → X) (q : P → Y) :
    IsSetProduct p q ↔ IsMapProduct p q := by
  constructor
  · intro h S a b
    choose t ht hu using h
    refine ⟨fun s => t (a s) (b s), ⟨funext fun s => (ht _ _).1, funext fun s => (ht _ _).2⟩, ?_⟩
    rintro u ⟨rfl, rfl⟩
    exact funext fun s => hu _ _ _ ⟨rfl, rfl⟩
  · intro h x y
    obtain ⟨u, ⟨h1, h2⟩, hu⟩ := h Unit (fun _ => x) (fun _ => y)
    refine ⟨u (), ⟨congrFun h1 (), congrFun h2 ()⟩, fun t ht => ?_⟩
    exact congrFun (hu (fun _ => t) ⟨funext fun _ => ht.1, funext fun _ => ht.2⟩) ()

/-- Where there is at most one arrow between any two objects, the definition of a product says
exactly what `IsOrderProduct` says for the relation "there is an arrow". -/
theorem isProduct_iff_of_thin {C : Type*} [Category C]
    (thin : ∀ (A B : C) (f g : A ⟶ B), f = g) (X Y P : C) :
    (∃ (p : P ⟶ X) (q : P ⟶ Y), IsProduct p q) ↔
      IsOrderProduct (fun A B : C => Nonempty (A ⟶ B)) X Y P := by
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨⟨⟨p⟩, ⟨q⟩⟩, fun S ⟨a⟩ ⟨b⟩ => ⟨(h S a b).choose⟩⟩
  · rintro ⟨⟨⟨p⟩, ⟨q⟩⟩, h⟩
    refine ⟨p, q, fun S a b => ?_⟩
    obtain ⟨u⟩ := h S ⟨a⟩ ⟨b⟩
    exact ⟨u, ⟨thin _ _ _ _, thin _ _ _ _⟩, fun v _ => thin _ _ _ _⟩

/-! ### Two questions -/

/-- Drill `dev.cat.products.comparison.known-by-arrows/find-number`. Among the numbers from `0` to
`11`, only `3` has remainders `0` and `3` on division by `3` and by `4`, only `10` has `1` and `2`, and
only `8` has `2` and `0`. The numbers with remainder `3` on division by `4` are `3, 7, 11`, with
remainders `0, 1, 2` on division by `3`; and every pair of remainders belongs to exactly one number. -/
theorem find_number :
    ((∀ n ≤ 11, (n % 3 = 0 ∧ n % 4 = 3) ↔ n = 3) ∧
      (∀ n ≤ 11, (n % 3 = 1 ∧ n % 4 = 2) ↔ n = 10) ∧
      (∀ n ≤ 11, (n % 3 = 2 ∧ n % 4 = 0) ↔ n = 8)) ∧
    ((∀ n ≤ 11, n % 4 = 3 ↔ n = 3 ∨ n = 7 ∨ n = 11) ∧ 3 % 3 = 0 ∧ 7 % 3 = 1 ∧ 11 % 3 = 2) ∧
    (∀ r < 3, ∀ s < 4, ∃! n, n ≤ 11 ∧ n % 3 = r ∧ n % 4 = s) := by
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by norm_num⟩, fun r hr s hs => ?_⟩
  refine ⟨(4 * r + 9 * s) % 12, by dsimp only; omega, fun n hn => by omega⟩

/-- The question "is `n` even?" for a number from `0` to `7`. -/
def even (n : Fin 8) : Bool := decide (n.val % 2 = 0)

/-- The question "is `n` below `4`?". -/
def below (n : Fin 8) : Bool := decide (n.val < 4)

/-- The remainder of `n` on division by `4`. -/
def rem4 (n : Fin 8) : Fin 4 := ⟨n.val % 4, by omega⟩

/-- `n` divided by `2`, rounded down. -/
def half (n : Fin 8) : Fin 4 := ⟨n.val / 2, by omega⟩

/-- Drill `dev.cat.products.comparison.known-by-arrows/which-questions`. Every pair of answers belongs
to exactly one number from `0` to `7` for options 1 and 3, and not for options 0 and 2. In option 0
the remainder settles whether `n` is even, and no `n` is even with remainder `1`. In option 2 there
are only four pairs. Options 0 and 2 also fail if one counts only pairs that do occur: `0` and `4`,
or `0` and `2`, give the same answers. In options 0, 1 and 3 there are eight pairs. -/
theorem which_questions :
    (¬ IsSetProduct even rem4 ∧ IsSetProduct below rem4 ∧
      ¬ IsSetProduct even below ∧ IsSetProduct even half) ∧
    ((∀ m n, rem4 m = rem4 n → even m = even n) ∧ ¬ ∃ n, even n = true ∧ rem4 n = 1) ∧
    (Nat.card (Fin 8) = 8 ∧ Nat.card (Bool × Fin 4) = 8 ∧ Nat.card (Bool × Bool) = 4) ∧
    ((even 0 = even 4 ∧ rem4 0 = rem4 4) ∧ (even 0 = even 2 ∧ below 0 = below 2)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨by decide, by decide⟩, by simp, by decide⟩ <;>
    unfold IsSetProduct ExistsUnique <;> decide

/-! ### Exactly one -/

/-- The two colours. -/
inductive Colour
  | red
  | blue

/-- Drill `dev.cat.products.comparison.known-by-arrows/spoiled`. `X` and `Y` have elements, and `P` is
the set of triples `(x, y, c)` with `p = x` and `q = y`. Option 0 is false: a map `u` always exists.
Option 1 is true: for some `S`, `a`, `b` there are two different ones. So option 2, both, is false, and
so is option 3: `P` is not a product, by maps or by elements. Painting everything red gives a `u`, and
so does painting everything blue; these differ as soon as `S` has an element, and for a set `S` with
one element there are exactly two `u`. -/
theorem spoiled (X Y : Type) [Nonempty X] [Nonempty Y] :
    let P := X × Y × Colour
    let p : P → X := fun t => t.1
    let q : P → Y := fun t => t.2.1
    let someHasNone := ∃ (S : Type) (a : S → X) (b : S → Y), ¬ ∃ u : S → P, p ∘ u = a ∧ q ∘ u = b
    let someHasSeveral := ∃ (S : Type) (a : S → X) (b : S → Y), ∃ u v : S → P,
      u ≠ v ∧ (p ∘ u = a ∧ q ∘ u = b) ∧ (p ∘ v = a ∧ q ∘ v = b)
    (¬ someHasNone ∧ someHasSeveral ∧ ¬ (someHasNone ∧ someHasSeveral) ∧
      ¬ IsMapProduct p q ∧ ¬ IsSetProduct p q) ∧
    (∀ (S : Type) (a : S → X) (b : S → Y),
      let red : S → P := fun s => (a s, b s, Colour.red)
      let blue : S → P := fun s => (a s, b s, Colour.blue)
      (p ∘ red = a ∧ q ∘ red = b) ∧ (p ∘ blue = a ∧ q ∘ blue = b) ∧ (Nonempty S → red ≠ blue)) ∧
    (∀ (a : Unit → X) (b : Unit → Y),
      Nat.card {u : Unit → P // p ∘ u = a ∧ q ∘ u = b} = 2) := by
  intro P p q someHasNone someHasSeveral
  have ne : ∀ (S : Type) (a : S → X) (b : S → Y), Nonempty S →
      (fun s => (a s, b s, Colour.red) : S → P) ≠ fun s => (a s, b s, Colour.blue) := by
    rintro S a b ⟨s⟩ h
    have := congrArg (fun t : P => t.2.2) (congrFun h s)
    exact Colour.noConfusion this
  have h0 : ¬ someHasNone := by
    rintro ⟨S, a, b, h⟩
    exact h ⟨fun s => (a s, b s, Colour.red), rfl, rfl⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h1 : someHasSeveral :=
    ⟨Unit, fun _ => x, fun _ => y, _, _, ne Unit (fun _ => x) (fun _ => y) ⟨()⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  have h3 : ¬ IsMapProduct p q := by
    intro h
    obtain ⟨S, a, b, u, v, huv, hu, hv⟩ := h1
    exact huv ((h S a b).unique hu hv)
  refine ⟨⟨h0, h1, fun h => h0 h.1, h3, fun h => h3 ((isSetProduct_iff_isMapProduct p q).1 h)⟩,
    fun S a b => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ne S a b⟩, fun a b => ?_⟩
  let e : {u : Unit → P // p ∘ u = a ∧ q ∘ u = b} ≃ Bool :=
    { toFun := fun u => match (u.1 ()).2.2 with | .red => true | .blue => false
      invFun := fun c => ⟨fun s => (a s, b s, if c then .red else .blue), rfl, rfl⟩
      left_inv := by
        rintro ⟨u, rfl, rfl⟩
        apply Subtype.ext
        funext s
        rcases h : u () with ⟨x, y, c⟩
        cases c <;> simp [p, q, h]
      right_inv := by intro c; cases c <;> rfl }
  rw [Nat.card_congr e]; simp

/-- Drill `dev.cat.products.comparison.known-by-arrows/count-maps`. If `X`, `Y`, `S` have `2`, `3`, `2`
elements, there are `36` pairs of maps `S → X` and `S → Y`, `36` maps `S → X × Y` and `64` maps
`X × Y → S`. Maps into the product correspond one to one to pairs of maps, by following them with the
projections; but there are only `32` pairs of maps `X → S` and `Y → S`. -/
theorem count_maps (X Y S : Type) (hX : Nat.card X = 2) (hY : Nat.card Y = 3)
    (hS : Nat.card S = 2) :
    (Nat.card ((S → X) × (S → Y)) = 36 ∧ Nat.card (S → X × Y) = 36 ∧
      Nat.card (X × Y → S) = 64) ∧
    (Function.Bijective fun u : S → X × Y => (Prod.fst ∘ u, Prod.snd ∘ u)) ∧
    Nat.card ((X → S) × (Y → S)) = 32 ∧
    (2 ^ 2 * 3 ^ 2 = 36 ∧ 6 ^ 2 = 36 ∧ 2 ^ 6 = 64 ∧ 2 ^ 2 * 2 ^ 3 = 32) := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun u v h => ?_, fun ab => ⟨fun s => (ab.1 s, ab.2 s), rfl⟩⟩, ?_, by norm_num⟩
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hS]
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hS]
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hS]
  · funext s
    exact Prod.ext (congrFun (congrArg Prod.fst h) s) (congrFun (congrArg Prod.snd h) s)
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hS]

/-! ### In other worlds -/

/-- Drill `dev.cat.products.comparison.known-by-arrows/three-orders`. The objects are the positive
whole numbers. The only product of `20` and `30` is `10` when an arrow from `a` to `b` means that `a`
divides `b`, `20` when it means `a ≤ b`, and `60` when it means that `a` is a multiple of `b`. For any
two numbers it is the greatest common divisor, the smaller one, and the least common multiple. -/
theorem three_orders :
    (∀ P : ℕ+, IsOrderProduct (fun a b => a ∣ b) 20 30 P ↔ P = 10) ∧
    (∀ P : ℕ+, IsOrderProduct (fun a b => a ≤ b) 20 30 P ↔ P = 20) ∧
    (∀ P : ℕ+, IsOrderProduct (fun a b => ∃ k, a = k * b) 20 30 P ↔ P = 60) ∧
    (∀ x y P : ℕ+, IsOrderProduct (fun a b => a ∣ b) x y P ↔ P = PNat.gcd x y) ∧
    (∀ x y P : ℕ+, IsOrderProduct (fun a b => a ≤ b) x y P ↔ P = min x y) ∧
    (∀ x y P : ℕ+, IsOrderProduct (fun a b => ∃ k, a = k * b) x y P ↔ P = PNat.lcm x y) := by
  have g : ∀ x y P : ℕ+, IsOrderProduct (fun a b => a ∣ b) x y P ↔ P = PNat.gcd x y := by
    intro x y P
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact PNat.dvd_antisymm (PNat.dvd_gcd h1 h2) (h _ (PNat.gcd_dvd_left x y) (PNat.gcd_dvd_right x y))
    · rintro rfl
      exact ⟨⟨PNat.gcd_dvd_left x y, PNat.gcd_dvd_right x y⟩, fun S => PNat.dvd_gcd⟩
  have m : ∀ x y P : ℕ+, IsOrderProduct (fun a b => a ≤ b) x y P ↔ P = min x y := by
    intro x y P
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact le_antisymm (le_min h1 h2) (h _ (min_le_left x y) (min_le_right x y))
    · rintro rfl
      exact ⟨⟨min_le_left x y, min_le_right x y⟩, fun S => le_min⟩
  have mul : ∀ a b : ℕ+, (∃ k, a = k * b) ↔ b ∣ a := fun a b =>
    ⟨fun ⟨k, h⟩ => ⟨k, by rw [h, mul_comm]⟩, fun ⟨k, h⟩ => ⟨k, by rw [h, mul_comm]⟩⟩
  have l : ∀ x y P : ℕ+, IsOrderProduct (fun a b => ∃ k, a = k * b) x y P ↔ P = PNat.lcm x y := by
    intro x y P
    simp only [IsOrderProduct, mul]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact PNat.dvd_antisymm (h _ (PNat.dvd_lcm_left x y) (PNat.dvd_lcm_right x y)) (PNat.lcm_dvd h1 h2)
    · rintro rfl
      exact ⟨⟨PNat.dvd_lcm_left x y, PNat.dvd_lcm_right x y⟩, fun S => PNat.lcm_dvd⟩
  have e1 : PNat.gcd 20 30 = 10 := PNat.eq (by rw [PNat.gcd_coe]; rfl)
  have e2 : min (20 : ℕ+) 30 = 20 := by decide
  have e3 : PNat.lcm 20 30 = 60 := PNat.eq (by rw [PNat.lcm_coe]; rfl)
  exact ⟨fun P => e1 ▸ g 20 30 P, fun P => by rw [m, e2], fun P => by rw [l, e3], g, m, l⟩

/-- Drill `dev.cat.products.comparison.known-by-arrows/no-product`. Among `2, 3, 12, 18`, ordered by
divisibility, `12` and `18` have no product. `2` and `3` divide both, neither divides the other, and
no other of the four numbers divides both. `6` is not among them; with it there would be a product,
namely `6`. -/
theorem no_product :
    (¬ ∃ P : ({2, 3, 12, 18} : Finset ℕ),
      IsOrderProduct (fun a b : ({2, 3, 12, 18} : Finset ℕ) => a.1 ∣ b.1)
        ⟨12, by decide⟩ ⟨18, by decide⟩ P) ∧
    ((2 ∣ 12 ∧ 2 ∣ 18) ∧ (3 ∣ 12 ∧ 3 ∣ 18) ∧ ¬ 2 ∣ 3 ∧ ¬ 3 ∣ 2) ∧
    (∀ n ∈ ({2, 3, 12, 18} : Finset ℕ), n ∣ 12 ∧ n ∣ 18 → n = 2 ∨ n = 3) ∧
    6 ∉ ({2, 3, 12, 18} : Finset ℕ) ∧
    IsOrderProduct (fun a b : ({2, 3, 6, 12, 18} : Finset ℕ) => a.1 ∣ b.1)
      ⟨12, by decide⟩ ⟨18, by decide⟩ ⟨6, by decide⟩ := by
  unfold IsOrderProduct
  decide

/-! ### As good as the same -/

/-- Drill `dev.cat.products.comparison.known-by-arrows/how-many-matchings`. There are
`720 = 6 · 5 · 4 · 3 · 2 · 1` one to one matchings of the numbers from `0` to `5` with the pairs
`(i, j)`, `i < 2`, `j < 3`. Exactly one makes `i` the remainder by `2` and `j` the remainder by `3`, and
it is `n ↦ (n mod 2, n mod 3)`. -/
theorem how_many_matchings :
    Nat.card (Fin 6 ≃ Fin 2 × Fin 3) = 720 ∧
    Nat.card {e : Fin 6 ≃ Fin 2 × Fin 3 //
      ∀ n, (e n).1.val = n.val % 2 ∧ (e n).2.val = n.val % 3} = 1 ∧
    6 * 5 * 4 * 3 * 2 * 1 = 720 ∧
    ∃ e : Fin 6 ≃ Fin 2 × Fin 3,
      ∀ n, e n = (⟨n.val % 2, by omega⟩, ⟨n.val % 3, by omega⟩) := by
  let r : Fin 6 → Fin 2 × Fin 3 := fun n => (⟨n.val % 2, by omega⟩, ⟨n.val % 3, by omega⟩)
  have hr : Function.Bijective r := by decide
  let e := Equiv.ofBijective r hr
  refine ⟨?_, ?_, by norm_num, e, fun n => rfl⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_equiv e]; rfl
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨e, fun n => ⟨rfl, rfl⟩⟩⟩
    apply Subtype.ext
    ext n
    · rw [(a.2 n).1, (b.2 n).1]
    · rw [(a.2 n).2, (b.2 n).2]

/-- Drill `dev.cat.products.comparison.known-by-arrows/round-trip`. In every category lines 0 and 1
hold. Line 2 fails for sets, with `P` of two elements and `Q` of one: there are maps `f : P → Q` and
`g : Q → P`, but `g ∘ f` is never `1_P`, since there are other maps `P → P` (four in all); and `P` and `Q`
are not isomorphic, nor is there a bijection, so the claim is false. Line 3 follows from line 2: where
every round trip is the identity, so is `f ∘ g`, and `f` is an isomorphism. For two products of `X` and
`Y`, arrows `f` and `g` that keep the projections exist; for any such, `g ∘ f` keeps the projections of
`P`, only one arrow `P → P` does, and `g ∘ f = 1_P`. -/
theorem round_trip :
    -- lines 0 and 1
    (∀ (C : Type u) [Category.{v} C] (P Q : C) (f : P ⟶ Q) (g : Q ⟶ P),
      (∃ h : P ⟶ P, h = f ≫ g) ∧ ∃ h : P ⟶ P, h = 𝟙 P) ∧
    -- line 2 fails, and so does the claim
    (∃ P Q : Type, Nat.card P = 2 ∧ Nat.card Q = 1 ∧
      Nonempty (P ⟶ Q) ∧ Nonempty (Q ⟶ P) ∧
      (∀ (f : P ⟶ Q) (g : Q ⟶ P), f ≫ g ≠ 𝟙 P) ∧
      Nat.card (P ⟶ P) = 4 ∧
      ¬ Nonempty (P ≅ Q) ∧ ¬ ∃ f : P → Q, Function.Bijective f) ∧
    -- line 3 follows from line 2
    (∀ (C : Type u) [Category.{v} C],
      (∀ (P Q : C) (f : P ⟶ Q) (g : Q ⟶ P), f ≫ g = 𝟙 P) →
        ∀ (P Q : C) (f : P ⟶ Q) (g : Q ⟶ P), g ≫ f = 𝟙 Q ∧ IsIso f) ∧
    -- for products line 2 is right
    (∀ (C : Type u) [Category.{v} C] (X Y P Q : C) (p : P ⟶ X) (q : P ⟶ Y)
      (p' : Q ⟶ X) (q' : Q ⟶ Y), IsProduct p q → IsProduct p' q' →
      (∃ (f : P ⟶ Q) (g : Q ⟶ P), (f ≫ p' = p ∧ f ≫ q' = q) ∧ (g ≫ p = p' ∧ g ≫ q = q')) ∧
      (∃! h : P ⟶ P, h ≫ p = p ∧ h ≫ q = q) ∧
      ∀ (f : P ⟶ Q) (g : Q ⟶ P), (f ≫ p' = p ∧ f ≫ q' = q) → (g ≫ p = p' ∧ g ≫ q = q') →
        ((f ≫ g) ≫ p = p ∧ (f ≫ g) ≫ q = q) ∧ f ≫ g = 𝟙 P) := by
  have nobij : ¬ ∃ f : Bool → Unit, Function.Bijective f := by
    rintro ⟨f, hf⟩
    exact Bool.noConfusion (hf.1 (Subsingleton.elim (f true) (f false)))
  refine ⟨fun C _ P Q f g => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨Bool, Unit, by simp, by simp, ⟨↾fun _ => ()⟩, ⟨↾fun _ => true⟩, fun f g h => ?_, ?_, ?_,
      nobij⟩
    · have h1 := ConcreteCategory.congr_hom h true
      have h2 := ConcreteCategory.congr_hom h false
      have : f true = f false := Subsingleton.elim (α := Unit) _ _
      simp only [types_comp_apply, types_id_apply] at h1 h2
      rw [this, h2] at h1
      exact Bool.noConfusion h1
    · let e : (Bool ⟶ Bool) ≃ (Bool → Bool) :=
        { toFun := fun f => f, invFun := fun f => ↾f, left_inv := fun _ => rfl,
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]; simp
    · rintro ⟨i⟩
      exact nobij ⟨_, i.toEquiv.bijective⟩
  · intro C _ h P Q f g
    exact ⟨h Q P g f, ⟨g, h P Q f g, h Q P g f⟩⟩
  · intro C _ X Y P Q p q p' q' hP hQ
    have one := hP P p q
    refine ⟨?_, one, fun f g hf hg => ?_⟩
    · obtain ⟨f, hf, -⟩ := hQ P p q
      obtain ⟨g, hg, -⟩ := hP Q p' q'
      exact ⟨f, g, hf, hg⟩
    · have k : (f ≫ g) ≫ p = p ∧ (f ≫ g) ≫ q = q := by
        rw [Category.assoc, Category.assoc, hg.1, hg.2]; exact hf
      exact ⟨k, one.unique k ⟨Category.id_comp p, Category.id_comp q⟩⟩

/-! ### What was forgotten? -/

/-- Drill `dev.cat.products.comparison.known-by-arrows/onto`. Not for every product of two sets is
every element of `X` a value of `p`. If `Y` is empty then so is `P`, and `p` has no values; this happens
with `X` a set with one element. If `Y` has an element `y`, each `x` is a value of `p`, at the one element
that answers `x` and `y`. -/
theorem onto :
    (¬ ∀ (X Y P : Type) (p : P → X) (q : P → Y), IsSetProduct p q → ∀ x, ∃ t, p t = x) ∧
    (∃ (Y P : Type) (p : P → Unit) (q : P → Y), IsEmpty Y ∧ IsSetProduct p q ∧ ¬ ∃ t, p t = ()) ∧
    (∀ (X Y P : Type) (p : P → X) (q : P → Y), IsSetProduct p q → IsEmpty Y →
      IsEmpty P ∧ ∀ x, ¬ ∃ t, p t = x) ∧
    (∀ (X Y P : Type) (p : P → X) (q : P → Y), IsSetProduct p q →
      ∀ (y : Y) (x : X), ∃! t, p t = x ∧ q t = y) ∧
    (∀ (X Y P : Type) (p : P → X) (q : P → Y), IsSetProduct p q → Nonempty Y →
      ∀ x, ∃ t, p t = x) := by
  have ex : IsSetProduct (fun _ => () : Empty → Unit) (id : Empty → Empty) := fun _ y => y.elim
  refine ⟨fun h => ?_, ⟨Empty, Empty, _, _, inferInstance, ex, fun ⟨t, _⟩ => t.elim⟩,
    fun X Y P p q _ hY => ?_, fun X Y P p q h y x => h x y, fun X Y P p q h ⟨y⟩ x => ?_⟩
  · obtain ⟨t, _⟩ := h _ _ _ _ _ ex ()
    exact t.elim
  · exact ⟨⟨fun t => hY.false (q t)⟩, fun x ⟨t, _⟩ => hY.false (q t)⟩
  · obtain ⟨t, ht, -⟩ := h x y
    exact ⟨t, ht.1⟩

/-- Drill `dev.cat.products.comparison.known-by-arrows/cancel`. Lines 0 and 1 hold for all finite sets.
Line 2 fails when `Z` is empty, with `X` of one element and `Y` of two: there is a bijection between
`X × Z` and `Y × Z` and `xz = yz`, but `x ≠ y`, and there is no bijection between `X` and `Y`, so the claim is
false. Line 3 holds for all finite sets, so the claim would follow from line 2. If `z = 0`, then
`xz = yz` for all `x` and `y`, and an empty `Z` makes `X × Z` and `Y × Z` match for all `X` and `Y`. If `z > 0`,
line 2 is right. -/
theorem cancel :
    -- line 0
    (∀ (X Z : Type) [Finite X] [Finite Z], Nat.card (X × Z) = Nat.card X * Nat.card Z) ∧
    -- line 1
    (∀ (X Y Z : Type) [Finite X] [Finite Y] [Finite Z], Nonempty (X × Z ≃ Y × Z) →
      Nat.card X * Nat.card Z = Nat.card Y * Nat.card Z) ∧
    -- line 2 fails, and so does the claim
    (∃ X Y Z : Type, Finite X ∧ Finite Y ∧ Finite Z ∧
      Nat.card X = 1 ∧ Nat.card Y = 2 ∧ Nat.card Z = 0 ∧
      Nonempty (X × Z ≃ Y × Z) ∧ Nat.card X * Nat.card Z = Nat.card Y * Nat.card Z ∧
      Nat.card X ≠ Nat.card Y ∧ ¬ Nonempty (X ≃ Y)) ∧
    -- line 3
    (∀ (X Y : Type) [Finite X] [Finite Y], Nat.card X = Nat.card Y → Nonempty (X ≃ Y)) ∧
    -- the explanation
    (∀ x y z : ℕ, z = 0 → x * z = y * z) ∧
    (∀ X Y Z : Type, IsEmpty Z → Nonempty (X × Z ≃ Y × Z)) ∧
    (∀ x y z : ℕ, 0 < z → x * z = y * z → x = y) := by
  have l1 : ∀ (X Y Z : Type) [Finite X] [Finite Y] [Finite Z], Nonempty (X × Z ≃ Y × Z) →
      Nat.card X * Nat.card Z = Nat.card Y * Nat.card Z := by
    rintro X Y Z _ _ _ ⟨e⟩
    rw [← Nat.card_prod, ← Nat.card_prod, Nat.card_congr e]
  have em : ∀ X Y Z : Type, IsEmpty Z → Nonempty (X × Z ≃ Y × Z) := fun X Y Z _ =>
    ⟨Equiv.equivOfIsEmpty _ _⟩
  refine ⟨fun X Z _ _ => Nat.card_prod X Z, l1, ?_,
    fun X Y _ _ h => ⟨(Finite.equivFinOfCardEq h).trans (Finite.equivFin Y).symm⟩, ?_, em,
    fun x y z hz h => Nat.eq_of_mul_eq_mul_right hz h⟩
  · refine ⟨Unit, Bool, Empty, inferInstance, inferInstance, inferInstance, by simp, by simp, by simp,
      em _ _ _ inferInstance, by simp, by simp, ?_⟩
    rintro ⟨e⟩
    have := Nat.card_congr e
    simp at this
  · rintro x y z rfl; simp

end Arche.Drills.Items.ProductByArrows
