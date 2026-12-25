import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Category.PartOrd
import Mathlib.Tactic

set_option autoImplicit false

open CategoryTheory

namespace Arche.Drills.Claims.NaturalRules

/-!
Certificates for the claims of `library/pages/cat.bidual.transformation.mathematics.yaml`.

Functors are Mathlib's. The condition of the page's definition is `IsNatural`. In Mathlib `f ≫ g` is
first `f`, then `g`. "All sets" are all types of one universe.
-/

universe u v w

/-- The page's definition: a family of arrows `α_X : F(X) → G(X)` is a natural transformation if
`G(f) ∘ α_X = α_Y ∘ F(f)` for every arrow `f : X → Y`. -/
def IsNatural {C : Type*} {D : Type*} [Category C] [Category D] (F G : C ⥤ D)
    (α : ∀ X, F.obj X ⟶ G.obj X) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), α X ≫ G.map f = F.map f ≫ α Y

/-- The same for functors to sets, where the family consists of maps. -/
def IsNaturalRule {C : Type*} [Category C] (F G : C ⥤ Type w) (α : ∀ X, F.obj X → G.obj X) : Prop :=
  IsNatural F G fun X => ↾(α X)

/-- For functors to sets the square can be read element by element. -/
theorem isNaturalRule_iff {C : Type*} [Category C] (F G : C ⥤ Type w)
    (α : ∀ X, F.obj X → G.obj X) :
    IsNaturalRule F G α ↔ ∀ (X Y : C) (f : X ⟶ Y) (x : F.obj X),
      G.map f (α X x) = α Y (F.map f x) := by
  constructor
  · intro h X Y f x
    exact ConcreteCategory.congr_hom (h f) x
  · intro h X Y f
    ext x
    exact h X Y f x

/-! ### Lists -/

/-- The functor `L`: a set `X` goes to the set of all finite lists of elements of `X`, and a map `f`
to the map that applies `f` to each item. -/
abbrev lists : Type u ⥤ Type u where
  obj X := List X
  map f := ↾(List.map f)
  map_id X := by ext l : 3; exact List.map_id l
  map_comp f g := by ext l : 3; exact (@List.map_map _ _ _ g f l).symm

/-- A rule from lists to lists is natural when the items may be replaced, by any map, before or after
the rule. -/
theorem lists_iff (α : ∀ X : Type u, List X → List X) :
    IsNaturalRule lists lists α ↔
      ∀ (X Y : Type u) (f : X → Y) (l : List X), (α X l).map f = α Y (l.map f) := by
  rw [isNaturalRule_iff]
  exact ⟨fun h X Y f => h X Y (↾f), fun h X Y f => h X Y f⟩

open Classical in
/-- Strike out repetitions: of equal items only the first stays. -/
noncomputable def strike (X : Type u) (l : List X) : List X := l.eraseDups

theorem strike_nil (X : Type u) : strike X [] = [] := by simp [strike]

open Classical in
theorem strike_cons {X : Type u} (a : X) (l : List X) :
    strike X (a :: l) = a :: strike X (l.filter fun b => decide (b ≠ a)) := by
  simp only [strike, List.eraseDups_cons]
  congr 3

theorem strike_two {X : Type u} {a b : X} (h : a ≠ b) : strike X [a, b] = [a, b] := by
  simp [strike_cons, strike_nil, h.symm]

theorem strike_same {X : Type u} (a : X) : strike X [a, a] = [a] := by
  simp [strike_cons, strike_nil]

/-- A one-to-one map may be applied before or after the repetitions are struck out. -/
theorem strike_map {X Y : Type u} (f : X → Y) (hf : Function.Injective f) (l : List X) :
    (strike X l).map f = strike Y (l.map f) := by
  classical
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [strike_nil]
    | cons a l =>
      rw [List.map_cons, strike_cons, strike_cons, List.map_cons,
        ih _ (by
          have := List.length_filter_le (fun b => decide (b ≠ a)) l
          simp only [List.length_cons] at h
          omega) _ rfl, List.filter_map]
      congr 4
      funext b
      simp [hf.eq_iff]

/-- The words of the shopping list, from English to Italian. -/
def italian (w : String) : String :=
  if w = "milk" then "latte" else if w = "bread" then "pane" else if w = "apples" then "mele"
  else if w = "sofa" then "divano" else if w = "couch" then "divano" else w

/-- `s` is the list `l`, sorted by the alphabet. -/
def IsSorted (l s : List String) : Prop := s.Perm l ∧ s.Pairwise (· ≤ ·)

/-- The claim `shopping`. -/
theorem shopping :
    -- turning round
    (∀ (X Y : Type u) (f : X → Y) (l : List X), l.reverse.map f = (l.map f).reverse) ∧
    (["milk", "bread", "apples"].reverse = ["apples", "bread", "milk"] ∧
      ["apples", "bread", "milk"].map italian = ["mele", "pane", "latte"] ∧
      (["milk", "bread", "apples"].map italian).reverse = ["mele", "pane", "latte"]) ∧
    -- sorting
    ((∀ s, IsSorted ["milk", "bread", "apples"] s ↔ s = ["apples", "bread", "milk"]) ∧
      (∀ s, IsSorted (["milk", "bread", "apples"].map italian) s ↔ s = ["latte", "mele", "pane"]) ∧
      ["apples", "bread", "milk"].map italian ≠ ["latte", "mele", "pane"]) ∧
    -- striking out repetitions
    (∀ (X Y : Type u) (f : X → Y) (x y : X), x ≠ y → f x = f y →
      strike X [x, y] = [x, y] ∧ strike Y ([x, y].map f) = [f x] ∧
        (strike X [x, y]).map f ≠ strike Y ([x, y].map f)) ∧
    (strike String ["sofa", "couch"] = ["sofa", "couch"] ∧
      ["sofa", "couch"].map italian = ["divano", "divano"] ∧
      strike String ["divano", "divano"] = ["divano"]) ∧
    ∀ (X Y : Type u) (f : X → Y), Function.Injective f →
      ∀ l : List X, (strike X l).map f = strike Y (l.map f) := by
  have uniq : ∀ l t : List String, IsSorted l t → ∀ s, IsSorted l s ↔ s = t := by
    intro l t ht s
    constructor
    · intro hs
      exact (hs.1.trans ht.1.symm).eq_of_pairwise (fun a b _ _ h k => Std.le_antisymm h k) hs.2 ht.2
    · rintro rfl
      exact ht
  refine ⟨fun X Y f l => List.map_reverse, by decide, ⟨uniq _ _ ⟨by decide, by decide⟩,
    uniq _ _ ⟨by decide, by decide⟩, by decide⟩, ?_,
    ⟨strike_two (by decide), by decide, strike_same _⟩, fun X Y f hf l => strike_map f hf l⟩
  intro X Y f x y hxy hf
  have h : strike Y ([x, y].map f) = [f x] := by simp [← hf, strike_same]
  refine ⟨strike_two hxy, h, ?_⟩
  rw [h, strike_two hxy]
  simp

/-! ### The table -/

/-- The functor that sends every set to the set of numbers `0, 1, 2, …` and every map to the
identity. (`ULift` only moves `ℕ` to the universe of the sets.) -/
abbrev numbers : Type u ⥤ Type u := (Functor.const (Type u)).obj (ULift ℕ)

/-- The `n × n` matrices over a commutative ring; a ring map is applied to each entry. -/
abbrev matrices (n : ℕ) : CommRingCat.{u} ⥤ Type u where
  obj R := Matrix (Fin n) (Fin n) R
  map f := ↾fun M => M.map f
  map_id R := by ext M; rfl
  map_comp f g := by ext M; rfl

/-- The second dual `V ↦ V**`; a linear map `f` goes to `f**`. -/
def secondDual (K : Type u) [Field K] : ModuleCat.{max u v} K ⥤ ModuleCat.{max u v} K where
  obj V := ModuleCat.of K (Module.Dual K (Module.Dual K V))
  map f := ModuleCat.ofHom f.hom.dualMap.dualMap
  map_id V := by ext; rfl
  map_comp f g := by ext; rfl

/-- The pairs of comparable elements of an ordered set; the arrows are the maps with `f(x) ≤ f(y)`
whenever `x ≤ y`. -/
abbrev comparable : PartOrd.{u} ⥤ Type u where
  obj P := {p : P × P // p.1 ≤ p.2 ∨ p.2 ≤ p.1}
  map f := ↾fun p => ⟨(f p.1.1, f p.1.2), p.2.imp (fun h => f.hom.monotone h)
    fun h => f.hom.monotone h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

open Classical in
/-- The larger of two comparable elements. -/
noncomputable def larger (P : PartOrd.{u}) (p : comparable.obj P) : P :=
  if p.1.1 ≤ p.1.2 then p.1.2 else p.1.1

theorem larger_spec (P : PartOrd.{u}) (p : comparable.obj P) (z : P) :
    larger P p = z ↔ (z = p.1.1 ∨ z = p.1.2) ∧ p.1.1 ≤ z ∧ p.1.2 ≤ z := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  change x ≤ y ∨ y ≤ x at h
  unfold larger
  dsimp only
  split_ifs with hxy
  · constructor
    · rintro rfl
      exact ⟨Or.inr rfl, hxy, le_rfl⟩
    · rintro ⟨rfl | rfl, h1, h2⟩
      · exact le_antisymm h2 hxy
      · rfl
  · have hyx := h.resolve_left hxy
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl, le_rfl, hyx⟩
    · rintro ⟨rfl | rfl, h1, h2⟩
      · rfl
      · exact absurd h1 hxy

/-- The claim `table`, one part for each row. -/
theorem table :
    -- turn a list round
    IsNaturalRule lists.{u} lists (fun _ l => List.reverse l) ∧
    -- count the items of a list
    (IsNaturalRule lists.{u} numbers (fun _ l => ULift.up (List.length l)) ∧
      ∀ (X Y : Type u) (f : X → Y) (l : List X), (l.map f).length = l.length) ∧
    -- `x ↦ x ^ 2` in groups
    (IsNaturalRule (forget GrpCat.{u}) (forget GrpCat) (fun G (x : G) => x ^ 2) ∧
      ∀ (G H : Type u) [Group G] [Group H] (f : G →* H) (x : G), f (x ^ 2) = f x ^ 2) ∧
    -- the determinant
    (∀ n : ℕ, IsNaturalRule (matrices.{u} n) (forget CommRingCat)
        (fun _ M => Matrix.det M) ∧
      ∀ M : Matrix (Fin n) (Fin n) ℤ,
        ((M.det : ℤ) : ZMod 5) = (M.map fun a => (a : ZMod 5)).det) ∧
    -- evaluation, from `V` to its second dual
    (∀ (K : Type u) [Field K],
      IsNatural (𝟭 (ModuleCat.{max u v} K)) (secondDual.{u, v} K)
        (fun V => ModuleCat.ofHom (Module.Dual.eval K V)) ∧
      ∀ (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] (f : V →ₗ[K] W),
        (∀ (v : V) (φ : Module.Dual K V), Module.Dual.eval K V v φ = φ v) ∧
        ∀ v : V, f.dualMap.dualMap (Module.Dual.eval K V v) = Module.Dual.eval K W (f v)) ∧
    -- the larger of two comparable elements
    (IsNaturalRule comparable.{u} (forget PartOrd) larger ∧
      ∀ (P : PartOrd.{u}) (p : comparable.obj P) (z : P),
        larger P p = z ↔ (z = p.1.1 ∨ z = p.1.2) ∧ p.1.1 ≤ z ∧ p.1.2 ≤ z) := by
  refine ⟨?_, ⟨?_, fun X Y f l => List.length_map f⟩, ⟨?_, fun G H _ _ f x => map_pow f x 2⟩,
    fun n => ⟨?_, fun M => ?_⟩, fun K _ => ⟨?_, fun V W _ _ _ _ f => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩,
    ?_, larger_spec⟩
  · exact (lists_iff _).2 fun X Y f l => List.map_reverse
  · rw [isNaturalRule_iff]
    intro X Y f l
    exact congrArg ULift.up (List.length_map (as := l) f).symm
  · rw [isNaturalRule_iff]
    intro G H f x
    exact map_pow f.hom x 2
  · rw [isNaturalRule_iff]
    intro R S f M
    exact RingHom.map_det f.hom M
  · exact RingHom.map_det (Int.castRingHom (ZMod 5)) M
  · intro V W f
    ext
    rfl
  · rw [isNaturalRule_iff]
    intro P Q f p
    symm
    rw [larger_spec]
    obtain ⟨h, h1, h2⟩ := (larger_spec P p _).1 rfl
    exact ⟨h.imp (congrArg f) (congrArg f), f.hom.monotone h1, f.hom.monotone h2⟩

/-! ### Rules for lists of a fixed length -/

/-- The lists of `n` elements of a set `X`, as maps from the `n` places to `X`; a map `f` is applied
to each item. -/
abbrev tuples (n : ℕ) : Type u ⥤ Type u where
  obj X := Fin n → X
  map f := ↾fun x i => f (x i)
  map_id X := by ext x; rfl
  map_comp f g := by ext x; rfl

theorem tuples_iff {n m : ℕ} (α : ∀ X : Type u, (Fin n → X) → (Fin m → X)) :
    IsNaturalRule (tuples n) (tuples m) α ↔
      ∀ (X Y : Type u) (f : X → Y) (x : Fin n → X), (fun j => f (α X x j)) = α Y fun i => f (x i) := by
  rw [isNaturalRule_iff]
  exact ⟨fun h X Y f => h X Y (↾f), fun h X Y f => h X Y f⟩

/-- The natural rules that make a list of `m` elements from each list of `n` elements. -/
abbrev PlaceRule (n m : ℕ) : Type (u + 1) :=
  {α : ∀ X : Type u, (Fin n → X) → (Fin m → X) // IsNaturalRule (tuples n) (tuples m) α}

/-- A map `σ` of the places gives the rule `(x_1, …, x_n) ↦ (x_σ(1), …, x_σ(m))`, and each natural
rule comes from exactly one `σ`. -/
def placesEquiv (n m : ℕ) : (Fin m → Fin n) ≃ PlaceRule.{u} n m where
  toFun σ := ⟨fun _ x j => x (σ j), (tuples_iff _).2 fun _ _ _ _ => rfl⟩
  invFun α j := (α.1 (ULift (Fin n)) ULift.up j).down
  left_inv _ := rfl
  right_inv α := Subtype.ext <| by
    funext X x
    exact (tuples_iff _).1 α.2 _ _ (fun i : ULift (Fin n) => x i.down) ULift.up

/-- The claim `places`. -/
theorem places (n m : ℕ) :
    (∀ α : ∀ X : Type u, (Fin n → X) → (Fin m → X), IsNaturalRule (tuples n) (tuples m) α ↔
      ∃! σ : Fin m → Fin n, ∀ (X : Type u) (x : Fin n → X) (j : Fin m), α X x j = x (σ j)) ∧
    Nat.card (PlaceRule.{u} n m) = n ^ m := by
  refine ⟨fun α => ⟨fun h => ?_, ?_⟩, ?_⟩
  · refine ⟨(placesEquiv n m).symm ⟨α, h⟩, fun X x j => ?_, fun σ hσ => ?_⟩
    · have := congrArg Subtype.val ((placesEquiv n m).apply_symm_apply ⟨α, h⟩)
      exact (congrFun (congrFun (congrFun this X) x) j).symm
    · rw [Equiv.eq_symm_apply]
      exact Subtype.ext (funext fun X => funext fun x => funext fun j => (hσ X x j).symm)
  · rintro ⟨σ, hσ, -⟩
    rw [tuples_iff]
    intro X Y f x
    funext j
    rw [hσ, hσ]
  · rw [← Nat.card_congr (placesEquiv n m)]
    simp

/-- The claim `composite`. The second part is the remark on lists: first `σ`, then `τ` is the rule of
the composite `σ ∘ τ`. -/
theorem composite :
    (∀ {C : Type*} {D : Type*} [Category C] [Category D] (F G H : C ⥤ D)
      (α : ∀ X, F.obj X ⟶ G.obj X) (β : ∀ X, G.obj X ⟶ H.obj X),
      IsNatural F G α → IsNatural G H β → IsNatural F H fun X => α X ≫ β X) ∧
    ∀ (n m k : ℕ) (σ : Fin m → Fin n) (τ : Fin k → Fin m) (X : Type u) (x : Fin n → X),
      (placesEquiv m k τ).1 X ((placesEquiv n m σ).1 X x) = (placesEquiv n k (σ ∘ τ)).1 X x := by
  refine ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩
  intro C D _ _ F G H α β hα hβ X Y f
  rw [Category.assoc, hβ f, ← Category.assoc, hα f, Category.assoc]

/-! ### Choices -/

open Classical in
/-- If `X` has an even number of elements, turn the list round; otherwise leave it. -/
noncomputable def evenRule (X : Type u) (l : List X) : List X :=
  if Finite X ∧ Even (Nat.card X) then l.reverse else l

/-- The claim `no-choice`. The last part is the remark that after the first step the choice can still
be seen: two bases of `ℚ` whose matchings with the dual space differ. -/
theorem no_choice :
    (evenRule (Fin 2) [0, 1] = [1, 0] ∧ evenRule (Fin 3) [0, 1] = [0, 1] ∧
      (evenRule (Fin 2) [0, 1]).map (Fin.castLE (show 2 ≤ 3 by omega))
        ≠ evenRule (Fin 3) ([0, 1].map (Fin.castLE (show 2 ≤ 3 by omega)))) ∧
    ¬ IsNaturalRule lists.{u} lists evenRule ∧
    (∀ (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite ι] [DecidableEq ι]
      (B : Module.Basis ι K V),
      (∀ i j, B.dualBasis i (B j) = if j = i then 1 else 0) ∧
      (∀ i, B.dualBasis.dualBasis i = Module.Dual.eval K V (B i)) ∧
      B.constr K B.dualBasis.dualBasis = Module.Dual.eval K V) ∧
    ∃ B B' : Module.Basis (Fin 1) ℚ ℚ, B.constr ℚ B.dualBasis ≠ B'.constr ℚ B'.dualBasis := by
  have h2 : evenRule (Fin 2) [0, 1] = [1, 0] := by
    rw [evenRule, ite_eq_left ⟨inferInstance, by simp⟩]
    rfl
  have h3 : evenRule (Fin 3) [0, 1] = [0, 1] := by
    rw [evenRule, ite_eq_right]
    rintro ⟨-, h⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact absurd h (by decide)
  refine ⟨⟨h2, h3, ?_⟩, ?_, ?_, ?_⟩
  · rw [h2, show [(0 : Fin 2), 1].map (Fin.castLE (show 2 ≤ 3 by omega)) = [0, 1] from rfl, h3]
    decide
  · rw [lists_iff]
    intro h
    have := h (ULift (Fin 2)) (ULift (Fin 3)) (fun i => ⟨Fin.castLE (show 2 ≤ 3 by omega) i.down⟩) [⟨0⟩, ⟨1⟩]
    unfold evenRule at this
    rw [ite_eq_left ⟨inferInstance, by simp⟩, ite_eq_right] at this
    · have := congrArg (List.map ULift.down) this
      revert this
      simp
    · rintro ⟨-, h⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] at h
      exact absurd h (by decide)
  · intro K V ι _ _ _ _ _ B
    refine ⟨fun i j => B.dualBasis_apply_self i j, fun i => ?_, B.ext fun i => ?_⟩
    · refine B.dualBasis.ext fun j => ?_
      rw [Module.Basis.dualBasis_apply_self, Module.Dual.eval_apply,
        Module.Basis.dualBasis_apply_self]
      simp only [eq_comm]
    · rw [Module.Basis.constr_basis]
      refine B.dualBasis.ext fun j => ?_
      rw [Module.Basis.dualBasis_apply_self, Module.Dual.eval_apply,
        Module.Basis.dualBasis_apply_self]
      simp only [eq_comm]
  · let B : Module.Basis (Fin 1) ℚ ℚ := Module.Basis.singleton (Fin 1) ℚ
    let B' := B.isUnitSMul (w := fun _ => (2 : ℚ)) fun _ => IsUnit.mk0 _ two_ne_zero
    refine ⟨B, B', fun h => ?_⟩
    have h1 : B'.constr ℚ B'.dualBasis (B' 0) (B' 0) = 1 := by
      rw [Module.Basis.constr_basis, Module.Basis.dualBasis_apply_self]
      simp
    have h2 : B.constr ℚ B.dualBasis (B' 0) (B' 0) = 4 := by
      rw [show B' 0 = (2 : ℚ) • B 0 from Module.Basis.isUnitSMul_apply _ 0, map_smul, map_smul,
        LinearMap.smul_apply, Module.Basis.constr_basis, Module.Basis.dualBasis_apply_self]
      norm_num
    rw [h, h1] at h2
    norm_num at h2

/-! ### Orders and permutations -/

/-- The orders of `X`: all elements in a row, each of them once. -/
def Orders (X : Type u) : Type u := {l : List X // l.Nodup ∧ ∀ x, x ∈ l}

/-- A bijection `f` renames the elements of an order: `x_1, …, x_n` becomes `f(x_1), …, f(x_n)`. -/
def renameOrder {X Y : Type u} (f : X ≃ Y) (l : Orders X) : Orders Y :=
  ⟨l.1.map f, l.2.1.map f.injective, fun y =>
    List.mem_map.2 ⟨f.symm y, l.2.2 _, f.apply_symm_apply y⟩⟩

/-- A bijection `f` renames the elements in a permutation `s`: where `s` sends `x` to `y`, the new one
sends `f(x)` to `f(y)`. So it is `f ∘ s ∘ f⁻¹`. -/
def renamePerm {X Y : Type u} (f : X ≃ Y) (s : Equiv.Perm X) : Equiv.Perm Y :=
  (f.symm.trans s).trans f

/-- For a chosen order `x_1, …, x_n` of `X`, the permutations `s` match the orders
`s(x_1), …, s(x_n)`. -/
theorem matching_bijective {X : Type u} (o : Orders X) :
    Function.Bijective fun s : Equiv.Perm X => renameOrder s o := by
  classical
  constructor
  · intro s t h
    have h' : o.1.map s = o.1.map t := congrArg Subtype.val h
    exact Equiv.ext fun x => List.map_inj_left.1 h' x (o.2.2 x)
  · intro l
    have hlen : o.1.length = l.1.length :=
      ((List.perm_ext_iff_of_nodup o.2.1 l.2.1).2 fun x => by simp [o.2.2, l.2.2]).length_eq
    let a := List.Nodup.getEquivOfForallMemList o.1 o.2.1 o.2.2
    let b := List.Nodup.getEquivOfForallMemList l.1 l.2.1 l.2.2
    refine ⟨(a.symm.trans (finCongr hlen)).trans b, Subtype.ext ?_⟩
    refine List.ext_getElem (by simp [renameOrder, hlen]) fun i h1 h2 => ?_
    have hi : i < o.1.length := by simpa [renameOrder] using h1
    have ha : a.symm (o.1[i]) = ⟨i, hi⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp only [renameOrder, List.getElem_map, Equiv.trans_apply, ha]
    rfl

theorem exists_order (X : Type u) [Finite X] : Nonempty (Orders X) := by
  have := Fintype.ofFinite X
  exact ⟨⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩⟩

theorem card_perm (X : Type u) [Finite X] : Nat.card (Equiv.Perm X) = (Nat.card X).factorial := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]

theorem card_orders (X : Type u) [Finite X] : Nat.card (Orders X) = (Nat.card X).factorial := by
  obtain ⟨o⟩ := exists_order X
  rw [← card_perm, Nat.card_congr (Equiv.ofBijective _ (matching_bijective o))]

/-- No order of a set is left as it is by a bijection that moves something. -/
theorem renameOrder_ne {X : Type u} (f : Equiv.Perm X) (hf : f ≠ 1) (l : Orders X) :
    renameOrder f l ≠ l := by
  intro h
  have h' : l.1.map f = l.1 := congrArg Subtype.val h
  rw [← List.map_id l.1, List.map_map] at h'
  exact hf (Equiv.ext fun x => List.map_inj_left.1 h' x (l.2.2 x))

/-- The claim `orders`. The naturality condition is written out for the category of finite sets and
bijections: for every bijection `f`, renaming by `f` and `α` can be exchanged. -/
theorem orders :
    (∀ (X : Type u) [Finite X], Nat.card (Orders X) = (Nat.card X).factorial ∧
      Nat.card (Equiv.Perm X) = (Nat.card X).factorial) ∧
    (∀ (X : Type u) (l l' : Orders X), ∃ f : X ≃ X, renameOrder f l = l') ∧
    (∀ (X : Type u) (s : Equiv.Perm X), s ≠ 1 → ¬ ∃ f : X ≃ X, renamePerm f 1 = s) ∧
    -- the figure: the exchange of the two elements
    ((∀ s : Equiv.Perm (Fin 2), renamePerm (Equiv.swap 0 1) s = s) ∧
      ∀ l : Orders (Fin 2), renameOrder (Equiv.swap 0 1) l ≠ l) ∧
    ¬ ∃ α : ∀ (X : Type u) [Finite X], Equiv.Perm X → Orders X,
      ∀ (X Y : Type u) [Finite X] [Finite Y] (f : X ≃ Y) (s : Equiv.Perm X),
        renameOrder f (α X s) = α Y (renamePerm f s) := by
  refine ⟨fun X _ => ⟨card_orders X, card_perm X⟩, fun X l l' => (matching_bijective l).2 l', ?_,
    ⟨by unfold renamePerm; decide, renameOrder_ne _ (by decide)⟩, ?_⟩
  · rintro X s hs ⟨f, rfl⟩
    exact hs (Equiv.ext fun x => by simp [renamePerm])
  · rintro ⟨α, h⟩
    let f : Equiv.Perm (ULift.{u} (Fin 2)) := Equiv.swap ⟨0⟩ ⟨1⟩
    have hf : f ≠ 1 := fun e => by
      have := congrArg ULift.down (Equiv.congr_fun e ⟨0⟩)
      simp [f] at this
    refine renameOrder_ne f hf (α _ 1) ?_
    rw [h]
    congr 1
    exact Equiv.ext fun x => by simp [renamePerm]

/-- The claim `choose-one`. -/
theorem choose_one :
    ¬ ∃ c : ∀ X : Type u, Nonempty X → X,
      ∀ (X Y : Type u) (hX : Nonempty X) (hY : Nonempty Y) (f : X → Y), f (c X hX) = c Y hY := by
  rintro ⟨c, h⟩
  have := h (ULift Bool) (ULift Bool) ⟨⟨true⟩⟩ ⟨⟨true⟩⟩ fun b => ⟨!b.down⟩
  have := congrArg ULift.down this
  simp at this

end Arche.Drills.Claims.NaturalRules
