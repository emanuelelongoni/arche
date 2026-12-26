import Mathlib.Order.Sublattice
import Mathlib.Order.Hom.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! # Order isomorphisms, preorders, finite products of sets, and the pentagon

Five proofs of the order cluster: order embeddings are injective and isomorphisms invert, a preorder
becomes a partial order on its classes (two proofs), the elements of a finite product are counted, and
a lattice is modular exactly when it has no pentagon. -/

namespace Arche.Lessons.GroupProofs.Order.MapsQuotientsAndPentagon

/-! ## Order isomorphisms -/

section OrderIsomorphisms

universe u v w

/-- `f` preserves and reflects the order. -/
def IsEmb {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] (f : P → Q) : Prop :=
  ∀ x y, x ≤ y ↔ f x ≤ f y

/-- An order isomorphism: a bijection that preserves and reflects the order. -/
def IsIso {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] (f : P → Q) : Prop :=
  Function.Bijective f ∧ ∀ x y, x ≤ y ↔ f x ≤ f y

variable {P : Type u} {Q : Type v} {R : Type w} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- Antisymmetry turns `f x = f y` into `x = y`. -/
theorem IsEmb.injective {f : P → Q} (hf : IsEmb f) : Function.Injective f := fun x y h =>
  le_antisymm ((hf x y).mpr h.le) ((hf y x).mpr h.ge)

theorem iso_of_monotone_inverse {f : P → Q} (hf : Monotone f) {g : Q → P} (hg : Monotone g)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : IsIso f := by
  refine ⟨⟨Function.LeftInverse.injective gf, Function.RightInverse.surjective fg⟩,
    fun x y => ⟨fun h => hf h, fun h => ?_⟩⟩
  have := hg h
  rwa [gf, gf] at this

theorem monotone_inverse_of_iso {f : P → Q} (hf : IsIso f) {g : Q → P}
    (fg : ∀ y, f (g y) = y) : Monotone g := by
  intro a b h
  rw [hf.2, fg, fg]
  exact h

theorem iso_inverse {f : P → Q} (hf : IsIso f) {g : Q → P}
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : IsIso g :=
  iso_of_monotone_inverse (monotone_inverse_of_iso hf fg) (fun x y h => (hf.2 x y).mp h) fg gf

theorem iso_comp {f : P → Q} {h : Q → R} (hf : IsIso f) (hh : IsIso h) : IsIso (h ∘ f) :=
  ⟨hh.1.comp hf.1, fun x y => (hf.2 x y).trans (hh.2 _ _)⟩

theorem iso_id : IsIso (id : P → P) := ⟨Function.bijective_id, fun _ _ => Iff.rfl⟩

/-- `grp.order.order-isomorphism.proof-embedding-is-injective`. The conjuncts are: (a), (b) and (c)
are equivalent; statement 1; the three closure properties of statement 2; the automorphisms are a
subgroup of all permutations; the description of anti-isomorphisms. Injectivity comes from
antisymmetry, the inverse preserves the order because the map reflects it. -/
theorem embedding_is_injective :
    (∀ f : P → Q,
      (IsIso f ↔ Function.Surjective f ∧ IsEmb f) ∧
      (IsIso f ↔ Monotone f ∧ ∃ g : Q → P,
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ Monotone g) ∧
      (IsEmb f → Function.Injective f ∧
        IsIso (fun x => (⟨f x, x, rfl⟩ : Set.range f))) ∧
      (∀ g : Q → P, IsIso f → (∀ x, g (f x) = x) → (∀ y, f (g y) = y) → IsIso g) ∧
      (∀ h : Q → R, IsIso f → IsIso h → IsIso (h ∘ f)) ∧
      (IsIso (fun x => OrderDual.toDual (f x)) ↔
        Function.Bijective f ∧ ∀ x y, x ≤ y ↔ f y ≤ f x)) ∧
    IsIso (id : P → P) ∧
    ∃ A : Subgroup (Equiv.Perm P), ∀ σ : Equiv.Perm P, σ ∈ A ↔ IsIso (σ : P → P) := by
  refine ⟨fun f => ⟨⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨IsEmb.injective h.2, h.1⟩, h.2⟩⟩, ⟨?_, ?_⟩,
    fun hf => ⟨hf.injective, ⟨fun x y h => hf.injective (congrArg Subtype.val h), ?_⟩, hf⟩,
    fun g hf gf fg => iso_inverse hf gf fg, fun h hf hh => iso_comp hf hh, ?_⟩, iso_id, ?_⟩
  · intro hf
    obtain ⟨g, gf, fg⟩ := Function.bijective_iff_has_inverse.mp hf.1
    exact ⟨fun x y h => (hf.2 x y).mp h, g, gf, fg, monotone_inverse_of_iso hf fg⟩
  · rintro ⟨hf, g, gf, fg, hg⟩
    exact iso_of_monotone_inverse hf hg gf fg
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  · exact Iff.rfl
  · exact ⟨{
      carrier := {σ | IsIso (σ : P → P)}
      one_mem' := iso_id
      mul_mem' := fun {a b} ha hb => iso_comp (f := (b : P → P)) (h := (a : P → P)) hb ha
      inv_mem' := fun {a} ha => iso_inverse ha a.symm_apply_apply a.apply_symm_apply },
      fun σ => Iff.rfl⟩

end OrderIsomorphisms

/-! ## Preorders -/

section Preorders

universe u

/-- The theorem on a preorder `r`: (1) mutual comparability is an equivalence relation; (2) the rule
does not depend on representatives; (3) the relation it defines on the classes is a partial order. -/
def PreorderTheorem (X : Type u) (r : X → X → Prop) : Prop :=
  ∃ e : Equivalence (fun x y => r x y ∧ r y x),
    (∀ x x' y y', Quotient.mk ⟨_, e⟩ x = Quotient.mk ⟨_, e⟩ x' →
      Quotient.mk ⟨_, e⟩ y = Quotient.mk ⟨_, e⟩ y' → (r x y ↔ r x' y')) ∧
    ∃ R : Quotient ⟨_, e⟩ → Quotient ⟨_, e⟩ → Prop,
      (∀ x y, r x y ↔ R (Quotient.mk ⟨_, e⟩ x) (Quotient.mk ⟨_, e⟩ y)) ∧
      (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ ∀ a b, R a b → R b a → a = b

/-- `grp.order.preorder-quotient.proof-descend-to-classes`. Each axiom is checked on
representatives. -/
theorem descend_to_classes (X : Type u) (r : X → X → Prop) (rf : ∀ x, r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) : PreorderTheorem X r := by
  have e : Equivalence (fun x y => r x y ∧ r y x) :=
    ⟨fun x => ⟨rf x, rf x⟩, fun h => ⟨h.2, h.1⟩,
      fun h k => ⟨tr _ _ _ h.1 k.1, tr _ _ _ k.2 h.2⟩⟩
  have one : ∀ x x' y y', (r x x' ∧ r x' x) → (r y y' ∧ r y' y) → r x y → r x' y' :=
    fun x x' y y' hx hy h => tr _ _ _ hx.2 (tr _ _ _ h hy.1)
  have two : ∀ x x' y y', (r x x' ∧ r x' x) → (r y y' ∧ r y' y) → (r x y ↔ r x' y') :=
    fun x x' y y' hx hy => ⟨one x x' y y' hx hy, one x' x y' y ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩⟩
  refine ⟨e, fun x x' y y' hx hy => two x x' y y' (Quotient.exact hx) (Quotient.exact hy),
    Quotient.lift₂ (s₁ := ⟨_, e⟩) (s₂ := ⟨_, e⟩) r
      (fun x y x' y' hx hy => propext (two x x' y y' hx hy)), fun x y => Iff.rfl, ?_, ?_, ?_⟩
  · rintro ⟨x⟩
    exact rf x
  · rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ h k
    exact tr x y z h k
  · rintro ⟨x⟩ ⟨y⟩ h k
    exact Quotient.sound (s := ⟨_, e⟩) ⟨h, k⟩

/-- `grp.order.preorder-quotient.proof-principal-down-sets`. An element is replaced by the set of
elements below it, and the order on classes is inclusion carried back along the injection
`[x] ↦ D x`. -/
theorem principal_down_sets (X : Type u) (r : X → X → Prop) (rf : ∀ x, r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) : PreorderTheorem X r := by
  let D : X → Set X := fun x => {z | r z x}
  have star : ∀ x y, r x y ↔ D x ⊆ D y := fun x y =>
    ⟨fun h z hz => tr z x y hz h, fun h => h (rf x)⟩
  -- `≈` is the kernel of `D`
  have ker : ∀ x y, (r x y ∧ r y x) ↔ D x = D y := fun x y => by
    rw [star, star, Set.Subset.antisymm_iff]
  have e : Equivalence (fun x y => r x y ∧ r y x) := by
    have : (fun x y => r x y ∧ r y x) = fun x y => D x = D y := by
      funext x y
      exact propext (ker x y)
    rw [this]
    exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  -- the canonical factorisation of `D`
  let bar : Quotient (⟨_, e⟩ : Setoid X) → Set X := Quotient.lift D fun x y h => (ker x y).mp h
  have bar_inj : Function.Injective bar := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (s := ⟨_, e⟩) ((ker x y).mpr h)
  refine ⟨e, fun x x' y y' hx hy => ?_, fun a b => bar a ⊆ bar b, star,
    fun a => Set.Subset.rfl, fun a b c => Set.Subset.trans,
    fun a b h k => bar_inj (Set.Subset.antisymm h k)⟩
  have hx' : D x = D x' := congrArg bar hx
  have hy' : D y = D y' := congrArg bar hy
  rw [star, star, hx', hy']

end Preorders

/-! ## Products of sets -/

section Products

universe u v

/-- Induction on the number of indices, one index split off at a time. -/
theorem count_product (n : ℕ) : ∀ (I : Type u) [Fintype I] (X : I → Type v) [∀ i, Finite (X i)],
    Fintype.card I = n → Finite (∀ i, X i) ∧ Nat.card (∀ i, X i) = ∏ i, Nat.card (X i) := by
  classical
  induction n with
  | zero =>
    intro I _ X _ h
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp h
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    intro I _ X _ h
    obtain ⟨j⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have hJ : Fintype.card {i // i ≠ j} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h, Nat.add_sub_cancel]
    obtain ⟨fin, count⟩ := ih {i // i ≠ j} (fun i => X i) hJ
    -- the pair (coordinate at `j`, restriction to the other indices)
    let split : (∀ i, X i) ≃ X j × ∀ i : {i // i ≠ j}, X i :=
      { toFun := fun x => (x j, fun i => x i)
        invFun := fun p i => if h : i = j then h ▸ p.1 else p.2 ⟨i, h⟩
        left_inv := fun x => by
          funext i
          by_cases h : i = j
          · subst h; simp
          · simp [h]
        right_inv := fun p => by
          refine Prod.ext (by simp) ?_
          funext i
          simp [i.2] }
    refine ⟨Finite.of_equiv _ split.symm, ?_⟩
    rw [Nat.card_congr split, Nat.card_prod, count,
      ← Fintype.prod_eq_mul_prod_subtype_ne (fun i => Nat.card (X i)) j]

/-- `grp.order.product-empty-cases.proof-count-the-choice-functions`. An element of the product is a
family with a value at each index. The count is by induction on the number of indices, through the
bijection that splits off one coordinate. -/
theorem count_the_choice_functions {I : Type u} (X : I → Type v) :
    (IsEmpty I → ∃ x : ∀ i, X i, ∀ y, y = x) ∧
    ((∃ j, IsEmpty (X j)) → IsEmpty (∀ i, X i)) ∧
    (∀ [Fintype I] [∀ i, Finite (X i)],
      Finite (∀ i, X i) ∧ Nat.card (∀ i, X i) = ∏ i, Nat.card (X i)) ∧
    ∀ (A : Type u) (B : Type v) [Finite A] [Finite B],
      Finite (A → B) ∧ Nat.card (A → B) = Nat.card B ^ Nat.card A := by
  refine ⟨fun h => ⟨fun i => h.elim i, fun y => funext fun i => h.elim i⟩,
    fun ⟨j, hj⟩ => ⟨fun x => hj.elim (x j)⟩, count_product _ I X rfl, fun A B _ _ => ?_⟩
  have := Fintype.ofFinite A
  obtain ⟨fin, count⟩ := count_product _ A (fun _ => B) rfl
  refine ⟨fin, ?_⟩
  rw [count, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card (α := A)]

end Products

/-! ## The pentagon -/

section Pentagon

/-- The five elements of the pentagon. -/
inductive N5
  | zero | a | c | b | one
  deriving DecidableEq, Fintype

namespace N5

/-- The order `0 < a < c < 1`, `0 < b < 1` as a table. -/
def leB : N5 → N5 → Bool
  | zero, _ => true
  | _, one => true
  | a, a => true
  | a, c => true
  | c, c => true
  | b, b => true
  | _, _ => false

/-- The table of joins. -/
def join : N5 → N5 → N5
  | zero, y => y
  | x, zero => x
  | a, a => a
  | a, c => c
  | c, a => c
  | c, c => c
  | b, b => b
  | _, _ => one

/-- The table of meets. -/
def meet : N5 → N5 → N5
  | one, y => y
  | x, one => x
  | a, a => a
  | a, c => a
  | c, a => a
  | c, c => c
  | b, b => b
  | _, _ => zero

instance : LE N5 := ⟨fun x y => leB x y = true⟩
instance : DecidableRel (α := N5) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (leB x y = true))

instance : Lattice N5 where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := join
  inf := meet
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

end N5

universe u
variable {L : Type u} [Lattice L]

/-- The modular law (M). -/
def Modular (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

/-- Cancellation for comparable elements. -/
def Cancels (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ y → x ⊓ z = y ⊓ z → x ⊔ z = y ⊔ z → x = y

/-- The precise form: the five elements of a failing triple are distinct and are a pentagon. -/
theorem failing_triple (x y z : L) (hxz : x ≤ z) (hne : x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ z) :
    [y ⊓ z, x ⊔ (y ⊓ z), (x ⊔ y) ⊓ z, y, x ⊔ y].Nodup ∧
    ∃ S : Sublattice L, (S : Set L) = {y ⊓ z, x ⊔ (y ⊓ z), (x ⊔ y) ⊓ z, y, x ⊔ y} ∧
      ∃ e : N5 ≃o S, (e .zero : L) = y ⊓ z ∧ (e .a : L) = x ⊔ (y ⊓ z) ∧
        (e .c : L) = (x ⊔ y) ⊓ z ∧ (e .b : L) = y ∧ (e .one : L) = x ⊔ y := by
  have huv : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  -- (ii), (iii) in part, before the five elements are given names
  have vy' : ((x ⊔ y) ⊓ z) ⊓ y = y ⊓ z := by
    rw [inf_right_comm, inf_eq_right.mpr (le_sup_right : y ≤ x ⊔ y)]
  have uy' : (x ⊔ (y ⊓ z)) ⊔ y = x ⊔ y := by
    rw [sup_assoc, sup_eq_right.mpr (inf_le_left : y ⊓ z ≤ y)]
  have pu : y ⊓ z ≤ x ⊔ (y ⊓ z) := le_sup_right
  have vq : (x ⊔ y) ⊓ z ≤ x ⊔ y := inf_le_left
  have py : y ⊓ z ≤ y := inf_le_left
  have yq : y ≤ x ⊔ y := le_sup_right
  generalize y ⊓ z = p at *
  generalize x ⊔ p = u at *
  generalize (x ⊔ y) ⊓ z = v at *
  generalize x ⊔ y = q at *
  have lt : u < v := lt_of_le_of_ne huv hne
  -- (ii) meets with `y`
  have uym : u ⊓ y = p :=
    le_antisymm ((inf_le_inf_right y huv).trans vy'.le) (le_inf pu py)
  -- (iii) joins with `y`
  have vyj : v ⊔ y = q := le_antisymm (sup_le vq yq) (uy' ▸ sup_le_sup_right huv y)
  -- (iv) `y` is incomparable with `u` and `v`
  have nvy : ¬ v ≤ y := fun h => by
    have : v = p := (inf_eq_left.mpr h).symm.trans vy'
    exact lt.not_ge (this ▸ pu)
  have nuy : ¬ u ≤ y := fun h => by
    have : y = q := (sup_eq_right.mpr h).symm.trans uy'
    exact nvy (this ▸ vq)
  have nyv : ¬ y ≤ v := fun h => by
    have hy : y = p := (inf_eq_right.mpr h).symm.trans vy'
    have : u = q := (sup_eq_left.mpr (hy ▸ pu)).symm.trans uy'
    exact lt.not_ge (this ▸ vq)
  have nyu : ¬ y ≤ u := fun h => nyv (h.trans huv)
  -- (v) five distinct elements
  let f : N5 → L := fun
    | .zero => p | .a => u | .c => v | .b => y | .one => q
  have n1 : p ≠ u := fun h => nuy (h ▸ py)
  have n2 : p ≠ v := fun h => nvy (h ▸ py)
  have n3 : p ≠ y := fun h => nyu (h ▸ pu)
  have n4 : p ≠ q := fun h => nyu (yq.trans (h ▸ pu))
  have n5 : u ≠ y := fun h => nuy h.le
  have n6 : u ≠ q := fun h => nyu (h ▸ yq)
  have n7 : v ≠ y := fun h => nvy h.le
  have n8 : v ≠ q := fun h => nyv (h ▸ yq)
  have n9 : y ≠ q := fun h => nvy (h ▸ vq)
  have hf : Function.Injective f := by
    intro s t h
    cases s <;> cases t <;>
      first
        | rfl
        | exact absurd h ‹_ ≠ _›
        | exact absurd h.symm ‹_ ≠ _›
  -- (vi) closure under the operations
  have fsup : ∀ s t, f (s ⊔ t) = f s ⊔ f t := by
    have pv := pu.trans huv
    have pq := pv.trans vq
    have uq := huv.trans vq
    intro s t
    cases s <;> cases t <;> symm <;>
      first
        | exact sup_idem _
        | exact sup_eq_right.mpr ‹_›
        | exact sup_eq_left.mpr ‹_›
        | exact uy'
        | exact vyj
        | exact (sup_comm _ _).trans uy'
        | exact (sup_comm _ _).trans vyj
  have finf : ∀ s t, f (s ⊓ t) = f s ⊓ f t := by
    have pv := pu.trans huv
    have pq := pv.trans vq
    have uq := huv.trans vq
    intro s t
    cases s <;> cases t <;> symm <;>
      first
        | exact inf_idem _
        | exact inf_eq_right.mpr ‹_›
        | exact inf_eq_left.mpr ‹_›
        | exact uym
        | exact vy'
        | exact (inf_comm _ _).trans uym
        | exact (inf_comm _ _).trans vy'
  have fle : ∀ s t, f s ≤ f t ↔ s ≤ t := fun s t => by
    rw [← sup_eq_right, ← fsup, hf.eq_iff, sup_eq_right]
  refine ⟨List.Nodup.map (l := [N5.zero, .a, .c, .b, .one]) hf (by decide),
    { carrier := Set.range f
      supClosed' := ?_
      infClosed' := ?_ }, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨s ⊔ t, fsup s t⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨s ⊓ t, finf s t⟩
  · ext w
    constructor
    · rintro ⟨s, rfl⟩
      cases s <;> simp [f]
    · rintro (h | h | h | h | h)
      exacts [⟨.zero, h.symm⟩, ⟨.a, h.symm⟩, ⟨.c, h.symm⟩, ⟨.b, h.symm⟩, ⟨.one, h.symm⟩]
  · refine ⟨{ toEquiv := Equiv.ofInjective f hf, map_rel_iff' := fun {s t} => fle s t }, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `grp.order.pentagon-criterion.proof-a-failing-triple-spans-a-pentagon`. The conjuncts are the
shape of the pentagon, the round 1, 2, 3, 1, and the precise form for a failing triple. -/
theorem failing_triple_spans_a_pentagon :
    ((N5.zero < N5.a ∧ N5.a < N5.c ∧ N5.c < N5.one ∧ N5.zero < N5.b ∧ N5.b < N5.one) ∧
      ¬ N5.a ≤ N5.b ∧ ¬ N5.b ≤ N5.a ∧ ¬ N5.c ≤ N5.b ∧ ¬ N5.b ≤ N5.c) ∧
    [Modular L, Cancels L, ¬ ∃ S : Sublattice L, Nonempty (N5 ≃o S)].TFAE ∧
    ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ z →
      [y ⊓ z, x ⊔ (y ⊓ z), (x ⊔ y) ⊓ z, y, x ⊔ y].Nodup ∧
      ∃ S : Sublattice L, (S : Set L) = {y ⊓ z, x ⊔ (y ⊓ z), (x ⊔ y) ⊓ z, y, x ⊔ y} ∧
        ∃ e : N5 ≃o S, (e .zero : L) = y ⊓ z ∧ (e .a : L) = x ⊔ (y ⊓ z) ∧
          (e .c : L) = (x ⊔ y) ⊓ z ∧ (e .b : L) = y ∧ (e .one : L) = x ⊔ y := by
  refine ⟨by simp only [lt_iff_le_not_ge]; decide, ?_, failing_triple⟩
  tfae_have 1 → 2 := by
    intro hM x y z hxy hm hj
    calc x = x ⊔ (x ⊓ z) := sup_inf_self.symm
      _ = x ⊔ (z ⊓ y) := by rw [hm, inf_comm]
      _ = (x ⊔ z) ⊓ y := hM x z y hxy
      _ = (y ⊔ z) ⊓ y := by rw [hj]
      _ = y := by rw [inf_comm, inf_sup_self]
  tfae_have 2 → 3 := by
    rintro hC ⟨S, ⟨f⟩⟩
    have hm : f .a ⊓ f .b = f .c ⊓ f .b := by rw [← map_inf, ← map_inf]; rfl
    have hj : f .a ⊔ f .b = f .c ⊔ f .b := by rw [← map_sup, ← map_sup]; rfl
    have h := hC (f .a) (f .c) (f .b) (f.monotone (show N5.a ≤ N5.c by decide))
      (congrArg Subtype.val hm) (congrArg Subtype.val hj)
    exact absurd (f.injective (Subtype.ext h)) (by decide)
  tfae_have 3 → 1 := by
    intro h x y z hxz
    by_contra hne
    obtain ⟨-, S, -, e, -⟩ := failing_triple x y z hxz hne
    exact h ⟨S, ⟨e⟩⟩
  tfae_finish

end Pentagon

end Arche.Lessons.GroupProofs.Order.MapsQuotientsAndPentagon
