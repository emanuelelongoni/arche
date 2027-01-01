import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Set.Card

/-!
# Well-founded sets over the atoms of the rings of five

An object is recorded by its code in each rotated position. Tags distinguish
atoms from sets, even from the empty set. These are not arbitrary functions.
The inductive construction starts with the atoms and allows any small family
of objects already constructed. Equality of codes in the original position
determines the whole object. Thus translation of a position implements the
recursive action of turns on extensional sets.
-/

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Shared

universe u v

/-- A turn in each ring, with no restriction on the number of rings turned. -/
abbrev Turn := Multiplicative (ℕ → ZMod 5)

abbrev Code := Turn → ZFSet.{u}

private def mark (n : ℕ) : ZFSet.{u} := Ordinal.toZFSet n

private lemma mark_inj : Function.Injective mark.{u} :=
  fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective h)

private def label (n : ℕ) (i : ZMod 5) : ZFSet.{u} :=
  ZFSet.pair ∅ (ZFSet.pair (mark n) (mark i.val))

private def wrap (s : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair {∅} s

private lemma label_inj {n m : ℕ} {i j : ZMod 5} (h : label.{u} n i = label m j) :
    n = m ∧ i = j := by
  obtain ⟨a,b⟩ := ZFSet.pair_inj.mp (ZFSet.pair_inj.mp h).2
  exact ⟨mark_inj a, ZMod.val_injective 5 (mark_inj b)⟩

private lemma wrap_inj : Function.Injective wrap.{u} := fun _ _ h => (ZFSet.pair_inj.mp h).2

private lemma separate (n : ℕ) (i : ZMod 5) (s : ZFSet.{u}) : label n i ≠ wrap s := by
  intro h
  have he : (∅ : ZFSet.{u}) = {∅} := (ZFSet.pair_inj.mp h).1
  exact ZFSet.not_nonempty_empty (he.symm ▸ ZFSet.singleton_nonempty (∅ : ZFSet.{u}))

private def point (n : ℕ) (i : ZMod 5) : Code.{u} :=
  fun g => label n (i + g.toAdd n)

private def gather {ι : Type v} [Small.{u} ι] (f : ι → Code.{u}) : Code.{u} :=
  fun g => wrap (ZFSet.range fun i => f i g)

private inductive Built : Code.{u} → Prop
  | point (n : ℕ) (i : ZMod 5) : Built (point n i)
  | gather {ι : Type u} (f : ι → Code.{u}) (hf : ∀ i, Built (f i)) : Built (gather f)

/-- A tag and an extensional set of the child codes suffice. The other
positions carry no additional information. -/
private lemma unique_code {x y : Code.{u}} (hx : Built x) (hy : Built y)
    (h : x 1 = y 1) : x = y := by
  induction hx generalizing y with
  | point n i =>
    cases hy with
    | point m j =>
      have hn : label.{u} n i = label m j := by simpa [point] using h
      obtain ⟨rfl,rfl⟩ := label_inj hn
      rfl
    | gather f _ => exact (separate _ _ _ h).elim
  | gather f _ ih =>
    cases hy with
    | point n i => exact (separate _ _ _ h.symm).elim
    | gather a ha =>
      have hr : ZFSet.range (fun i => f i 1) = ZFSet.range (fun j => a j 1) := wrap_inj h
      funext g
      apply congrArg wrap
      apply ZFSet.ext
      intro z
      simp only [ZFSet.mem_range]
      constructor
      · rintro ⟨i,rfl⟩
        have hm : f i 1 ∈ ZFSet.range (fun j => a j 1) := hr ▸ ZFSet.mem_range_self i
        obtain ⟨j,hj⟩ := ZFSet.mem_range.mp hm
        exact ⟨j,congrFun (ih i (ha j) hj.symm).symm g⟩
      · rintro ⟨j,rfl⟩
        have hm : a j 1 ∈ ZFSet.range (fun i => f i 1) := hr.symm ▸ ZFSet.mem_range_self j
        obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hm
        exact ⟨i,congrFun (ih i (ha j) hi) g⟩

/-- The hierarchy before restricting to supported sets. -/
def V := {x : Code.{u} // Built x}

def atom (n : ℕ) (i : ZMod 5) : V.{u} := ⟨point n i, .point n i⟩

private lemma gather_built {ι : Type v} [Small.{u} ι] (f : ι → V.{u}) :
    Built (gather fun i => (f i).1) := by
  let e := equivShrink.{u} ι
  have he : (gather fun i => (f i).1) = gather (fun j => (f (e.symm j)).1) := by
    funext g
    apply congrArg wrap
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_range]
    exact (e.symm.exists_congr_right).symm
  rw [he]
  exact .gather _ fun _ => (f _).2

/-- A set indexed by any small type. The index is not part of its identity. -/
def collect {ι : Type v} [Small.{u} ι] (f : ι → V.{u}) : V.{u} :=
  ⟨gather (fun i => (f i).1), gather_built f⟩

def IsSet (x : V.{u}) : Prop := ∃ s, x.1 1 = wrap s

def members (x : V.{u}) : Set V.{u} := {y | ∃ s, x.1 1 = wrap s ∧ y.1 1 ∈ s}

lemma atom_inj {n m : ℕ} {i j : ZMod 5} :
    atom.{u} n i = atom m j ↔ n = m ∧ i = j := by
  constructor
  · intro h
    have e : point.{u} n i 1 = point m j 1 := congrArg (fun x : V.{u} => x.1 1) h
    apply label_inj.{u}
    simpa [point] using e
  · rintro ⟨rfl,rfl⟩
    rfl

@[simp] lemma atom_not_set (n : ℕ) (i : ZMod 5) : ¬ IsSet (atom.{u} n i) := by
  rintro ⟨s,h⟩
  exact separate _ _ _ h

@[simp] lemma atom_empty (n : ℕ) (i : ZMod 5) : members (atom.{u} n i) = ∅ := by
  ext y
  exact iff_of_false (fun ⟨s,h,_⟩ => atom_not_set n i ⟨s,h⟩) (Set.notMem_empty _)

lemma isSet_collect {ι : Type v} [Small.{u} ι] (f : ι → V.{u}) : IsSet (collect f) :=
  ⟨_,rfl⟩

@[simp] lemma members_collect {ι : Type v} [Small.{u} ι] (f : ι → V.{u}) :
    members (collect f) = Set.range f := by
  ext y
  constructor
  · rintro ⟨s,h,hy⟩
    obtain rfl : ZFSet.range (fun i => (f i).1 1) = s := wrap_inj h
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hy
    exact ⟨i, Subtype.ext (unique_code (f i).2 y.2 hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl,ZFSet.mem_range_self i⟩

/-- There are no extra objects. This induction permits arbitrary ordinal height. -/
@[elab_as_elim] theorem inductionOn {P : V.{u} → Prop} (x : V.{u})
    (base : ∀ n i, P (atom n i))
    (step : ∀ {ι : Type u} (f : ι → V.{u}), (∀ i, P (f i)) → P (collect f)) : P x := by
  obtain ⟨_,h⟩ := x
  induction h with
  | point n i => exact base n i
  | gather f hf ih => exact step (fun i => ⟨f i, hf i⟩) ih

variable {x y : V.{u}}

lemma as_collect (h : IsSet x) :
    ∃ (ι : Type u) (f : ι → V.{u}), x = collect f := by
  induction x using inductionOn with
  | base n i => exact (atom_not_set n i h).elim
  | @step ι f _ => exact ⟨ι, f, rfl⟩

/-- Extensionality for sets. Atoms have no members and are treated separately. -/
theorem set_ext (hx : IsSet x) (hy : IsSet y) (e : members x = members y) : x = y := by
  obtain ⟨ι,f,rfl⟩ := as_collect hx
  obtain ⟨κ,a,rfl⟩ := as_collect hy
  rw [members_collect, members_collect] at e
  apply Subtype.ext
  apply unique_code (collect f).2 (collect a).2
  apply congrArg wrap
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (show f i ∈ Set.range a by rw [← e]; exact Set.mem_range_self i)
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := (show a j ∈ Set.range f by rw [e]; exact Set.mem_range_self j)
    exact ⟨i, by rw [hi]⟩

theorem wellFounded : WellFounded (fun x y : V.{u} => x ∈ members y) := by
  constructor
  intro x
  induction x using inductionOn with
  | base n i =>
    exact .intro _ (by intro y hy; simp at hy)
  | step f ih =>
    refine .intro _ ?_
    intro y hy
    rw [members_collect] at hy
    obtain ⟨i,rfl⟩ := hy
    exact ih i

instance members_small (x : V.{u}) : Small.{u} (↥(members x)) := by
  induction x using inductionOn with
  | base n i =>
    rw [atom_empty]
    infer_instance
  | step f _ =>
    rw [members_collect]
    exact small_of_surjective Set.rangeFactorization_surjective

private lemma point_turn (g : Turn) (n : ℕ) (i : ZMod 5) :
    (fun k : Turn => point.{u} n i (k * g)) = point n (i + g.toAdd n) := by
  funext k
  change label n (i + (k.toAdd n + g.toAdd n)) = label n (i + g.toAdd n + k.toAdd n)
  rw [add_comm (k.toAdd n), add_assoc]

private lemma turn_built (g : Turn) {x : Code.{u}} (hx : Built x) :
    Built (fun k => x (k * g)) := by
  induction hx with
  | point n i => rw [point_turn]; exact .point _ _
  | gather f _ ih => exact .gather (fun i k => f i (k * g)) ih

instance : MulAction Turn V.{u} where
  smul g x := ⟨fun k => x.1 (k * g), turn_built g x.2⟩
  one_smul x := Subtype.ext (funext fun k => congrArg x.1 (mul_one k))
  mul_smul g h x := Subtype.ext (funext fun k => congrArg x.1 (mul_assoc k g h).symm)

@[simp] lemma turn_atom (g : Turn) (n : ℕ) (i : ZMod 5) :
    g • atom.{u} n i = atom n (i + g.toAdd n) := Subtype.ext (point_turn g n i)

theorem turn_collect {ι : Type v} [Small.{u} ι] (g : Turn) (f : ι → V.{u}) :
    g • collect f = collect (fun i => g • f i) := rfl

theorem turn_members (g : Turn) (x : V.{u}) :
    members (g • x) = (fun y => g • y) '' members x := by
  induction x using inductionOn with
  | base n i => simp
  | step f _ =>
    rw [turn_collect, members_collect, members_collect, ← Set.range_comp]
    rfl

@[simp] lemma turn_mem (g : Turn) : g • y ∈ members (g • x) ↔ y ∈ members x := by
  rw [turn_members]
  exact (MulAction.injective g).mem_set_image

lemma turn_set (g : Turn) (hx : IsSet x) : IsSet (g • x) := by
  obtain ⟨ι,f,rfl⟩ := as_collect hx
  rw [turn_collect]
  exact isSet_collect _

/-- A support may restrict only finitely many of the coordinates. -/
def fixing (D : Finset ℕ) : Subgroup Turn where
  carrier := {g | ∀ n ∈ D, g.toAdd n = 0}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh n hn := by
    change g.toAdd n + h.toAdd n = 0
    rw [hg n hn, hh n hn, add_zero]
  inv_mem' {g} hg n hn := by
    change -g.toAdd n = 0
    rw [hg n hn, neg_zero]

def Supported (x : V.{u}) : Prop :=
  ∃ D : Finset ℕ, ∀ g ∈ fixing D, g • x = x

/-- Admitted sets are symmetric all the way down. The base case also
admits every atom, whose support can be its own ring. -/
inductive Admitted : V.{u} → Prop
  | intro {x : V.{u}} (support : Supported x) (children : ∀ y ∈ members x, Admitted y) :
    Admitted x

theorem Admitted.support (h : Admitted x) : Supported x := by
  cases h with | intro hs _ => exact hs

theorem Admitted.child (h : Admitted x) (hy : y ∈ members x) : Admitted y := by
  cases h with | intro _ hc => exact hc _ hy

lemma admitted_atom (n : ℕ) (i : ZMod 5) : Admitted (atom.{u} n i) := by
  refine .intro ⟨{n}, fun g hg => ?_⟩ ?_
  · rw [turn_atom, hg n (Finset.mem_singleton_self n), add_zero]
  · simp

lemma admitted_collect {ι : Type v} [Small.{u} ι] {f : ι → V.{u}}
    (hs : Supported (collect f)) (hf : ∀ i, Admitted (f i)) : Admitted (collect f) := by
  refine .intro hs ?_
  rw [members_collect]
  rintro _ ⟨i,rfl⟩
  exact hf i

theorem turns_are_fives : IsPGroup 5 Turn := by
  intro g
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Multiplicative.toAdd.injective
  change (5 : ℕ) • g.toAdd = 0
  funext n
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem admitted_iff : Admitted x ↔ Supported x ∧ ∀ y ∈ members x, Admitted y :=
  ⟨fun h => ⟨h.support, fun _ => h.child⟩, fun h => .intro h.1 h.2⟩

/-- All turns commute, so turning a set preserves every support of that set. -/
theorem Admitted.turn (g : Turn) (h : Admitted x) : Admitted (g • x) := by
  induction h with
  | @intro x hs _ ih =>
    obtain ⟨D,s⟩ := hs
    refine .intro ⟨D, fun k hk => ?_⟩ ?_
    · rw [← mul_smul, mul_comm, mul_smul, s k hk]
    · rw [turn_members]
      rintro _ ⟨y,hy,rfl⟩
      exact ih y hy

def unordered (x y : V.{u}) : V.{u} := collect (fun b : Bool => if b then x else y)

@[simp] lemma members_unordered (x y : V.{u}) :
    members (unordered x y) = {x, y} := by
  rw [unordered, members_collect]
  ext z
  simp [eq_comm, or_comm]

lemma turn_unordered (g : Turn) (x y : V.{u}) :
    g • unordered x y = unordered (g • x) (g • y) := by
  unfold unordered
  rw [turn_collect]
  apply congrArg collect
  funext b
  cases b <;> rfl

theorem Admitted.unordered_pair (hx : Admitted x) (hy : Admitted y) :
    Admitted (unordered x y) := by
  obtain ⟨D,hD⟩ := hx.support
  obtain ⟨E,hE⟩ := hy.support
  refine .intro ⟨D ∪ E, fun g hg => ?_⟩ ?_
  · have hd : g ∈ fixing D := fun n hn => hg n (Finset.mem_union_left _ hn)
    have he : g ∈ fixing E := fun n hn => hg n (Finset.mem_union_right _ hn)
    rw [turn_unordered, hD g hd, hE g he]
  · simp [hx,hy]

/-- The ordered pair is a set in the same hierarchy. -/
def ordered (x y : V.{u}) := unordered (unordered x x) (unordered x y)

private lemma unordered_eq {a b c d : V.{u}} (e : unordered a b = unordered c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hh := congrArg members e
  rw [members_unordered, members_unordered] at hh
  exact Set.pair_eq_pair_iff.mp hh

lemma ordered_inj {a b c d : V.{u}} :
    ordered a b = ordered c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    rcases unordered_eq h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
      have h₁ := unordered_eq hx <;>
      have h₂ := unordered_eq hy <;> grind
  · rintro ⟨rfl,rfl⟩
    rfl

@[simp] lemma turn_ordered (g : Turn) (x y : V.{u}) :
    g • ordered x y = ordered (g • x) (g • y) := by
  simp only [ordered, turn_unordered]

theorem Admitted.pair (hx : Admitted x) (hy : Admitted y) : Admitted (ordered x y) :=
  (hx.unordered_pair hx).unordered_pair (hx.unordered_pair hy)

/-- Every element of the admitted family is a set of exactly m objects. -/
def Family (F : V.{u}) (m : ℕ) : Prop :=
  IsSet F ∧ Admitted F ∧ ∀ P ∈ members F,
    IsSet P ∧ (members P).Finite ∧ (members P).ncard = m

/-- An admitted graph with domain exactly the given family and a unique
value in each member. No extra entries or extraneous values are allowed. -/
def Chooses (F c : V.{u}) : Prop :=
  IsSet c ∧ Admitted c ∧
  (∀ b ∈ members c, ∃ P ∈ members F, ∃ y ∈ members P, b = ordered P y) ∧
  ∀ P ∈ members F, ∃! y, ordered P y ∈ members c

def ChoiceFor (m : ℕ) : Prop :=
  ∀ F : V.{u}, Family F m → ∃ c, Chooses F c

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Shared
