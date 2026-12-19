import Arche.Lessons.Category.Classifiers
import Arche.Lessons.Category.InfiniteNumbers
import Arche.Lessons.Category.Subobjects

/-!
Certificates for Peano's postulates and induction (issue 526). In Lean, `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PeanoNumbers

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules TerminalObjects PointsAndProbes
  NumbersObjects InfiniteNumbers SubobjectMeets

universe v u w

attribute [local instance] Monic.setoid

section General

variable {C : Type u} [Category.{v} C] {T N P : C} {z : T ⟶ N} {s : N ⟶ N}

/-- cat.numbers.peano.proof. Clauses 1 and 2 are the types of `z` and of `x ≫ s`. Only clause 3 uses that
`T` is terminal. The last conjunct is the trivial case, in which clause 3 fails. -/
theorem peano (h : Naturals z s) :
    (∃ x : T ⟶ N, x = z) ∧ (∀ x : T ⟶ N, ∃ y : T ⟶ N, y = x ≫ s) ∧
    (Terminal T → z ≫ s ≠ z → ∀ x : T ⟶ N, x ≫ s ≠ z) ∧
    (∀ {p₁ p₂ : P ⟶ N}, Product p₁ p₂ → Mono s ∧ ∀ x y : T ⟶ N, x ≫ s = y ≫ s → x = y) ∧
    (z ≫ s = z → ∃ x : T ⟶ N, x ≫ s = z) := by
  refine ⟨⟨z, rfl⟩, fun x => ⟨x ≫ s, rfl⟩, fun one move x hx => zeroNotSuccessor one h move ⟨x, hx⟩,
    fun hP => ?_, fun same => ⟨z, same⟩⟩
  obtain ⟨p, ⟨_, cancel⟩, _⟩ := predecessor h hP
  have key {X : C} (g k : X ⟶ N) (same : g ≫ s = k ≫ s) : g = k := by
    calc
      g = (g ≫ s) ≫ p := by rw [Category.assoc, cancel, Category.comp_id]
      _ = (k ≫ s) ≫ p := by rw [same]
      _ = k := by rw [Category.assoc, cancel, Category.comp_id]
  exact ⟨⟨fun g k => key g k⟩, fun x y => key x y⟩

/-- cat.numbers.induction.proof. Nothing is assumed besides the natural numbers object and that `a` is
monic, not even that `T` is terminal. -/
theorem induction (h : Naturals z s) {A : C} (a : A ⟶ N) (mono : Mono a) {z' : T ⟶ A} {s' : A ⟶ A}
    (zero : z' ≫ a = z) (succ : s' ≫ a = a ≫ s) :
    (∃ u : N ⟶ A, (z ≫ u = z' ∧ s ≫ u = u ≫ s') ∧ u ≫ a = 𝟙 N ∧ a ≫ u = 𝟙 A) ∧
    IsIso a ∧ Nonempty (A ≅ N) ∧ (⟨A, a, mono⟩ : Monic N) ≈ Subobjects.whole N := by
  -- Step 1. From `N` to `A`.
  obtain ⟨u, hu, _⟩ := h A z' s'
  -- Step 2. And back.
  have round : u ≫ a = 𝟙 N :=
    (h N z s).unique (compositeMaps hu ⟨zero, succ⟩) (identityMaps z s)
  -- Step 3. Cancel `a`.
  have back : a ≫ u = 𝟙 A := by
    apply mono.right_cancellation
    rw [Category.assoc, round, Category.comp_id, Category.id_comp]
  exact ⟨⟨u, hu, round, back⟩, (isIso_iff a).mpr ⟨u, back, round⟩, ⟨⟨a, u, back, round⟩⟩,
    ⟨a, Category.comp_id a⟩, ⟨u, round⟩⟩

/-! ### cat.numbers.induction-with-classifier -/

/-- cat.numbers.induction-with-classifier.proof, step 2. An arrow with a right inverse is epic. -/
theorem rightInverseEpic {A : C} {a : A ⟶ N} {u : N ⟶ A} (round : u ≫ a = 𝟙 N) : Epi a := by
  constructor
  intro Z g k same
  calc
    g = u ≫ a ≫ g := by rw [← Category.assoc, round, Category.id_comp]
    _ = u ≫ a ≫ k := by rw [same]
    _ = k := by rw [← Category.assoc, round, Category.id_comp]

/-- cat.numbers.induction-with-classifier.proof. The first part holds for every arrow `a` with the two
equations. The last part is the remark on balanced categories. The theorem `induction` is not used. -/
theorem inductionWithClassifier (h : Naturals z s) {A : C} (a : A ⟶ N) {z' : T ⟶ A} {s' : A ⟶ A}
    (zero : z' ≫ a = z) (succ : s' ≫ a = a ≫ s) :
    -- 1.
    ((∃ u : N ⟶ A, (z ≫ u = z' ∧ s ≫ u = u ≫ s') ∧ u ≫ a = 𝟙 N) ∧ Epi a) ∧
    -- 2.
    (∀ {One Ω : C} {tr : One ⟶ Ω}, Classifiers.Classifier tr → Mono a → IsIso a ∧ Nonempty (A ≅ N)) ∧
    ((∀ {S X : C} (m : S ⟶ X), Mono m → Epi m → IsIso m) → Mono a → IsIso a ∧ Nonempty (A ≅ N)) := by
  -- Step 1. There and back.
  obtain ⟨u, hu, _⟩ := h A z' s'
  have round : u ≫ a = 𝟙 N :=
    (h N z s).unique (compositeMaps hu ⟨zero, succ⟩) (identityMaps z s)
  -- Step 2. Epic.
  have epi : Epi a := rightInverseEpic round
  -- Step 3. Monic and epic.
  have final (balanced : ∀ {S X : C} (m : S ⟶ X), Mono m → Epi m → IsIso m) (mono : Mono a) :
      IsIso a ∧ Nonempty (A ≅ N) := by
    have iso : IsIso a := balanced a mono epi
    exact ⟨iso, ⟨asIso a⟩⟩
  exact ⟨⟨⟨u, hu, round⟩, epi⟩, fun k => final (Classifiers.balanced k).2.1, final⟩

end General

/-! ### cat.numbers.induction, the paragraphs on sets -/

/-- Induction for subsets, the even numbers, and an arrow that is not monic. -/
theorem inductionInSets :
    (∀ {N : Type u} (z : N) (s : N → N), Naturals (pick One z) (↾s) →
      ∀ A : Set N, z ∈ A → (∀ n ∈ A, s n ∈ A) → A = Set.univ) ∧
    (let E : Set ℕ := {n | Even n};
      Nonempty (E ≃ ℕ) ∧ E ≠ Set.univ ∧ 0 ∈ E ∧ ∀ n ∈ E, n + 1 ∉ E) ∧
    (let a : (Nums.{u} × Bool : Type u) ⟶ Nums := ↾fun p => p.1
      let z' : (One : Type u) ⟶ Nums.{u} × Bool := pick One (⟨0⟩, false)
      let s' : (Nums.{u} × Bool : Type u) ⟶ Nums.{u} × Bool := ↾fun p => (⟨p.1.down + 1⟩, p.2)
      z' ≫ a = pick One ⟨0⟩ ∧ s' ≫ a = a ≫ next ∧ ¬ Function.Injective a ∧ ¬ Mono a) := by
  refine ⟨fun {N} z s h A hz hs => ?_, ⟨⟨?_⟩, fun all => ?_, Even.zero, fun n hn => ?_⟩, ?_⟩
  · -- The inclusion of `A` is a bijection by the theorem.
    have mono : Mono (↾(Subtype.val : A → N)) := (Cancellation.monoSet _).mpr Subtype.val_injective
    obtain ⟨u, _, round, _⟩ := (induction h (↾(Subtype.val : A → N)) mono
      (z' := pick One (⟨z, hz⟩ : A)) (s' := ↾fun n : A => (⟨s n.1, hs n.1 n.2⟩ : A)) rfl rfl).1
    refine Set.eq_univ_of_forall fun x => ?_
    have value : (u x).1 = x := types_congr_hom round x
    rw [← value]
    exact (u x).2
  · exact ⟨fun n => n.1 / 2, fun n => ⟨2 * n, even_two_mul n⟩,
      fun ⟨n, hn⟩ => Subtype.ext (Nat.two_mul_div_two_of_even hn), fun n => by simp⟩
  · have : (1 : ℕ) ∈ {n | Even n} := all ▸ Set.mem_univ 1
    exact absurd this (by decide : ¬ Even 1)
  · exact Nat.not_even_iff_odd.mpr (Even.add_one hn)
  · intro a z' s'
    have not : ¬ Function.Injective a := fun inj => by
      have same := inj (a₁ := (⟨0⟩, false)) (a₂ := (⟨0⟩, true)) rfl
      exact Bool.false_ne_true (congrArg Prod.snd same)
    exact ⟨rfl, rfl, not, fun m => not ((Cancellation.monoSet a).mp m)⟩

/-! ### cat.numbers.postulates -/

section Sets

variable {N : Type u}

/-- The postulates 3, 4 and 5. The postulates 1 and 2 are the types of `z` and `s`. -/
structure Postulates (z : N) (s : N → N) : Prop where
  notSuccessor : ∀ n, s n ≠ z
  cancel : ∀ m n, s m = s n → m = n
  induction : ∀ P : N → Prop, P z → (∀ n, P n → P (s n)) → ∀ n, P n

/-- The form 5′. -/
def SubsetInduction (z : N) (s : N → N) : Prop :=
  ∀ A : Set N, z ∈ A → (∀ n, n ∈ A → s n ∈ A) → A = Set.univ

/-- cat.numbers.postulates, induction for subsets. -/
theorem induction_iff (z : N) (s : N → N) :
    ((∀ P : N → Prop, P z → (∀ n, P n → P (s n)) → ∀ n, P n) ↔ SubsetInduction z s) ∧
    -- Only some properties are admitted.
    ∀ K : Set (N → Prop), (∀ P ∈ K, P z → (∀ n, P n → P (s n)) → ∀ n, P n) ↔
      ∀ A : Set N, (∃ P ∈ K, A = {n | P n}) → z ∈ A → (∀ n, n ∈ A → s n ∈ A) → A = Set.univ := by
  refine ⟨⟨fun h A hz hs => Set.eq_univ_of_forall (h (· ∈ A) hz hs), fun h P hz hs n => ?_⟩, fun K =>
    ⟨?_, fun h P hP hz hs n => ?_⟩⟩
  · have all := h {n | P n} hz hs
    exact (all ▸ Set.mem_univ n : n ∈ {n | P n})
  · rintro h _ ⟨P, hP, rfl⟩ hz hs
    exact Set.eq_univ_of_forall (h P hP hz hs)
  · have all := h {n | P n} ⟨P, hP, rfl⟩ hz hs
    exact (all ▸ Set.mem_univ n : n ∈ {n | P n})

/-- The ordinary numbers with one more element `none`, which is its own successor. -/
def extra : Option ℕ → Option ℕ := Option.map Nat.succ

/-- cat.numbers.postulates, with the three examples. In each of them the two other postulates hold. -/
theorem postulates :
    (∀ {N : Type u} (z : N) (s : N → N),
      (∀ P : N → Prop, P z → (∀ n, P n → P (s n)) → ∀ n, P n) ↔ SubsetInduction z s) ∧
    -- 3 fails.
    (let s : Fin 3 → Fin 3 := ![1, 2, 0];
      s 2 = 0 ∧ Function.Injective s ∧ ∀ P : Fin 3 → Prop, P 0 → (∀ n, P n → P (s n)) → ∀ n, P n) ∧
    -- 4 fails.
    (let s : Fin 3 → Fin 3 := ![1, 2, 1];
      s 0 = s 2 ∧ (∀ n, s n ≠ 0) ∧ ∀ P : Fin 3 → Prop, P 0 → (∀ n, P n → P (s n)) → ∀ n, P n) ∧
    -- 5 fails.
    ((∀ n, extra n ≠ some 0) ∧ Function.Injective extra ∧ extra none = none ∧
      (∀ n, extra (some n) = some (n + 1)) ∧ ∃ A : Set (Option ℕ), A = Set.range some ∧ some 0 ∈ A ∧
        (∀ n, n ∈ A → extra n ∈ A) ∧ A ≠ Set.univ) := by
  refine ⟨fun z s => (induction_iff z s).1, ⟨rfl, by decide, fun P h0 hs n => ?_⟩,
    ⟨rfl, by decide, fun P h0 hs n => ?_⟩, fun n => ?_, Option.map_injective Nat.succ_injective, rfl,
    fun _ => rfl, _, rfl, ⟨0, rfl⟩, ?_, fun all => ?_⟩
  · have h1 : P 1 := hs 0 h0
    have h2 : P 2 := hs 1 h1
    fin_cases n
    exacts [h0, h1, h2]
  · have h1 : P 1 := hs 0 h0
    have h2 : P 2 := hs 1 h1
    fin_cases n
    exacts [h0, h1, h2]
  · cases n with
    | none => exact nofun
    | some n => exact fun h => Nat.succ_ne_zero n (Option.some.inj h)
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  · obtain ⟨n, hn⟩ : none ∈ Set.range (some : ℕ → Option ℕ) := all ▸ Set.mem_univ _
    cases hn

/-! ### cat.numbers.sets -/

/-- (b). No repetition and no stray members. -/
def EachReachedOnce (z : N) (s : N → N) : Prop :=
  (∀ m n, m ≠ n → s^[m] z ≠ s^[n] z) ∧ ∀ x, ∃ n, s^[n] z = x

/-- Step 1. Compare with the ordinary numbers. -/
theorem noRepetition {z : N} {s : N → N} (h : Naturals (pick One z) (↾s)) {m n : ℕ} (ne : m ≠ n) :
    s^[m] z ≠ s^[n] z := by
  obtain ⟨u, hu, _⟩ := h Nums (pick One ⟨0⟩) next
  intro same
  have points : place (pick One z) (↾s) m = place (pick One z) (↾s) n :=
    ConcreteCategory.hom_ext _ _ fun _ => by rw [place_value, place_value, same]
  have value (r : ℕ) : (place (pick One (⟨0⟩ : Nums.{u})) next r .unit).down = r := by
    induction r with
    | zero => rw [place_zero]; rfl
    | succ r ih => rw [place_succ]; exact congrArg Nat.succ ih
  have images := congrArg ULift.down (types_congr_hom (coincidence hu points) .unit)
  rw [value, value] at images
  exact ne images

/-- Step 2. Compare with the part that contains only the numerals. -/
theorem noStray {z : N} {s : N → N} (h : Naturals (pick One z) (↾s)) (x : N) : ∃ n, s^[n] z = x := by
  let A : Set N := Set.range fun n => s^[n] z
  let z' : A := ⟨z, 0, rfl⟩
  let s' : A → A := fun a => ⟨s a.1, by
    obtain ⟨_, n, rfl⟩ := a
    exact ⟨n + 1, Function.iterate_succ_apply' s n z⟩⟩
  obtain ⟨u, hu, _⟩ := h A (pick One z') (↾s')
  have inclusion : Maps (pick One z') (↾s') (pick One z) (↾s) (↾(Subtype.val : A → N)) := ⟨rfl, rfl⟩
  have fixed : u ≫ (↾(Subtype.val : A → N)) = 𝟙 N :=
    (h N (pick One z) (↾s)).unique (compositeMaps hu inclusion) (identityMaps _ _)
  have value : (u x).1 = x := types_congr_hom fixed x
  rw [← value]
  exact (u x).2

/-- Step 3. Move the question to the ordinary numbers. The target may lie in any universe. -/
theorem recursion {z : N} {s : N → N} (h : EachReachedOnce z s) (Y : Type w) (j : Y) (g : Y → Y) :
    ∃! u : N → Y, u z = j ∧ ∀ x, u (s x) = g (u x) := by
  let ν : ℕ → N := fun n => s^[n] z
  have step (n : ℕ) : ν (n + 1) = s (ν n) := Function.iterate_succ_apply' s n z
  have inj : Function.Injective ν := fun m n same => by
    by_contra ne
    exact h.1 m n ne same
  let e : ℕ ≃ N := Equiv.ofBijective ν ⟨inj, h.2⟩
  have key (u : N → Y) : (u z = j ∧ ∀ x, u (s x) = g (u x)) ↔
      ((u ∘ ν) 0 = j ∧ ∀ n, (u ∘ ν) (n + 1) = g ((u ∘ ν) n)) := by
    constructor
    · exact fun hu => ⟨hu.1, fun n => (congrArg u (step n)).trans (hu.2 _)⟩
    · refine fun hr => ⟨hr.1, fun x => ?_⟩
      obtain ⟨n, rfl⟩ := h.2 x
      exact (congrArg u (step n)).symm.trans (hr.2 n)
  obtain ⟨r, hr, only⟩ := Arche.Recursion.iterator j g
  have undo : (r ∘ e.symm) ∘ ν = r := funext fun n => congrArg r (e.symm_apply_apply n)
  refine ⟨r ∘ e.symm, (key _).mpr ?_, fun u hu => ?_⟩
  · rw [undo]
    exact hr
  · have same : u ∘ ν = r := only _ ((key u).mp hu)
    funext x
    calc
      u x = u (ν (e.symm x)) := congrArg u (e.apply_symm_apply x).symm
      _ = r (e.symm x) := congrFun same _

/-- Step 4. (b) implies (c). -/
theorem toPostulates {z : N} {s : N → N} (h : EachReachedOnce z s) : Postulates z s := by
  have next (n : ℕ) : s (s^[n] z) = s^[n + 1] z := (Function.iterate_succ_apply' s n z).symm
  refine ⟨fun x hx => ?_, fun x y same => ?_, fun P h0 hs x => ?_⟩
  · obtain ⟨n, rfl⟩ := h.2 x
    rw [next] at hx
    exact h.1 (n + 1) 0 (Nat.succ_ne_zero n) hx
  · obtain ⟨m, rfl⟩ := h.2 x
    obtain ⟨n, rfl⟩ := h.2 y
    rw [next, next] at same
    have eq : m = n := by
      by_contra ne
      exact h.1 (m + 1) (n + 1) (by omega) same
    rw [eq]
  · obtain ⟨n, rfl⟩ := h.2 x
    induction n with
    | zero => exact h0
    | succ n ih => rw [← next]; exact hs _ ih

/-- Step 5. (c) implies (b). -/
theorem ofPostulates {z : N} {s : N → N} (h : Postulates z s) : EachReachedOnce z s := by
  have next (n : ℕ) : s (s^[n] z) = s^[n + 1] z := (Function.iterate_succ_apply' s n z).symm
  -- Remove one `s` on both sides, `m` times.
  have remove : ∀ m k, s^[m] z = s^[m + k] z → z = s^[k] z := by
    intro m k
    induction m with
    | zero => exact fun e => by rwa [Nat.zero_add] at e
    | succ m ih =>
      intro e
      rw [show m + 1 + k = m + k + 1 by omega, ← next, ← next] at e
      exact ih (h.cancel _ _ e)
  have different {m n : ℕ} (lt : m < n) : s^[m] z ≠ s^[n] z := fun same => by
    have e := remove m (n - m) (by rwa [show m + (n - m) = n by omega])
    rw [show n - m = n - m - 1 + 1 by omega, ← next] at e
    exact h.notSuccessor _ e.symm
  constructor
  · intro m n ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact different lt
    · exact (different gt).symm
  · have all := (induction_iff z s).1.mp h.induction (Set.range fun n => s^[n] z) ⟨0, rfl⟩ (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, (next n).symm⟩)
    exact fun x => (all ▸ Set.mem_univ x : x ∈ Set.range fun n => s^[n] z)

/-- cat.numbers.sets.proof. For (a) the targets lie in the universe of `N`. The last conjunct says that
the property then holds for targets in any universe. -/
theorem sets (z : N) (s : N → N) :
    (Naturals (pick One z) (↾s) ↔ EachReachedOnce z s) ∧ (EachReachedOnce z s ↔ Postulates z s) ∧
    (EachReachedOnce z s → ∀ (Y : Type w) (j : Y) (g : Y → Y), ∃! u : N → Y, u z = j ∧ ∀ x, u (s x) = g (u x)) :=
  ⟨⟨fun h => ⟨fun _ _ ne => noRepetition h ne, noStray h⟩, fun h => (setNaturals z s).mpr (recursion h)⟩,
    ⟨toPostulates, ofPostulates⟩, fun h => recursion h⟩

/-- cat.numbers.sets, the example of a stray member. -/
theorem stray :
    (∀ (Y : Type u) (j y : Y) (g : Y → Y), g y = y →
      ∃ v : Option ℕ → Y, v (some 0) = j ∧ (∀ x, v (extra x) = g (v x)) ∧ v none = y) ∧
    ∀ b : Bool, ∃ v : Option ℕ → Bool, (v (some 0) = false ∧ ∀ x, v (extra x) = id (v x)) ∧
      (∀ n, v (some n) = false) ∧ v none = b := by
  have build {Y : Type u} (j y : Y) (g : Y → Y) (fix : g y = y) :
      ∃ v : Option ℕ → Y, (∀ n, v (some n) = g^[n] j) ∧ (∀ x, v (extra x) = g (v x)) ∧ v none = y := by
    refine ⟨fun x => x.elim y fun n => g^[n] j, fun _ => rfl, fun x => ?_, rfl⟩
    cases x with
    | none => exact fix.symm
    | some n => exact Function.iterate_succ_apply' g n j
  refine ⟨fun Y j y g fix => ?_, fun b => ?_⟩
  · obtain ⟨v, h, hs, hn⟩ := build j y g fix
    exact ⟨v, h 0, hs, hn⟩
  · refine ⟨fun x => x.elim b fun _ => false, ⟨rfl, fun x => ?_⟩, fun _ => rfl, rfl⟩
    cases x <;> rfl

end Sets

end Arche.Lessons.Category.PeanoNumbers
