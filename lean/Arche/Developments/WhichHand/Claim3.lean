import Arche.Lessons.First.W1Sentences.Symmetry

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim3

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m3` of `dev.logic.sentences.symmetry.which-hand`, stated in the section
"One symmetry is enough" (the theorem, the street without end, and the red house).

Structures, isomorphisms and definable sets are those of the certificates of the atoms
`logic.sentences.isomorphism`, `logic.sentences.definable` and `logic.sentences.invariant`.
-/

/-! ### Naming every integer from one of them -/

section names
universe u v
variable {L : Language.{u, v}} (R : L.Rel 2)

/-- The formula `x < y` for the relation symbol `R`. -/
def less (x y : ℕ) : Formula L := .rel R ![.var x, .var y]

/-- "`y` comes next after `x`": `x < y`, and there is no `z` with `x < z` and `z < y`. -/
def next (x y z : ℕ) : Formula L :=
  .and (less R x y) (.not (.ex z (.and (less R x z) (less R z y))))

variable (B : ℕ → Formula L)

/-- "`x` is `n` places after the marked element", if `B x` says that `x` is the marked element. -/
def after : ℕ → ℕ → Formula L
  | 0, x => B x
  | n + 1, x => .ex (x + 1) (.and (after n (x + 1)) (next R (x + 1) x (x + 2)))

/-- "`x` is `n` places before the marked element". -/
def before : ℕ → ℕ → Formula L
  | 0, x => B x
  | n + 1, x => .ex (x + 1) (.and (before n (x + 1)) (next R x (x + 1) (x + 2)))

theorem free_less (x y : ℕ) : (less R x y).free = {x, y} := by
  ext z
  simp only [less, Formula.free, Set.mem_ofPred_eq, Fin.exists_fin_two]
  rfl

theorem free_next (x y z : ℕ) : (next R x y z).free ⊆ {x, y} := by
  intro t
  simp only [next, Formula.not, Formula.free, free_less, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  tauto

variable {R B}

theorem free_after (hB : ∀ x, (B x).free ⊆ {x}) (n x : ℕ) : (after R B n x).free ⊆ {x} := by
  induction n generalizing x with
  | zero => exact hB x
  | succ n ih =>
    rintro z ⟨h1 | h1, h2⟩
    · exact absurd (ih (x + 1) h1) h2
    · exact (free_next R _ _ _ h1).resolve_left h2

theorem free_before (hB : ∀ x, (B x).free ⊆ {x}) (n x : ℕ) : (before R B n x).free ⊆ {x} := by
  induction n generalizing x with
  | zero => exact hB x
  | succ n ih =>
    rintro z ⟨h1 | h1, h2⟩
    · exact absurd (ih (x + 1) h1) h2
    · exact (free_next R _ _ _ h1).resolve_right h2

variable {S : Str L ℤ}

theorem holds_next (hR : ∀ m, m ∈ S.rel R ↔ m 0 < m 1) {x y z : ℕ} (hx : x ≠ z) (hy : y ≠ z)
    (a : ℕ → ℤ) : (next R x y z).Holds S a ↔ a y = a x + 1 := by
  have h : ∀ (s t : ℕ) (b : ℕ → ℤ), (less R s t).Holds S b ↔ b s < b t := fun s t b => hR _
  simp only [next, Formula.not, Formula.Holds, h, update_self, update_of_ne hx, update_of_ne hy]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨a x + 1, by omega, by omega⟩
  · intro h1
    exact ⟨by omega, fun ⟨k, h2, h3⟩ => by omega⟩

theorem holds_after (hR : ∀ m, m ∈ S.rel R ↔ m 0 < m 1) {c : ℤ}
    (hB : ∀ x a, (B x).Holds S a ↔ a x = c) (n x : ℕ) (a : ℕ → ℤ) :
    (after R B n x).Holds S a ↔ a x = c + n := by
  induction n generalizing x a with
  | zero => exact (hB x a).trans (by simp)
  | succ n ih =>
    simp only [after, Formula.Holds, ih, holds_next hR (show x + 1 ≠ x + 2 by omega)
      (show x ≠ x + 2 by omega), update_self, update_of_ne (show x ≠ x + 1 by omega),
      exists_eq_left]
    push_cast
    rw [add_assoc]

theorem holds_before (hR : ∀ m, m ∈ S.rel R ↔ m 0 < m 1) {c : ℤ}
    (hB : ∀ x a, (B x).Holds S a ↔ a x = c) (n x : ℕ) (a : ℕ → ℤ) :
    (before R B n x).Holds S a ↔ a x = c - n := by
  induction n generalizing x a with
  | zero => exact (hB x a).trans (by simp)
  | succ n ih =>
    simp only [before, Formula.Holds, ih, holds_next hR (show x ≠ x + 2 by omega)
      (show x + 1 ≠ x + 2 by omega), update_self, update_of_ne (show x ≠ x + 1 by omega),
      exists_eq_left]
    push_cast
    constructor <;> intro h <;> omega

/-- If a structure on `ℤ` has the order, and one integer has a name, then every integer has one. -/
theorem all_named (hR : ∀ m, m ∈ S.rel R ↔ m 0 < m 1) {c : ℤ} (hf : ∀ x, (B x).free ⊆ {x})
    (hB : ∀ x a, (B x).Holds S a ↔ a x = c) (n : ℤ) : DefinableSet S {n} := by
  rw [definableSet_iff]
  rcases le_total c n with h | h
  · refine ⟨after R B (n - c).toNat 0, 0, free_after hf _ 0, fun a => ?_⟩
    rw [holds_after hR hB, Set.mem_singleton_iff]
    omega
  · refine ⟨before R B (c - n).toNat 0, 0, free_before hf _ 0, fun a => ?_⟩
    rw [holds_before hR hB, Set.mem_singleton_iff]
    omega

end names

/-! ### The street -/

/-- A bijection of `ℤ` that respects `<` is a shift. -/
theorem eq_shift {h : ℤ → ℤ} (hs : Surjective h) (hlt : ∀ m n, m < n ↔ h m < h n) (n : ℤ) :
    h n = n + h 0 := by
  have h1 : ∀ n, h (n + 1) = h n + 1 := by
    intro n
    have h2 := (hlt n (n + 1)).1 (by omega)
    by_contra h3
    obtain ⟨m, hm⟩ := hs (h n + 1)
    have h4 := (hlt n m).2 (by omega)
    have h5 := (hlt m (n + 1)).2 (by omega)
    omega
  induction n using Int.induction_on with
  | zero => omega
  | succ n ih => rw [h1, ih]; ring
  | pred n ih =>
    have h2 := h1 (-n - 1)
    rw [sub_add_cancel, ih] at h2
    omega

/-- The one constant "red". -/
inductive RedFn : ℕ → Type
  | red : RedFn 0

/-- The language with `<` and the constant "red". -/
def RedOrd : Language where
  Fn := RedFn
  Rel := OrdRel

/-- The street without end, with the house `c` painted red. -/
def redStr (c : ℤ) : Str RedOrd ℤ where
  fn := fun _ _ => c
  rel | .lt => {m | m 0 < m 1}

/-- The formula "`x` is the red house". -/
def isRed (x : ℕ) : Formula RedOrd := .eq (.var x) (.app RedFn.red ![])

theorem red_iso_iff (c : ℤ) (h : ℤ → ℤ) : IsIso (redStr c) (redStr c) h ↔ h = id := by
  constructor
  · intro hh
    have h1 := eq_shift hh.bij.surjective fun m n => hh.map_rel OrdRel.lt ![m, n]
    have h2 : h c = c := hh.map_fn RedFn.red ![]
    have h3 := h1 c
    funext n
    rw [h1 n, id]
    omega
  · rintro rfl
    exact ⟨bijective_id, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem red_named (c n : ℤ) : DefinableSet (redStr c) {n} := by
  refine all_named (R := OrdRel.lt) (B := isRed) (c := c) (fun _ => Iff.rfl) (fun x => ?_)
    (fun _ _ => Iff.rfl) n
  rintro z (h | ⟨i, -⟩)
  · exact h
  · exact i.elim0

/-- The claim `m3`. -/
theorem certificate.{u, v, w} :
    -- the theorem: a definable set `D` contains `m` exactly if it contains `h m`, for every symmetry `h`
    (∀ (L : Language.{u, v}) (M : Type w) (S : Str L M) (D : Set M) (h : M → M),
      DefinableSet S D → IsIso S S h → ∀ m, m ∈ D ↔ h m ∈ D) ∧
    -- `i` is not definable in `ℂ` with `0`, `1`, `+` and `·`
    ¬ DefinableSet (opStr True True ℂ) {Complex.I} ∧
    -- in `(ℤ, <)` the shifts are symmetries, and exactly the empty set and `ℤ` are definable
    ((∀ n : ℤ, IsIso (ordStr ℤ) (ordStr ℤ) fun x => x + n) ∧
      ∀ D : Set ℤ, DefinableSet (ordStr ℤ) D ↔ D = ∅ ∨ D = Set.univ) ∧
    -- with a constant for one element `c`, every single integer is definable, and the identity is the
    -- only symmetry
    ∀ c : ℤ, (∀ n : ℤ, DefinableSet (redStr c) {n}) ∧
      ∀ h : ℤ → ℤ, IsIso (redStr c) (redStr c) h ↔ h = id :=
  ⟨fun _ _ _ _ _ hD hh m => have : Nonempty _ := ⟨m⟩; invariant_set hD hh m,
    (complex_numbers.2.2.2 True).2.2.2, ⟨int_order.1, int_order.2.1⟩,
    fun c => ⟨red_named c, red_iso_iff c⟩⟩

end Arche.Developments.WhichHand.Claim3
