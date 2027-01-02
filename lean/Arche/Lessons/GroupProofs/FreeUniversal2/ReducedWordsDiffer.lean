import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.ReducedWordsDiffer

open FreeGroup

variable {X : Type*} [DecidableEq X]

/-- The word `xⁿ`: `|n|` letters `x` if `n ≥ 0`, and `|n|` letters `x⁻¹` if `n < 0`. -/
def powerWord (x : X) (n : ℤ) : List (X × Bool) := List.replicate n.natAbs (x, decide (0 ≤ n))

/-- The `n`-th power of `x` in `F(X)` is the word `xⁿ`. -/
theorem toWord_pow_symbol (x : X) (n : ℤ) : (of x ^ n).toWord = powerWord x n :=
  toWord_of_zpow x n

omit [DecidableEq X] in
/-- The words `xⁿ` are all different. -/
theorem powerWord_injective (x : X) : Function.Injective (powerWord x) := by
  intro m n h
  have hl : m.natAbs = n.natAbs := by simpa [powerWord] using congrArg List.length h
  by_cases hm : m.natAbs = 0
  · omega
  have hs : decide (0 ≤ m) = decide (0 ≤ n) := by
    have h1 : (x, decide (0 ≤ m)) ∈ powerWord x n := h ▸ List.mem_replicate.mpr ⟨hm, rfl⟩
    exact congrArg Prod.snd (List.eq_of_mem_replicate h1)
  have : 0 ≤ m ↔ 0 ≤ n := decide_eq_decide.mp hs
  omega

omit [DecidableEq X] in
/-- In a reduced word in the one symbol `x` all letters are equal. -/
theorem letters_equal {x : X} {w : List (X × Bool)} (hw : IsReduced w) (hx : ∀ p ∈ w, p.1 = x) :
    ∃ b, ∀ p ∈ w, p = (x, b) := by
  induction w with
  | nil => exact ⟨true, by simp⟩
  | cons p w ih =>
    cases w with
    | nil => exact ⟨p.2, by rintro q hq; rw [List.mem_singleton.mp hq, ← hx p (by simp)]⟩
    | cons q w =>
      obtain ⟨hpq, hw'⟩ := isReduced_cons_cons.mp hw
      obtain ⟨b, hb⟩ := ih hw' fun r hr => hx r (List.mem_cons_of_mem _ hr)
      refine ⟨b, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · have hq := hb q (by simp)
        have h1 := hx r (by simp)
        exact Prod.ext h1 ((hpq (by rw [h1, hq])).trans (by rw [hq]))
      · exact hb r hr

/-- A word all of whose letters are the same letter `(x, b)` represents a power of `x`. -/
theorem eq_zpow_of_letters {x : X} {b : Bool} {g : FreeGroup X}
    (h : ∀ p ∈ g.toWord, p = (x, b)) : ∃ n : ℤ, g = of x ^ n := by
  have hr := List.eq_replicate_iff.mpr ⟨rfl, h⟩
  cases b
  · by_cases h0 : g.toWord.length = 0
    · exact ⟨0, toWord_injective (by rw [List.length_eq_zero_iff.mp h0]; simp)⟩
    · refine ⟨-(g.toWord.length : ℤ), toWord_injective ?_⟩
      rw [toWord_pow_symbol, powerWord, Int.natAbs_neg, Int.natAbs_natCast,
        show decide (0 ≤ -(g.toWord.length : ℤ)) = false from decide_eq_false (by omega)]
      exact hr
  · refine ⟨g.toWord.length, toWord_injective ?_⟩
    rw [toWord_pow_symbol, powerWord, Int.natAbs_natCast,
      show decide (0 ≤ (g.toWord.length : ℤ)) = true by simp]
    exact hr

/-- If `xw = wx` as words, then every letter of `w` is `x`: compare letter by letter. -/
theorem letters_of_shift {A : Type*} {a : A} {w : List A} (h : a :: w = w ++ [a]) :
    ∀ p ∈ w, p = a := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact ih h p hp

/-- First case of statement 3: `w` neither begins nor ends with `x⁻¹`. -/
theorem case_neither {x : X} {w : FreeGroup X} (h : w * of x = of x * w)
    (h1 : w.toWord.head? ≠ some (x, false)) (h2 : w.toWord.getLast? ≠ some (x, false)) :
    ∃ n : ℤ, w = of x ^ n := by
  have h' := congrArg toWord h
  rw [← mk_eq_of, toWord_mk_mul_eq, toWord_mul_mk_eq, Bool.not_true, ite_eq_right h1,
    ite_eq_right h2, List.concat_eq_append] at h'
  exact eq_zpow_of_letters (letters_of_shift h'.symm)

/-- Statement 3: the elements commuting with a symbol `x` are the powers of `x`. -/
theorem commutes_iff (x : X) (w : FreeGroup X) :
    w * of x = of x * w ↔ ∃ n : ℤ, w = of x ^ n := by
  constructor
  swap
  · rintro ⟨n, rfl⟩
    exact ((Commute.refl (of x)).zpow_left n).eq
  intro h
  by_cases h1 : w.toWord.head? = some (x, false) <;>
    by_cases h2 : w.toWord.getLast? = some (x, false)
  · -- `w` begins and ends with `x⁻¹`: pass to `w⁻¹`
    have hinv : w⁻¹ * of x = of x * w⁻¹ := (Commute.inv_left (show Commute w (of x) from h)).eq
    obtain ⟨m, hm⟩ := case_neither hinv
      (by rw [toWord_inv, invRev, List.head?_reverse, List.getLast?_map, h2]; simp)
      (by rw [toWord_inv, invRev, List.getLast?_reverse, List.head?_map, h1]; simp)
    exact ⟨-m, by rw [zpow_neg, ← hm, inv_inv]⟩
  · -- exactly one of the two: the lengths of the two products differ
    exfalso
    have h' := congrArg (List.length ∘ toWord) h
    simp only [Function.comp_apply, ← mk_eq_of, toWord_mk_mul_eq, toWord_mul_mk_eq, Bool.not_true,
      ite_eq_right h2, ite_eq_left h1, List.length_concat, List.length_tail] at h'
    omega
  · exfalso
    have h' := congrArg (List.length ∘ toWord) h
    simp only [Function.comp_apply, ← mk_eq_of, toWord_mk_mul_eq, toWord_mul_mk_eq, Bool.not_true,
      ite_eq_left h2, ite_eq_right h1, List.length_dropLast, List.length_cons] at h'
    omega
  · exact case_neither h h1 h2

/-- `grp.free.free-group-small-rank.proof-reduced-words-differ`. The four statements, for the
group of reduced words `F(X)`; `g.toWord` is the reduced word that is the element `g`. -/
theorem small_rank (X : Type*) [DecidableEq X] :
    -- 1. no symbols: the only element is the empty word
    (IsEmpty X → Nat.card (FreeGroup X) = 1 ∧ ∀ g : FreeGroup X, g.toWord = []) ∧
    -- 2. one symbol `x`: the elements are the words `xⁿ`, and `n ↦ xⁿ` is an isomorphism from `ℤ`
    (∀ x : X, (∀ y, y = x) →
      (∀ n : ℤ, (of x ^ n).toWord = powerWord x n) ∧
      (∀ g : FreeGroup X, ∃! n : ℤ, g.toWord = powerWord x n) ∧
      ∃ e : Multiplicative ℤ ≃* FreeGroup X, ∀ n : ℤ, e (Multiplicative.ofAdd n) = of x ^ n) ∧
    -- 3. the elements that commute with `x` are the powers of `x`
    (∀ (x : X) (w : FreeGroup X), w * of x = of x * w ↔ ∃ n : ℤ, w = of x ^ n) ∧
    -- 4. two symbols: not abelian, trivial centre
    ((∃ x y : X, x ≠ y) →
      (¬ ∀ a b : FreeGroup X, a * b = b * a) ∧ Subgroup.center (FreeGroup X) = ⊥) := by
  refine ⟨fun _ => ?_, fun x hx => ?_, commutes_iff, ?_⟩
  · have hnil (g : FreeGroup X) : g.toWord = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun p _ => isEmptyElim p.1
    refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩, hnil⟩
    exact toWord_injective ((hnil a).trans (hnil b).symm)
  · have hpow (g : FreeGroup X) : ∃ n : ℤ, g = of x ^ n := by
      obtain ⟨b, hb⟩ := letters_equal (isReduced_toWord (x := g)) fun p _ => hx p.1
      exact eq_zpow_of_letters hb
    have hinj : Function.Injective fun n : ℤ => (of x ^ n : FreeGroup X) := fun m n h =>
      powerWord_injective x (by
        rw [← toWord_pow_symbol, ← toWord_pow_symbol]; exact congrArg toWord h)
    refine ⟨toWord_pow_symbol x, fun g => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ := hpow g
      exact ⟨n, toWord_pow_symbol x n, fun m hm =>
        powerWord_injective x (hm.symm.trans (toWord_pow_symbol x n))⟩
    · refine ⟨MulEquiv.ofBijective (zpowersHom _ (of x)) ⟨fun a b h => ?_, fun g => ?_⟩,
        fun n => rfl⟩
      · exact hinj h
      · obtain ⟨n, rfl⟩ := hpow g
        exact ⟨Multiplicative.ofAdd n, rfl⟩
  · rintro ⟨x, y, hxy⟩
    constructor
    · intro h
      have h' := congrArg toWord (h (of x) (of y))
      rw [← mk_eq_of, ← mk_eq_of, toWord_mk_mul_eq, toWord_mk_mul_eq] at h'
      simp [toWord_mk, hxy] at h'
    · rw [Subgroup.eq_bot_iff_forall]
      intro w hw
      rw [Subgroup.mem_center_iff] at hw
      obtain ⟨m, hm⟩ := (commutes_iff x w).mp (hw (of x)).symm
      obtain ⟨n, hn⟩ := (commutes_iff y w).mp (hw (of y)).symm
      by_contra hw1
      have hm0 : m ≠ 0 := by rintro rfl; exact hw1 (by simpa using hm)
      -- a letter of the word `xᵐ = yⁿ` is a power of `x` and of `y`
      have h1 : (x, decide (0 ≤ m)) ∈ powerWord y n := by
        rw [← toWord_pow_symbol, ← hn, hm, toWord_pow_symbol]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      exact hxy (congrArg Prod.fst (List.eq_of_mem_replicate h1))

end Arche.Lessons.GroupProofs.FreeUniversal2.ReducedWordsDiffer
