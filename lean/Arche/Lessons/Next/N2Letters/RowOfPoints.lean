import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! # Free groups are residually finite: move one point along the word

Certificate for `grp.letters.row-of-points`, a proof of `grp.free.residually-finite`.

A word is a list of pairs `(x, b)`; `(x, true)` is the letter `x` and `(x, false)` its inverse. The
letter `y_i` of the prose stands at the place `k = i - 1` of the list. -/

namespace Arche.Lessons.Next.N2Letters.RowOfPoints

/-- A group is residually finite if every element `g ≠ e` has an image different from `e` in some
finite quotient. -/
def ResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ (g : G ⧸ N) ≠ 1

variable {X : Type*}

/-- Step 1. The prescriptions for the letter `x`, for a word of length `ℓ`: if `y_i = x`, then
`ℓ - i ↦ ℓ - i + 1`; if `y_i = x⁻¹`, then `ℓ - i + 1 ↦ ℓ - i`. Here `i = k + 1`. -/
def Prescribed (w : List (X × Bool)) (x : X) (p q : ℕ) : Prop :=
  ∃ k, (w[k]? = some (x, true) ∧ p + (k + 1) = w.length ∧ q = p + 1) ∨
    (w[k]? = some (x, false) ∧ q + (k + 1) = w.length ∧ p = q + 1)

/-- In a reduced word two letters that stand side by side are not inverse to each other. -/
theorem side_by_side {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) {k : ℕ} {x : X}
    {b c : Bool} (h₁ : w[k]? = some (x, b)) (h₂ : w[k + 1]? = some (x, c)) : b = c := by
  obtain ⟨l₁, e₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨l₂, e₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have := List.isChain_iff_getElem.mp hw k l₂
  rw [e₁, e₂] at this
  exact this rfl

/-- Step 2, first half: no point gets two different images. -/
theorem one_image {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) {x : X} {j q q' : ℕ}
    (h : Prescribed w x j q) (h' : Prescribed w x j q') : q = q' := by
  obtain ⟨k, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ := h <;> obtain ⟨m, ⟨a', b', c'⟩ | ⟨a', b', c'⟩⟩ := h'
  · omega
  · obtain rfl : m = k + 1 := by omega
    exact absurd (side_by_side hw a a') (by simp)
  · obtain rfl : k = m + 1 := by omega
    exact absurd (side_by_side hw a' a) (by simp)
  · omega

/-- Step 2, second half: no two different points get the same image. -/
theorem one_source {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) {x : X} {p p' j : ℕ}
    (h : Prescribed w x p j) (h' : Prescribed w x p' j) : p = p' := by
  obtain ⟨k, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ := h <;> obtain ⟨m, ⟨a', b', c'⟩ | ⟨a', b', c'⟩⟩ := h'
  · omega
  · obtain rfl : k = m + 1 := by omega
    exact absurd (side_by_side hw a' a) (by simp)
  · obtain rfl : m = k + 1 := by omega
    exact absurd (side_by_side hw a a') (by simp)
  · omega

/-- Step 2, the completion: an injective map from one subset of a finite set to another can be
completed to a permutation, because what is left over on both sides has the same number of points. -/
theorem complete {P : Type*} [Finite P] (R : P → P → Prop)
    (image : ∀ p q q', R p q → R p q' → q = q') (source : ∀ p p' q, R p q → R p' q → p = p') :
    ∃ π : Equiv.Perm P, ∀ p q, R p q → π p = q := by
  classical
  have := Fintype.ofFinite P
  let D := {p // ∃ q, R p q}
  let I := {q // ∃ p, R p q}
  let m : D → I := fun p => ⟨p.2.choose, p.1, p.2.choose_spec⟩
  have bij : Function.Bijective m := by
    constructor
    · intro p p' h
      have e : p.2.choose = p'.2.choose := congrArg Subtype.val h
      exact Subtype.ext (source _ _ _ p.2.choose_spec (e ▸ p'.2.choose_spec))
    · rintro ⟨q, p, h⟩
      exact ⟨⟨p, q, h⟩, Subtype.ext (image p _ _ (Exists.choose_spec (⟨q, h⟩ : ∃ q, R p q)) h)⟩
  let e : D ≃ I := Equiv.ofBijective m bij
  have left : Fintype.card {p // ¬ ∃ q, R p q} = Fintype.card {q // ¬ ∃ p, R p q} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    congr 1
    exact Fintype.card_congr e
  refine ⟨Equiv.subtypeCongr e (Fintype.equivOfCardEq left), fun p q h => ?_⟩
  have hp : ∃ q, R p q := ⟨q, h⟩
  rw [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_pos (p := fun p => ∃ q, R p q) hp]
  exact image p _ _ hp.choose_spec h

/-- Step 2: for each letter `x` there is a permutation of the points `0, …, ℓ` with all the values
prescribed for `x`; for a letter that does not occur in the word it is the identity. -/
theorem permutation {w : List (X × Bool)} (hw : FreeGroup.IsReduced w) (x : X) :
    ∃ π : Equiv.Perm (Fin (w.length + 1)), (∀ p q : Fin (w.length + 1), Prescribed w x p q → π p = q) ∧
      ((∀ b, (x, b) ∉ w) → π = 1) := by
  by_cases occurs : ∀ b, (x, b) ∉ w
  · refine ⟨1, fun p q h => ?_, fun _ => rfl⟩
    obtain ⟨k, ⟨a, -⟩ | ⟨a, -⟩⟩ := h <;> exact absurd (List.mem_of_getElem? a) (occurs _)
  · obtain ⟨π, h⟩ := complete (fun p q : Fin (w.length + 1) => Prescribed w x p q)
      (fun _ _ _ h h' => Fin.ext (one_image hw h h'))
      (fun _ _ _ h h' => Fin.ext (one_source hw h h'))
    exact ⟨π, h, fun no => absurd no occurs⟩

/-- Step 3: the last `m` letters of the word carry the point `0` to the point `m`. -/
theorem walk (w : List (X × Bool)) (π : X → Equiv.Perm (Fin (w.length + 1)))
    (hπ : ∀ x, ∀ p q : Fin (w.length + 1), Prescribed w x p q → π x p = q) (m : ℕ) (hm : m ≤ w.length) :
    (FreeGroup.lift π (FreeGroup.mk (w.drop (w.length - m))) 0 : Fin (w.length + 1)) =
      ⟨m, by omega⟩ := by
  induction m with
  | zero => simp [← FreeGroup.one_eq_mk]
  | succ m ih =>
    have lt : w.length - (m + 1) < w.length := by omega
    rw [List.drop_eq_getElem_cons lt, show w.length - (m + 1) + 1 = w.length - m by omega,
      ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, Equiv.Perm.mul_apply, ih (by omega)]
    rcases hy : w[w.length - (m + 1)] with ⟨x, b⟩
    have hy' : w[w.length - (m + 1)]? = some (x, b) := by rw [List.getElem?_eq_getElem lt, hy]
    cases b
    · have := hπ x ⟨m + 1, by omega⟩ ⟨m, by omega⟩
        ⟨_, .inr ⟨hy', by simp only; omega, rfl⟩⟩
      simp only [FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Bool.cond_false]
      rw [Equiv.Perm.inv_eq_iff_eq, this]
    · simpa [FreeGroup.lift_mk] using hπ x ⟨m, by omega⟩ ⟨m + 1, by omega⟩
        ⟨_, .inl ⟨hy', by simp only; omega, rfl⟩⟩

/-- Steps 1 to 3 together: for an element `g ≠ e`, a reduced word of length `ℓ ≥ 1`, there is a
homomorphism to the permutations of `ℓ + 1` points whose value at `g` sends the first point to the
last one, and these are different. -/
theorem moves_a_point [DecidableEq X] (g : FreeGroup X) (hg : g ≠ 1) :
    ∃ f : FreeGroup X →* Equiv.Perm (Fin (g.toWord.length + 1)),
      f g 0 = Fin.last _ ∧ f g ≠ 1 := by
  have pos : g.toWord.length ≠ 0 := fun h =>
    hg (FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h))
  choose π hπ _ using permutation (FreeGroup.isReduced_toWord (x := g))
  have key := walk g.toWord π hπ g.toWord.length le_rfl
  rw [Nat.sub_self, List.drop_zero, FreeGroup.mk_toWord] at key
  refine ⟨FreeGroup.lift π, key, fun h => ?_⟩
  rw [h] at key
  exact pos (congrArg Fin.val key).symm

/-- `grp.letters.row-of-points`: every free group is residually finite. The finite quotient is the
quotient by the kernel of the homomorphism to the permutations of the points `0, …, ℓ`. -/
theorem free_residually_finite (X : Type*) : ResiduallyFinite (FreeGroup X) := by
  classical
  intro g hg
  obtain ⟨f, -, hf⟩ := moves_a_point g hg
  refine ⟨f.ker, inferInstance,
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).symm.toEquiv, fun h => hf ?_⟩
  exact MonoidHom.mem_ker.mp ((QuotientGroup.eq_one_iff g).mp h)

/-- The remark. For `g = a b a⁻¹ b⁻¹` there are five points, and the prescriptions are `1 ↦ 0` and
`2 ↦ 3` for `b`, and `2 ↦ 1` and `3 ↦ 4` for `a`. Here `a = true` and `b = false`. -/
theorem remark (p q : ℕ) :
    let w : List (Bool × Bool) := [(true, true), (false, true), (true, false), (false, false)]
    (Prescribed w false p q ↔ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3)) ∧
      (Prescribed w true p q ↔ (p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 4)) := by
  intro w
  constructor <;> constructor
  all_goals try
    (rintro ⟨k, h⟩
     have : k < 4 := by
       rcases h with ⟨a, -⟩ | ⟨a, -⟩ <;> exact (List.getElem?_eq_some_iff.mp a).1
     interval_cases k <;> simp [w] at h <;> omega)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨3, by simp [w]⟩, ⟨1, by simp [w]⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨2, by simp [w]⟩, ⟨0, by simp [w]⟩]

end Arche.Lessons.Next.N2Letters.RowOfPoints
