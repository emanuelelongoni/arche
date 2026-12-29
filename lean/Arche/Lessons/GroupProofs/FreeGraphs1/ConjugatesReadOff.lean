import Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion
import Arche.Lessons.GroupProofs.FreeWords1.Shared

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.ConjugatesReadOff

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion

universe u

variable {X : Type u} [DecidableEq X] (a b : X)

/-- `c_n = bⁿ a b⁻ⁿ`. -/
def c (n : ℤ) : FreeGroup X := of b ^ n * of a * of b ^ (-n)

/-- The reduced word `bᵏ`: a block of `|k|` letters `b` or `b⁻¹`. -/
def block (k : ℤ) : List (X × Bool) := (of b ^ k).toWord

/-- Every letter of `bᵏ` is `b` or `b⁻¹`. -/
theorem fst_of_mem_block (k : ℤ) : ∀ y ∈ block b k, y.1 = b := by
  intro y hy
  rw [block, toWord_of_zpow] at hy
  exact congrArg Prod.fst (List.eq_of_mem_replicate hy)

theorem block_ne_nil {k : ℤ} (hk : k ≠ 0) : block b k ≠ [] := by
  intro h0
  have h1 := norm_of_zpow b k
  rw [norm, show (of b ^ k).toWord = [] from h0] at h1
  exact hk (Int.natAbs_eq_zero.mp h1.symm)

theorem block_zero : block b 0 = [] := by rw [block, zpow_zero, toWord_one]

/-- The word that is left after the cancellation in a product `c_{n₁}^{±1} c_{n₂}^{±1} ⋯ c_{n_r}^{±1}`,
multiplied by `b⁻ᵐ` from the left: `b^{n₁-m} a^{±1} b^{n₂-n₁} a^{±1} ⋯ a^{±1} b^{-n_r}`. -/
def readOff : ℤ → List (ℤ × Bool) → List (X × Bool)
  | m, [] => block b (-m)
  | m, y :: l => block b (y.1 - m) ++ (a, y.2) :: readOff y.1 l

/-- The value of that word: `b⁻ⁿ` and `bⁿ'` have been combined to `b^{n'-n}`. -/
theorem mk_readOff (m : ℤ) (l : List (ℤ × Bool)) :
    mk (readOff a b m l) = of b ^ (-m) * value (c a b) l := by
  induction l generalizing m with
  | nil => rw [readOff, block, mk_toWord, value, List.map_nil, List.prod_nil, mul_one]
  | cons y l ih =>
    obtain ⟨n, e⟩ := y
    have h1 : (mk ((a, e) :: readOff a b n l) : FreeGroup X) =
        mk [(a, e)] * mk (readOff a b n l) := by rw [mul_mk]; rfl
    have h2 : value (c a b) ((n, e) :: l) =
        of b ^ n * mk [(a, e)] * of b ^ (-n) * value (c a b) l := by
      rw [value, List.map_cons, List.prod_cons]
      congr 1
      cases e
      · change (of b ^ n * of a * of b ^ (-n))⁻¹ = of b ^ n * (of a)⁻¹ * of b ^ (-n)
        simp [mul_assoc]
      · rfl
    rw [readOff, ← mul_mk, block, mk_toWord, h1, ih, h2, sub_eq_neg_add, zpow_add]
    simp only [mul_assoc]

variable {a b}

/-- The word is reduced, when the product is reduced. Between two letters `a^{±1}` with different
`n` stands the block `b^{n'-n}`, which is not empty; between two with the same `n` stands nothing, and
the signs agree. If the word is not empty, it begins with a letter `b^{±1}`, or with the first letter
`a^{±1}` if `n₁ = m`. -/
theorem readOff_reduced (hab : a ≠ b) (m : ℤ) (l : List (ℤ × Bool)) (hl : IsReduced l) :
    IsReduced (readOff a b m l) ∧ ∀ y ∈ (readOff a b m l).head?,
      y.1 = b ∨ ∃ e, l.head? = some (m, e) ∧ y = (a, e) := by
  induction l generalizing m with
  | nil =>
    exact ⟨isReduced_toWord, fun y hy =>
      Or.inl (fst_of_mem_block b _ y (List.mem_of_mem_head? hy))⟩
  | cons z l ih =>
    obtain ⟨n, e⟩ := z
    have hl' : IsReduced ([(n, e)] ++ l) := hl
    rw [isReduced_append] at hl'
    obtain ⟨h1, h2⟩ := ih n hl'.2.1
    rw [readOff]
    constructor
    · rw [isReduced_append, ← List.singleton_append, isReduced_append]
      refine ⟨isReduced_toWord, ⟨IsReduced.singleton, h1, ?_⟩, ?_⟩
      · intro x hx y hy hyx
        obtain rfl : (a, e) = x := by simpa using hx
        rcases h2 y hy with h3 | ⟨e', h3, h4⟩
        · exact hab ((congrArg Prod.fst hyx).symm.trans h3)
        · refine hl'.2.2 (n, e) (by simp) (n, e') h3 ?_
          rw [h4] at hyx
          exact Prod.ext rfl (Prod.mk.inj hyx).2
      · intro x hx y hy hyx
        obtain rfl : (a, e) = y := by simpa using hy
        have h3 := fst_of_mem_block b _ x (List.mem_of_mem_getLast? hx)
        exact hab ((congrArg Prod.fst hyx).trans h3)
    · intro y hy
      by_cases hn : n = m
      · subst hn
        rw [sub_self, block_zero, List.nil_append] at hy
        exact Or.inr ⟨e, rfl, by simpa using hy.symm⟩
      · left
        rw [List.head?_append_of_ne_nil _ (block_ne_nil b (sub_ne_zero.mpr hn))] at hy
        exact fst_of_mem_block b _ y (List.mem_of_mem_head? hy)

/-- No non-empty reduced word in the `c_n` has value `1`: its value has a reduced form that
contains a letter `a^{±1}`. -/
theorem no_relation (hab : a ≠ b) (l : List (ℤ × Bool)) (hl : IsReduced l) (hne : l ≠ []) :
    value (c a b) l ≠ 1 := by
  intro h0
  have h1 := mk_readOff a b 0 l
  rw [h0, neg_zero, zpow_zero, one_mul] at h1
  have h2 := eq_of_mk (readOff_reduced hab 0 l hl).1 IsReduced.nil h1
  cases l with
  | nil => exact hne rfl
  | cons z l => simp [readOff] at h2

omit [DecidableEq X] in
/-- `grp.free.conjugates-free-of-infinite-rank.proof-read-off-the-reduced-form`, for the statement
`grp.free.conjugate-generators-free-basis`.
Let `a ≠ b` be two symbols of `X` (for `F(a, b)`, the only two). The elements `c_n = bⁿ a b⁻ⁿ` of `F(X)`
for `n ∈ ℤ` are pairwise different and are a free basis of the subgroup that they generate. -/
theorem conjugates_free_basis (hab : a ≠ b) :
    Function.Injective (fun n : ℤ => of b ^ n * of a * of b ^ (-n)) ∧
    ∃ B : FreeGroupBasis ℤ
        (Subgroup.closure (Set.range fun n : ℤ => of b ^ n * of a * of b ^ (-n))),
      ∀ n, (B n : FreeGroup X) = of b ^ n * of a * of b ^ (-n) := by
  classical
  refine ⟨fun n m hnm => ?_, exists_basis _ (c a b) rfl (no_relation hab)⟩
  -- the word `c_n c_m⁻¹` of length two
  by_contra hne
  refine no_relation hab [(n, true), (m, false)]
    (List.isChain_pair.mpr fun h1 => (hne h1).elim) (by simp) ?_
  have h1 : c a b n = c a b m := hnm
  simp [value, h1]

/-- The case of `F(a, b)`, with `a` and `b` the two symbols of `Fin 2`. -/
example : ∃ B : FreeGroupBasis ℤ (Subgroup.closure
      (Set.range fun n : ℤ => (of 1 : FreeGroup (Fin 2)) ^ n * of 0 * of 1 ^ (-n))),
    ∀ n, (B n : FreeGroup (Fin 2)) = of 1 ^ n * of 0 * of 1 ^ (-n) :=
  (conjugates_free_basis (by decide)).2

end Arche.Lessons.GroupProofs.FreeGraphs1.ConjugatesReadOff
