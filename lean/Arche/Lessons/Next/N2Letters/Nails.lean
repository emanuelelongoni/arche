import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-! # A picture on `n` nails: a new nail and its commutator

Certificate for `grp.letters.nails.proof`. A word is a list of pairs `(x, b)`; `(x, true)` is the
letter `x` and `(x, false)` its inverse. `FreeGroup.invRev u` is the formal inverse of the word `u`,
and `FreeGroup.mk u` is the element of the free group with the word `u`. -/

namespace Arche.Lessons.Next.N2Letters.Nails

open FreeGroup (IsReduced invRev)

variable {X Y : Type*}

/-- The word `u v u⁻¹ v⁻¹`, written out and not reduced. -/
def commutator (u v : List (X × Bool)) : List (X × Bool) := u ++ (v ++ (invRev u ++ invRev v))

theorem mk_commutator (u v : List (X × Bool)) : FreeGroup.mk (commutator u v) =
    FreeGroup.mk u * FreeGroup.mk v * (FreeGroup.mk u)⁻¹ * (FreeGroup.mk v)⁻¹ := by
  simp [commutator, FreeGroup.inv_mk, FreeGroup.mul_mk]

theorem length_commutator (u v : List (X × Bool)) :
    (commutator u v).length = 2 * u.length + 2 * v.length := by
  simp only [commutator, List.length_append, FreeGroup.invRev_length]
  omega

/-- The letters of the inverse word are those of the word. -/
theorem mem_invRev {u : List (X × Bool)} {a : X × Bool} (h : a ∈ invRev u) :
    ∃ b, (a.1, b) ∈ u := by
  simp only [invRev, List.mem_reverse, List.mem_map] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c.2, hc⟩

theorem reduced_invRev {u : List (X × Bool)} (h : IsReduced u) : IsReduced (invRev u) := by
  classical
  rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev, h.reduce_eq]

theorem reduced_map {f : X → Y} (hf : Function.Injective f) {u : List (X × Bool)}
    (h : IsReduced u) : IsReduced (u.map fun a => (f a.1, a.2)) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  exact h.imp fun a b hab e => hab (hf e)

/-- If the reduced words `u`, `v` are not empty and have no letter in common, then `u v u⁻¹ v⁻¹` is
reduced: at each of the three junctions two different letters meet. -/
theorem reduced_commutator {u v : List (X × Bool)} (hu : IsReduced u) (hv : IsReduced v)
    (nu : u ≠ []) (nv : v ≠ []) (apart : ∀ a ∈ u, ∀ b ∈ v, a.1 ≠ b.1) :
    IsReduced (commutator u v) := by
  have nu' : invRev u ≠ [] := by simpa [invRev] using nu
  have ne {a b : X × Bool} (ha : ∃ c, (a.1, c) ∈ u) (hb : ∃ c, (b.1, c) ∈ v) : a.1 ≠ b.1 := by
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    have := apart _ hc _ hd
    exact this
  refine List.isChain_append.mpr ⟨hu, List.isChain_append.mpr ⟨hv, List.isChain_append.mpr
    ⟨reduced_invRev hu, reduced_invRev hv, ?_⟩, ?_⟩, ?_⟩
  · intro a ha b hb e
    exact absurd e (ne (mem_invRev (List.mem_of_mem_getLast? ha))
      (mem_invRev (List.mem_of_mem_head? hb)))
  · intro a ha b hb e
    rw [List.head?_append_of_ne_nil _ nu'] at hb
    exact absurd e.symm (ne (mem_invRev (List.mem_of_mem_head? hb))
      ⟨a.2, List.mem_of_mem_getLast? ha⟩)
  · intro a ha b hb e
    rw [List.head?_append_of_ne_nil _ nv] at hb
    exact absurd e (ne ⟨a.2, List.mem_of_mem_getLast? ha⟩ ⟨b.2, List.mem_of_mem_head? hb⟩)

/-- A reduced word that is not empty is not `e`. -/
theorem ne_one {u : List (X × Bool)} (hu : IsReduced u) (nu : u ≠ []) : FreeGroup.mk u ≠ 1 := by
  classical
  intro h
  apply nu
  rw [← hu.reduce_eq, ← FreeGroup.toWord_mk, h, FreeGroup.toWord_one]

section Kill

variable [DecidableEq X] [DecidableEq Y]

/-- The homomorphism that sends the letter `i` to `e` and every other letter to itself. -/
def kill (i : X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift fun j => if j = i then 1 else FreeGroup.of j

theorem kill_self (i : X) : kill i (FreeGroup.of i) = 1 := by simp [kill]

theorem kill_other {i j : X} (h : j ≠ i) : kill i (FreeGroup.of j) = FreeGroup.of j := by
  simp [kill, h]

omit [DecidableEq X] in
/-- After a renaming `f` of the letters, a letter outside the image of `f` does not occur. -/
theorem kill_absent (f : X → Y) {i : Y} (h : ∀ j, f j ≠ i) (g : FreeGroup X) :
    kill i (FreeGroup.map f g) = FreeGroup.map f g := by
  have : (kill i).comp (FreeGroup.map f) = FreeGroup.map f := by
    ext j
    simp [kill_other (h j)]
  exact DFunLike.congr_fun this g

/-- Renaming the letters is compatible with replacing one of them by `e`. -/
theorem kill_present {f : X → Y} (hf : Function.Injective f) (i : X) (g : FreeGroup X) :
    kill (f i) (FreeGroup.map f g) = FreeGroup.map f (kill i g) := by
  have : (kill (f i)).comp (FreeGroup.map f) = (FreeGroup.map f).comp (kill i) := by
    ext j
    by_cases h : j = i
    · subst h
      simp [kill_self]
    · simp [kill_other h, kill_other fun e => h (hf e)]
  exact DFunLike.congr_fun this g

end Kill

/-- The words of the prose: `word n` is `w_{n+1}`, a word in the letters `x₁, …, x_{n+1}`, which are
the elements `0, …, n` of `Fin (n + 1)`. The first is `x₁`; the next is `w x w⁻¹ x⁻¹` with the new
letter `x`. -/
def word : (n : ℕ) → List (Fin (n + 1) × Bool)
  | 0 => [(0, true)]
  | n + 1 => commutator ((word n).map fun a => (a.1.castSucc, a.2)) [(Fin.last (n + 1), true)]

theorem mk_word_succ (n : ℕ) : FreeGroup.mk (word (n + 1)) =
    FreeGroup.map Fin.castSucc (FreeGroup.mk (word n)) * FreeGroup.of (Fin.last (n + 1)) *
      (FreeGroup.map Fin.castSucc (FreeGroup.mk (word n)))⁻¹ *
      (FreeGroup.of (Fin.last (n + 1)))⁻¹ := by
  rw [word, mk_commutator, FreeGroup.map.mk]
  rfl

/-- Step 1. The words are reduced and not empty, by induction. -/
theorem reduced (n : ℕ) : IsReduced (word n) ∧ word n ≠ [] := by
  induction n with
  | zero => exact ⟨FreeGroup.IsReduced.singleton, by simp [word]⟩
  | succ n ih =>
    refine ⟨reduced_commutator (reduced_map (Fin.castSucc_injective _) ih.1)
      FreeGroup.IsReduced.singleton (by simpa using ih.2) (by simp) ?_, by simp [word, commutator]⟩
    intro a ha b hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    obtain rfl := List.mem_singleton.mp hb
    exact (Fin.castSucc_lt_last _).ne

/-- Step 1. The length: `2 (3 · 2^(n-1) - 2) + 2 = 3 · 2^n - 2`. -/
theorem length (n : ℕ) : (word n).length = 3 * 2 ^ n - 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : 0 < 2 ^ n := by positivity
    rw [word, length_commutator, List.length_map, ih, List.length_singleton, pow_succ]
    omega

/-- Step 2. Replace the letter `i` by `e`. If `i` is the new letter, `w e w⁻¹ e = e` is left. If it is
an old one, `w` becomes `e` by the claim for `n`, and `e x e x⁻¹ = e` is left. -/
theorem falls (n : ℕ) (i : Fin (n + 1)) : kill i (FreeGroup.mk (word n)) = 1 := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact kill_self 0
  | succ n ih =>
    rw [mk_word_succ, map_mul, map_mul, map_mul, map_inv, map_inv]
    induction i using Fin.lastCases with
    | last =>
      rw [kill_absent _ (fun j => (Fin.castSucc_lt_last j).ne), kill_self]
      group
    | cast i =>
      rw [kill_present (Fin.castSucc_injective _), ih, kill_other (Fin.castSucc_lt_last i).ne',
        map_one]
      group

/-- `grp.letters.nails.proof`. With `N = n + 1` nails: (a) `w_N` is a reduced word of length
`3 · 2^(N-1) - 2`, and it is not `e`; (b) every homomorphism that sends one letter to `e` and the
others to themselves sends `w_N` to `e`. Last, the example
`w₃ = a b a⁻¹ b⁻¹ c b a b⁻¹ a⁻¹ c⁻¹`, of length `10`. -/
theorem nails :
    (∀ n, IsReduced (word n) ∧ (word n).length = 3 * 2 ^ n - 2 ∧ FreeGroup.mk (word n) ≠ 1 ∧
      ∀ i, kill i (FreeGroup.mk (word n)) = 1) ∧
    word 2 = [(0, true), (1, true), (0, false), (1, false), (2, true),
      (1, true), (0, true), (1, false), (0, false), (2, false)] ∧ (word 2).length = 10 :=
  ⟨fun n => ⟨(reduced n).1, length n, ne_one (reduced n).1 (reduced n).2, falls n⟩, by decide,
    by decide⟩

end Arche.Lessons.Next.N2Letters.Nails
