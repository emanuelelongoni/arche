import Arche.Lessons.Nonstandard.Shared
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Sym.Sym2

/-!
Ramsey's theorem for pairs from one infinite number. The colouring is a function on all unordered
pairs of natural numbers; only its values at pairs of different positive numbers are used.
-/

open Filter
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.Ramsey
noncomputable section

variable {U : Ultrafilter ℕ} {r : ℕ}

/-- The pairs `(m, n)` of different positive integers with `c(m, n) = i`, as a subset of `ℝ²`. -/
def colour (c : Sym2 ℕ → Fin r) (i : Fin r) : Set (Fin 2 → ℝ) :=
  {v | ∃ m n : ℕ, v = ![(m : ℝ), n] ∧ 0 < m ∧ 0 < n ∧ m ≠ n ∧ c s(m, n) = i}

/-- The set `Aᵢ` of the positive integers `n` for which `{n, N}` has the colour `i`, where the
colouring is extended to `*ℕ`. -/
def A (c : Sym2 ℕ → Fin r) (N : Hyper U) (i : Fin r) : Set ℕ :=
  {n | 0 < n ∧ ![((n : ℝ) : Hyper U), N] ∈ starT (colour c i)}

/-- `Aᵢ` as a set of real numbers. -/
abbrev real (S : Set ℕ) : Set ℝ := (fun n : ℕ => (n : ℝ)) '' S

lemma mem_colour (c : Sym2 ℕ → Fin r) (i : Fin r) (m n : ℕ) :
    ![(m : ℝ), n] ∈ colour c i ↔ 0 < m ∧ 0 < n ∧ m ≠ n ∧ c s(m, n) = i := by
  refine ⟨?_, fun h => ⟨m, n, rfl, h⟩⟩
  rintro ⟨m', n', e, h⟩
  have h0 : m = m' := Nat.cast_injective (R := ℝ) (by simpa using congrFun e 0)
  have h1 : n = n' := Nat.cast_injective (R := ℝ) (by simpa using congrFun e 1)
  rwa [h0, h1]

/-- What `n ∈ Aᵢ` says for `N = [k]`. -/
lemma mem_A (c : Sym2 ℕ → Fin r) (k : ℕ → ℕ) (i : Fin r) (n : ℕ) :
    n ∈ A c (mk (fun j => (k j : ℝ)) : Hyper U) i ↔
      0 < n ∧ ∀ᶠ j in (U : Filter ℕ), 0 < k j ∧ n ≠ k j ∧ c s(n, k j) = i := by
  have e : (![((n : ℝ) : Hyper U), mk fun j => (k j : ℝ)] : Fin 2 → Hyper U) =
      tuple ![fun _ => (n : ℝ), fun j => (k j : ℝ)] := by funext i; fin_cases i <;> rfl
  refine and_congr_right fun hn => ?_
  rw [e, mem_starT]
  refine eventually_congr (Eventually.of_forall fun j => ?_)
  have e2 : (fun i => (![fun _ => (n : ℝ), fun j => (k j : ℝ)] : Fin 2 → ℕ → ℝ) i j) =
      ![(n : ℝ), k j] := by funext i; fin_cases i <;> rfl
  rw [e2, mem_colour]
  exact and_iff_right hn

/-- If finitely many sets divide a set into parts, their extensions divide its extension. -/
lemma parts {B : Fin r → Set ℝ} {P : Set ℝ} (h : ∀ x ∈ P, ∃! i, x ∈ B i) {x : Hyper U}
    (hx : x ∈ star P) : ∃! i, x ∈ star (B i) := by
  obtain ⟨a, rfl⟩ := exists_rep x
  have h1 : ∀ᶠ n in (U : Filter ℕ), ∃ i, a n ∈ B i :=
    (mem_star.mp hx).mono fun n hn => (h _ hn).exists
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ n in (U : Filter ℕ), a n ∈ B i := by
    by_contra! hc
    have h2 := eventually_all.mpr hc
    obtain ⟨n, ⟨i, hi⟩, hn⟩ := (h1.and h2).exists
    exact hn i hi
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨n, hn, h1, h2⟩ := ((mem_star.mp hx).and (Eventually.and hj hi)).exists
  exact (h _ hn).unique h1 h2

/-- The sets `A₁, …, Aᵣ` divide the positive integers into parts. -/
lemma divide (c : Sym2 ℕ → Fin r) {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) (n : ℕ)
    (hn : 0 < n) : ∃! i, n ∈ A c N i := by
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  -- the pairs `{n, x}` with `x > n` have exactly one colour, and `N > n`
  have h := parts (U := U) (B := fun i => real {x | 0 < x ∧ n ≠ x ∧ c s(n, x) = i})
    (P := real {x | n < x}) ?_ (x := mk fun j => (k j : ℝ)) ?_
  · obtain ⟨i, h1, h2⟩ := h
    have e : ∀ i, (mk (fun j => (k j : ℝ)) : Hyper U) ∈
        star (real {x | 0 < x ∧ n ≠ x ∧ c s(n, x) = i}) ↔
          n ∈ A c (mk (fun j => (k j : ℝ)) : Hyper U) i := by
      intro i
      rw [mem_A, mem_star, and_iff_right hn]
      exact eventually_congr (Eventually.of_forall fun j => Nat.cast_injective.mem_set_image)
    exact ⟨i, (e i).mp h1, fun j hj => h2 j ((e j).mpr hj)⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨c s(n, x), ⟨x, ⟨hn.trans hx, (ne_of_lt hx), rfl⟩, rfl⟩, ?_⟩
    intro j hj
    exact ((Nat.cast_injective.mem_set_image).mp hj).2.2.symm
  · exact mem_star.mpr ((mk_lt.mp (lt_of_infinite hN hi n)).mono fun j hj =>
      ⟨k j, Nat.cast_lt.mp hj, rfl⟩)

/-- Step 1: there is exactly one `i` with `N ∈ *Aᵢ`. -/
theorem step1 (c : Sym2 ℕ → Fin r) {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) :
    ∃! i, N ∈ star (real (A c N i)) := by
  refine parts (P := real {n | 0 < n}) ?_ ?_
  · rintro _ ⟨n, hn, rfl⟩
    simpa only [real, Nat.cast_injective.mem_set_image] using divide c hN hi n hn
  · obtain ⟨k, rfl⟩ := exists_nat_rep hN
    exact mem_star.mpr ((mk_lt.mp (lt_of_infinite hN hi 0)).mono fun j hj =>
      ⟨k j, Nat.cast_pos.mp hj, rfl⟩)

/-- Step 2: for finitely many elements of `Aᵢ` there is a larger `m ∈ Aᵢ` that has the colour `i`
with all of them. `N` has these properties, so `kⱼ` has them for almost all `j`. -/
theorem step2 (c : Sym2 ℕ → Fin r) {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) {i : Fin r}
    (hA : N ∈ star (real (A c N i))) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ A c N i) :
    ∃ m ∈ A c N i, ∀ n ∈ s, n < m ∧ c s(n, m) = i := by
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  -- it is in `*Aᵢ`
  have h1 : ∀ᶠ j in (U : Filter ℕ), k j ∈ A c (mk fun j => (k j : ℝ) : Hyper U) i :=
    (mem_star.mp hA).mono fun j hj => (Nat.cast_injective.mem_set_image).mp hj
  -- it is larger than each of the elements, and its pairs with them have the colour `i`
  have h2 : ∀ᶠ j in (U : Filter ℕ), ∀ n ∈ s, n < k j ∧ c s(n, k j) = i :=
    (eventually_all_finset s).mpr fun n hn =>
      ((mk_lt.mp (lt_of_infinite hN hi n)).and ((mem_A c k i n).mp (hs n hn)).2).mono
        fun j hj => ⟨Nat.cast_lt.mp hj.1, hj.2.2.2⟩
  obtain ⟨j, h3, h4⟩ := (h1.and h2).exists
  exact ⟨k j, h3, h4⟩

/-- `x.logic.nonstandard.ramsey.solution`. There is exactly one colour `i` with `N ∈ *Aᵢ`, and for
this `i` there are `n₁ < n₂ < ⋯` in `Aᵢ` all of whose pairs have the colour `i`; so they form an
infinite set as required. -/
theorem ramsey (c : Sym2 ℕ → Fin r) {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) :
    (∃! i, N ∈ star (real (A c N i))) ∧ ∀ i, N ∈ star (real (A c N i)) →
      (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ j, f j ∈ A c N i) ∧ ∀ j k, j < k → c s(f j, f k) = i) ∧
      ∃ S : Set ℕ, S.Infinite ∧ S ⊆ A c N i ∧ (∀ n ∈ S, 0 < n) ∧
        ∀ m ∈ S, ∀ n ∈ S, m ≠ n → c s(m, n) = i := by
  refine ⟨step1 c hN hi, fun i hA => ?_⟩
  -- Step 3: use the second step again and again
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists (· ∈ A c N i)
    (fun n m => n < m ∧ c s(n, m) = i) (step2 c hN hi hA)
  have mono : StrictMono f := fun j k h => (hr j k h).1
  refine ⟨⟨f, mono, hf, fun j k h => (hr j k h).2⟩, Set.range f,
    Set.infinite_range_of_injective mono.injective, ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact hf j
  · rintro _ ⟨j, rfl⟩; exact (hf j).1
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
    rcases lt_or_gt_of_ne (fun e => h (congrArg f e)) with h1 | h1
    · exact (hr j k h1).2
    · rw [Sym2.eq_swap]; exact (hr k j h1).2

/-- The statement on the integers alone. -/
theorem exists_infinite_set (c : Sym2 ℕ → Fin r) : ∃ i, ∃ S : Set ℕ, S.Infinite ∧
    (∀ n ∈ S, 0 < n) ∧ ∀ m ∈ S, ∀ n ∈ S, m ≠ n → c s(m, n) = i := by
  obtain ⟨U, hU⟩ := exists_free
  obtain ⟨N, hN, hi⟩ := exists_infinite hU
  obtain ⟨⟨i, h, -⟩, h2⟩ := ramsey c hN hi
  obtain ⟨S, h3, -, h4⟩ := (h2 i h).2
  exact ⟨i, S, h3, h4⟩

end
end Arche.Lessons.Nonstandard.Ramsey
