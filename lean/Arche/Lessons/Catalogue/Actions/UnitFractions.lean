import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # The unit-fraction equation has finitely many solutions -/

namespace Arche.Lessons.Catalogue.Actions.UnitFractions

/-- The solutions of `q = 1 / m₁ + ⋯ + 1 / mₖ` in positive integers. -/
def Sol (q : ℚ) (k : ℕ) : Set (Fin k → ℕ) :=
  {m | (∀ i, 0 < m i) ∧ q = ∑ i, 1 / (m i : ℚ)}

/-- The last sentence of the lemma, from the finiteness: `(k, …, k)` is a solution for `q = 1`. -/
lemma greatest {k : ℕ} (hk : 1 ≤ k) (fin : (Sol 1 k).Finite) :
    ∃ M : ℕ, IsGreatest {n | ∃ m ∈ Sol 1 k, ∃ i, m i = n} M := by
  have e : {n | ∃ m ∈ Sol 1 k, ∃ i, m i = n} = ⋃ m ∈ Sol 1 k, Set.range m := by
    ext n; simp
  have hf : {n | ∃ m ∈ Sol 1 k, ∃ i, m i = n}.Finite := by
    rw [e]; exact fin.biUnion fun m _ => Set.finite_range m
  have k0 : (k : ℚ) ≠ 0 := by positivity
  have hne : {n | ∃ m ∈ Sol 1 k, ∃ i, m i = n}.Nonempty :=
    ⟨k, fun _ => k, ⟨fun _ => hk, by simp [k0]⟩, ⟨0, hk⟩, rfl⟩
  obtain ⟨M, hM, max⟩ := Set.exists_max_image _ id hf hne
  exact ⟨M, hM, max⟩

/-- A sum of at least one unit fraction is positive. -/
lemma pos_of_mem {q : ℚ} {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℕ} (hm : m ∈ Sol q k) : 0 < q := by
  rw [hm.2]
  refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have : (0 : ℚ) < m i := by exact_mod_cast hm.1 i
  positivity

/-- The equation has finitely many solutions, and for `q = 1` a largest integer occurs in them.
Proof by a bound for the smallest denominator and induction on `k`, for all `q` at once.
Atom: `grp.actions.unit-fraction-equation-finite.proof-bound-the-smallest-denominator`. -/
theorem by_smallest_denominator :
    (∀ q : ℚ, 0 < q → ∀ k : ℕ, 1 ≤ k → (Sol q k).Finite) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, IsGreatest {n | ∃ m ∈ Sol 1 k, ∃ i, m i = n} M := by
  have main : ∀ k : ℕ, 1 ≤ k → ∀ q : ℚ, 0 < q → (Sol q k).Finite := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro q _
      refine Set.Subsingleton.finite fun a ha b hb => ?_
      have h := ha.2.symm.trans hb.2
      simp only [Fin.sum_univ_one, one_div, inv_inj, Nat.cast_inj] at h
      ext i
      rw [Subsingleton.elim i 0, h]
    | succ k hk ih =>
      intro q hq
      -- choose the position of the least entry, its value, and the remaining entries
      have fin : (⋃ i : Fin (k + 1), ⋃ m ∈ {m : ℕ | m ≤ ⌊((k + 1 : ℕ) : ℚ) / q⌋₊ ∧
          0 < q - 1 / (m : ℚ)}, (Fin.insertNth (α := fun _ => ℕ) i m) ''
            Sol (q - 1 / (m : ℚ)) k).Finite := by
        refine Set.finite_iUnion fun i => Set.Finite.biUnion ?_ fun m hm => (ih _ hm.2).image _
        exact (Set.finite_Iic _).subset fun m hm => hm.1
      refine fin.subset fun m hm => ?_
      obtain ⟨i, -, least⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
      have mi : (0 : ℚ) < m i := by exact_mod_cast hm.1 i
      have rest : (fun j => m (i.succAbove j)) ∈ Sol (q - 1 / (m i : ℚ)) k := by
        refine ⟨fun j => hm.1 _, ?_⟩
        rw [hm.2, Fin.sum_univ_succAbove _ i]
        ring
      have small : q ≤ ((k + 1 : ℕ) : ℚ) / m i := by
        rw [hm.2]
        calc ∑ j, 1 / (m j : ℚ) ≤ ∑ _j : Fin (k + 1), 1 / (m i : ℚ) := by
              refine Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le mi ?_
              exact_mod_cast least j (Finset.mem_univ j)
          _ = _ := by simp [div_eq_mul_inv]
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion (x := m i) ⟨?_, pos_of_mem hk rest⟩
        ⟨_, rest, Fin.insertNth_self_removeNth i m⟩⟩
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hq, mul_comm]
      exact (le_div_iff₀ mi).mp small
  exact ⟨fun q hq k hk => main k hk q hq, fun k hk => greatest hk (main k hk 1 one_pos)⟩

/-- A sequence of natural numbers has a subsequence that is constant or strictly increasing. -/
lemma subsequence (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ((∀ a b, f (g a) = f (g b)) ∨ StrictMono (f ∘ g)) := by
  by_cases h : (Set.range f).Finite
  · -- one value occurs infinitely often
    have : ∃ v, {n | f n = v}.Infinite := by
      by_contra no
      push Not at no
      refine Set.infinite_univ (α := ℕ) ((h.biUnion fun v _ => no v).subset fun n _ => ?_)
      exact Set.mem_biUnion (Set.mem_range_self n) rfl
    obtain ⟨v, hv⟩ := this
    exact ⟨Nat.nth fun n => f n = v, Nat.nth_strictMono hv, Or.inl fun a b =>
      (Nat.nth_mem_of_infinite hv a).trans (Nat.nth_mem_of_infinite hv b).symm⟩
  · -- the values are unbounded, so there is always a later and larger one
    have next : ∀ n, ∃ m, n < m ∧ f n < f m := by
      intro n
      by_contra no
      push Not at no
      refine h ((((Set.finite_Iic n).image f).union (Set.finite_Iic (f n))).subset ?_)
      rintro _ ⟨m, rfl⟩
      rcases le_or_gt m n with le | lt
      · exact Or.inl ⟨m, le, rfl⟩
      · exact Or.inr (no m lt)
    choose s hs using next
    refine ⟨fun j => s^[j] 0, strictMono_nat_of_lt_succ fun j => ?_,
      Or.inr (strictMono_nat_of_lt_succ fun j => ?_)⟩
    · rw [Function.iterate_succ_apply']; exact (hs _).1
    · simp only [Function.comp_apply, Function.iterate_succ_apply']; exact (hs _).2

/-- The same for finitely many positions at once, treated in turn. -/
lemma common_subsequence {k : ℕ} (s : ℕ → Fin k → ℕ) (T : Finset (Fin k)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i ∈ T,
      (∀ a b, s (g a) i = s (g b) i) ∨ StrictMono fun j => s (g j) i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i T _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨g', hg', h'⟩ := subsequence fun j => s (g j) i
    refine ⟨g ∘ g', hg.comp hg', fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact h'
    · rcases h l hl with c | c
      · exact Or.inl fun a b => c _ _
      · exact Or.inr (c.comp hg')

/-- The same lemma, by passing to a subsequence of an infinite family of solutions.
Atom: `grp.actions.unit-fraction-equation-finite.proof-pass-to-a-subsequence`. -/
theorem by_subsequence :
    (∀ q : ℚ, 0 < q → ∀ k : ℕ, 1 ≤ k → (Sol q k).Finite) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, IsGreatest {n | ∃ m ∈ Sol 1 k, ∃ i, m i = n} M := by
  classical
  have main : ∀ q : ℚ, ∀ k : ℕ, (Sol q k).Finite := by
    intro q k
    by_contra inf
    let e := Set.Infinite.natEmbedding _ inf
    obtain ⟨g, hg, h⟩ := common_subsequence (fun n => (e n : Fin k → ℕ)) Finset.univ
    -- the solutions of the subsequence
    let t : ℕ → Fin k → ℕ := fun j => e (g j)
    have sol (j : ℕ) : t j ∈ Sol q k := (e (g j)).2
    let U : Finset (Fin k) := Finset.univ.filter fun i => ¬ ∀ a b, t a i = t b i
    have const {i : Fin k} (hi : i ∉ U) (a b : ℕ) : t a i = t b i := by
      have : ∀ a b, t a i = t b i := by simpa [U] using hi
      exact this a b
    have incr {i : Fin k} (hi : i ∈ U) : StrictMono fun j => t j i :=
      (h i (Finset.mem_univ i)).resolve_left (Finset.mem_filter.mp hi).2
    have nonempty : U.Nonempty := by
      by_contra no
      rw [Finset.not_nonempty_iff_eq_empty] at no
      have same : t 0 = t 1 := funext fun i => const (by simp [no]) 0 1
      exact absurd (hg.injective (e.injective (Subtype.ext same))) (by decide)
    let c : ℚ := q - ∑ i ∈ Uᶜ, 1 / (t 0 i : ℚ)
    have hc (j : ℕ) : c = ∑ i ∈ U, 1 / (t j i : ℚ) := by
      have a : ∑ i ∈ Uᶜ, 1 / (t 0 i : ℚ) = ∑ i ∈ Uᶜ, 1 / (t j i : ℚ) :=
        Finset.sum_congr rfl fun i hi => by rw [const (Finset.mem_compl.mp hi) 0 j]
      have b := Finset.sum_add_sum_compl U fun i => 1 / (t j i : ℚ)
      rw [← (sol j).2] at b
      simp only [c]
      rw [a, ← b, add_sub_cancel_right]
    have pos : 0 < c := by
      rw [hc 0]
      refine Finset.sum_pos (fun i _ => ?_) nonempty
      have : (0 : ℚ) < t 0 i := by exact_mod_cast (sol 0).1 i
      positivity
    have upper (j : ℕ) (hj : 0 < j) : c ≤ U.card / (j : ℚ) := by
      rw [hc j]
      calc ∑ i ∈ U, 1 / (t j i : ℚ) ≤ ∑ _i ∈ U, 1 / (j : ℚ) := by
            refine Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (by exact_mod_cast hj) ?_
            exact_mod_cast (incr hi).le_apply
        _ = _ := by simp [div_eq_mul_inv]
    obtain ⟨j, hj⟩ := exists_nat_gt ((U.card : ℚ) / c)
    have j0 : (0 : ℚ) < j := lt_of_le_of_lt (by positivity) hj
    have := upper j (by exact_mod_cast j0)
    rw [le_div_iff₀ j0] at this
    rw [div_lt_iff₀ pos] at hj
    linarith [mul_comm c (j : ℚ)]
  exact ⟨fun q _ k _ => main q k, fun k hk => greatest hk (main 1 k)⟩

end Arche.Lessons.Catalogue.Actions.UnitFractions
