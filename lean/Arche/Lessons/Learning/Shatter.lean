import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-!
# Shattered sets, the dimension of a class and its growth function

The definitions of `prob.learning.shatter`, for a class `C` of subsets of any type `X`.
-/

namespace Arche.Lessons.Learning.Shatter

variable {X : Type*}

/-- The trace of a class on a set: all sets `A ∩ S` with `A` in the class. -/
def trace (C : Set (Set X)) (S : Set X) : Set (Set X) := {B | ∃ A ∈ C, A ∩ S = B}

/-- The class shatters the finite set `S`: every subset of `S` belongs to the trace. -/
def Shatters (C : Set (Set X)) (S : Finset X) : Prop :=
  ∀ B : Set X, B ⊆ S → B ∈ trace C S

/-- No shattered set has more than `d` elements. -/
def DimLE (C : Set (Set X)) (d : ℕ) : Prop := ∀ S : Finset X, Shatters C S → S.card ≤ d

/-- The dimension is `d`: this is the greatest size of a shattered set. -/
def DimEq (C : Set (Set X)) (d : ℕ) : Prop :=
  (∃ S : Finset X, Shatters C S ∧ S.card = d) ∧ DimLE C d

/-- The dimension is infinite: there are shattered sets with arbitrarily many elements. -/
def DimInfinite (C : Set (Set X)) : Prop := ∀ d : ℕ, ∃ S : Finset X, Shatters C S ∧ d ≤ S.card

/-- The growth function: the greatest number of traces on a set with at most `n` points.
That the supremum is a maximum is `growth_isGreatest`. -/
noncomputable def growth (C : Set (Set X)) (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset X, S.card ≤ n ∧ (trace C S).ncard = k}

/-- The class of sets `{h = 1}` that belongs to a class of functions with two values. -/
def setsOf (H : Set (X → Bool)) : Set (Set X) := {A | ∃ h ∈ H, {x | h x = true} = A}

/-- The vectors of membership of the points `x i` in the members of the class. -/
def patterns {ι : Type*} (C : Set (Set X)) (x : ι → X) : Set (ι → Prop) :=
  {v | ∃ A ∈ C, (fun i => x i ∈ A) = v}

theorem trace_subset (C : Set (Set X)) (S : Set X) : trace C S ⊆ 𝒫 S := by
  rintro _ ⟨A, _, rfl⟩
  exact Set.inter_subset_right

theorem trace_finite (C : Set (Set X)) (S : Finset X) : (trace C (S : Set X)).Finite :=
  S.finite_toSet.finite_subsets.subset (trace_subset C S)

theorem trace_ncard_le (C : Set (Set X)) (S : Finset X) :
    (trace C (S : Set X)).ncard ≤ 2 ^ S.card := by
  rw [← Set.ncard_coe_finset S, ← Set.ncard_powerset _ S.finite_toSet]
  exact Set.ncard_le_ncard (trace_subset C S) S.finite_toSet.finite_subsets

/-- A shattered set has all `2 ^ |S|` traces, and only a shattered set has. -/
theorem shatters_iff_ncard (C : Set (Set X)) (S : Finset X) :
    Shatters C S ↔ (trace C (S : Set X)).ncard = 2 ^ S.card := by
  constructor
  · intro h
    have : trace C (S : Set X) = 𝒫 (S : Set X) := (trace_subset C S).antisymm fun B hB => h B hB
    rw [this, Set.ncard_powerset _ S.finite_toSet, Set.ncard_coe_finset]
  · intro h B hB
    have : trace C (S : Set X) = 𝒫 (S : Set X) := by
      apply Set.eq_of_subset_of_ncard_le (trace_subset C S) _ S.finite_toSet.finite_subsets
      rw [h, Set.ncard_powerset _ S.finite_toSet, Set.ncard_coe_finset]
    rw [this]
    exact hB

/-- Every subset of a shattered set is shattered. -/
theorem Shatters.mono {C : Set (Set X)} {S T : Finset X} (h : Shatters C S) (hT : T ⊆ S) :
    Shatters C T := by
  intro B hB
  obtain ⟨A, hA, e⟩ := h B (hB.trans (Finset.coe_subset.2 hT))
  refine ⟨A, hA, ?_⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    rw [← e]
    exact ⟨h1, hT h2⟩
  · intro hx
    have h' := hx
    rw [← e] at h'
    exact ⟨h'.1, hB hx⟩

/-- The empty set is shattered by every nonempty class. -/
theorem shatters_empty {C : Set (Set X)} (hC : C.Nonempty) : Shatters C ∅ := by
  obtain ⟨A, hA⟩ := hC
  intro B hB
  refine ⟨A, hA, ?_⟩
  have : B = ∅ := by simpa using hB
  simp [this]

theorem DimInfinite.exists_card_eq {C : Set (Set X)} (h : DimInfinite C) (n : ℕ) :
    ∃ S : Finset X, Shatters C S ∧ S.card = n := by
  obtain ⟨S, hS, hn⟩ := h n
  obtain ⟨T, hT, e⟩ := Finset.exists_subset_card_eq hn
  exact ⟨T, hS.mono hT, e⟩

/-- For a nonempty class the dimension is infinite if and only if it is no number. -/
theorem dimInfinite_iff {C : Set (Set X)} (hC : C.Nonempty) :
    DimInfinite C ↔ ∀ d, ¬ DimEq C d := by
  constructor
  · rintro h d ⟨_, hd⟩
    obtain ⟨S, hS, hn⟩ := h (d + 1)
    have := hd S hS
    omega
  · intro h d
    induction d with
    | zero => exact ⟨∅, shatters_empty hC, le_rfl⟩
    | succ d ih =>
      obtain ⟨S, hS, hd⟩ := ih
      obtain ⟨T, hT, e⟩ := Finset.exists_subset_card_eq hd
      by_contra hne
      push Not at hne
      exact h d ⟨⟨T, hS.mono hT, e⟩, fun U hU => Nat.lt_succ_iff.1 (hne U hU)⟩

theorem growth_bddAbove (C : Set (Set X)) (n : ℕ) :
    BddAbove {k | ∃ S : Finset X, S.card ≤ n ∧ (trace C (S : Set X)).ncard = k} := by
  refine ⟨2 ^ n, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact (trace_ncard_le C S).trans (Nat.pow_le_pow_right two_pos hS)

/-- The growth function is a maximum, not only a supremum. -/
theorem growth_isGreatest (C : Set (Set X)) (n : ℕ) :
    IsGreatest {k | ∃ S : Finset X, S.card ≤ n ∧ (trace C (S : Set X)).ncard = k} (growth C n) :=
  ⟨Nat.sSup_mem ⟨_, ∅, by simp, rfl⟩ (growth_bddAbove C n),
    fun _ hk => le_csSup (growth_bddAbove C n) hk⟩

theorem trace_ncard_le_growth (C : Set (Set X)) {S : Finset X} {n : ℕ} (h : S.card ≤ n) :
    (trace C (S : Set X)).ncard ≤ growth C n :=
  (growth_isGreatest C n).2 ⟨S, h, rfl⟩

theorem growth_le {C : Set (Set X)} {n b : ℕ}
    (h : ∀ S : Finset X, S.card ≤ n → (trace C (S : Set X)).ncard ≤ b) : growth C n ≤ b := by
  obtain ⟨S, hS, e⟩ := (growth_isGreatest C n).1
  exact e ▸ h S hS

theorem growth_le_two_pow (C : Set (Set X)) (n : ℕ) : growth C n ≤ 2 ^ n :=
  growth_le fun S hS => (trace_ncard_le C S).trans (Nat.pow_le_pow_right two_pos hS)

theorem one_le_growth {C : Set (Set X)} (hC : C.Nonempty) (n : ℕ) : 1 ≤ growth C n := by
  obtain ⟨A, hA⟩ := hC
  refine le_trans ?_ (trace_ncard_le_growth C (S := ∅) (n := n) (by simp))
  exact (Set.ncard_pos (trace_finite C ∅)).2 ⟨_, A, hA, rfl⟩

theorem growth_mono (C : Set (Set X)) {m n : ℕ} (h : m ≤ n) : growth C m ≤ growth C n :=
  growth_le fun _ hS => trace_ncard_le_growth C (hS.trans h)

theorem patterns_finite {ι : Type*} [Finite ι] (C : Set (Set X)) (x : ι → X) :
    (patterns C x).Finite := Set.toFinite _

/-- Points `x i`, which may be repeated, see at most `growth C n` different patterns, where `n`
is the number of the indices. -/
theorem patterns_ncard_le_growth {ι : Type*} [Fintype ι] (C : Set (Set X)) (x : ι → X) :
    (patterns C x).ncard ≤ growth C (Fintype.card ι) := by
  classical
  set S : Finset X := Finset.univ.image x
  have hS : S.card ≤ Fintype.card ι := Finset.card_image_le
  have e : patterns C x = (fun B : Set X => fun i => x i ∈ B) '' trace C (S : Set X) := by
    ext v
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨A ∩ S, ⟨A, hA, rfl⟩, ?_⟩
      funext i
      simp [S]
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      refine ⟨A, hA, ?_⟩
      funext i
      simp [S]
  rw [e]
  exact (Set.ncard_image_le (trace_finite C S)).trans (trace_ncard_le_growth C hS)

/-- A class of functions shatters `S` if and only if every labelling of `S` is attained. -/
theorem shatters_setsOf_iff (H : Set (X → Bool)) (S : Finset X) :
    Shatters (setsOf H) S ↔ ∀ b : X → Bool, ∃ h ∈ H, ∀ t ∈ S, h t = b t := by
  constructor
  · intro h b
    obtain ⟨_, ⟨f, hf, rfl⟩, e⟩ := h {t | t ∈ S ∧ b t = true} fun t ht => ht.1
    refine ⟨f, hf, fun t ht => ?_⟩
    have := Set.ext_iff.1 e t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, ht, and_true, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · classical
    intro h B hB
    obtain ⟨f, hf, e⟩ := h fun t => decide (t ∈ B)
    refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : f t = true := h1
      rw [e t h2] at h3
      simpa using h3
    · intro ht
      refine ⟨?_, hB ht⟩
      change f t = true
      rw [e t (hB ht)]
      simpa using ht

/-- The example of `prob.learning.shatter`: the intervals of the line have the dimension `2`. -/
theorem intervals_dimEq : DimEq {A : Set ℝ | A.OrdConnected} 2 := by
  constructor
  · refine ⟨{0, 1}, ?_, by simp⟩
    intro B hB
    have h01 : ∀ z ∈ B, z = 0 ∨ z = 1 := fun z hz => by simpa using hB hz
    by_cases h0 : (0 : ℝ) ∈ B <;> by_cases h1 : (1 : ℝ) ∈ B
    · refine ⟨Set.univ, Set.ordConnected_univ, ?_⟩
      ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.univ_inter, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl) <;> assumption, h01 z⟩
    · refine ⟨Set.Iic 0, Set.ordConnected_Iic, ?_⟩
      ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_inter_iff, Set.mem_Iic,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · exact h0
        · norm_num at h
      · intro hz
        rcases h01 z hz with rfl | rfl
        · simp
        · exact absurd hz h1
    · refine ⟨Set.Ici 1, Set.ordConnected_Ici, ?_⟩
      ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · norm_num at h
        · exact h1
      · intro hz
        rcases h01 z hz with rfl | rfl
        · exact absurd hz h0
        · simp
    · refine ⟨∅, Set.ordConnected_empty, ?_⟩
      ext z
      simp only [Set.empty_inter, Set.mem_empty_iff_false, false_iff]
      intro hz
      rcases h01 z hz with rfl | rfl <;> contradiction
  · intro S hS
    by_contra hc
    obtain ⟨T, hT, e⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    -- three points `r < s < t`: an interval that contains `r` and `t` contains `s`
    let g := T.orderEmbOfFin e
    have hrs : g 0 < g 1 := g.strictMono (by decide)
    have hst : g 1 < g 2 := g.strictMono (by decide)
    have hg : ∀ i, g i ∈ T := fun i => T.orderEmbOfFin_mem e i
    obtain ⟨A, hA, e'⟩ := hS.mono hT {g 0, g 2} (by
      rintro z (rfl | rfl) <;> exact hg _)
    have hr : g 0 ∈ A ∩ (T : Set ℝ) := by rw [e']; simp
    have ht : g 2 ∈ A ∩ (T : Set ℝ) := by rw [e']; simp
    have hs : g 1 ∈ A ∩ (T : Set ℝ) := ⟨(show A.OrdConnected from hA).out hr.1 ht.1 ⟨hrs.le, hst.le⟩, hg 1⟩
    rw [e'] at hs
    rcases hs with h | h
    · exact hrs.ne' h
    · exact hst.ne h

end Arche.Lessons.Learning.Shatter
