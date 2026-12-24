import Arche.Lessons.Matchings.Flow

/-! Cuts of undirected networks. `cap c S` is the capacity from `S` to its complement. -/

namespace Arche.Lessons.NetworkFlows.Uncrossing
open Finset Arche.Lessons.Matchings.Flow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two properties in part (a). -/
structure CutFunction (d : Finset V → ℝ) : Prop where
  compl : ∀ S, d S = d Sᶜ
  submod : ∀ S T, d (S ∩ T) + d (S ∪ T) ≤ d S + d T

/-- `S` contains exactly one of `u` and `v`. -/
def Separates (S : Finset V) (u v : V) : Prop := ¬ (u ∈ S ↔ v ∈ S)

/-- `S` divides `R`: both parts of `R` are nonempty. -/
def Divides (S R : Finset V) : Prop := (R ∩ S).Nonempty ∧ (R \ S).Nonempty

/-- The smallest value of a set that separates `u` and `v`; see `lam_least`. -/
noncomputable def lam (d : Finset V → ℝ) (u v : V) : ℝ := sInf (d '' {S | Separates S u v})

omit [Fintype V] [DecidableEq V] in
lemma separates_singleton {u v : V} (h : u ≠ v) : Separates {u} u v := by
  simp [Separates, h.symm]

omit [Fintype V] [DecidableEq V] in
lemma separates_symm {S : Finset V} {u v : V} (h : Separates S u v) : Separates S v u :=
  fun e => h e.symm

lemma separates_compl {S : Finset V} {u v : V} (h : Separates S u v) : Separates Sᶜ u v := by
  simpa [Separates, not_iff_not] using h

omit [DecidableEq V] in
/-- The number `lam d u v` is attained and is a lower bound. -/
lemma lam_least (d : Finset V → ℝ) {u v : V} (h : u ≠ v) :
    IsLeast (d '' {S | Separates S u v}) (lam d u v) :=
  have fin : (d '' {S | Separates S u v}).Finite := Set.toFinite _
  ⟨Set.Nonempty.csInf_mem ⟨_, {u}, separates_singleton h, rfl⟩ fin,
    fun _ hx => csInf_le fin.bddBelow hx⟩

omit [DecidableEq V] in
lemma lam_le (d : Finset V → ℝ) {u v : V} {S : Finset V} (h : Separates S u v) :
    lam d u v ≤ d S :=
  (lam_least d (by rintro rfl; exact h Iff.rfl)).2 ⟨S, h, rfl⟩

omit [DecidableEq V] in
lemma lam_attained (d : Finset V → ℝ) {u v : V} (h : u ≠ v) :
    ∃ S, Separates S u v ∧ d S = lam d u v := (lam_least d h).1

omit [Fintype V] [DecidableEq V] in
lemma lam_symm (d : Finset V → ℝ) (u v : V) : lam d u v = lam d v u := by
  unfold lam
  congr 2
  ext S
  exact ⟨separates_symm, separates_symm⟩

/-- `d(S)` counts `c x y` once for each pair with `x ∈ S` and `y ∉ S`. -/
lemma cap_count (c : V → V → ℝ) (S : Finset V) :
    cap c S = ∑ x, ∑ y, if x ∈ S ∧ y ∉ S then c x y else 0 := by
  have row (x : V) : (∑ y, if x ∈ S ∧ y ∉ S then c x y else 0) =
      if x ∈ S then ∑ y ∈ Sᶜ, c x y else 0 := by
    by_cases h : x ∈ S
    · simp only [h, true_and, ite_true, ← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    · simp [h]
  simp [cap, row]

/-- Step 1. The first property uses symmetry, the second one compares how often each pair counts. -/
theorem cutFunction {c : V → V → ℝ} (nonneg : ∀ x y, 0 ≤ c x y) (symm : ∀ x y, c x y = c y x) :
    CutFunction (cap c) := by
  constructor
  · intro S
    unfold cap
    rw [compl_compl, sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => symm x y
  · intro S T
    simp only [cap_count, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have := nonneg x y
    by_cases a : x ∈ S <;> by_cases b : x ∈ T <;> by_cases e : y ∈ S <;> by_cases f : y ∈ T <;>
      simp [a, b, e, f, this]

/-- Step 2: a cheapest cut for `u` and `v` inside the cheapest division. -/
theorem inside {d : Finset V → ℝ} (hd : CutFunction d) {U R : Finset V} (hU : Divides U R)
    (cheapest : ∀ S, Divides S R → d U ≤ d S) {u v : V} (hu : u ∈ R ∩ U) (hv : v ∈ R ∩ U)
    (ne : u ≠ v) : ∃ W ⊆ U, Separates W u v ∧ d W = lam d u v := by
  obtain ⟨s, hs⟩ := hU.2
  obtain ⟨hsR, hsU⟩ := mem_sdiff.mp hs
  -- We may assume that `s` is not in `S`.
  obtain ⟨S, sep, val, out⟩ : ∃ S, Separates S u v ∧ d S = lam d u v ∧ s ∉ S := by
    obtain ⟨S, sep, val⟩ := lam_attained d ne
    by_cases h : s ∈ S
    · exact ⟨Sᶜ, separates_compl sep, by rw [← hd.compl, val], by simpa using h⟩
    · exact ⟨S, sep, val, h⟩
  have sepW : Separates (S ∩ U) u v := by
    simpa [Separates, (mem_inter.mp hu).2, (mem_inter.mp hv).2] using sep
  have div : Divides (S ∪ U) R :=
    ⟨⟨u, by simp [(mem_inter.mp hu).1, (mem_inter.mp hu).2]⟩, ⟨s, by simp [hsR, hsU, out]⟩⟩
  have big := cheapest _ div
  have sub := hd.submod S U
  exact ⟨S ∩ U, inter_subset_right, sepW, le_antisymm (by linarith) (lam_le d sepW)⟩

/-- comb.flows.uncrossing.proof. Part (a) for the capacity of cuts, and part (b) for every
function with the two properties. -/
theorem uncrossing :
    (∀ c : V → V → ℝ, (∀ x y, 0 ≤ c x y) → (∀ x y, c x y = c y x) → ∀ S T : Finset V,
      cap c S = cap c Sᶜ ∧ cap c (S ∩ T) + cap c (S ∪ T) ≤ cap c S + cap c T) ∧
    ∀ d : Finset V → ℝ, (∀ S, d S = d Sᶜ) → (∀ S T, d (S ∩ T) + d (S ∪ T) ≤ d S + d T) →
      ∀ U R : Finset V, Divides U R → (∀ S, Divides S R → d U ≤ d S) →
      ∀ u ∈ R ∩ U, ∀ v ∈ R ∩ U, u ≠ v →
        ∃ W ⊆ U, Separates W u v ∧ d W = lam d u v ∧
          IsLeast (d '' {S | Separates S u v}) (d W) := by
  refine ⟨fun c h0 hs S T => ⟨(cutFunction h0 hs).compl S, (cutFunction h0 hs).submod S T⟩, ?_⟩
  intro d h1 h2 U R hU hmin u hu v hv ne
  obtain ⟨W, sub, sep, val⟩ := inside ⟨h1, h2⟩ hU hmin hu hv ne
  exact ⟨W, sub, sep, val, val ▸ lam_least d ne⟩

end Arche.Lessons.NetworkFlows.Uncrossing
