import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Arche.Lessons.QSeries.FalseThirteen

/-- The number of the partitions of `n`. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- `δ` is the number with `0 < δ < l` and `24 δ ≡ 1` modulo `l`. -/
def IsDelta (l δ : ℕ) : Prop := 0 < δ ∧ δ < l ∧ 24*δ ≡ 1 [MOD l]

instance (l δ : ℕ) : Decidable (IsDelta l δ) := by unfold IsDelta; infer_instance

/-- The refuted claim, for every prime `l ≥ 5`. -/
def Claim : Prop := ∀ l : ℕ, l.Prime → 5 ≤ l → ∀ δ, IsDelta l δ → ∀ n, l ∣ p (l*n+δ)

/-- The eleven partitions of six in the order of the atom. -/
def listed : List (Multiset ℕ) :=
  [{6}, {5,1}, {4,2}, {4,1,1}, {3,3}, {3,2,1}, {3,1,1,1}, {2,2,2}, {2,2,1,1}, {2,1,1,1,1},
    {1,1,1,1,1,1}]

lemma listed_nodup : listed.Nodup := by decide +kernel

/-- The search through the lists in descending order, by the number of parts. -/
lemma search (t : List ℕ) (ord : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x) (sum : t.sum = 6) :
    (t : Multiset ℕ) ∈ listed := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.pairwise_cons, List.mem_cons, List.sum_cons, List.sum_nil, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at ord pos sum
  · omega
  · obtain rfl : a = 6 := by omega
    decide
  · have : a ≤ 5 := by omega
    have : 3 ≤ a := by omega
    obtain rfl : b = 6-a := by omega
    interval_cases a <;> decide
  · have : a ≤ 4 := by omega
    have : 2 ≤ a := by omega
    have : b ≤ 3 := by omega
    have : 1 ≤ b := by omega
    obtain rfl : c = 6-a-b := by omega
    interval_cases a <;> interval_cases b <;> first | omega | decide
  · have : a ≤ 3 := by omega
    have : 2 ≤ a := by omega
    obtain rfl : c = 1 := by omega
    obtain rfl : d = 1 := by omega
    obtain rfl : b = 4-a := by omega
    interval_cases a <;> decide
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    decide
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by omega
    decide
  · omega

/-- Every partition of six is in the list, and every entry is a partition of six. -/
lemma complete : (Finset.univ : Finset (Nat.Partition 6)).image Nat.Partition.parts =
    listed.toFinset := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨q, rfl⟩
    have e : (q.parts.sort (· ≥ ·) : Multiset ℕ) = q.parts := Multiset.sort_eq _ _
    rw [← e]
    apply search _ (Multiset.pairwise_sort _ _)
    · intro x hx
      exact q.parts_pos ((Multiset.mem_sort _).mp hx)
    · rw [← Multiset.sum_coe, e, q.parts_sum]
  · intro h
    have all : ∀ m ∈ listed, (∀ x ∈ m, 0 < x) ∧ m.sum = 6 := by decide
    exact ⟨⟨m, fun {i} hi => (all m h).1 i hi, (all m h).2⟩, rfl⟩

lemma p_six : p 6 = 11 := by
  have inj : Function.Injective (Nat.Partition.parts (n := 6)) := fun _ _ => Nat.Partition.ext
  rw [p, ← Finset.card_univ, ← Finset.card_image_of_injective _ inj, complete,
    List.toFinset_card_of_nodup listed_nodup]
  rfl

/-- nt.q-series.false-thirteen.witness. The values of `δ` for 5, 7, 11 and 13, each the only one,
the eleven partitions of six, and the failure of the claim at `l = 13`, `n = 0`. -/
theorem witness :
    (∀ δ, IsDelta 5 δ ↔ δ = 4) ∧ (∀ δ, IsDelta 7 δ ↔ δ = 5) ∧ (∀ δ, IsDelta 11 δ ↔ δ = 6) ∧
    (∀ δ, IsDelta 13 δ ↔ δ = 6) ∧
    (Finset.univ : Finset (Nat.Partition 6)).image Nat.Partition.parts = listed.toFinset ∧
    p 6 = 11 ∧ ¬ 13 ∣ p (13*0+6) ∧ ¬ Claim := by
  have unique (l d : ℕ) (hd : IsDelta l d) (h : ∀ δ < l, IsDelta l δ → δ = d) (δ : ℕ) :
      IsDelta l δ ↔ δ = d := ⟨fun g => h δ g.2.1 g, fun g => g ▸ hd⟩
  have t := unique 13 6 (by decide) (by decide)
  have no : ¬ 13 ∣ p (13*0+6) := by rw [show 13*0+6 = 6 from rfl, p_six]; decide
  exact ⟨unique 5 4 (by decide) (by decide), unique 7 5 (by decide) (by decide),
    unique 11 6 (by decide) (by decide), t, complete, p_six, no,
    fun claim => no (claim 13 (by decide) (by decide) 6 ((t 6).mpr rfl) 0)⟩

end Arche.Lessons.QSeries.FalseThirteen
