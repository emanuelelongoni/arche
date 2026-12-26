import Mathlib


namespace Arche.Lessons.Astra.TreatisesHalvesZero.Shared

open Finset
variable {α : Type*} [DecidableEq α]

/-- An abstract simplicial surface. Each side occurs twice. Connectivity is
expressed by the impossibility of a nonconstant two-colouring constant on
each simplex. The same test on the opposite edges in a vertex link makes
the degree-two link a single cycle. -/
structure Surface (α : Type*) [DecidableEq α] where
  F : Finset (Finset α)
  inhabited : F.Nonempty
  tri : ∀ t ∈ F, t.card = 3
  twice : ∀ e : Finset α, e.card = 2 → (∃ t ∈ F, e ⊆ t) →
    (F.filter fun t => e ⊆ t).card = 2
  connected : ∀ p : α → Prop, (∀ t ∈ F, ∀ x ∈ t, ∀ y ∈ t, p x ↔ p y) →
    ∀ t ∈ F, ∀ x ∈ t, ∀ s ∈ F, ∀ y ∈ s, p x ↔ p y
  link : ∀ v, ∀ p : α → Prop,
    (∀ t ∈ F, v ∈ t → ∀ x ∈ t, x ≠ v → ∀ y ∈ t, y ≠ v → (p x ↔ p y)) →
    ∀ t ∈ F, v ∈ t → ∀ x ∈ t, x ≠ v → ∀ s ∈ F, v ∈ s → ∀ y ∈ s, y ≠ v → (p x ↔ p y)

namespace Surface
variable (S : Surface α)
def V := S.F.biUnion id
def E := S.F.biUnion (powersetCard 2)
def chi : ℤ := S.V.card - (S.E.card : ℤ) + S.F.card
def star (v : α) := S.F.filter fun t => v ∈ t
def valence (v : α) := (S.star v).card
lemma vertex {t} (ht : t ∈ S.F) : t ⊆ S.V := fun _v hv => mem_biUnion.mpr ⟨t,ht,hv⟩
lemma memV {v} : v ∈ S.V ↔ ∃ t ∈ S.F, v ∈ t := mem_biUnion
lemma memE {e} : e ∈ S.E ↔ e.card = 2 ∧ ∃ t ∈ S.F, e ⊆ t := by
  simp only [E,mem_biUnion,mem_powersetCard]
  grind
lemma edges {t} (ht : t ∈ S.F) : S.E.filter (· ⊆ t) = powersetCard 2 t := by
  ext e
  rw [mem_filter,memE,mem_powersetCard]
  grind
lemma count : 3 * S.F.card = 2 * S.E.card := by
  have b := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S.F) (t := S.E) (fun t e => e ⊆ t)
  simp only [bipartiteAbove,bipartiteBelow] at b
  rw [sum_congr rfl (g := fun _ => 3) (fun t ht => by
        rw [S.edges ht,card_powersetCard,S.tri _ ht]; rfl),
      sum_congr (s₁ := S.E) rfl (g := fun _ => 2) (fun e he =>
        S.twice e (S.memE.mp he).1 (S.memE.mp he).2)] at b
  simpa [mul_comm] using b
lemma twiceChi : 2 * S.chi = 2 * (S.V.card : ℤ) - S.F.card := by
  have h : 3 * (S.F.card : ℤ) = 2 * S.E.card := by exact_mod_cast S.count
  unfold chi
  omega
lemma exchange {M : Type*} [AddCommMonoid M] (w : Finset α → α → M) :
    ∑ v ∈ S.V, ∑ t ∈ S.star v, w t v = ∑ t ∈ S.F, ∑ v ∈ t, w t v := by
  simp only [star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (S.vertex ht)]

theorem halves_share (w : Finset α → α → ℝ)
    (hw : ∀ t ∈ S.F, ∑ v ∈ t, w t v = 1/2) :
    3 * S.F.card = 2 * S.E.card ∧
    (S.chi : ℝ) = S.V.card - (S.F.card : ℝ)/2 ∧
    (∑ v ∈ S.V, (1 - ∑ t ∈ S.star v, w t v)) = (S.chi : ℝ) := by
  have e : 2 * (S.chi : ℝ) = 2 * S.V.card - S.F.card := by exact_mod_cast S.twiceChi
  refine ⟨S.count,by linarith,?_⟩
  rw [sum_sub_distrib,S.exchange w,sum_congr (s₁ := S.F) rfl hw]
  simp only [sum_const,nsmul_eq_mul]
  linarith
end Surface

end Arche.Lessons.Astra.TreatisesHalvesZero.Shared
