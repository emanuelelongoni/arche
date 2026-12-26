import Mathlib
import Arche.Lessons.RootSystems.McKay

namespace Arche.Lessons.Astra.LevelsAboveTreatises.Nets
open Arche.Lessons.RootSystems.Dynkin Arche.Lessons.RootSystems.Extended
open Arche.Lessons.RootSystems.McKay Arche.Lessons.Induction.Support
open scoped Classical
noncomputable section

/-- Ext.A 0 is the two-vertex ring (two parallel edges), impossible in a simple graph.
The dichotomy removes cycles, four neighbours, and two forks in this order. -/
theorem excluded {V : Type*} [Fintype V] [Nonempty V] (m : V → V → ℕ)
    (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0) (hc : Conn m)
    (h : ∀ g : Ext, ¬ Contains g.m m) : ∃ g : Dyn, IsIso g.m m :=
  (dichotomy hs hz hc).resolve_left (by rintro ⟨g,hg⟩; exact h g hg)

theorem fractions (p q r : ℕ) (hp : 2 ≤ p) (hq : p ≤ q) (hr : q ≤ r) :
    1 < 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) ↔
      p = 2 ∧ (q = 2 ∨ q = 3 ∧ (r = 3 ∨ r = 4 ∨ r = 5)) := by
  have le (i j : ℕ) (hi : 0 < i) (h : i ≤ j) :
      1/(j:ℝ) ≤ 1/(i:ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  constructor
  · intro h
    by_contra hn
    rcases (show 3 ≤ p ∨ (p = 2 ∧ 4 ≤ q) ∨ (p = 2 ∧ q = 3 ∧ 6 ≤ r) by omega)
      with ha|⟨rfl,hb⟩|⟨rfl,rfl,hc⟩
    · have a := le 3 p (by decide) ha
      have b := le 3 q (by decide) (by omega)
      have c := le 3 r (by decide) (by omega)
      norm_num at *; linarith
    · have b := le 4 q (by decide) hb
      have c := le 4 r (by decide) (by omega)
      norm_num at *; linarith
    · have c := le 6 r (by decide) hc
      norm_num at *; linarith
  · rintro ⟨rfl,rfl|⟨rfl,rfl|rfl|rfl⟩⟩ <;> norm_num
    have : 0 < r := by omega
    linarith [show 0 < 1/(r:ℝ) by positivity]

theorem balance {V : Type*} [Fintype V] [Nonempty V] (m : V → V → ℕ)
    (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0) (hc : Conn m)
    (d : V → ℝ) (hd : ∀ i, 0 < d i) (h : ∀ i, 2 * d i = ∑ j, m i j * d j) :
    Q m d = 0 ∧ ∃ g : Ext, IsIso g.m m := by
  have nt : Nontrivial V := by
    by_contra! hsub
    obtain ⟨i⟩ := ‹Nonempty V›
    have ht (j) : m i j = 0 := by rw [Subsingleton.elim j i, hz]
    have eq := h i
    simp [ht] at eq
    linarith [hd i]
  constructor
  · unfold Q
    rw [Finset.mul_sum,sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*d i^2 = d i*(2*d i) by ring, h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  · obtain ⟨g,e,he,_⟩ := extended hs hz hc hd h
    exact ⟨g,e,he⟩

attribute [local instance 2000] Fintype.ofFinite
theorem matrices (G : Subgroup SU2) [Finite G] (c : G) (hc : c.1.1 = -1) :
    (∀ i : Irr ℂ G, 2 * deg i = ∑ j, mult G i j * deg j) ∧
    (∀ i, mult G i i = 0) ∧ (∀ i j, mult G i j = mult G j i) ∧
    (∑ i, Ext.E6.δ i ^ 2) = 24 ∧ (∑ i, Ext.E7.δ i ^ 2) = 48 ∧
    (∑ i, Ext.E8.δ i ^ 2) = 120 := by
  refine ⟨deg_sum G,?_,mult_symm G,order_eq .E6,order_eq .E7,order_eq .E8⟩
  intro i
  have h := mult_self_of_neg G c hc i
  rw [mult_eq] at h
  exact_mod_cast h
end
end Arche.Lessons.Astra.LevelsAboveTreatises.Nets

