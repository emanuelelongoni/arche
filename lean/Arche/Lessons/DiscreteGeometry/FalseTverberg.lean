import Arche.Lessons.DiscreteGeometry.Shared
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Arche.Lessons.DiscreteGeometry.FalseTverberg
open Finset

/-- The points `x i` can be divided into `r` nonempty groups whose hulls have a common point. -/
def Divides {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (r : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ I : Fin r → Finset ι, (∀ j, (I j).Nonempty) ∧ (∀ j j', j ≠ j' → Disjoint (I j) (I j')) ∧
    univ.biUnion I = univ ∧ (⋂ j, convexHull ℝ (x '' (I j : Set ι))).Nonempty

/-- `2(r-1)` different points cannot be divided: two groups consist of one point each. The
dimension plays no role in this count; the statement uses it for the line. -/
lemma line {d r : ℕ} (hr : 2 ≤ r) (x : Fin ((r - 1) * 2) → EuclideanSpace ℝ (Fin d))
    (hx : x.Injective) : ¬ Divides r x := by
  rintro ⟨I, hne, hdis, hcov, p, hp⟩
  have hcard : ∑ j, #(I j) = (r - 1) * 2 := by
    rw [← card_biUnion fun j _ j' _ h => hdis j j' h, hcov, card_univ, Fintype.card_fin]
  -- at least two groups consist of a single point
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ #(I a) = 1 ∧ #(I b) = 1 := by
    by_contra hno
    push Not at hno
    have hpos : ∀ j, 1 ≤ #(I j) := fun j => card_pos.2 (hne j)
    obtain ⟨a, ha⟩ : ∃ a, ∀ b, b ≠ a → 2 ≤ #(I b) := by
      by_cases h : ∃ a, #(I a) = 1
      · obtain ⟨a, ha⟩ := h
        exact ⟨a, fun b hb => by have := hno a b hb.symm ha; have := hpos b; omega⟩
      · push Not at h
        exact ⟨⟨0, by omega⟩, fun b _ => by have := h b; have := hpos b; omega⟩
    have h1 : ∑ b ∈ univ.erase a, 2 ≤ ∑ b ∈ univ.erase a, #(I b) :=
      sum_le_sum fun b hb => ha b (ne_of_mem_erase hb)
    rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    have h2 := add_sum_erase univ (fun j => #(I j)) (mem_univ a)
    have := hpos a
    omega
  -- these points are different
  obtain ⟨i, hi⟩ := card_eq_one.1 ha
  obtain ⟨k, hk⟩ := card_eq_one.1 hb
  rw [Set.mem_iInter] at hp
  have h1 := hp a
  have h2 := hp b
  rw [hi, coe_singleton, Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] at h1
  rw [hk, coe_singleton, Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] at h2
  have hik := hx (h1.symm.trans h2)
  have := hdis a b hab
  rw [hi, hk, hik] at this
  simp at this

/-- The vertices `0, e₁, …, e_d` of a simplex. -/
noncomputable def vertex (d : ℕ) (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun j => EuclideanSpace.single j 1) i

lemma sum_vertex {d : ℕ} (w : Fin (d + 1) → ℝ) (j : Fin d) :
    (∑ i, w i • vertex d i) j = w j.succ := by
  rw [Fin.sum_univ_succ]
  simp [vertex, Pi.single_apply]

/-- For `r = 2` the vertices of a simplex cannot be divided. -/
lemma simplex (d : ℕ) : ¬ Divides 2 (vertex d) := by
  rintro ⟨I, -, hdis, -, p, hp⟩
  rw [Set.mem_iInter] at hp
  obtain ⟨w, -, hw, h1, hs⟩ := Shared.exists_weights (hp 0)
  obtain ⟨w', -, hw', h1', hs'⟩ := Shared.exists_weights (hp 1)
  -- the affine relation between the vertices is trivial
  have hsucc : ∀ j : Fin d, w j.succ = w' j.succ := fun j => by
    rw [← sum_vertex w j, ← sum_vertex w' j, hs, hs']
  have hzero : w 0 = w' 0 := by
    rw [Fin.sum_univ_succ] at h1 h1'
    rw [sum_congr rfl fun j _ => hsucc j] at h1
    linarith
  have heq : ∀ i, w i = w' i := Fin.cases hzero hsucc
  have : ∀ i, w i = 0 := fun i => by
    by_cases h : i ∈ I 0
    · rw [heq]
      exact hw' i fun h' => disjoint_left.1 (hdis 0 1 (by decide)) h h'
    · exact hw i h
  simp [this] at h1

/-- `geo.discrete.false-tverberg.witness`. On the line no `2(r-1)` different points can be divided
into `r` groups with a common point of the hulls; in each dimension `d` the `d + 1` vertices of a
simplex cannot be divided into two. So the claim with `(r-1)(d+1)` points is false. -/
theorem false_tverberg :
    (∀ r, 2 ≤ r → ∀ x : Fin ((r - 1) * (1 + 1)) → EuclideanSpace ℝ (Fin 1), x.Injective →
      ¬ Divides r x) ∧
    (∀ d, ¬ Divides 2 (vertex d)) ∧
    ¬ ∀ d r, 1 ≤ d → 2 ≤ r → ∀ x : Fin ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d),
      Divides r x := by
  refine ⟨fun r hr x hx => line hr x hx, simplex, fun h => ?_⟩
  refine line le_rfl (fun i => WithLp.toLp 2 fun _ : Fin 1 => ((i : ℕ) : ℝ)) (fun i j e => ?_)
    (h 1 2 le_rfl le_rfl _)
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) e
  exact Fin.ext (by simpa using this)

end Arche.Lessons.DiscreteGeometry.FalseTverberg
