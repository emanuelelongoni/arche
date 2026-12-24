import Arche.Lessons.RootSystems.CartanMatrix

/-! The graph of the simple roots is a forest: Step 1 of grp.root-systems.classification.proof.
The sum of the unit vectors of the vertices of a set `S` is not `0`. As every edge
contributes at most `-1`, there are fewer edges than vertices in `S`. -/

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
  Arche.Lessons.RootSystems.WeylGroup Arche.Lessons.RootSystems.CartanMatrix
namespace Arche.Lessons.RootSystems.Forest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Φ : Set E} {v : E} (h : IsRootSystem Φ) (hv : Regular Φ v)

/-- The unit vector `α / |α|`. -/
def u (α : E) : E := ‖α‖⁻¹ • α

lemma inner_u_u {α : E} (hα : α ≠ 0) : ⟪u α, u α⟫ = 1 := by
  have := norm_pos_iff.2 hα
  rw [u, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
lemma inner_u_right (x α : E) : ⟪x, u α⟫ = ‖α‖⁻¹ * ⟪x, α⟫ := by rw [u, real_inner_smul_right]
lemma n_smul_eq (x : E) {α : E} (hα : α ≠ 0) : n x α • α = (2 * ⟪x, u α⟫) • u α := by
  have := norm_pos_iff.2 hα
  rw [n, inner_u_right, u, smul_smul, real_inner_self_eq_norm_sq]
  congr 1; field_simp
lemma inner_u_eq_zero_iff (x : E) {α : E} (hα : α ≠ 0) : ⟪x, u α⟫ = 0 ↔ ⟪x, α⟫ = 0 := by
  have := (norm_pos_iff.2 hα).ne'
  rw [inner_u_right]; simp [hα]

include h hv in
lemma inner_u_nonpos {α β : E} (hα : α ∈ simple Φ v) (hβ : β ∈ simple Φ v) (hne : α ≠ β) :
    ⟪u α, u β⟫ ≤ 0 := by
  rw [inner_u_right, real_inner_comm, inner_u_right, real_inner_comm]
  have := inner_nonpos h hv hα hβ hne
  have h1 : 0 ≤ ‖α‖⁻¹ := by positivity
  have h2 : 0 ≤ ‖β‖⁻¹ := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos h2 (mul_nonpos_of_nonneg_of_nonpos h1 this)

/-- `n(α, β) n(β, α) = 4 (u_α, u_β)²`. -/
lemma product_u {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) :
    n α β * n β α = 4 * ⟪u α, u β⟫ ^ 2 := by
  have h1 := norm_pos_iff.2 hα
  have h2 := norm_pos_iff.2 hβ
  rw [inner_u_right, real_inner_comm (u α) β |>.symm, inner_u_right, n, n,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm α β]
  field_simp
  ring

include h hv in
/-- Joined vertices have unit vectors with a product at most `-1/2`. -/
lemma inner_u_adj {i j : simple Φ v} (hij : (graph Φ v).Adj i j) :
    ⟪u (i : E), u (j : E)⟫ ≤ -(1 / 2) := by
  have hi := h.ne_zero (simple_subset i.2)
  have hj := h.ne_zero (simple_subset j.2)
  have h1 := inner_u_nonpos h hv i.2 j.2 (fun h2 => hij.1 (Subtype.ext h2))
  have h2 := product_u hi hj
  obtain ⟨p, hp⟩ := h.int j (simple_subset j.2) i (simple_subset i.2)
  obtain ⟨q, hq⟩ := h.int i (simple_subset i.2) j (simple_subset j.2)
  have h3 : ⟪u (i : E), u (j : E)⟫ ≠ 0 := by
    rw [Ne, inner_u_eq_zero_iff _ hj, real_inner_comm, inner_u_eq_zero_iff _ hi, real_inner_comm]
    exact hij.2
  rw [hp, hq] at h2
  have h4 : (0 : ℝ) < p * q := by rw [h2]; positivity
  have h5 : 1 ≤ p * q := by
    have : 0 < p * q := by exact_mod_cast h4
    omega
  have h6 : (1 : ℝ) ≤ p * q := by exact_mod_cast h5
  nlinarith

include h hv in
open Classical in
/-- In every nonempty set of vertices the sum of the degrees is less than twice the number
of vertices: there are fewer edges than vertices. -/
theorem degree_sum {S : Finset (simple Φ v)} (hS : S.Nonempty) :
    ∑ i ∈ S, (S.filter fun j => (graph Φ v).Adj i j).card < 2 * S.card := by
  let w := ∑ i ∈ S, u (i : E)
  have h1 : 0 < ⟪v, w⟫ := by
    rw [inner_sum]
    refine Finset.sum_pos (fun i _ => ?_) hS
    rw [inner_u_right]
    have := norm_pos_iff.2 (h.ne_zero (simple_subset i.2))
    exact mul_pos (inv_pos.2 this) i.2.1.2
  have h2 : 0 < ⟪w, w⟫ := inner_self_pos fun h3 => by simp [h3] at h1
  have h3 : ⟪w, w⟫ ≤ ∑ i ∈ S, (1 - ((S.filter fun j => (graph Φ v).Adj i j).card : ℝ) / 2) := by
    rw [sum_inner]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ hi,
      inner_u_u (h.ne_zero (simple_subset i.2))]
    have h4 : ∑ j ∈ S.erase i, ⟪u (i : E), u (j : E)⟫
        ≤ ∑ j ∈ S.erase i, if (graph Φ v).Adj i j then -(1 / 2 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      split_ifs with h5
      · exact inner_u_adj h hv h5
      · exact inner_u_nonpos h hv i.2 j.2
          (fun h6 => (Finset.mem_erase.1 hj).1 (Subtype.ext h6.symm))
    have h5 : (∑ j ∈ S.erase i, if (graph Φ v).Adj i j then -(1 / 2 : ℝ) else 0)
        = -((S.filter fun j => (graph Φ v).Adj i j).card : ℝ) / 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (S.erase i).filter (fun j => (graph Φ v).Adj i j)
          = S.filter fun j => (graph Φ v).Adj i j := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h6 => ⟨h6.1.2, h6.2⟩, fun h6 => ⟨⟨h6.2.1.symm, h6.1⟩, h6.2⟩⟩
      rw [this]; ring
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_div, nsmul_eq_mul, mul_one] at h3
  have h4 : ((∑ i ∈ S, (S.filter fun j => (graph Φ v).Adj i j).card : ℕ) : ℝ)
      < ((2 * S.card : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h4

include h hv in
open Classical in
/-- Every nonempty set of vertices contains one that is joined to at most one other. -/
theorem exists_leaf {S : Finset (simple Φ v)} (hS : S.Nonempty) :
    ∃ k ∈ S, (S.filter fun j => (graph Φ v).Adj k j).card ≤ 1 := by
  by_contra! hc
  have h1 := degree_sum h hv hS
  have h2 := Finset.sum_le_sum (s := S) (f := fun _ => 2) fun i hi => hc i hi
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

include h hv in
/-- The graph of the simple roots has no closed path. -/
theorem acyclic : (graph Φ v).IsAcyclic := by
  classical
  intro i p hp
  have := (finite_simple (v := v) h).fintype
  let S : Finset (simple Φ v) := p.support.toFinset
  obtain ⟨k, hk, h1⟩ := exists_leaf h hv (S := S) ⟨i, by simp [S]⟩
  have hk' : k ∈ p.support := by simpa [S] using hk
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hk'
  have h3 : p.toSubgraph.neighborSet k ⊆ (S.filter fun j => (graph Φ v).Adj k j) := by
    intro j hj
    have h4 : p.toSubgraph.Adj k j := hj
    have h5 : j ∈ p.toSubgraph.verts := h4.snd_mem
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, List.mem_toFinset]
    exact ⟨by simpa using h5, h4.adj_sub⟩
  have h4 := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
  rw [h2, Set.ncard_coe_finset] at h4
  omega

include h hv in
/-- The vertices can be divided into two classes so that joined ones are in different classes. -/
theorem exists_colouring : ∃ c : simple Φ v → Bool, ∀ i j, (graph Φ v).Adj i j → c i ≠ c j := by
  -- Mathlib colours a forest by the parity of the distance from one vertex
  let d := (acyclic h hv).coloringTwo
  refine ⟨fun i => decide (d i = 0), fun i j hij h1 => ?_⟩
  have h2 : d i ≠ d j := d.valid hij
  have h3 : ∀ x y : Fin 2, decide (x = 0) = decide (y = 0) → x = y := by decide
  exact h2 (h3 _ _ h1)

end Arche.Lessons.RootSystems.Forest
