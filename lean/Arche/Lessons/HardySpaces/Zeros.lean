import Mathlib
import Arche.Lessons.HardySpaces.Shared

/-! # The zeros of a holomorphic function on the disc, and division by finitely many of them -/

open Filter Topology Set Metric Complex
open scoped ENNReal

namespace Arche.Lessons.HardySpaces.Zeros
noncomputable section

variable {f : ℂ → ℂ} {ι : Type*} {a : ι → ℂ}

/-- The family `a` lists the zeros of `f` in the disc, each as often as its order says. -/
def Lists (a : ι → ℂ) (f : ℂ → ℂ) : Prop :=
  (∀ i, a i ∈ D) ∧ ∀ z ∈ D, analyticOrderAt f z = {i | a i = z}.encard

lemma anal (hf : DifferentiableOn ℂ f D) : AnalyticOnNhd ℂ f D := hf.analyticOnNhd openD

lemma connD : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected

lemma order_ne_top (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) {z : ℂ} (hz : z ∈ D) :
    analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw, h⟩ := nz
  refine (anal hf).analyticOrderAt_ne_top_of_isPreconnected connD hw hz ?_
  simp [(anal hf w hw).analyticOrderAt_eq_zero.mpr h]

lemma exists_lists (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) :
    ∃ (ι : Type) (a : ι → ℂ), Lists a f := by
  refine ⟨Σ z : D, Fin (analyticOrderNatAt f z), fun i => i.1, fun i => i.1.2, fun z hz => ?_⟩
  have e : {i : Σ z : D, Fin (analyticOrderNatAt f z) | (i.1 : ℂ) = z}
      = range (Sigma.mk (⟨z, hz⟩ : D)) := by
    ext ⟨w, i⟩
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · intro h
      obtain rfl : w = ⟨z, hz⟩ := Subtype.ext h
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      rw [Sigma.mk.injEq] at hj
      rw [← hj.1]
  rw [e, ← image_univ, sigma_mk_injective.encard_image, encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_analyticOrderNatAt (order_ne_top hf nz hz)]

lemma finite_zeros (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) {R : ℝ} (hR : R < 1) :
    {z | ‖z‖ ≤ R ∧ f z = 0}.Finite := by
  by_contra h
  have sub : closedBall (0 : ℂ) R ⊆ D := closedBall_subset_ball hR
  obtain ⟨x, hx, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (K := closedBall (0 : ℂ) R)
    h (isCompact_closedBall _ _) (fun z hz => by simpa using hz.1)
  obtain ⟨w, hw, h0⟩ := nz
  refine h0 ((anal hf).eqOn_zero_of_preconnected_of_frequently_eq_zero connD (sub hx) ?_ hw)
  exact (accPt_iff_frequently_nhdsNE.mp acc).mono fun z hz => hz.2

lemma zero_iff (hf : DifferentiableOn ℂ f D) (L : Lists a f) {z : ℂ} (hz : z ∈ D) :
    f z = 0 ↔ ∃ i, a i = z := by
  rw [← (anal hf z hz).analyticOrderAt_ne_zero, L.2 z hz, Set.encard_ne_zero]
  rfl

lemma finite_fiber (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (L : Lists a f)
    {z : ℂ} (hz : z ∈ D) : {i | a i = z}.Finite :=
  Set.encard_ne_top_iff.mp (L.2 z hz ▸ order_ne_top hf nz hz)

lemma finite_index (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (L : Lists a f)
    {R : ℝ} (hR : R < 1) : {i | ‖a i‖ ≤ R}.Finite := by
  have h := (finite_zeros hf nz hR).preimage' (f := a) fun z hz =>
    finite_fiber hf nz L (mem_D.mpr (hz.1.trans_lt hR))
  exact h.subset fun i hi => ⟨hi, (zero_iff hf L (L.1 i)).mpr ⟨i, rfl⟩⟩

/-- Division by one zero. -/
lemma peel (hf : DifferentiableOn ℂ f D) {b : ℂ} (hb : b ∈ D) (h0 : f b = 0) :
    ∃ g, DifferentiableOn ℂ g D ∧ ∀ z, f z = (z - b) * g z := by
  refine ⟨dslope f b, (differentiableOn_dslope (openD.mem_nhds hb)).mpr hf, fun z => ?_⟩
  have := sub_smul_dslope f b z
  rw [h0, sub_zero] at this
  exact this.symm

lemma order_linear (b z : ℂ) :
    analyticOrderAt (fun w => w - b) z = if b = z then 1 else 0 := by
  split_ifs with h
  · subst h; exact analyticOrderAt_id_sub_const_self
  · exact analyticOrderAt_id_sub_const_of_ne (Ne.symm h)

/-- Division by a finite part of the zeros. -/
lemma divide (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (L : Lists a f)
    (s : Finset ι) : ∃ g, DifferentiableOn ℂ g D ∧ (∀ z, f z = (∏ i ∈ s, (z - a i)) * g z) ∧
      ∀ z ∈ D, analyticOrderAt f z = {i | i ∈ s ∧ a i = z}.encard + analyticOrderAt g z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g, dg, eq, ord⟩ := ih
    have h0 : g (a i) = 0 := by
      rw [← (anal dg _ (L.1 i)).analyticOrderAt_ne_zero]
      intro h
      have e := ord _ (L.1 i)
      rw [h, add_zero, L.2 _ (L.1 i)] at e
      have sub : {j | j ∈ s ∧ a j = a i} ⊆ {j | a j = a i} := fun j hj => hj.2
      have := ((finite_fiber hf nz L (L.1 i)).subset sub).eq_of_subset_of_encard_le sub e.le
      exact hi (this.symm ▸ (rfl : a i = a i) : i ∈ {j | j ∈ s ∧ a j = a i}).1
    obtain ⟨k, dk, ek⟩ := peel dg (L.1 i) h0
    refine ⟨k, dk, fun z => ?_, fun z hz => ?_⟩
    · rw [Finset.prod_insert hi, eq, ek]; ring
    · rw [ord z hz, show g = (fun w => w - a i) * k from funext ek,
        analyticOrderAt_mul (by fun_prop) (anal dk z hz), order_linear, ← add_assoc]
      congr 1
      split_ifs with h
      · have : {j | j ∈ insert i s ∧ a j = z} = insert i {j | j ∈ s ∧ a j = z} := by
          ext j; simp only [Finset.mem_insert, mem_ofPred_eq, mem_insert_iff]; grind
        rw [this, encard_insert_of_notMem (by simp [hi])]
      · rw [add_zero]
        congr 1
        ext j; simp only [Finset.mem_insert, mem_ofPred_eq]; grind

lemma quotient_ne_zero (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) (L : Lists a f)
    {s : Finset ι} {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g D) {z : ℂ} (hz : z ∈ D)
    (ord : analyticOrderAt f z = {i | i ∈ s ∧ a i = z}.encard + analyticOrderAt g z)
    (all : ∀ i, a i = z → i ∈ s) : g z ≠ 0 := by
  rw [← (anal dg z hz).analyticOrderAt_eq_zero]
  have e : {i | i ∈ s ∧ a i = z} = {i | a i = z} := by ext i; exact ⟨fun h => h.2, fun h => ⟨all i h, h⟩⟩
  rw [e, L.2 z hz] at ord
  have fin := (finite_fiber hf nz L hz).encard_lt_top.ne
  exact (WithTop.add_left_cancel fin ((add_zero _).trans ord)).symm

end
end Arche.Lessons.HardySpaces.Zeros
