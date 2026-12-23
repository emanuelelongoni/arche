import Mathlib

noncomputable section
namespace Arche.Lessons.Forms.Inertia
open Module Submodule Finset
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
  (a : Basis (Fin n) ℝ V)

def part (s : Finset (Fin n)) := span ℝ (Set.range fun i : ↥s => a i)

lemma size (s : Finset (Fin n)) : finrank ℝ (part a s) = s.card := by
  unfold part
  rw [finrank_span_eq_card,Fintype.card_coe]
  exact a.linearIndependent.comp _ Subtype.val_injective

lemma outside (s : Finset (Fin n)) (x : V) (hx : x ∈ part a s)
    (i : Fin n) (hi : i ∉ s) : a.repr x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    have ne : j.val ≠ i := fun h => hi (h ▸ j.property)
    simp [ne]
  | zero => simp
  | add _ _ _ _ u v => simp [u,v]
  | smul _ _ _ u => simp [u]

def pos (d : Fin n → ℝ) := univ.filter fun i => 0 < d i
def negs (d : Fin n → ℝ) := univ.filter fun i => d i < 0
def zeros (d : Fin n → ℝ) := univ.filter fun i => d i = 0

def maximum (q : V → ℝ) (p : ℕ) := IsGreatest
  {k | ∃ U : Submodule ℝ V, finrank ℝ U = k ∧ ∀ x ∈ U, x ≠ 0 → 0 < q x} p

variable [FiniteDimensional ℝ V] (q : V → ℝ) (d : Fin n → ℝ)
  (h : ∀ x, q x = ∑ i, d i * (a.repr x i)^2)

include h in
lemma positive : maximum q (pos d).card := by
  constructor
  · refine ⟨part a (pos d),size _ _,?_⟩
    intro x hx ne
    rw [h]
    apply sum_pos'
    · intro i _
      by_cases hi : i ∈ pos d
      · exact mul_nonneg (mem_filter.mp hi).2.le (sq_nonneg _)
      · simp [outside a _ _ hx i hi]
    · obtain ⟨i,hi⟩ : ∃ i, a.repr x i ≠ 0 := by
        by_contra! z
        apply ne
        rw [← a.sum_repr x]
        simp [z]
      have m : i ∈ pos d := Classical.byContradiction fun hm => hi (outside a _ _ hx i hm)
      exact ⟨i,mem_univ _,mul_pos (mem_filter.mp m).2 (sq_pos_of_ne_zero hi)⟩
  · rintro k ⟨U,rfl,hu⟩
    let W := part a (pos d)ᶜ
    have weak (x) (hx : x ∈ W) : q x ≤ 0 := by
      rw [h]
      apply sum_nonpos
      intro i _
      by_cases hi : 0 < d i
      · simp [outside a _ _ hx i (by simp [pos,hi])]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
    have dis : Disjoint U W := by
      apply Submodule.disjoint_def.mpr
      intro x ux wx
      exact Classical.byContradiction fun ne => (weak x wx).not_gt (hu x ux ne)
    have eq := U.finrank_sup_add_finrank_inf_eq W
    rw [dis.eq_bot,finrank_bot,add_zero] at eq
    have bound := (U ⊔ W).finrank_le
    rw [eq,show W = part a (pos d)ᶜ from rfl,size,card_compl,finrank_eq_card_basis a,Fintype.card_fin] at bound
    omega

lemma total (c : Fin n → ℝ) : (pos c).card + (negs c).card + (zeros c).card = n := by
  have dis : Disjoint (pos c) (negs c) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (mem_filter.mp hi).2.asymm (mem_filter.mp hj).2
  have eq : pos c ∪ negs c = (zeros c)ᶜ := by
    ext i
    simp [pos,negs,zeros,or_comm]
  rw [← card_union_of_disjoint dis,eq,card_compl_add_card,Fintype.card_fin]

include h in
/-- lin.forms.inertia.proof. Positive dimensions, their negative counterparts and the remainder. -/
theorem inertia (b : Basis (Fin n) ℝ V) (e : Fin n → ℝ)
    (g : ∀ x, q x = ∑ i, e i * (b.repr x i)^2) :
    maximum q (pos d).card ∧ (pos d).card = (pos e).card ∧
    (negs d).card = (negs e).card ∧ (zeros d).card = (zeros e).card := by
  have p := positive a q d h
  have pe := p.unique (positive b q e g)
  have m := positive a (-q) (-d) (by intro x; simp [h,Finset.sum_neg_distrib])
  have me := m.unique (positive b (-q) (-e) (by intro x; simp [g,Finset.sum_neg_distrib]))
  have flip (c : Fin n → ℝ) : pos (-c) = negs c := by ext; simp [pos,negs]
  rw [flip,flip] at me
  refine ⟨p,pe,me,?_⟩
  have := total d
  have := total e
  omega

