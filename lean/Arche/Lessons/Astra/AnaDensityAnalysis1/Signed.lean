import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Hahn–Jordan by maximizing the signed measure on measurable sets. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.AnaDensityAnalysis1.Signed

open Set MeasureTheory MeasureTheory.VectorMeasure Filter
open scoped Topology Function MeasureTheory

variable {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)

private def BoundedOn (E : Set X) : Prop :=
  ∃ c : ℝ, ∀ A ⊆ E, MeasurableSet A → |σ A| ≤ c

private lemma split (A B : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    σ (B ∩ A) + σ (B \ A) = σ B := by
  rw [← of_union disjoint_inf_sdiff (hb.inter ha) (hb.diff ha), union_comm, sdiff_union_inter]

private lemma shrink (E : Set X) (he : MeasurableSet E) (bad : ¬BoundedOn σ E) :
    ∃ B ⊆ E, MeasurableSet B ∧ ¬BoundedOn σ B ∧ 1 ≤ |σ (E \ B)| := by
  have large := bad
  unfold BoundedOn at large
  push Not at large
  obtain ⟨A, sub, ha, big⟩ := large (|σ E| + 1)
  by_cases b : BoundedOn σ A
  · refine ⟨E \ A, sdiff_subset, he.diff ha, ?_, ?_⟩
    · rintro ⟨d,hd⟩
      obtain ⟨c,hc⟩ := b
      apply bad
      refine ⟨c+d, fun B hb hm => ?_⟩
      rw [← split σ A B ha hm]
      exact (abs_add_le _ _).trans (add_le_add (hc _ inter_subset_right (hm.inter ha))
        (hd _ (sdiff_subset_sdiff_left hb) (hm.diff ha)))
    · rw [sdiff_sdiff_cancel_left sub]
      linarith [abs_nonneg (σ E)]
  · refine ⟨A, sub, ha, b, ?_⟩
    rw [of_sdiff ha he sub, abs_sub_comm]
    linarith [abs_sub_abs_le_abs_sub (σ A) (σ E)]

/-- Step 1. Successively splitting a bad set would give disjoint increments
whose absolute signed measures stay at least one. -/
theorem bounded : ∃ c : ℝ, ∀ A, MeasurableSet A → |σ A| ≤ c := by
  suffices BoundedOn σ univ by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,fun A => hc A (subset_univ A)⟩
  by_contra bad
  let T := {E : Set X // MeasurableSet E ∧ ¬BoundedOn σ E}
  have step (E : T) : ∃ B : T, B.val ⊆ E.val ∧ 1 ≤ |σ (E.val \ B.val)| := by
    obtain ⟨B,hb,m,b,h⟩ := shrink σ _ E.property.1 E.property.2
    exact ⟨⟨B,m,b⟩,hb,h⟩
  choose next hn using step
  let e : ℕ → T := Nat.rec ⟨univ,MeasurableSet.univ,bad⟩ (fun _ B => next B)
  let D := fun n => (e n).val \ (e (n+1)).val
  have dec : Antitone (fun n => (e n).val) := antitone_nat_of_succ_le fun n => (hn (e n)).1
  have dis (n m : ℕ) (h : n < m) : Disjoint (D n) (D m) :=
    disjoint_left.mpr fun _ l r => l.2 (dec h r.1)
  have pd : Pairwise (Disjoint on D) := by
    intro n m h
    rcases h.lt_or_gt with h|h
    · exact dis n m h
    · exact (dis m n h).symm
  have hm (n : ℕ) : MeasurableSet (D n) := (e n).property.1.diff (e (n+1)).property.1
  have lim := (σ.m_iUnion hm pd).summable.tendsto_atTop_zero.abs
  have h : (1 : ℝ) ≤ |0| := ge_of_tendsto' lim fun n => (hn (e n)).2
  norm_num at h

private lemma inclusion (B C : Set X) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    σ (B ∩ C) + σ (B ∪ C) = σ B + σ C := by
  have h : B ∪ C = (B \ C) ∪ C := by ext; simp
  rw [h, of_union disjoint_sdiff_left (hb.diff hc) hc, ← add_assoc, split σ C B hc hb]

/-- Step 2. Intersect the successive near maximizers, first over finite
intervals of indices, then over tails, and take the increasing union. -/
theorem maximum : ∃ P, MeasurableSet P ∧ ∀ A, MeasurableSet A → σ A ≤ σ P := by
  obtain ⟨c,hc⟩ := bounded σ
  let V := σ '' {A | MeasurableSet A}
  let M := sSup V
  have hne : V.Nonempty := ⟨_, ∅, MeasurableSet.empty, rfl⟩
  have hb : BddAbove V := by
    refine ⟨c, ?_⟩
    rintro _ ⟨A,ha,rfl⟩
    exact (le_abs_self _).trans (hc _ ha)
  have ub (A) (ha : MeasurableSet A) : σ A ≤ M := le_csSup hb ⟨A,ha,rfl⟩
  let δ (n : ℕ) := (1/2 : ℝ)^n
  have pos (n : ℕ) : 0 < δ n := pow_pos (by norm_num) _
  have near (n : ℕ) : ∃ A, MeasurableSet A ∧ M - δ n ≤ σ A := by
    obtain ⟨_,⟨A,ha,rfl⟩,h⟩ := exists_lt_of_lt_csSup hne (sub_lt_self M (pos n))
    exact ⟨A,ha,h.le⟩
  choose A ha lower using near
  let B (m : ℕ) := ⋂ n : ℕ, A (m+n)
  have hm (m) : MeasurableSet (B m) := MeasurableSet.iInter fun _ => ha _
  have hl (m) : M - 2*δ m ≤ σ (B m) := by
    let F : ℕ → Set X := Nat.rec (A m) (fun n S => S ∩ A (m+n+1))
    have step (n) : F (n+1) = F n ∩ A (m+n+1) := rfl
    have anti : Antitone F := antitone_nat_of_succ_le fun n => inter_subset_left
    have hf (n) : MeasurableSet (F n) := by
      induction n with
      | zero => exact ha m
      | succ n ih => exact ih.inter (ha _)
    have estimate (n) : M - 2*δ m + δ (m+n) ≤ σ (F n) := by
      induction n with
      | zero =>
        change M - 2*δ m + δ m ≤ σ (A m)
        linarith [lower m]
      | succ n ih =>
        rw [step, ← Nat.add_assoc]
        have e : δ (m+n+1) = δ (m+n) * (1/2) := pow_succ _ _
        linarith [lower (m+n+1), inclusion σ _ _ (hf n) (ha (m+n+1)),
          ub _ ((hf n).union (ha (m+n+1)))]
    have eq : B m = ⋂ n, F n := by
      ext x
      simp only [B,mem_iInter]
      constructor
      · intro hx n
        induction n with
        | zero => exact hx 0
        | succ n ih => exact ⟨ih,hx (n+1)⟩
      · intro hx n
        cases n with
        | zero => exact hx 0
        | succ n => exact (hx (n+1)).2
    rw [eq]
    apply ge_of_tendsto' (tendsto_vectorMeasure_iInter_atTop_nat anti hf)
    intro n
    linarith [estimate n, pos (m+n)]
  have mono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro m x hx
    apply mem_iInter.mpr
    intro n
    rw [Nat.add_right_comm m 1 n]
    exact mem_iInter.mp hx (n+1)
  have lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h : M - 2 * 0 ≤ σ (⋃ m, B m) := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul lim))
    (tendsto_vectorMeasure_iUnion_atTop_nat mono hm) hl
  simp only [mul_zero, sub_zero] at h
  exact ⟨_, MeasurableSet.iUnion hm, fun A hA => (ub _ hA).trans h⟩

def Hahn (f : Set X → ℝ) (P : Set X) : Prop :=
  MeasurableSet P ∧ (∀ A, MeasurableSet A → A ⊆ P → 0 ≤ f A) ∧
    (∀ A, MeasurableSet A → A ⊆ Pᶜ → f A ≤ 0)

/-- Step 3. Removing losses or adjoining gains cannot improve a maximum. -/
theorem hahn : ∃ P, Hahn σ P := by
  obtain ⟨P,hp,h⟩ := maximum σ
  refine ⟨P,hp,?_,?_⟩
  · intro A ha sub
    have le := h _ (hp.diff ha)
    rw [of_sdiff ha hp sub] at le
    linarith
  · intro A ha sub
    have dis : Disjoint P A := disjoint_left.mpr fun _ l r => sub r l
    have le := h _ (hp.union ha)
    rw [of_union dis hp ha] at le
    linarith

/-- Step 4. Every admissible P gives the same maximum on subsets of A. -/
theorem local_max {P : Set X} (hp : Hahn σ P) {A : Set X} (ha : MeasurableSet A)
    {B : Set X} (hb : MeasurableSet B) (sub : B ⊆ A) : σ B ≤ σ (A ∩ P) := by
  have neg := hp.2.2 _ (hb.diff hp.1) (fun _ hx => hx.2)
  have pos := hp.2.1 _ ((ha.inter hp.1).diff (hb.inter hp.1)) (fun _ hx => hx.1.2)
  rw [of_sdiff (hb.inter hp.1) (ha.inter hp.1) (inter_subset_inter sub (Subset.refl P))] at pos
  linarith [split σ P B hp.1 hb]

def Decomposition (f : Set X → ℝ) : Prop :=
  (∃ P, Hahn f P) ∧ ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    (∀ A, MeasurableSet A → f A = μ.real A - ν.real A) ∧
    ∀ P, Hahn f P → ∀ A, MeasurableSet A →
      μ.real A = f (A ∩ P) ∧ ν.real A = -f (A \ P) ∧
      ∀ B, MeasurableSet B → B ⊆ A → f B ≤ μ.real A

theorem decompose : Decomposition σ := by
  obtain ⟨P,hp⟩ := hahn σ
  have pos : 0 ≤[P] σ := (restrict_le_restrict_iff _ _ hp.1).mpr fun {A} h => hp.2.1 A h
  have neg : σ ≤[Pᶜ] 0 := (restrict_le_restrict_iff _ _ hp.1.compl).mpr fun {A} h => hp.2.2 A h
  let μ := σ.toMeasureOfZeroLE P hp.1 pos
  let ν := σ.toMeasureOfLEZero Pᶜ hp.1.compl neg
  have p (A) (ha : MeasurableSet A) : μ.real A = σ (A ∩ P) := by
    rw [inter_comm]
    exact σ.toMeasureOfZeroLE_real_apply pos hp.1 ha
  have n (A) (ha : MeasurableSet A) : ν.real A = -σ (A \ P) := by
    rw [sdiff_eq, inter_comm]
    exact σ.toMeasureOfLEZero_real_apply neg hp.1.compl ha
  refine ⟨⟨P,hp⟩, μ,ν, inferInstance,inferInstance,?_,?_⟩
  · intro A ha
    rw [p A ha, n A ha, sub_neg_eq_add, split σ P A hp.1 ha]
  · intro Q hq A ha
    have eq : σ (A ∩ P) = σ (A ∩ Q) := le_antisymm
      (local_max σ hq ha (ha.inter hp.1) inter_subset_left)
      (local_max σ hp ha (ha.inter hq.1) inter_subset_left)
    rw [p A ha, n A ha, eq]
    refine ⟨rfl,?_, fun _ hb sub => local_max σ hq ha hb sub⟩
    linarith [split σ P A hp.1 ha, split σ Q A hq.1 ha]

/-- Start with a function whose values outside the measurable sets are arbitrary.
The all-empty sequence forces its value at the empty set to vanish. -/
theorem certificate (f : Set X → ℝ)
    (h : ∀ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
      HasSum (fun i => f (A i)) (f (⋃ i, A i))) : Decomposition f := by
  classical
  have emp : f ∅ = 0 := by
    have t := (h (fun _ => ∅) (fun _ => .empty) (fun _ _ _ => disjoint_bot_left)).summable
    exact tendsto_nhds_unique (tendsto_const_nhds (x := f ∅)) t.tendsto_atTop_zero
  let s : SignedMeasure X := {
    measureOf' := fun A => if MeasurableSet A then f A else 0
    empty' := by simp [emp]
    not_measurable' := fun {A} ha => by simp [ha]
    m_iUnion' := by
      intro A ha hd
      simp only [ha, MeasurableSet.iUnion ha, ite_true]
      exact h A ha hd }
  have eq (A) (ha : MeasurableSet A) : s A = f A := ite_eq_left ha
  have lift (P) : Hahn f P ↔ Hahn s P := by
    constructor
    · rintro ⟨m,p,n⟩
      exact ⟨m,fun A ha hA => (eq A ha).symm ▸ p A ha hA,
        fun A ha hA => (eq A ha).symm ▸ n A ha hA⟩
    · rintro ⟨m,p,n⟩
      exact ⟨m,fun A ha hA => eq A ha ▸ p A ha hA,
        fun A ha hA => eq A ha ▸ n A ha hA⟩
  obtain ⟨⟨P,hp⟩,μ,ν,hm,hn,d,u⟩ := decompose s
  refine ⟨⟨P,(lift P).mpr hp⟩,μ,ν,hm,hn,fun A ha => (eq A ha).symm.trans (d A ha),?_⟩
  intro Q hq A ha
  obtain ⟨p,n,b⟩ := u Q ((lift Q).mp hq) A ha
  exact ⟨p.trans (eq _ (ha.inter hq.1)), n.trans (congrArg Neg.neg (eq _ (ha.diff hq.1))),
    fun B hb sub => (eq _ hb).symm.le.trans (b B hb sub)⟩

end Arche.Lessons.Astra.AnaDensityAnalysis1.Signed
