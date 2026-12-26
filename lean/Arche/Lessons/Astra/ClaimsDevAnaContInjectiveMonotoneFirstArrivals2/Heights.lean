import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Heights

open Set
noncomputable section

def Valid (f : ℝ → ℝ) : Prop := MonotoneOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1

def height (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf (f '' Ioc x 1) - sSup (f '' Ico 0 x)

def points (P : ℝ → Prop) (f : ℝ → ℝ) := {x ∈ Ioo (0 : ℝ) 1 | P (height f x)}

variable {f : ℝ → ℝ}

/-- The gaps are ordered. Each finite sum is bounded by the value at any later point. -/
theorem budget (hf : Valid f) (s : Finset ℝ) :
    ∀ b : ℝ, b ∈ Icc (0 : ℝ) 1 → (∀ x ∈ s, x ∈ Ioo 0 b) →
      ∑ x ∈ s, height f x ≤ f b := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro b hb _
    simpa [hf.2.1] using hf.1 (left_mem_Icc.mpr zero_le_one) hb hb.1
  | insert x s hmax ih =>
    intro b hb h
    have hx := h x (Finset.mem_insert_self _ _)
    have hlt : (insert 0 s).max' (Finset.insert_nonempty _ _) < x := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx.1
      · exact hmax y hy
    obtain ⟨a, ha, ax⟩ := exists_between hlt
    have mid : ∀ y ∈ insert 0 s, y < a := fun y hy => (Finset.le_max' _ y hy).trans_lt ha
    have a0 := mid 0 (Finset.mem_insert_self _ _)
    have x1 := hx.2.trans_le hb.2
    have prev := ih a ⟨a0.le, (ax.trans x1).le⟩ fun y hy =>
      ⟨(h y (Finset.mem_insert_of_mem hy)).1, mid y (Finset.mem_insert_of_mem hy)⟩
    have left : f a ≤ sSup (f '' Ico 0 x) := by
      apply le_csSup _ (mem_image_of_mem _ (show a ∈ Ico 0 x from ⟨a0.le, ax⟩))
      refine ⟨f 1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy1 := (hy.2.trans x1).le
      exact hf.1 ⟨hy.1, hy1⟩ (right_mem_Icc.mpr zero_le_one) hy1
    have right : sInf (f '' Ioc x 1) ≤ f b := by
      apply csInf_le _ (mem_image_of_mem _ (show b ∈ Ioc x 1 from ⟨hx.2, hb.2⟩))
      refine ⟨f 0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy0 := (hx.1.trans hy.1).le
      exact hf.1 (left_mem_Icc.mpr zero_le_one) ⟨hy0, hy.2⟩ hy0
    rw [Finset.sum_insert (fun e => (hmax x e).false)]
    unfold height at *
    linarith

def stairs (s : Finset ℝ) (n : ℕ) (x : ℝ) :=
  ∑ t ∈ s, if t ≤ x then 1 / (n : ℝ) else 0

lemma stairs_mono (s : Finset ℝ) (n : ℕ) : Monotone (stairs s n) := by
  intro x y le
  apply Finset.sum_le_sum
  intro t _
  split_ifs with h k <;> first | exact le_rfl | positivity | exact (k (h.trans le)).elim

lemma staircase {n : ℕ} (hn : 0 < n) (s : Finset ℝ) (hs : ↑s ⊆ Ioo (0 : ℝ) 1)
    (card : s.card = n) :
    Valid (stairs s n) ∧ ∀ x ∈ s, 1 / (n : ℝ) ≤ height (stairs s n) x := by
  refine ⟨⟨(stairs_mono s n).monotoneOn _, ?_, ?_⟩, ?_⟩
  · exact Finset.sum_eq_zero fun t ht => if_neg (not_le.mpr (hs ht).1)
  · unfold stairs
    rw [Finset.sum_congr rfl (fun t ht => if_pos (hs ht).2.le), Finset.sum_const,
      nsmul_eq_mul, card, mul_one_div, div_self (by positivity)]
  intro x hx
  have hx0 := (hs hx).1
  have hx1 := (hs hx).2
  have l : sSup (stairs s n '' Ico 0 x) ≤ stairs (s.erase x) n x := by
    refine csSup_le ⟨_, 0, ⟨le_rfl, hx0⟩, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    calc
      stairs s n y = stairs (s.erase x) n y := by
        unfold stairs
        rw [← Finset.sum_erase_add _ _ hx, if_neg (not_le.mpr hy.2), add_zero]
      _ ≤ _ := stairs_mono _ _ hy.2.le
  have r : stairs (s.erase x) n x + 1 / (n : ℝ) ≤ sInf (stairs s n '' Ioc x 1) := by
    refine le_csInf ⟨_, 1, ⟨hx1, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    calc
      _ = stairs s n x := by
        unfold stairs
        rw [← Finset.sum_erase_add _ _ hx, if_pos le_rfl]
      _ ≤ _ := stairs_mono _ _ hy.1.le
  unfold height
  linarith
