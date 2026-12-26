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
  · exact Finset.sum_eq_zero fun t ht => ite_eq_right (not_le.mpr (hs ht).1)
  · unfold stairs
    rw [Finset.sum_congr rfl (fun t ht => ite_eq_left (hs ht).2.le), Finset.sum_const,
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
        rw [← Finset.sum_erase_add _ _ hx, ite_eq_right (not_le.mpr hy.2), add_zero]
      _ ≤ _ := stairs_mono _ _ hy.2.le
  have r : stairs (s.erase x) n x + 1 / (n : ℝ) ≤ sInf (stairs s n '' Ioc x 1) := by
    refine le_csInf ⟨_, 1, ⟨hx1, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    calc
      _ = stairs s n x := by
        unfold stairs
        rw [← Finset.sum_erase_add _ _ hx, ite_eq_left le_rfl]
      _ ≤ _ := stairs_mono _ _ hy.1.le
  unfold height
  linarith

def Maximum (P : ℝ → Prop) (n : ℕ) : Prop :=
  (∀ f, Valid f → (points P f).Finite ∧ (points P f).ncard ≤ n) ∧
  ∃ f, Valid f ∧ (points P f).ncard = n ∧
    ∀ x ∈ points P f, height f x = 1 / (n : ℝ)

lemma sharp (P : ℝ → Prop) (n : ℕ) (hn : 0 < n) (attain : P (1 / (n : ℝ)))
    (bound : ∀ (s : Finset ℝ) (g : ℝ → ℝ), (∀ x ∈ s, P (g x)) →
      ∑ x ∈ s, g x ≤ 1 → s.card ≤ n) : Maximum P n := by
  have upper (f) (hf : Valid f) (s : Finset ℝ) (hs : ↑s ⊆ points P f) : s.card ≤ n :=
    bound s (height f) (fun _ hx => (hs hx).2)
      ((budget hf s 1 (right_mem_Icc.mpr zero_le_one) (fun _ hx => (hs hx).1)).trans_eq hf.2.2)
  have total (f) (hf : Valid f) : (points P f).Finite ∧ (points P f).ncard ≤ n := by
    have fin : (points P f).Finite := by
      by_contra h
      obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (n+1)
      have := upper f hf s hs
      omega
    refine ⟨fin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ fin]
    exact upper f hf _ (by simp)
  refine ⟨total, ?_⟩
  obtain ⟨s, hs, hc⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_subset_card_eq n
  obtain ⟨hf, high⟩ := staircase hn s hs hc
  have eq (x) (hx : x ∈ s) : height (stairs s n) x = 1 / (n : ℝ) := by
    refine (high x hx).eq_or_lt.resolve_right ?_ |>.symm
    intro lt
    have big := Finset.sum_lt_sum high ⟨x, hx, lt⟩
    have small := (budget hf s 1 (right_mem_Icc.mpr zero_le_one)
      (fun _ hy => hs hy)).trans_eq hf.2.2
    rw [Finset.sum_const, nsmul_eq_mul, hc, mul_one_div, div_self (by positivity)] at big
    exact (not_lt_of_ge small) big
  have sub : ↑s ⊆ points P (stairs s n) := fun x hx => ⟨hs hx, (eq x hx).symm ▸ attain⟩
  obtain ⟨fin, le⟩ := total _ hf
  have same := Set.eq_of_subset_of_ncard_le sub (by simpa [hc] using le) fin
  refine ⟨_, hf, ?_, ?_⟩
  · rw [← same, Set.ncard_coe_finset, hc]
  · rw [← same]; exact eq

theorem atLeast (n : ℕ) (hn : 0 < n) : Maximum (fun h => 1 / (n : ℝ) ≤ h) n := by
  apply sharp _ _ hn le_rfl
  intro s g hg ht
  have h := (Finset.sum_le_sum hg).trans ht
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity), one_mul] at h
  exact_mod_cast h

theorem strictTen : Maximum (fun h => 1 / 10 < h) 9 := by
  apply sharp _ _ (by decide) (by norm_num)
  intro s g hg ht
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  have h := (Finset.sum_lt_sum_of_nonempty ne hg).trans_le ht
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have hl : (s.card : ℝ) < 10 := by linarith
  have : s.card < 10 := by exact_mod_cast hl
  omega

theorem certificate :
    Maximum (fun h => 1 / 3 ≤ h) 3 ∧ Maximum (fun h => 1 / 10 ≤ h) 10 ∧
    Maximum (fun h => 1 / 10 < h) 9 ∧
    ∀ f, Valid f → (∀ n : ℕ, 0 < n → (points (fun h => 1 / (n : ℝ) < h) f).Finite) ∧
      (points (fun h => 0 < h) f).Countable := by
  refine ⟨by simpa using atLeast 3 (by decide), by simpa using atLeast 10 (by decide),
    strictTen, fun f hf => ?_⟩
  have fin (n : ℕ) : (points (fun h => 1 / ((n+1 : ℕ) : ℝ) ≤ h) f).Finite :=
    ((atLeast (n+1) (by omega)).1 f hf).1
  constructor
  · exact fun n hn => (((atLeast n hn).1 f hf).1).subset (fun _ hx => ⟨hx.1, hx.2.le⟩)
  · apply (Set.countable_iUnion (fun n => (fin n).countable)).mono
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.2
    exact Set.mem_iUnion.mpr ⟨n, hx.1, by simpa using hn.le⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Heights
