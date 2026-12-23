import Mathlib

namespace Arche.Lessons.Counting.Cycle
open Finset

def height (x : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => ∑ i ∈ range n, x i
  | .negSucc n => -∑ i ∈ range (n+1), x (-1-i)

lemma step (x : ℤ → ℤ) (j : ℤ) : height x (j+1) = height x j + x j := by
  match j with
  | .ofNat n => exact sum_range_succ _ _
  | .negSucc 0 => simp [height]
  | .negSucc (n+1) =>
    change height x (.negSucc n) = _
    simp only [height, sum_range_succ _ (n+1)]
    rw [show Int.negSucc (n+1) = -1 - ((n+1 : ℕ) : ℤ) by omega]
    ring

def Good (x : ℤ → ℤ) (m : ℕ) (j : ℤ) :=
  ∀ r : ℕ, 0 < r → r ≤ m → 0 < ∑ i ∈ range r, x (j+i)

def Last (h : ℤ → ℤ) (j : ℤ) := ∀ i, j < i → h i ≠ h j

lemma prefixSum (x : ℤ → ℤ) (j : ℤ) (r : ℕ) :
    height x (j+r) = height x j + ∑ i ∈ range r, x (j+i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.cast_succ, ← add_assoc, step, ih, sum_range_succ, add_assoc]

lemma shift (h : ℤ → ℤ) (m s : ℤ) (p : ∀ j, h (j+m) = h j + s) (j t : ℤ) :
    h (j+t*m) = h j + t*s := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_mul, one_mul, ← add_assoc, p, ih]; ring
  | pred i ih =>
    rw [sub_mul, one_mul, ← add_sub_assoc]
    have a := p (j + -(i : ℤ)*m - m)
    rw [sub_add_cancel, ih] at a
    linear_combination -a

lemma visits (h : ℤ → ℤ) (m s : ℤ) (hm : 0 < m) (hs : 0 < s)
    (p : ∀ j, h (j+m) = h j + s) (u : ∀ j, h (j+1) ≤ h j + 1) (c : ℤ) :
    ∃ j, h j = c ∧ ∀ i, j < i → c < h i := by
  obtain ⟨a, _, ha⟩ := exists_min_image (Ico 0 m) h ⟨0, by simp [hm]⟩
  have b : ∃ b : ℤ, ∀ z, h z ≤ c → z ≤ b := by
    refine ⟨(max 0 (c-h a)+1)*m, fun z hz => ?_⟩
    have r := Int.emod_lt_of_pos z hm
    have l := Int.emod_nonneg z hm.ne'
    have low := ha (z%m) (mem_Ico.mpr ⟨l,r⟩)
    have e := shift h m s p (z%m) (z/m)
    rw [mul_comm (z/m), Int.emod_add_mul_ediv] at e
    have q : z/m ≤ max 0 (c-h a) := by
      by_cases w : z/m < 0
      · omega
      have := mul_le_mul_of_nonneg_left (show 1 ≤ s by omega) (le_of_not_gt w)
      omega
    have := mul_le_mul_of_nonneg_right q hm.le
    rw [add_mul, one_mul]
    have d := Int.emod_add_mul_ediv z m
    rw [mul_comm m] at d
    omega
  let t := min 0 (c-h 0)
  have ex : ∃ z, h z ≤ c := by
    refine ⟨0+t*m, ?_⟩
    rw [shift h m s p]
    have := mul_le_mul_of_nonpos_left (show 1 ≤ s by omega)
      (show t ≤ 0 from min_le_left _ _)
    have := min_le_right (0 : ℤ) (c-h 0)
    unfold t at *
    omega
  obtain ⟨j,hj,H⟩ := Int.exists_greatest_of_bdd b ex
  have after (i : ℤ) (hi : j < i) : c < h i := lt_of_not_ge fun w => hi.not_ge (H i w)
  exact ⟨j, by have := after (j+1) (by omega); have := u j; omega, after⟩

open scoped Classical in
/-- comb.count.cycle-lemma.proof. Index the first step by zero. -/
theorem rotations (x : ℤ → ℤ) (m : ℕ) (s : ℤ)
    (period : ∀ j, x (j+m) = x j) (unit : ∀ j, x j = 1 ∨ x j = -1)
    (total : ∑ i ∈ range m, x i = s) (hs : 0 < s) :
    ((range m).filter (fun j : ℕ => Good x m j)).card = s.toNat := by
  classical
  have hm : 0 < (m : ℤ) := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at total
    omega
  let h := height x
  have p (j : ℤ) : h (j+m) = h j + s := by
    have d (i : ℤ) : h (i+1+m) - h (i+1) = h (i+m) - h i := by
      unfold h
      rw [add_right_comm, step, step, period]
      ring
    induction j using Int.induction_on with
    | zero => simpa [h, height] using total
    | succ i ih => have := d i; omega
    | pred i ih =>
      have a := d (-↑i-1)
      rw [sub_add_cancel] at a
      omega
  have V := visits h m s hm hs p (fun j => by
    unfold h
    rw [step]
    have := unit j
    omega)
  have strong (j : ℤ) (hj : Last h j) (i : ℤ) (hi : j < i) : h j < h i := by
    obtain ⟨z,hz,after⟩ := V (h j)
    exact after i (by have : z ≤ j := le_of_not_gt fun a => hj z a hz; omega)
  have good (j : ℤ) : Good x m j ↔ Last h j := by
    constructor
    · intro g i hi
      obtain ⟨r, hr⟩ : ∃ r : ℕ, i = j+r := ⟨(i-j).toNat, by omega⟩
      subst i
      suffices ∀ n : ℕ, 0 < n → h j < h (j+n) from (this r (by omega)).ne'
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        by_cases le : n ≤ m
        · unfold h
          rw [prefixSum]
          exact lt_add_of_pos_right _ (g n hn le)
        have a := ih (n-m) (by omega) (by omega)
        have b := p (j+↑(n-m : ℕ))
        rw [show j+↑(n-m : ℕ)+m = j+n by omega] at b
        omega
    · intro l r hr _
      have a := strong j l (j+r) (by omega)
      unfold h at a
      rw [prefixSum] at a
      omega
  have translate (j t : ℤ) (l : Last h j) : Last h (j+t*m) := by
    intro i hi
    have a := l (i-t*m) (by omega)
    rw [shift h m s p, show h i = h (i-t*m) + t*s by
      simpa using shift h m s p (i-t*m) t]
    omega
  have unique (j i : ℤ) (a : Last h j) (b : Last h i) (e : h j = h i) : j = i := by
    rcases lt_trichotomy j i with w|w|w
    · exact (a i w e.symm).elim
    · exact w
    · exact (b j w e).elim
  rw [← card_range s.toNat]
  apply card_bij (fun (j : ℕ) _ => (h j % s).toNat)
  · intro j _
    exact mem_range.mpr (by have := Int.emod_lt_of_pos (h j) hs; omega)
  · intro i hi j hj eq
    simp only [mem_filter, mem_range, good] at hi hj
    have r : h i % s = h j % s := by
      have := Int.emod_nonneg (h i) hs.ne'
      have := Int.emod_nonneg (h j) hs.ne'
      omega
    let t := h i / s - h j / s
    have E : h i = h (j+t*m) := by
      rw [shift h m s p, show t*s = s*(h i/s) - s*(h j/s) by unfold t; ring]
      have := Int.emod_add_mul_ediv (h i) s
      have := Int.emod_add_mul_ediv (h j) s
      omega
    have z := unique _ _ hi.2 (translate _ t hj.2) E
    rcases lt_trichotomy t 0 with w|w|w
    · have := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hm.le; omega
    · rw [w, zero_mul] at z; omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) hm.le; omega
  · intro c hc
    rw [mem_range] at hc
    obtain ⟨j,hj,H⟩ := V c
    have l := translate j (-(j/m)) (fun i hi => by have := H i hi; omega)
    have r := Int.emod_lt_of_pos j hm
    have a := Int.emod_nonneg j hm.ne'
    have e : ((j%m).toNat : ℤ) = j + -(j/m)*m := by
      rw [neg_mul, mul_comm (j/m)]
      have := Int.emod_add_mul_ediv j m
      omega
    refine ⟨(j%m).toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), (good _).mpr (e.symm ▸ l)⟩, ?_⟩
    rw [e, shift h m s p, hj, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
end Arche.Lessons.Counting.Cycle
