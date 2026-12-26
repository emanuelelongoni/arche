import Arche.Lessons.Symbolic.Sturmian

namespace Arche.Lessons.Astra.TopSymbols2.MissingPair

open Arche.Lessons.Symbolic.Sturmian Arche.Lessons.Symbolic.Words Set
noncomputable section

variable {a b : ℝ} {n d : ℕ}

def Gap (x : ℕ → ℤ) (n d : ℕ) : Prop :=
  0 < d ∧ x n = 1 ∧ x (n+d) = 1 ∧ ∀ i, 0 < i → i < d → x (n+i) = 0

def rise (a b : ℝ) (n i : ℕ) : ℤ := ⌊Int.fract (n*a+b) + i*a⌋

lemma diff (i : ℕ) :
    rot a b (n+i) = rise a b n (i+1) - rise a b n i := by
  have e (k : ℕ) : rise a b n k = ⌊((n+k:ℕ):ℝ)*a+b⌋ - ⌊n*a+b⌋ := by
    unfold rise Int.fract
    rw [show (n:ℝ)*a+b - ↑⌊n*a+b⌋ + k*a = ((n+k:ℕ):ℝ)*a+b - ↑⌊n*a+b⌋ by push_cast; ring,
      Int.floor_sub_intCast]
  rw [e, e, rot]
  push_cast
  ring_nf

lemma zero_rise : rise a b n 0 = 0 := by
  simp [rise, Int.floor_fract]

lemma gap_iff (ha : 0 < a) (hb : a < 1) (hd : 0 < d) :
    Gap (rot a b) n d ↔
      1 ≤ Int.fract (n*a+b) + a ∧
      Int.fract (n*a+b) + d*a < 2 ∧
      2 ≤ Int.fract (n*a+b) + (d+1:ℝ)*a := by
  have t := Int.fract_lt_one (n*a+b)
  have f : rot a b n = rise a b n 1 := by simpa [zero_rise] using (diff (a:=a) (b:=b) (n:=n) 0)
  constructor
  · rintro ⟨_, first,last,mid⟩
    rw [f] at first
    have r (i : ℕ) (h : 0 < i) (hi : i ≤ d) : rise a b n i = 1 := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases z : i = 0
        · subst i; exact first
        have m := mid i (by omega) (by omega)
        rw [diff] at m
        have := ih (by omega) (by omega)
        omega
    have rd := r d hd le_rfl
    rw [diff,rd] at last
    have rl : rise a b n (d+1) = 2 := by omega
    unfold rise at first rd rl
    rw [Int.floor_eq_iff] at first rd rl
    push_cast at first rd rl
    exact ⟨by linarith [first.1], by linarith [rd.2], by linarith [rl.1]⟩
  · rintro ⟨h,l,u⟩
    have r (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : rise a b n i = 1 := by
      have m : (1:ℝ) ≤ i := by exact_mod_cast hi
      have m' : (i:ℝ) ≤ d := by exact_mod_cast hi'
      rw [rise, Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    have rl : rise a b n (d+1) = 2 := by
      rw [rise, Int.floor_eq_iff]
      push_cast
      exact ⟨u,by linarith⟩
    refine ⟨hd, f.trans (r 1 le_rfl hd), ?_, fun i hi hi' => ?_⟩
    · rw [diff,rl,r d hd le_rfl]; norm_num
    · rw [diff,r _ (by omega) (by omega),r i hi hi'.le, sub_self]

lemma far (irr : Irrational a) {s t : ℝ} (hs : 0 ≤ s) (lt : s < t) (ht : t ≤ 1) (N : ℕ) :
    ∃ k ≥ N, Int.fract (k * a + b) ∈ Ioo s t := by
  obtain ⟨i,hi⟩ := visit (β := N*a+b) irr hs lt ht
  exact ⟨N+i, by omega, by rw [show ((N+i:ℕ):ℝ)*a+b = i*a+(N*a+b) by push_cast; ring]; exact hi⟩

lemma gaps (ha : 0 < a) (hb : a < 1) (irr : Irrational a) (b : ℝ) :
    let q := ⌊1/a⌋₊
    (∀ n d, Gap (rot a b) n d → d = q ∨ d = q + 1) ∧
    (∀ N, ∃ n ≥ N, Gap (rot a b) n q) ∧ (∀ N, ∃ n ≥ N, Gap (rot a b) n (q+1)) := by
  let q := ⌊1/a⌋₊
  have lo : (q:ℝ) * a < 1 := by
    apply (lt_div_iff₀ ha).mp
    refine lt_of_le_of_ne (Nat.floor_le (by positivity)) ?_
    intro e
    exact irr.inv.ne_int (q:ℤ) (by push_cast; rw [← one_div]; exact e.symm)
  have hi : 1 < ((q:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (1/a))
  have pos : 0 < q := by
    by_contra! h
    have z : q = 0 := by omega
    rw [z] at hi
    norm_num at hi
    linarith
  refine ⟨fun n d g => ?_, fun N => ?_, fun N => ?_⟩
  · obtain ⟨x,y,z⟩ := (gap_iff ha hb g.1).mp g
    have h := Int.fract_lt_one (n*a+b)
    change d = q ∨ d = q+1
    by_contra! bad
    rcases show d+1 ≤ q ∨ q+2 ≤ d by omega with h'|h'
    · have u : (d:ℝ)+1 ≤ q := by exact_mod_cast h'
      nlinarith
    · have u : (q:ℝ)+2 ≤ d := by exact_mod_cast h'
      nlinarith
  · obtain ⟨k,hk,h⟩ := far (b:=b) irr (s:=2-(q+1:ℝ)*a) (t:=1)
      (by linarith) (by linarith) le_rfl N
    exact ⟨k,hk,(gap_iff ha hb pos).mpr ⟨by linarith [h.1], by linarith [h.2], by linarith [h.1]⟩⟩
  · obtain ⟨k,hk,h⟩ := far (b:=b) irr (s:=1-a) (t:=2-(q+1:ℝ)*a)
      (by linarith) (by linarith) (by linarith) N
    refine ⟨k,hk,(gap_iff ha hb (Nat.succ_pos q)).mpr ?_⟩
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2], by linarith [h.1]⟩
