import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Chains
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

/-!
A cumulative length bound on a parameter interval. Its increments
bound the chords, so they bound the sum on every finite subdivision.
-/

def Controls (N : ℂ → ℝ) (X : ℝ → ℂ) (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → N (X t - X s) ≤ F t - F s

def Cost (N : ℂ → ℝ) (X : ℝ → ℂ) (a b L : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, Controls N X F a b ∧ F b - F a ≤ L

def Bound (N : ℂ → ℝ) (X : ℝ → ℂ) (L : ℝ) : Prop :=
  ∀ a, Cost N X a (a+2*π) L

variable {N : ℂ → ℝ} {X : ℝ → ℂ} {F : ℝ → ℝ} {a b d L M : ℝ}

lemma singleton (h : IsNorm ℝ N) (X : ℝ → ℂ) (a : ℝ) : Cost N X a a 0 := by
  refine ⟨fun _ => 0, ?_, by simp⟩
  intro s t x y z
  rw [le_antisymm y (z.trans x), sub_self, h.zero, sub_self]

lemma join (h : IsNorm ℝ N) (ab : a ≤ b) (bd : b ≤ d)
    (left : Cost N X a b L) (right : Cost N X b d M) : Cost N X a d (L+M) := by
  obtain ⟨F,u,l⟩ := left
  obtain ⟨G,v,r⟩ := right
  let H := fun t => if t ≤ b then F t else F b + (G t - G b)
  have f {t} (ht : t ≤ b) : H t = F t := ite_eq_left ht
  have g {t} (ht : b ≤ t) : H t = F b + (G t - G b) := by
    rcases ht.eq_or_lt with rfl|e
    · simp [H]
    · exact ite_eq_right e.not_ge
  refine ⟨H,?_,by rw [g bd,f ab]; linarith⟩
  intro s t hs st ht
  rcases le_total t b with e|e
  · rw [f e,f (st.trans e)]
    exact u _ _ hs st e
  rw [g e]
  rcases le_total b s with z|z
  · rw [g z]
    linarith [v _ _ z st ht]
  rw [f z]
  linarith [tri h (X s) (X b) (X t),u s b hs z le_rfl,v b t le_rfl e ht]

lemma from_start (h : IsNorm ℝ N) (hp : Function.Periodic X (2*π))
    (start : Cost N X a (a+2*π) L) : Bound N X L := by
  obtain ⟨F,c,l⟩ := start
  intro s
  obtain ⟨k,⟨hs,ht⟩,-⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos s a
  let z := s - k • (2*π)
  change a ≤ z at hs
  change z < a+2*π at ht
  have left : Cost N X z (a+2*π) (F (a+2*π) - F z) :=
    ⟨F,fun x y hx => c x y (hs.trans hx), le_rfl⟩
  have right : Cost N X (a+2*π) (z+2*π) (F z-F a) := by
    refine ⟨fun t => F (t-2*π), ?_, by simp⟩
    intro x y hx hxy hy
    simpa only [hp.sub_eq] using c (x-2*π) (y-2*π) (by linarith) (by linarith) (by linarith)
  obtain ⟨G,u,v⟩ := join h ht.le (by linarith) left right
  refine ⟨fun t => G (t-k • (2*π)), ?_, ?_⟩
  · intro x y hx xy hy
    unfold z at u
    simpa only [hp.sub_zsmul_eq k] using u (x-k • (2*π)) (y-k • (2*π))
      (by linarith) (by linarith) (by linarith)
  · dsimp only
    rw [add_sub_right_comm]
    exact v.trans (by linarith)

lemma sum_le {n : ℕ} {t : ℕ → ℝ} (hb : Bound N X L) (ht : Turn n t) :
    travel N n (X ∘ t) ≤ L := by
  obtain ⟨F,c,l⟩ := hb (t 0)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (F (t (i+1)) - F (t i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have e := Finset.mem_range.mp hi
      apply c
      · exact ht.mono (Nat.zero_le n) e.le (Nat.zero_le i)
      · exact ht.mono e.le e i.le_succ
      · rw [← ht.last]
        exact ht.mono e (mem_Iic.mpr le_rfl) e
    _ = _ := Finset.sum_range_sub (fun i => F (t i)) n
    _ ≤ _ := by rwa [ht.last]

lemma of_edges (h : IsNorm ℝ N) (hp : Function.Periodic X (2*π))
    {n : ℕ} {t : ℕ → ℝ} (ht : Turn n t)
    (edge : ∀ i < n, Cost N X (t i) (t (i+1)) (N (X (t (i+1))-X (t i)))) :
    Bound N X (travel N n (X ∘ t)) := by
  have step (i : ℕ) (hi : i ≤ n) : Cost N X (t 0) (t i) (travel N i (X ∘ t)) := by
    induction i with
    | zero => simpa [travel] using singleton h X (t 0)
    | succ i ih =>
      rw [travel, Finset.sum_range_succ]
      exact join h (ht.mono (Nat.zero_le n) (Nat.le_of_succ_le hi) (Nat.zero_le i))
        (ht.mono (Nat.le_of_succ_le hi) hi i.le_succ) (ih (Nat.le_of_succ_le hi)) (edge i hi)
  apply from_start (a := t 0) h hp
  rw [← ht.last]
  exact step n le_rfl

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Chains
