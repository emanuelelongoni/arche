import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Strips
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Straight

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Posts
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

open Strips Straight

/-- The two x-coordinates in column j, with zero-based numbering. -/
def rail (j : Fin n) (r : Bool) : ℝ := if r then (j.val:ℝ)+5/6 else (j.val:ℝ)+1/6

lemma inner (j : Fin n) (r : Bool) :
    (j.val:ℝ) < rail j r ∧ rail j r < (j.val:ℝ)+1 := by
  cases r <;> simp [rail] <;> norm_num

lemma rail_bounds (j : Fin n) (r : Bool) :
    -1 ≤ rail j r ∧ rail j r ≤ (n:ℝ)+1 := by
  obtain ⟨a,b⟩ := unit_bounds j
  obtain ⟨d,e⟩ := inner j r
  exact ⟨by linarith, by linarith⟩

lemma rail_clear (j : Fin n) (r : Bool) : clear n (rail j r) := by
  obtain ⟨a,b⟩ := inner j r
  apply clear_cell a.le b.le
  cases r
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    simp only [c,rail,Bool.false_eq_true,ite_false]
    linarith
  · apply lt_of_lt_of_le _ (le_abs_self _)
    simp only [c,rail,ite_true]
    linarith

lemma rail_mem (j : Fin n) (r : Bool) {y : ℝ} (a : -1 ≤ y) (b : y ≤ 2) :
    (rail j r,y) ∈ core n :=
  safe (rail_bounds j r).1 (rail_bounds j r).2 a b (.inr (.inr fun i => (rail_clear j r i).le))

def foot (j : Fin n) (r : Bool) : core n :=
  ⟨(rail j r,-1/4),rail_mem _ _ (by norm_num) (by norm_num)⟩
def cap (j : Fin n) (r : Bool) : core n :=
  ⟨(rail j r,5/6),rail_mem _ _ (by norm_num) (by norm_num)⟩

lemma below {x y : Plane} (a : x ∈ core n) (b : y ∈ core n) (d : x.2 ≤ 1/3)
    (e : y.2 ≤ 1/3) : Good (T n) x y := by
  obtain ⟨x₁,x₂,x₃,x₄⟩ := bounds ⟨x,a⟩
  obtain ⟨y₁,y₂,y₃,y₄⟩ := bounds ⟨y,b⟩
  intro t
  rw [coords_segment]
  have z := mix_le t d e
  exact ⟨safe (le_mix t x₁ y₁) (mix_le t x₂ y₂) (le_mix t x₃ y₃)
    (mix_le t x₄ y₄) (.inl z),.inl (lt_of_le_of_lt z (by norm_num))⟩

lemma across {j : Fin n} {u v : ℝ} (a : (j.val:ℝ) < u ∧ u < (j.val:ℝ)+1)
    (b : (j.val:ℝ) < v ∧ v < (j.val:ℝ)+1) : Good (B j) (u,5/6) (v,5/6) := by
  intro t
  rw [coords_segment]
  dsimp only
  rw [mix_same]
  have d := lt_mix t a.1 b.1
  have e := mix_lt t a.2 b.2
  obtain ⟨l,r⟩ := unit_bounds j
  exact ⟨safe (by linarith) (by linarith) (by norm_num) (by norm_num)
    (.inr (.inl (by norm_num))),by exact ⟨by norm_num,d,e⟩⟩

lemma along (j : Fin n) (r : Bool) :
    Good (T n) (foot j r).val (cap j r).val := by
  intro t
  rw [coords_segment]
  dsimp only [foot,cap]
  rw [mix_same]
  exact ⟨rail_mem j r (le_mix t (by norm_num) (by norm_num))
      (mix_le t (by norm_num) (by norm_num)),.inr (rail_clear j r)⟩

lemma towards (j : Fin n) (r : Bool) : Good (T n) (start n).val (foot j r).val :=
  below (start n).property (foot j r).property (by norm_num [start,base]) (by norm_num [foot])

def leg (j : Fin n) (r : Bool) : Path (start n) (cap j r) :=
  (line (x := start n) (y := foot j r) (towards j r)).trans (line (along j r))

def cross (j : Fin n) : Path (cap j false) (cap j true) :=
  line (across (inner j false) (inner j true))

theorem leg_T (j : Fin n) (r : Bool) : stays (leg j r) (T n) :=
  join_in (line_in _) (line_in _)

theorem cross_B (j : Fin n) : stays (cross j) (B j) := line_in _

lemma down (x : core n) (h : x ∈ T n) : Good (T n) x.val (x.val.1,-1/2) := by
  intro t
  rw [coords_segment]
  dsimp only
  rw [mix_same]
  obtain ⟨a,b,d,e⟩ := bounds x
  have u := le_mix t d (by norm_num : (-1:ℝ) ≤ -1/2)
  have v := mix_le t e (by norm_num : (-1:ℝ)/2 ≤ 2)
  rcases h with l|m
  · have w := mix_lt t l (by norm_num : (-1:ℝ)/2 < 1/2)
    rcases low x l with h|h
    · exact ⟨safe a b u v (.inl (mix_le t h (by norm_num))),.inl w⟩
    · exact ⟨safe a b u v (.inr (.inr h)),.inl w⟩
  · exact ⟨safe a b u v (.inr (.inr fun j => (m j).le)),.inr m⟩

lemma rise (j : Fin n) (x : core n) (h : x ∈ B j) : Good (B j) x.val (x.val.1,5/6) := by
  intro t
  rw [coords_segment]
  dsimp only
  rw [mix_same]
  obtain ⟨a,b,d,e⟩ := bounds x
  have u := le_mix t d (by norm_num : (-1:ℝ) ≤ 5/6)
  have v := mix_le t e (by norm_num : (5:ℝ)/6 ≤ 2)
  refine ⟨safe a b u v (.inr ?_),lt_mix t h.1 (by norm_num),h.2⟩
  exact (high x h.1).imp_left fun l => le_mix t l (by norm_num)

lemma tree (n : ℕ) :
    (∀ x ∈ T n, ∃ p : Path (start n) x, stays p (T n)) ∧
    ∀ {x y : core n} (p q : Path x y), stays p (T n) → stays q (T n) → arr p = arr q := by
  refine contract (start n) (fun x => (x.1,-1/2)) (by fun_prop) down ?_
  intro x _
  obtain ⟨a,b,_⟩ := bounds x
  apply below _ (start n).property (by norm_num) (by norm_num [start,base])
  exact safe a b (by norm_num) (by norm_num) (.inl (by norm_num))

lemma strip (j : Fin n) :
    (∀ x ∈ B j, ∃ p : Path (cap j false) x, stays p (B j)) ∧
    ∀ {x y : core n} (p q : Path x y), stays p (B j) → stays q (B j) → arr p = arr q :=
  contract (cap j false) (fun x => (x.1,5/6)) (by fun_prop) (rise j)
    (fun _ hx => across hx.2 (inner j false))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Posts
