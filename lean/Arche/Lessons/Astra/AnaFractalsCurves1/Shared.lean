import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

namespace Arche.Lessons.Astra.AnaFractalsCurves1.Shared
noncomputable section
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared (f)
open Set Filter Topology

/-- All vertical rescalings, including reflections. -/
def g (r c x : ℝ) := c * f r x

@[simp] lemma unscaled (r : ℝ) : g r 1 = f r := by ext; simp [g]

/-- Whole-number indices are needed on arbitrary real intervals. -/
def node (n : ℕ) (j : ℤ) := (j:ℝ) / 2^n
def span (n : ℕ) : ℝ := 1 / 2^n
def tile (n : ℕ) (j : ℤ) := Icc (node n j) (node n (j+1))
def mid (n : ℕ) (j : ℤ) := (node n j + node n (j+1))/2

lemma span_pos (n : ℕ) : 0 < span n := by unfold span; positivity

lemma shrink : Tendsto span atTop (𝓝 0) := by
  unfold span
  simpa [one_div, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

lemma step (n : ℕ) (j : ℤ) : node n (j+1) - node n j = span n := by
  simp [node, span, ← sub_div]

lemma increasing (n : ℕ) : StrictMono (node n) := by
  intro i j h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

lemma ordered (n : ℕ) (j : ℤ) : node n j < node n (j+1) :=
  increasing n (by omega)

lemma mid_in (n : ℕ) (j : ℤ) : mid n j ∈ tile n j := by
  unfold tile mid
  constructor <;> linarith [ordered n j]

lemma double (n : ℕ) (j : ℤ) : node (n+1) (2*j) = node n j := by
  simp only [node, pow_succ]
  push_cast
  ring

lemma odd (n : ℕ) (j : ℤ) : node (n+1) (2*j+1) = mid n j := by
  simp only [node, mid, pow_succ]
  push_cast
  ring

lemma scaled (n : ℕ) (j : ℤ) : 2^n * node n j = (j:ℝ) := by
  unfold node
  field_simp

lemma floor_node (n : ℕ) (j : ℤ) : ⌊2^n * node n j⌋ = j := by
  rw [scaled, Int.floor_intCast]

lemma inside {a b : ℝ} (h : a < b) : ∃ k j, tile k j ⊆ Icc a b := by
  obtain ⟨k,hk⟩ := (shrink.eventually (gt_mem_nhds (show (0:ℝ) < (b-a)/2 by linarith))).exists
  change span k < (b-a)/2 at hk
  let j := ⌊2^k*a⌋
  have ha : node k j ≤ a := Arche.Lessons.Derivatives.Nowhere.left a k
  have hb : a < node k (j+1) := by
    simpa [node, j, Arche.Lessons.Derivatives.Nowhere.b] using
      Arche.Lessons.Derivatives.Nowhere.right a k
  exact ⟨k,j+1,Icc_subset_Icc hb.le (by linarith [step k j, step k (j+1)])⟩

/-- The j-th dyadic chord slope of the unscaled series. -/
def D (r : ℝ) (n : ℕ) (j : ℤ) :=
  (2:ℝ)^n * (f r (node n (j+1)) - f r (node n j))

lemma quotient (r : ℝ) (n : ℕ) (j : ℤ) : D r n j =
    (f r (node n (j+1)) - f r (node n j)) / (node n (j+1)-node n j) := by
  rw [step, span, one_div, div_inv_eq_mul, D, mul_comm]

/-- The subcells of (k,j) after m bisections have consecutive integer
indices and are bounded by these 2^m+1 division points. -/
def index (j : ℤ) (m i : ℕ) : ℤ := 2^m * j + i

def division (k : ℕ) (j : ℤ) (m i : ℕ) := node (k+m) (index j m i)

lemma index_inc (j : ℤ) (m : ℕ) : StrictMono (index j m) := by
  intro i i' h
  unfold index
  omega

lemma division_inc (k : ℕ) (j : ℤ) (m : ℕ) : StrictMono (division k j m) :=
  (increasing _).comp (index_inc j m)

lemma endpts (k : ℕ) (j : ℤ) (m : ℕ) :
    division k j m 0 = node k j ∧ division k j m (2^m) = node k (j+1) := by
  unfold division node index
  push_cast
  rw [pow_add]
  constructor <;> field_simp
  ring

lemma division_in (k : ℕ) (j : ℤ) (m i : ℕ) (hi : i ≤ 2^m) :
    division k j m i ∈ tile k j := by
  have H := (division_inc k j m).monotone
  rw [tile, ← (endpts k j m).1, ← (endpts k j m).2]
  exact ⟨H (Nat.zero_le _), H hi⟩

lemma index_step (j : ℤ) (m i : ℕ) : index j m (i+1) = index j m i + 1 := by
  simp [index, add_assoc]

lemma subcell (k : ℕ) (j : ℤ) (m : ℕ) (i : Fin (2^m)) :
    tile (k+m) (index j m i.val) ⊆ tile k j := by
  have e := (division_in k j m (i.val+1) i.isLt).2
  rw [division, index_step] at e
  exact Icc_subset_Icc (division_in k j m i.val i.isLt.le).1 e

end
end Arche.Lessons.Astra.AnaFractalsCurves1.Shared
