import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.AnaGridComputation4.Hot

def v (j : ℤ) : ℝ := if j = 0 then 1 else 0
def D (u : ℤ → ℝ) (j : ℤ) := u (j+1) - 2*u j + u (j-1)
def Bounded (u : ℤ → ℝ) : Prop := ∃ M : ℝ, ∀ j, |u j| ≤ M

def Half (s : ℝ) (u : ℤ → ℝ) : Prop :=
  Bounded u ∧ ∀ j, u j - s/2 * D u j = v j
def Step (s : ℝ) (u : ℤ → ℝ) : Prop :=
  Bounded u ∧ ∀ j, u j - s/2 * D u j = v j + s/2 * D v j

def q (s : ℝ) := (1+s-Real.sqrt (1+2*s))/s
def C (s : ℝ) := 1 / Real.sqrt (1+2*s)
def Y (s : ℝ) (j : ℤ) := C s * q s ^ j.natAbs
def W (s : ℝ) (j : ℤ) := 2*Y s j - v j

variable {s : ℝ}

/-- The homogeneous recurrence contracts the supremum of the absolute values.
No assumption that the supremum is attained is needed. -/
lemma unique (hs : 0 < s) {a b : ℤ → ℝ} (ha : Bounded a) (hb : Bounded b)
    (he : ∀ j, a j - s/2 * D a j = b j - s/2 * D b j) : a = b := by
  let d (j : ℤ) := a j - b j
  let M := ⨆ j : ℤ, |d j|
  have hbd : BddAbove (Set.range (fun j => |d j|)) := by
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    exact ⟨A+B, by rintro _ ⟨j,rfl⟩; exact (abs_sub _ _).trans (add_le_add (hA j) (hB j))⟩
  have hm (j : ℤ) : |d j| ≤ M := le_ciSup hbd j
  have hM : M ≤ s*M/(1+s) := by
    apply ciSup_le
    intro j
    have e : (1+s)*d j = s/2 * (d (j+1) + d (j-1)) := by
      specialize he j
      unfold D at he
      unfold d
      linear_combination he
    rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (by positivity : 0 < 1+s),
      ← abs_mul, e, abs_mul, abs_of_pos (by positivity : 0 < s/2)]
    calc
      _ ≤ s/2 * (M+M) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (hm _) (hm _))) (by positivity)
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)] at hM
  funext j
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hm j).trans (by linarith)))

lemma double {y : ℤ → ℝ} (hy : Half s y) : Step s (fun j => 2*y j - v j) := by
  constructor
  · obtain ⟨M,hM⟩ := hy.1
    refine ⟨2*M + 1, fun j => (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hM j) (by norm_num)
    · simp [v]; split <;> norm_num
  · intro j
    have h := hy.2 j
    simp only [D] at h ⊢
    linear_combination 2 * h

lemma root (hs : 0 < s) : 0 < q s ∧ q s < 1 ∧
    s/2 * q s ^ 2 - (1+s)*q s + s/2 = 0 ∧
    1+s-s*q s = Real.sqrt (1+2*s) := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ 1+2*s)
  have hn := Real.sqrt_nonneg (1+2*s)
  have h1 : 1 < Real.sqrt (1+2*s) := by nlinarith
  have h2 : Real.sqrt (1+2*s) < 1+s := by nlinarith [sq_pos_of_pos hs]
  unfold q
  refine ⟨div_pos (by linarith) hs, (div_lt_one hs).mpr (by linarith), ?_, ?_⟩
  · field_simp
    rw [mul_comm s 2]
    linear_combination he
  · field_simp
    ring

private lemma away (hs : 0 < s) (j : ℤ) (hj : 0 < j) : Y s j - s/2 * D (Y s) j = 0 := by
  have h1 : (j+1).natAbs = (j-1).natAbs + 2 := by omega
  have h2 : j.natAbs = (j-1).natAbs + 1 := by omega
  simp only [D,Y,h1,h2,pow_add,pow_one]
  linear_combination -C s * q s ^ (j-1).natAbs * (root hs).2.2.1

lemma solves (hs : 0 < s) : Half s (Y s) := by
  obtain ⟨hp,hu,_,he⟩ := root hs
  constructor
  · refine ⟨C s, fun j => ?_⟩
    have hc : 0 < C s := by unfold C; positivity
    rw [Y,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right hc.le (pow_le_one₀ hp.le hu.le)
  intro j
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have eq (m : ℤ) : Y s (-m) = Y s m := by simp [Y]
    have h := away hs (-j) (by omega)
    rw [D, show -j+1 = -(j-1) by ring, show -j-1 = -(j+1) by ring,eq,eq,eq] at h
    rw [v, ite_eq_right hj.ne, D]
    linear_combination h
  · have hc : C s * (1+s-s*q s) = 1 := by
      rw [he, C, one_div, inv_mul_cancel₀ (by positivity)]
    norm_num [D, v, Y]
    linear_combination hc
  · rw [v, ite_eq_right hj.ne']
    exact away hs j hj

lemma value : W s 0 = 2/Real.sqrt (1+2*s) - 1 := by
  simp [W,Y,C,v,div_eq_mul_inv]

lemma sign (hs : 0 < s) : W s 0 < 0 ↔ 3/2 < s := by
  rw [value, sub_neg, div_lt_one (by positivity)]
  have he := Real.sq_sqrt (by positivity : 0 ≤ 1+2*s)
  have hn := Real.sqrt_nonneg (1+2*s)
  constructor <;> intro h <;> nlinarith

theorem certificate (s : ℝ) (hs : 0 < s) :
    (∀ y w, Half s y → Step s w → ∀ j, w j = 2*y j - v j) ∧
    (0 < q s ∧ q s < 1 ∧ s/2 * q s ^ 2 - (1+s)*q s + s/2 = 0 ∧
      1+s-s*q s = Real.sqrt (1+2*s)) ∧
    Half s (Y s) ∧ (∀ y, Half s y → y = Y s) ∧
    Step s (W s) ∧ (∀ w, Step s w → w = W s) ∧
    W s 0 = 2/Real.sqrt (1+2*s) - 1 ∧ (W s 0 < 0 ↔ 3/2 < s) := by
  have hy := solves hs
  have hw : Step s (W s) := double hy
  refine ⟨?_, root hs, hy, ?_, hw, ?_, value, sign hs⟩
  · intro y w h k
    exact congrFun (unique hs k.1 (double h).1 (fun j => (k.2 j).trans ((double h).2 j).symm))
  · exact fun _ h => unique hs h.1 hy.1 (fun j => (h.2 j).trans (hy.2 j).symm)
  · exact fun _ h => unique hs h.1 hw.1 (fun j => (h.2 j).trans (hw.2 j).symm)

end Arche.Lessons.Astra.AnaGridComputation4.Hot
