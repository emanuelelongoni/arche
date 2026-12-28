import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Cover

/-! Per-column estimates for the actual minimum over finite sets of
integer-indexed grid intervals. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Squares
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

open Set (Icc)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Cover

def base (n j : ℕ) := Icc (cell n j 0) (cell n j 1)
def heights (r : ℝ) (n j : ℕ) := f r '' base n j
def q (r : ℝ) (n j : ℕ) := least n (heights r n j)
def Q (r : ℝ) (n : ℕ) := ∑ j ∈ range (2^n), q r n j
def K (r : ℝ) := 1/(2*r-1)+1/(2*(1-r))

lemma mem (n j : ℕ) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : cell n j t ∈ base n j := by
  obtain ⟨l,u⟩ := h
  unfold base cell
  constructor <;> gcongr

lemma parameter {n j : ℕ} {x : ℝ} (hx : x ∈ base n j) :
    ∃ t ∈ Icc (0:ℝ) 1, x = cell n j t := by
  obtain ⟨l,u⟩ := hx
  rw [cell,div_le_iff₀ (by positivity)] at l
  rw [cell,le_div_iff₀ (by positivity)] at u
  exact ⟨x*2^n-j,⟨by linarith,by linarith⟩,by rw [cell,eq_div_iff (by positivity)]; ring⟩

variable {r : ℝ} (hr : 0 < r) (h1 : r < 1)
include hr h1

lemma endpoints (n j : ℕ) :
    ∃ a b : ℝ, a ≤ b ∧ heights r n j = Icc a b ∧ r^n/2 ≤ b-a := by
  have ne : (base n j).Nonempty := ⟨_,mem n j (Set.left_mem_Icc.mpr zero_le_one)⟩
  have c := (cont hr h1).continuousOn (s := base n j)
  obtain ⟨x,hx,l⟩ := isCompact_Icc.exists_isMinOn ne c
  obtain ⟨y,hy,u⟩ := isCompact_Icc.exists_isMaxOn ne c
  have h : heights r n j = Icc (f r x) (f r y) := by
    refine Set.Subset.antisymm ?_
      ((isPreconnected_Icc.image _ c).ordConnected.out ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)
    rintro z ⟨w,hw,rfl⟩
    exact ⟨l hw,u hw⟩
  refine ⟨_,_,l hy,h,?_⟩
  have e : f r (cell n j (1/2)) ≤ f r y := u (mem n j (by norm_num))
  rw [Slopes.middle hr h1] at e
  have left : f r x ≤ f r (cell n j 0) := l (mem n j (by simp))
  have right : f r x ≤ f r (cell n j 1) := l (mem n j (by simp))
  linarith

lemma slopes_le {n j : ℕ} (hj : j < 2^n) :
    |Shared.slope r n j| ≤ ∑ i ∈ range n, (2*r)^i := by
  obtain ⟨e,h⟩ := Slopes.cells hr h1 n
  obtain ⟨v,hv⟩ := e.surjective ⟨j,hj⟩
  have p := h v
  rw [hv] at p
  exact p.symm ▸ Growth.slopeBound hr v

lemma spread {n j : ℕ} (hj : j < 2^n) {x y : ℝ}
    (hx : x ∈ base n j) (hy : y ∈ base n j) :
    (2:ℝ)^n*(f r x-f r y) ≤ (∑ i ∈ range n, (2*r)^i) + (2*r)^n/(2*(1-r)) := by
  obtain ⟨t,ht',rfl⟩ := parameter hx
  obtain ⟨s,hs,rfl⟩ := parameter hy
  have e : |t-s| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ht'.2,hs.1],by linarith [hs.2,ht'.1]⟩
  rw [Slopes.chord hr h1 _ _ _ ht', Slopes.chord hr h1 _ _ _ hs]
  calc
    _ = Shared.slope r n j * (t-s) + (2*r)^n*(f r t-f r s) := by
      rw [Shared.slope,mul_pow]
      ring
    _ ≤ _ := by
      apply add_le_add
      · refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) e).trans (slopes_le hr h1 hj)
      · rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          ((sub_le_self _ (ht hr h1 s).1).trans (ht hr h1 t).2) (by positivity)

lemma column {n j : ℕ} (hj : j < 2^n) :
    q r n j ∈ sizes n (heights r n j) ∧ 1 ≤ q r n j ∧
    (2*r)^n/2 ≤ q r n j ∧
    (q r n j : ℝ) ≤ (∑ i ∈ range n, (2*r)^i) + (2*r)^n/(2*(1-r))+2 := by
  obtain ⟨a,b,ab,g,k⟩ := endpoints hr h1 n j
  have ma : a ∈ heights r n j := g.symm ▸ Set.left_mem_Icc.mpr ab
  have mb : b ∈ heights r n j := g.symm ▸ Set.right_mem_Icc.mpr ab
  obtain ⟨x,hx,ex⟩ := ma
  obtain ⟨y,hy,ey⟩ := mb
  have z := spread hr h1 hj hy hx
  rw [ex,ey] at z
  rw [q,g]
  obtain ⟨a,b',l,u⟩ := count n ab
  refine ⟨a,b',le_trans ?_ l,u.trans (add_le_add_left z 2)⟩
  rw [mul_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)

omit hr h1 in
lemma add_columns (r : ℝ) (n : ℕ) {l u : ℝ}
    (h : ∀ j < 2^n, l ≤ q r n j ∧ (q r n j : ℝ) ≤ u) :
    (2:ℝ)^n*l ≤ Q r n ∧ (Q r n : ℝ) ≤ (2:ℝ)^n*u := by
  rw [Q,Nat.cast_sum]
  have low := Finset.sum_le_sum (s := range (2^n)) fun j hj => (h j (mem_range.mp hj)).1
  have high := Finset.sum_le_sum (s := range (2^n)) fun j hj => (h j (mem_range.mp hj)).2
  simpa [nsmul_eq_mul] using And.intro low high

theorem squares (n : ℕ) :
    (∀ j < 2^n, q r n j ∈ sizes n (heights r n j) ∧
      ∀ m ∈ sizes n (heights r n j), q r n j ≤ m) ∧
    (1/2 < r → (4*r)^n / 2 ≤ Q r n ∧ (Q r n : ℝ) ≤ (K r+2)*(4*r)^n) ∧
    (r = 1/2 → (2:ℝ)^n ≤ Q r n ∧ (Q r n : ℝ) ≤ (n+3:ℝ)*2^n) := by
  refine ⟨fun _ h => ⟨(column hr h1 h).1,fun _ e => Nat.sInf_le e⟩,fun h => ?_,fun h => ?_⟩
  · have g : 1 < 2*r := by linarith
    have e : 4*r = 2*(2*r) := by ring
    have hi (j) (hj : j < 2^n) : (q r n j:ℝ) ≤ (K r+2)*(2*r)^n := by
      apply (column hr h1 hj).2.2.2.trans
      rw [geom_sum_eq g.ne']
      calc
        _ ≤ (2*r)^n/(2*r-1) + (2*r)^n/(2*(1-r)) + 2*(2*r)^n := by
          have a := div_le_div_of_nonneg_right
            (sub_le_self ((2*r)^n) zero_le_one) (sub_nonneg.mpr g.le)
          have b : 1 ≤ (2*r)^n := one_le_pow₀ g.le
          linarith
        _ = _ := by unfold K; ring
    obtain ⟨l,u⟩ := add_columns r n (fun j hj => ⟨(column hr h1 hj).2.2.1,hi j hj⟩)
    rw [e,mul_pow]
    constructor
    · convert l using 1
      ring
    · convert u using 1
      ring
  · subst r
    have c (j) (hj : j < 2^n) :
        (1:ℝ) ≤ q (1/2) n j ∧ (q (1/2) n j:ℝ) ≤ n+3 := by
      obtain ⟨_,l,_,u⟩ := column hr h1 hj
      refine ⟨by exact_mod_cast l, u.trans ?_⟩
      norm_num
      linarith
    simpa [mul_comm] using add_columns _ _ c

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Squares


