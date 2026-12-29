import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Circle

/-! x.ana.near.between-six-and-eight.solution. Use the real coordinate plane ℂ.
The inscribed list keeps both side midpoints even when s = 1/2. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis2.Between

open Set Filter Topology
open scoped Real Pointwise
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared


local notation "J" => Complex.I
variable {s : ℝ} {N : ℂ → ℝ}

def d (s : ℝ) : ℂ := s • (1 + J)
def sites (s : ℝ) : Set ℂ := {1, d s, J, -1, -d s, -J}
def B (s : ℝ) := convexHull ℝ (sites s)
def list (s : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => d s
  | 2 => J
  | 3 => -1
  | 4 => -d s
  | 5 => -J
  | _ => 1

theorem generate (s) : hull 6 (list s) = B s := by
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i ≤ 6 at hi
    interval_cases i <;> simp [list,sites]
  · simp only [sites,mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,by norm_num,rfl⟩
    · exact ⟨1,by norm_num,rfl⟩
    · exact ⟨2,by norm_num,rfl⟩
    · exact ⟨3,by norm_num,rfl⟩
    · exact ⟨4,by norm_num,rfl⟩
    · exact ⟨5,by norm_num,rfl⟩

theorem cv (s) : Convex ℝ (B s) := convex_convexHull _ _
theorem cp (s) : IsCompact (B s) := by rw [← generate]; exact hull_compact 6 _
theorem centre (s) : (0 : ℂ) ∈ interior (B s) := by
  apply Lists.surrounds (cv s) (u := 1) (v := J) (by simp [det]) <;>
    apply subset_convexHull ℝ <;> simp [sites]

theorem balanced (s) : Balanced ℝ (B s) := by
  have neg : -sites s = sites s := by
    ext z
    simp only [Set.mem_neg,sites,mem_insert_iff,mem_singleton_iff,neg_eq_iff_eq_neg,neg_neg]
    tauto
  have eq : -B s = B s := by unfold B; rw [← convexHull_neg,neg]
  apply (balanced_iff_neg_mem (cv s)).mpr
  intro x hx
  change -x ∈ B s
  exact Set.mem_neg.mp (eq.symm.subset hx)

theorem norm_ball (s : ℝ) : IsNorm ℝ (gauge (B s)) ∧ ball (gauge (B s)) = B s := by
  have nh := mem_interior_iff_mem_nhds.mp (centre s)
  have ab := absorbent_nhds_zero (𝕜 := ℝ) nh
  refine ⟨⟨gauge_nonneg,fun _ e => (gauge_eq_zero ab ((cp s).isVonNBounded ℝ)).mp e,
    gauge_smul (balanced s),gauge_add_le (cv s) ab⟩,?_⟩
  ext z
  change gauge (B s) z ≤ 1 ↔ _
  rw [gauge_le_one_iff_mem_closure (cv s) nh,(cp s).isClosed.closure_eq]

theorem order (hs : 0 < s) : ∃ t, Turn 6 t ∧ ∀ i ≤ 6, Ray (t i) (list s i) := by
  have a : Ray 0 1 := ⟨1,one_pos,by simp⟩
  have c : Ray (π / 2) J := ⟨1,one_pos,by simp⟩
  have det1 : 0 < det 1 (d s) := by simpa [det,d] using hs
  obtain ⟨b,⟨l,r⟩,ray⟩ := Angles.next a det1
  have mid : b < π / 2 := by
    by_contra! h
    have low := Angles.nonneg c ray h (by linarith [Real.pi_pos])
    have e : det J (d s) = -s := by simp [det,d]
    linarith
  refine ⟨Six.angles 0 b (π / 2),⟨?_,rfl⟩,?_⟩
  · intro i hi j hj ij
    change i ≤ 6 at hi
    change j ≤ 6 at hj
    interval_cases i <;> interval_cases j <;> first | omega | simp only [Six.angles]; linarith
  · intro i hi
    interval_cases i
    · exact a
    · exact ray
    · exact c
    · exact a.neg
    · exact ray.neg
    · exact c.neg
    · simpa only [Ray,Six.angles,list,dir_per 0] using a

abbrev X := Complex.reCLM.toLinearMap
abbrev Y := Complex.imCLM.toLinearMap

theorem support (L : ℂ →ₗ[ℝ] ℝ) (u : |L 1| ≤ 1) (v : |L (d s)| ≤ 1) (w : |L J| ≤ 1) :
    ∀ z ∈ B s, |L z| ≤ 1 := by
  apply Four.abs_hull
  intro z hz
  simp only [sites,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [u,v,w]

theorem border (lo : 1/2 ≤ s) (hi : s ≤ 1) :
    ∀ i ≤ 6, list s i ∉ interior (B s) := by
  have hn : 0 ≤ s := by linarith
  have hx := Four.support_both X (support (s := s) X (by simp [X])
    (by simpa [X,d,abs_of_nonneg hn] using hi) (by simp [X])) (x := 1) (by simp [X])
  have hy := Four.support_both Y (support (s := s) Y (by simp [Y])
    (by simpa [Y,d,abs_of_nonneg hn] using hi) (by simp [Y])) (x := J) (by simp [Y])
  let L : ℂ →ₗ[ℝ] ℝ := (2*s)⁻¹ • (X + Y)
  have pos : 0 < 2*s := by linarith
  have le : |(2*s)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr pos), inv_le_one₀ pos]; linarith
  have eq : L (d s) = 1 := by
    change (2*s)⁻¹ * ((d s).re + (d s).im) = 1
    simp only [d,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
    field_simp
    ring
  have hd := Four.support_both L (support (s := s) L (by simpa [L,X,Y] using le)
    (by simp [eq]) (by simpa [L,X,Y] using le)) eq
  intro i h
  interval_cases i
  · exact hx.1
  · exact hd.1
  · exact hy.1
  · exact hx.2
  · exact hd.2
  · exact hy.2
  · exact hx.1


theorem polygon (lo : 1/2 ≤ s) (hi : s ≤ 1) : ∃ t, Polygon 6 t (list s) := by
  obtain ⟨t,turn,ray⟩ := order (s := s) (by linarith)
  refine ⟨t,turn,ray,rfl,?_,?_⟩
  · rw [generate]; exact centre s
  · rw [generate]; exact border lo hi

/-- Each point of the segment from (-1,0) to (0,1) lies on the support y-x=1. -/
theorem quarter (h : IsNorm ℝ N) (e : ball N = B s) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) :
    N (a • (-1 : ℂ) + b • J) = 1 := by
  apply Lists.of_ball h
  · rw [e]
    exact cv s (by apply subset_convexHull ℝ; simp [sites])
      (by apply subset_convexHull ℝ; simp [sites]) ha hb sum
  · rw [e]
    refine (Four.support_both (Y-X) (support (s := s) (Y-X) (by simp [X,Y])
      (by simp [X,Y,d]) (by simp [X,Y])) ?_).1
    simp [X,Y]
    linarith

theorem travel_value (lo : 1/2 ≤ s) (hi : s ≤ 1) (h : IsNorm ℝ N) (e : ball N = B s) :
    travel N 6 (list s) = 4 + 2/s := by
  have pos : 0 < s := by linarith
  have a : N (d s - 1) = 1 := by
    rw [show d s - 1 = (1-s) • (-1 : ℂ) + s • J by unfold d; module]
    exact quarter h e _ _ (by linarith) pos.le (by ring)
  have b : N (J - d s) = 1 := by
    rw [show J - d s = s • (-1 : ℂ) + (1-s) • J by unfold d; module]
    exact quarter h e _ _ pos.le (by linarith) (by ring)
  have v : N (d s) = 1 :=
    Lists.of_ball h (by rw [e]; apply subset_convexHull ℝ; simp [sites])
      (by rw [e]; exact border lo hi 1 (by decide))
  have c : N (1+J) = 1/s := by
    rw [d,homogeneous h pos.le] at v
    exact (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans v)
  simp only [travel,Finset.sum_range_succ,Finset.sum_range_zero,list]
  rw [show -(1:ℂ)-J = -(1+J) by abel,
      show -d s - -1 = -(d s - 1) by abel,show -J - -d s = -(J-d s) by abel,sub_neg_eq_add]
  simp only [h.neg,a,b,c]
  ring

theorem length (lo : 1/2 ≤ s) (hi : s ≤ 1) (h : IsNorm ℝ N) (e : ball N = B s) :
    circumference N = 4 + 2/s := by
  obtain ⟨t,P⟩ := polygon lo hi
  exact ((Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Circle.certificate N h).2.2.1
    6 t (list s) P (e.trans (generate s).symm)).trans (travel_value lo hi h e)

theorem realize {l : ℝ} (hl : l ∈ Icc (6:ℝ) 8) :
    ∃ s ∈ Icc (1/2 : ℝ) 1, 4 + 2/s = l ∧ circumference (gauge (B s)) = l := by
  obtain ⟨a,b⟩ := hl
  have pos : 0 < l-4 := by linarith
  let s := 2/(l-4)
  have lo : 1/2 ≤ s := (le_div_iff₀ pos).mpr (by linarith)
  have hi : s ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have eq : 4 + 2/s = l := by unfold s; field_simp; ring
  exact ⟨s,⟨lo,hi⟩,eq,(length lo hi (norm_ball s).1 (norm_ball s).2).trans eq⟩

/-- The properties of the six-point hull in (a), the circumference for any
norm having this ball in (b), and the exact range over all norms in (c). -/
theorem certificate :
    (∀ s ∈ Icc (1/2 : ℝ) 1, Convex ℝ (B s) ∧ IsCompact (B s) ∧ -B s = B s ∧
      (∃ r > 0, Metric.ball (0 : ℂ) r ⊆ B s) ∧
      IsNorm ℝ (gauge (B s)) ∧ ball (gauge (B s)) = B s ∧
      ∀ N : ℂ → ℝ, IsNorm ℝ N → ball N = B s → circumference N = 4 + 2/s) ∧
    {l | ∃ N : ℂ → ℝ, IsNorm ℝ N ∧ circumference N = l} = Icc (6:ℝ) 8 ∧
    ∀ l ∈ Icc (6:ℝ) 8, ∃ s ∈ Icc (1/2 : ℝ) 1,
      4 + 2/s = l ∧ circumference (gauge (B s)) = l := by
  refine ⟨fun s hs => ⟨cv s,cp s,(balanced s).neg_eq,
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (centre s)),
    (norm_ball s).1,(norm_ball s).2,fun _ => length hs.1 hs.2⟩,?_,fun _ => realize⟩
  ext l
  constructor
  · rintro ⟨N,h,rfl⟩
    exact (Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Circle.certificate N h).2.1
  · intro hl
    obtain ⟨s,_,_,e⟩ := realize hl
    exact ⟨_,(norm_ball s).1,e⟩

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis2.Between
