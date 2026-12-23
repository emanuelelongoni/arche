import Mathlib
import Arche.Lessons.RealLine.Subsequences

namespace Arche.Lessons.RealLine.Compact
open Set Filter Topology
variable {ι : Type*} (U : ι → Set ℝ) {a b : ℝ}

def Covered (l r : ℝ) : Prop :=
  ∃ F : Finset ι, ∀ x ∈ Icc l r, ∃ i ∈ F, x ∈ U i

private lemma single {l r : ℝ} (i : ι) (h : Icc l r ⊆ U i) : Covered U l r :=
  ⟨{i}, fun _ hx => ⟨i, Finset.mem_singleton_self _, h hx⟩⟩

private lemma join {l m r : ℝ} (h : Covered U l m) (g : Covered U m r) :
    Covered U l r := by
  classical
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  refine ⟨F ∪ G, fun x hx => ?_⟩
  rcases le_total x m with p|p
  · obtain ⟨i,hi,q⟩ := hF x ⟨hx.1,p⟩
    exact ⟨i,Finset.mem_union_left _ hi,q⟩
  · obtain ⟨i,hi,q⟩ := hG x ⟨p,hx.2⟩
    exact ⟨i,Finset.mem_union_right _ hi,q⟩

variable (hab : a ≤ b) (op : ∀ i, IsOpen (U i))
  (cov : ∀ x ∈ Icc a b, ∃ i, x ∈ U i)
include hab op cov

/-- ana.line.heine-borel.proof-by-a-supremum -/
theorem supremum : Covered U a b := by
  let S := {x ∈ Icc a b | Covered U a x}
  have start : a ∈ S := by
    obtain ⟨i,hi⟩ := cov a ⟨le_rfl,hab⟩
    exact ⟨⟨le_rfl,hab⟩,single U i (by simpa using hi)⟩
  have bound : b ∈ upperBounds S := fun _ hx => hx.1.2
  let s := sSup S
  have hs : IsLUB S s := isLUB_csSup ⟨a,start⟩ ⟨b,bound⟩
  have ins : s ∈ Icc a b := ⟨hs.1 start,hs.2 bound⟩
  obtain ⟨i,hi⟩ := cov s ins
  obtain ⟨e,he,ball⟩ := Metric.isOpen_iff.mp (op i) s hi
  obtain ⟨x,hx,near,_⟩ := hs.exists_between (sub_lt_self s he)
  have extend (y : ℝ) (hy : y < s+e) : Covered U a y := by
    refine join U hx.2 (single U i fun z hz => ball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  have reached := extend s (lt_add_of_pos_right _ he)
  have stop : s = b := by
    refine ins.2.eq_or_lt.resolve_right fun h => ?_
    obtain ⟨y,sy,yb⟩ := exists_between (lt_min h (lt_add_of_pos_right s he))
    exact sy.not_ge (hs.1 (show y ∈ S from
      ⟨⟨ins.1.trans sy.le,(lt_min_iff.mp yb).1.le⟩,extend y (lt_min_iff.mp yb).2⟩))
  exact stop ▸ reached

/-- ana.line.heine-borel.proof-by-bisection -/
theorem bisection : Covered U a b := by
  by_contra bad
  let Bad := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ ¬ Covered U p.1 p.2}
  have half (p : Bad) : ∃ q : Bad, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      q.val.2-q.val.1 = (p.val.2-p.val.1)/2 := by
    obtain ⟨⟨l,r⟩,h,g⟩ := p
    dsimp at *
    by_cases c : Covered U l ((l+r)/2)
    · refine ⟨⟨((l+r)/2,r),by dsimp; linarith,fun t => g (join U c t)⟩,?_⟩
      dsimp; constructor <;> first | linarith | constructor <;> linarith
    · refine ⟨⟨(l,(l+r)/2),by dsimp; linarith,c⟩,?_⟩
      dsimp; constructor <;> first | linarith | constructor <;> linarith
  choose next spec using half
  let I : ℕ → Bad := Nat.rec ⟨(a,b),hab,bad⟩ (fun _ p => next p)
  let l := fun n => (I n).val.1
  let r := fun n => (I n).val.2
  have step (n : ℕ) : l n ≤ l (n+1) ∧ r (n+1) ≤ r n ∧
      r (n+1)-l (n+1) = (r n-l n)/2 := spec (I n)
  have width (n : ℕ) : r n-l n = (b-a)*(1/2)^n := by
    induction n with
    | zero => change b-a = (b-a)*(1/2:ℝ)^0; simp
    | succ n ih => rw [(step n).2.2,ih,pow_succ]; ring
  obtain ⟨s,hs,_⟩ := Sequences.nested l r (fun n => (I n).property.1)
    (fun n => Icc_subset_Icc (step n).1 (step n).2.1)
  obtain ⟨i,hi⟩ := cov s (hs 0)
  obtain ⟨e,he,ball⟩ := Metric.isOpen_iff.mp (op i) s hi
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (b-a)
  rw [mul_zero] at small
  obtain ⟨k,hk⟩ := (small.eventually (gt_mem_nhds he)).exists
  have short : r k-l k < e := (width k).trans_lt hk
  apply (I k).property.2
  refine single U i (show Icc (l k) (r k) ⊆ U i from fun z hz => ball ?_)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hz.1,hz.2,(hs k).1,(hs k).2]

/-- ana.line.heine-borel.proof-by-sequences -/
theorem sequences : Covered U a b := by
  have uniform : ∃ d : ℝ, 0 < d ∧ ∀ l r, a ≤ l → l ≤ r → r ≤ b → r-l < d →
      ∃ i, Icc l r ⊆ U i := by
    by_contra! h
    choose l r hl lr hr short miss using
      fun n : ℕ => h (1/(n+1:ℝ)) (by positivity)
    obtain ⟨f,hf,s,hs,lim⟩ := Subsequences.levels l
      (show ∀ n, l n ∈ Icc a b from fun n => ⟨hl n,(lr n).trans (hr n)⟩)
    obtain ⟨i,hi⟩ := cov s hs
    obtain ⟨e,he,ball⟩ := Metric.isOpen_iff.mp (op i) s hi
    have tiny := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf.tendsto_atTop
    obtain ⟨k,hk,gk⟩ := ((lim.eventually (Metric.ball_mem_nhds s (half_pos he))).and
      (tiny.eventually (gt_mem_nhds (half_pos he)))).exists
    change dist (l (f k)) s < e/2 at hk
    rw [Real.dist_eq,abs_lt] at hk
    have w := (short (f k)).trans gk
    apply miss (f k) i
    intro z hz
    apply ball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  obtain ⟨d,hd,fit⟩ := uniform
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/d)
  have pos : 0 < (k : ℝ) := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hab) hd.le) hk
  let w := (b-a)/k
  have hw : w < d := (div_lt_iff₀ pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hk)
  have wn : 0 ≤ w := div_nonneg (sub_nonneg.mpr hab) pos.le
  let t (j : ℕ) := a+j*w
  have last : t k = b := by simp [t,w,mul_div_cancel₀ _ pos.ne']
  have mono : Monotone t := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) wn) _
  have pieces (j : ℕ) (hj : j ≤ k) : Covered U a (t j) := by
    induction j with
    | zero =>
      obtain ⟨i,hi⟩ := cov a ⟨le_rfl,hab⟩
      exact single U i (by simpa [t] using hi)
    | succ j ih =>
      obtain ⟨i,hi⟩ := fit (t j) (t (j+1)) (by simpa [t] using mono (Nat.zero_le j))
        (mono (Nat.le_succ j)) ((mono hj).trans_eq last)
        (by simp only [t,Nat.cast_add,Nat.cast_one]; linarith)
      exact join U (ih (Nat.le_of_succ_le hj)) (single U i hi)
  rw [← last]
  exact pieces k le_rfl

omit hab op cov

private lemma finiteLength (u v : ι → ℝ) (pos : ∀ i, u i < v i)
    (F : Finset ι) (ab : a ≤ b)
    (cover : ∀ x ∈ Icc a b, ∃ i ∈ F, x ∈ Ioo (u i) (v i)) :
    b-a < ∑ i ∈ F, (v i-u i) := by
  classical
  induction F using Finset.strongInductionOn generalizing b with
  | _ F ih =>
    obtain ⟨i,hi,lo,up⟩ := cover b ⟨ab,le_rfl⟩
    rw [← Finset.sum_erase_add F (fun j => v j-u j) hi]
    rcases lt_or_ge (u i) a with h|h
    · have nn : 0 ≤ ∑ j ∈ F.erase i, (v j-u j) :=
        Finset.sum_nonneg fun j _ => (sub_pos.mpr (pos j)).le
      linarith
    · have rest : ∀ x ∈ Icc a (u i), ∃ j ∈ F.erase i, x ∈ Ioo (u j) (v j) := by
        intro x hx
        obtain ⟨j,hj,hxj⟩ := cover x ⟨hx.1,hx.2.trans lo.le⟩
        have ne : j ≠ i := by rintro rfl; exact hx.2.not_gt hxj.1
        exact ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,hxj⟩
      linarith [ih _ (Finset.erase_ssubset hi) h rest]

/-- ana.line.length-cover.proof. A divergent positive sum satisfies the first disjunct. -/
theorem lengthCover (ab : a < b) (u v : ι → ℝ) (pos : ∀ i, u i < v i)
    (cover : ∀ x ∈ Icc a b, ∃ i, x ∈ Ioo (u i) (v i)) :
    ¬ Summable (fun i => v i-u i) ∨ b-a < ∑' i, (v i-u i) := by
  obtain ⟨F,hF⟩ := supremum (fun i => Ioo (u i) (v i)) ab.le (fun _ => isOpen_Ioo) cover
  have lower := finiteLength u v pos F ab.le hF
  exact or_iff_not_imp_left.mpr fun h => lower.trans_le
    ((not_not.mp h).sum_le_tsum F (fun i _ => (sub_pos.mpr (pos i)).le))

end Arche.Lessons.RealLine.Compact
