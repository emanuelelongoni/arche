import Mathlib
import Arche.Lessons.RealLine.Compact

namespace Arche.Lessons.RealLine.Uncountable
open Set
variable {a b : ℝ}

def Claim (a b : ℝ) : Prop :=
  ¬ (Ioo a b).Countable ∧ ∀ S : Set ℝ, S.Countable → ∃ x ∈ Ioo a b, x ∉ S

private lemma finish (h : ¬ (Ioo a b).Countable) : Claim a b := by
  refine ⟨h,fun S hc => ?_⟩
  by_contra! p
  exact h (hc.mono p)

private lemma lists (ab : a < b)
    (miss : ∀ x : ℕ → ℝ, ∃ s ∈ Ioo a b, ∀ n, s ≠ x n) : Claim a b := by
  apply finish
  intro hc
  obtain ⟨x,hx⟩ := hc.exists_eq_range (Set.nonempty_Ioo.mpr ab)
  obtain ⟨s,hs,ne⟩ := miss x
  rw [hx] at hs
  obtain ⟨n,rfl⟩ := hs
  exact ne n rfl

/-- top.trace.interval-uncountable.proof-nested-intervals -/
theorem thirds (ab : a < b) : Claim a b := by
  apply lists ab
  intro x
  let Part := {p : ℝ × ℝ // p.1 < p.2}
  have avoid (n : ℕ) (p : Part) : ∃ q : Part,
      p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧ x n ∉ Icc q.val.1 q.val.2 := by
    obtain ⟨⟨l,r⟩,h⟩ := p
    dsimp at *
    by_cases c : x n ≤ (2*l+r)/3
    · refine ⟨⟨((l+2*r)/3,r),by dsimp; linarith⟩,?_⟩
      simp only [mem_Icc]; exact ⟨by linarith,le_rfl,fun t => by linarith [t.1]⟩
    · refine ⟨⟨(l,(2*l+r)/3),by dsimp; linarith⟩,?_⟩
      exact ⟨le_rfl,by dsimp; linarith,fun t => c t.2⟩
  choose shrink spec using avoid
  let I : ℕ → Part := Nat.rec ⟨((2*a+b)/3,(a+2*b)/3),by dsimp; linarith⟩ shrink
  let l := fun n => (I n).val.1
  let r := fun n => (I n).val.2
  have step (n : ℕ) : l n ≤ l (n+1) ∧ r (n+1) ≤ r n ∧
      x n ∉ Icc (l (n+1)) (r (n+1)) := spec n (I n)
  obtain ⟨s,hs,_⟩ := Sequences.nested l r (fun n => (I n).property.le)
    (fun n => Icc_subset_Icc (step n).1 (step n).2.1)
  have init : s ∈ Icc ((2*a+b)/3) ((a+2*b)/3) := hs 0
  refine ⟨s,⟨by linarith [init.1],by linarith [init.2]⟩,fun n eq => ?_⟩
  exact (step n).2.2 (eq ▸ hs (n+1))

/-- top.trace.interval-uncountable.proof-total-length -/
theorem totalLength (ab : a < b) : Claim a b := by
  apply lists ab
  intro x
  let d := (b-a)/3
  have pos : 0 < d := by unfold d; linarith
  let w (n : ℕ) := (d/2)*(1/2:ℝ)^n
  let u (n : ℕ) := x n-w n/2
  let v (n : ℕ) := x n+w n/2
  have inside (n : ℕ) : x n ∈ Ioo (u n) (v n) := by
    have hp : 0 < w n := by unfold w; positivity
    constructor <;> simp only [u,v] <;> linarith
  have total : HasSum (fun n => v n-u n) d := by
    have eq : (fun n => v n-u n) = w := by funext n; unfold v u; ring
    rw [eq]
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (d/2) using 1
    ring
  have gap : ∃ s ∈ Icc (a+d) (b-d), ∀ n, s ∉ Ioo (u n) (v n) := by
    by_contra! cover
    have lt : a+d < b-d := by unfold d; linarith
    have longer := (Compact.lengthCover lt u v
      (fun n => (inside n).1.trans (inside n).2) cover).resolve_left
        (not_not.mpr total.summable)
    rw [total.tsum_eq] at longer
    unfold d at longer
    linarith
  obtain ⟨s,hs,miss⟩ := gap
  exact ⟨s,⟨by linarith [hs.1],by linarith [hs.2]⟩,
    fun n eq => miss n (eq.symm ▸ inside n)⟩

private abbrev Bits := ℕ → Bool
noncomputable section
private def weight (n : ℕ) : ℝ := (1/10:ℝ)^(n+1)
private def digit (c : Bits) (n : ℕ) := if c n then weight n else 0
private def decimal (c : Bits) := ∑' n, digit c n

private lemma positive (n : ℕ) : 0 < weight n := by unfold weight; positivity

private lemma bounds (c : Bits) (n : ℕ) : 0 ≤ digit c n ∧ digit c n ≤ weight n := by
  unfold digit
  split <;> simp [(positive n).le]

private lemma tail (k : ℕ) :
    HasSum (fun n => weight (n+k)) ((1/10:ℝ)^k / 9) := by
  have eq : (fun n => weight (n+k)) =
      (fun n => (1/10:ℝ)^n * (1/10:ℝ)^(k+1)) := by
    funext n
    rw [weight,← pow_add,Nat.add_assoc]
  rw [eq]
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/10)
    (by norm_num)).mul_right ((1/10:ℝ)^(k+1)) using 1
  rw [pow_succ]
  ring

-- The finite sums are increasing and bounded by the geometric series.
private lemma converges (c : Bits) (k : ℕ) :
    Summable (fun n => digit c (n+k)) := by
  apply summable_of_sum_le (c := (1/10:ℝ)^k / 9) (fun n => (bounds c _).1)
  intro F
  refine (Finset.sum_le_sum (fun n _ => (bounds c (n+k)).2)).trans ?_
  exact (tail k).summable.sum_le_tsum F (fun n _ => (positive _).le) |>.trans_eq
    (tail k).tsum_eq

private lemma rangeBound (c : Bits) : 0 ≤ decimal c ∧ decimal c ≤ 1/9 := by
  refine ⟨tsum_nonneg (fun n => (bounds c n).1),?_⟩
  have h := (converges c 0).tsum_le_tsum (fun n => (bounds c (n+0)).2) (tail 0).summable
  rw [(tail 0).tsum_eq] at h
  simpa [decimal] using h

private lemma firstDifference (c d : Bits) (m : ℕ) (same : ∀ i < m, c i = d i)
    (one : c m = true) (zero : d m = false) : decimal d < decimal c := by
  have prefixEq : ∑ i ∈ Finset.range m, digit c i = ∑ i ∈ Finset.range m, digit d i :=
    Finset.sum_congr rfl fun i hi => by unfold digit; rw [same i (Finset.mem_range.mp hi)]
  have rest := (converges d (m+1)).tsum_le_tsum
    (fun n => (bounds d (n+(m+1))).2) (tail (m+1)).summable
  rw [(tail (m+1)).tsum_eq] at rest
  have nn : 0 ≤ ∑' n, digit c (n+(m+1)) := tsum_nonneg fun n => (bounds c _).1
  have splitAt (x : Bits) : decimal x = (∑ i ∈ Finset.range m, digit x i) +
      digit x m + ∑' n, digit x (n+(m+1)) := by
    have h : Summable (digit x) := converges x 0
    rw [← Finset.sum_range_succ]
    exact (h.sum_add_tsum_nat_add (m+1)).symm
  rw [splitAt d,splitAt c,prefixEq,show digit c m = weight m by simp [digit,one],
    show digit d m = 0 by simp [digit,zero]]
  change _ ≤ weight m / 9 at rest
  linarith [positive m]

private lemma embedding : Function.Injective decimal := by
  classical
  intro c d eq
  by_contra ne
  have diff : ∃ n, c n ≠ d n := Function.ne_iff.mp ne
  let m := Nat.find diff
  have same : ∀ i < m, c i = d i := fun i hi => not_not.mp (Nat.find_min diff hi)
  have different : c m ≠ d m := Nat.find_spec diff
  cases hc : c m <;> cases hd : d m
  · exact different (hc.trans hd.symm)
  · exact (firstDifference d c m (fun i hi => (same i hi).symm) hd hc).ne eq
  · exact (firstDifference c d m same hc hd).ne eq.symm
  · exact different (hc.trans hd.symm)

/-- top.trace.interval-uncountable.proof-diagonal -/
theorem diagonal (ab : a < b) : Claim a b := by
  have noList (f : ℕ → Bits) : ¬ Function.Surjective f := by
    intro onto
    let d : Bits := fun i => !(f i i)
    obtain ⟨n,hn⟩ := onto d
    have h : f n n = !(f n n) := congrFun hn n
    cases t : f n n <;> simp [t] at h
  let g : Bits → Ioo a b := fun c =>
    ⟨a+(b-a)*((1+decimal c)/2),by
      obtain ⟨lo,hi⟩ := rangeBound c
      have low : 1/2 ≤ (1+decimal c)/2 := by linarith
      have high : (1+decimal c)/2 ≤ 5/9 := by linarith
      constructor <;> nlinarith⟩
  have inj : Function.Injective g := by
    intro c d h
    have eq : a+(b-a)*((1+decimal c)/2) = a+(b-a)*((1+decimal d)/2) :=
      congrArg Subtype.val h
    apply embedding
    linarith [mul_left_cancel₀ (sub_pos.mpr ab).ne' (add_left_cancel eq)]
  apply finish
  intro hc
  let : Countable (Ioo a b) := hc
  let : Countable Bits := inj.countable
  obtain ⟨f,hf⟩ := exists_surjective_nat Bits
  exact noList f hf

end
end Arche.Lessons.RealLine.Uncountable
