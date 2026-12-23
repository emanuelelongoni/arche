import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.CantorSet

noncomputable section

abbrev Digits := ℕ → Bool
def r (n : ℕ) : ℝ := (1/3 : ℝ)^n
def term (a : Digits) (n : ℕ) := (if a n then 2 else 0 : ℝ) * r (n+1)
def value (a : Digits) := ∑' n, term a n
def left (a : Digits) (n : ℕ) := ∑ k ∈ Finset.range n, term a k
def cell (a : Digits) (n : ℕ) := Icc (left a n) (left a n + r n)

lemma rp (n) : 0 < r n := by unfold r; positivity
lemma shrink (n) : r n = 3 * r (n+1) := by unfold r; rw [pow_succ]; ring
lemma nextLeft (a n) : left a (n+1) = left a n + term a n :=
  Finset.sum_range_succ _ _

lemma inside (a n) : value a ∈ cell a n := by
  have nn (k) : 0 ≤ term a k := by unfold term r; split <;> positivity
  have bound (m k : ℕ) : term a (k+m) ≤ (2*r (m+1)) * (1/3 : ℝ)^k := by
    unfold term r
    rw [show k+m+1 = m+1+k by omega,pow_add,← mul_assoc]
    gcongr
    split <;> norm_num
  have geo := summable_geometric_of_lt_one (r := (1/3 : ℝ)) (by norm_num) (by norm_num)
  have summ : Summable (term a) := Summable.of_nonneg_of_le nn (bound 0) (geo.mul_left _)
  have tail : (∑' k, term a (k+n)) ≤ r n := by
    apply (((summable_nat_add_iff n).mpr summ).tsum_le_tsum (bound n) (geo.mul_left _)).trans
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    linarith [shrink n]
  unfold cell value left
  rw [← summ.sum_add_tsum_nat_add n]
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun k => nn _),add_le_add le_rfl tail⟩

lemma nested (a : Digits) : Antitone (cell a) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold cell
  rw [nextLeft]
  apply Icc_subset_Icc <;> unfold term <;> split <;> linarith [rp (n+1), shrink n]

lemma sameLeft {a b : Digits} {n} (h : ∀ k < n, a k = b k) : left a n = left b n := by
  exact Finset.sum_congr rfl fun k hk => by
    unfold term; rw [h k (Finset.mem_range.mp hk)]

-- The first differing digit separates the two children by at least r (m+1).
lemma gap {a b : Digits} {k : ℕ} {x y : ℝ} (eq : left a k = left b k)
    (ea : a k = true) (eb : b k = false)
    (p : x ∈ cell a (k+1)) (q : y ∈ cell b (k+1)) : r (k+1) ≤ x-y := by
  simp only [cell,mem_Icc,nextLeft,eq,term,ea,eb,Bool.false_eq_true,ite_false,ite_true] at p q
  linarith

lemma uniquePrefix {a b : Digits} {x n} (ha : x ∈ cell a n) (hb : x ∈ cell b n) :
    ∀ k < n, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have eq := sameLeft (a := a) (b := b) (n := k) fun j hj => ih j hj (by omega)
    have p := nested a (show k+1 ≤ n from hk) ha
    have q := nested b (show k+1 ≤ n from hk) hb
    cases ea : a k <;> cases eb : b k
    · rfl
    · linarith [gap eq.symm eb ea q p, rp (k+1)]
    · linarith [gap eq ea eb p q, rp (k+1)]
    · rfl

/-- ana.measure.cantor-set.proof, step 1. -/
theorem uniqueDigits : Function.Injective value := by
  intro a b h
  funext k
  exact uniquePrefix (inside a (k+1)) (h.symm ▸ inside b (k+1) : value a ∈ cell b (k+1)) k (by omega)

def extend {n} (p : Fin n → Bool) : Digits := fun k => if h : k < n then p ⟨k,h⟩ else false
def stage (n) := ⋃ p : Fin n → Bool, cell (extend p) n

lemma cover (a n) : cell a n ⊆ stage n := by
  let p : Fin n → Bool := fun k => a k
  have e : left a n = left (extend p) n := sameLeft fun k hk => by simp [extend,p,hk]
  unfold cell
  rw [e]
  exact subset_iUnion (fun p : Fin n → Bool => cell (extend p) n) p

lemma vanish : Tendsto r atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
/-- ana.measure.cantor-set.proof, step 2. -/
theorem null : volume (range value) = 0 := by
  have bound (n : ℕ) : volume (range value) ≤ ENNReal.ofReal ((2/3 : ℝ)^n) := by
    apply (measure_mono (show range value ⊆ stage n by
      rintro _ ⟨a,rfl⟩; exact cover a n (inside a n))).trans
    unfold stage
    apply (measure_iUnion_le _).trans
    simp only [cell,Real.volume_Icc,add_sub_cancel_left,tsum_fintype,Finset.sum_const,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
    rw [show (2/3 : ℝ)^n = 2^n * r n by unfold r; rw [← mul_pow]; ring_nf,
      ENNReal.ofReal_mul (by positivity)]
    simp
  have lim := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2/3 : ℝ)) (by norm_num) (by norm_num))
  rw [ENNReal.ofReal_zero] at lim
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto lim (Eventually.of_forall bound))

/-- ana.measure.cantor-set.proof, step 3. Recover the consistent digits from the cells. -/
theorem compact : IsCompact (range value) := by
  have e : range value = ⋂ n, stage n := by
    apply Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      exact mem_iInter.mpr fun n => cover a n (inside a n)
    intro x hx
    choose p hp using fun n => mem_iUnion.mp (show x ∈ stage n from mem_iInter.mp hx n)
    let a : Digits := fun k => extend (p (k+1)) k
    have mem (n) : x ∈ cell a n := by
      have eq : left a n = left (extend (p n)) n := sameLeft fun k hk =>
        uniquePrefix (hp (k+1)) (nested _ (show k+1 ≤ n from hk) (hp n)) k (by omega)
      unfold cell; rw [eq]; exact hp n
    refine ⟨a,dist_le_zero.mp (ge_of_tendsto vanish (Eventually.of_forall fun n => ?_))⟩
    rw [Real.dist_eq,abs_le]
    have h := mem n
    have g := inside a n
    simp only [cell,mem_Icc] at h g
    constructor <;> linarith
  rw [e]
  have c (n) : IsCompact (stage n) := isCompact_iUnion fun _ => isCompact_Icc
  exact (c 0).of_isClosed_subset (isClosed_iInter fun n => (c n).isClosed) (iInter_subset _ 0)

/-- ana.measure.cantor-set.proof, step 4. Diagonalise against an enumeration. -/
theorem uncountable : ¬ (range value).Countable := by
  intro h
  obtain ⟨f,hf⟩ := h.exists_surjective (range_nonempty value)
  have pick (k) : ∃ a, value a = f k := by
    exact (f k).property
  choose a ha using pick
  let b : Digits := fun k => !(a k k)
  obtain ⟨k,hk⟩ := hf ⟨value b,mem_range_self b⟩
  have bad := congrFun (uniqueDigits ((ha k).trans (congrArg Subtype.val hk))) k
  simp [b] at bad

end

/-- ana.measure.cantor-set.proof. Boolean digits encode zero and two. -/
theorem cantor : Function.Injective value ∧ volume (range value) = 0 ∧
    IsCompact (range value) ∧ ¬ (range value).Countable :=
  ⟨uniqueDigits,null,compact,uncountable⟩

end Arche.Lessons.MeasureTheory.CantorSet
