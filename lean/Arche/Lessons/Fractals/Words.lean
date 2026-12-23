import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Tactic

/-! Words with the last letter first, and the measure on infinite words that is given by an additive
function of the finite words. Several proofs of this folder use them. -/

open MeasureTheory Set
open scoped ENNReal
namespace Arche.Lessons.Fractals.Words
noncomputable section
variable {D : Type*} [Fintype D]

/-- The first `n` letters of an infinite word, the last of them at the head of the list. -/
def pre (a : ℕ → D) : ℕ → List D
  | 0 => []
  | n + 1 => a n :: pre a n

omit [Fintype D] in
@[simp] lemma length_pre (a : ℕ → D) (n : ℕ) : (pre a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

omit [Fintype D] in
lemma pre_congr {a b : ℕ → D} {n : ℕ} (h : ∀ k < n, a k = b k) : pre a n = pre b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre, pre, h n n.lt_succ_self, ih fun k hk => h k (hk.trans n.lt_succ_self)]

omit [Fintype D] in
lemma eq_of_pre {a b : ℕ → D} {n : ℕ} (h : pre a n = pre b n) : ∀ k < n, a k = b k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [pre, List.cons.injEq] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
    · exact ih h.2 k h'
    · exact h.1

/-- The words of length `n`. -/
def words (D : Type*) [Fintype D] : ℕ → Finset (List D)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset D) ×ˢ words D n).map
      ⟨fun p : D × List D => p.1 :: p.2, fun p q h => by
        simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2⟩

lemma mem_words {n : ℕ} {w : List D} : w ∈ words D n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons d w =>
      simp only [words, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists,
        ih, Function.Embedding.coeFn_mk, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      exact ⟨by rintro ⟨_, _, h, e⟩; cases e; exact h, fun h => ⟨d, w, h, rfl⟩⟩

lemma sum_words {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List D → M) :
    ∑ w ∈ words D (n+1), f w = ∑ w ∈ words D n, ∑ d, f (d :: w) := by
  rw [words, Finset.sum_map, Finset.sum_product_right]; rfl

lemma card_words (n : ℕ) : (words D n).card = Fintype.card D ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words, ih, pow_succ, mul_comm]

/-- A finite word, continued by a fixed letter. -/
def ext (o : D) : List D → ℕ → D
  | [] => fun _ => o
  | d :: w => Function.update (ext o w) w.length d

omit [Fintype D] in
lemma pre_ext (o : D) (w : List D) : pre (ext o w) w.length = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.length_cons, pre]
    congr 1
    · simp [ext]
    · conv_rhs => rw [← ih]
      exact pre_congr fun k hk => by simp [ext, Function.update_of_ne hk.ne]

variable [MeasurableSpace D] [DiscreteMeasurableSpace D]

/-- The approximation that sees the first `n` letters. -/
def approx (o : D) (ν : List D → ℝ≥0∞) (n : ℕ) : Measure (ℕ → D) :=
  ∑ w ∈ words D n, ν w • Measure.dirac (ext o w)

lemma approx_step (o : D) (ν : List D → ℝ≥0∞) (hν : ∀ w, ν w = ∑ d, ν (d :: w))
    (J : Finset ℕ) {n m : ℕ} (hJ : ∀ j ∈ J, j < n) (hm : n ≤ m) :
    (approx o ν m).map J.restrict = (approx o ν n).map J.restrict := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    ext s hs
    have mr : Measurable (J.restrict (π := fun _ => D)) := J.measurable_restrict
    rw [Measure.map_apply mr hs, Measure.map_apply mr hs, approx, approx,
      _root_.sum_apply, _root_.sum_apply, sum_words]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hl := mem_words.mp hw
    have same (d : D) : J.restrict (π := fun _ => D) (ext o (d :: w)) = J.restrict (ext o w) := by
      funext j
      have : (j : ℕ) ≠ w.length := by have := hJ j j.2; omega
      simp [ext, Function.update_of_ne this]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (mr hs)]
    rw [hν w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have ms : ext o (d :: w) ∈ J.restrict (π := fun _ => D) ⁻¹' s ↔
        ext o w ∈ J.restrict (π := fun _ => D) ⁻¹' s := by
      rw [Set.mem_preimage, Set.mem_preimage, same]
    by_cases h : ext o w ∈ J.restrict (π := fun _ => D) ⁻¹' s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (ms.mpr h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt ms.mp h)]

omit [MeasurableSpace D] [DiscreteMeasurableSpace D] in
lemma total (ν : List D → ℝ≥0∞) (hν : ∀ w, ν w = ∑ d, ν (d :: w)) (n : ℕ) :
    ∑ w ∈ words D n, ν w = ν [] := by
  induction n with
  | zero => simp [words]
  | succ n ih => rw [sum_words, ← ih]; exact Finset.sum_congr rfl fun w _ => (hν w).symm

/-- An additive function of the finite words is a measure on the infinite ones. -/
theorem exists_measure [Nonempty D] (ν : List D → ℝ≥0∞) (hν : ∀ w, ν w = ∑ d, ν (d :: w))
    (fin : ν [] ≠ ∞) :
    ∃ P : Measure (ℕ → D), IsFiniteMeasure P ∧ P univ = ν [] ∧
      ∀ w : List D, P {a | pre a w.length = w} = ν w := by
  classical
  let o : D := Classical.arbitrary D
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have : BorelSpace D := ⟨by
    rw [borel_eq_top_of_discrete]; exact eq_top_iff.mpr fun s _ => .of_discrete⟩
  let N (J : Finset ℕ) := J.sup (· + 1)
  have hN (J : Finset ℕ) : ∀ j ∈ J, j < N J := fun j hj =>
    Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hj)
  let P (J : Finset ℕ) : Measure (Π _ : J, D) := (approx o ν (N J)).map J.restrict
  have mr (J : Finset ℕ) : Measurable (J.restrict (π := fun _ => D)) := J.measurable_restrict
  have univ_approx (n) : approx o ν n univ = ν [] := by
    rw [← total ν hν n, approx, _root_.sum_apply]
    simp
  have finP (J) : IsFiniteMeasure (P J) := ⟨by
    rw [Measure.map_apply (mr J) .univ, preimage_univ, univ_approx]; exact fin.lt_top⟩
  have proj : IsProjectiveMeasureFamily (α := fun _ : ℕ => D) P := by
    intro I J hJI
    have hle : N J ≤ N I := Finset.sup_mono hJI
    change (approx o ν (N J)).map J.restrict = ((approx o ν (N I)).map I.restrict).map _
    rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ => D) hJI) (mr I)]
    exact (approx_step o ν hν J (hN J) hle).symm
  refine ⟨projectiveLimit (α := fun _ : ℕ => D) P proj, inferInstance, ?_, fun w => ?_⟩
  · have h := isProjectiveLimit_projectiveLimit proj ∅
    have := congrArg (fun m => m univ) h
    simpa [P, Measure.map_apply (mr _), univ_approx] using this
  · let J := Finset.range w.length
    let S : Set (Π _ : J, D) := {b | ∀ j : J, b j = ext o w j}
    have mS : MeasurableSet S := by
      have : S = ⋂ j : J, (fun b => b j) ⁻¹' {ext o w j} := by ext; simp [S]
      rw [this]
      exact .iInter fun j => measurable_pi_apply j (measurableSet_singleton _)
    have key : {a : ℕ → D | pre a w.length = w} = J.restrict ⁻¹' S := by
      ext a
      constructor
      · intro h j
        have h : pre a w.length = pre (ext o w) w.length := h.trans (pre_ext o w).symm
        exact eq_of_pre h j (Finset.mem_range.mp j.2)
      · intro h
        exact (pre_congr fun k hk => h ⟨k, Finset.mem_range.mpr hk⟩).trans (pre_ext o w)
    have h := congrArg (fun m => m S) (isProjectiveLimit_projectiveLimit proj J)
    have hNJ : N J = w.length := by
      apply le_antisymm
      · exact Finset.sup_le fun j hj => Finset.mem_range.mp hj
      · by_contra! hlt
        exact (hN J (N J) (Finset.mem_range.mpr hlt)).false
    simp only [P, Measure.map_apply (mr J) mS, ← key, hNJ] at h
    rw [h, approx, _root_.sum_apply, Finset.sum_eq_single w]
    · have mk : MeasurableSet {a : ℕ → D | pre a w.length = w} := key ▸ mr J mS
      simp [Measure.dirac_apply' _ mk, pre_ext]
    · intro v hv hne
      have mk : MeasurableSet {a : ℕ → D | pre a w.length = w} := key ▸ mr J mS
      have : pre (ext o v) w.length ≠ w := by
        rw [← mem_words.mp hv, pre_ext]; exact hne
      simp [Measure.dirac_apply' _ mk, this]
    · intro h; exact (h (mem_words.mpr rfl)).elim

omit [Fintype D] in
/-- Sets of infinite words given by finitely many letters are measurable. -/
lemma measurable_pre [Countable D] (n : ℕ) (T : Set (List D)) :
    MeasurableSet {a : ℕ → D | pre a n ∈ T} := by
  let _ : MeasurableSpace (List D) := ⊤
  have : Measurable fun a : ℕ → D => pre a n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have h2 : Measurable fun a : ℕ → D => (a n, pre a n) := (measurable_pi_apply n).prodMk ih
      have h3 : Measurable (fun p : D × List D => p.1 :: p.2) := .of_discrete
      exact h3.comp h2
  exact this trivial

end
end Arche.Lessons.Fractals.Words
