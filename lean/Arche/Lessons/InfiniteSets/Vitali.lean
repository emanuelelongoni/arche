import Mathlib

namespace Arche.Lessons.InfiniteSets.Vitali

open Set
open scoped ENNReal

def rationalClass : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv := by
    constructor
    · exact fun x => ⟨0,by simp⟩
    · rintro x y ⟨q,h⟩
      exact ⟨-q,by push_cast; linarith⟩
    · rintro x y z ⟨q,h⟩ ⟨p,k⟩
      exact ⟨q+p,by push_cast; linarith⟩

abbrev cls := Quotient.mk rationalClass

def shift (A : Set ℝ) (t : ℝ) := (· + t) '' A

lemma transversal : ∃ V ⊆ Ico (0 : ℝ) 1,
    (∀ x : ℝ, ∃ v ∈ V, ∃ q : ℚ, x = v + q) ∧
    ∀ v ∈ V, ∀ w ∈ V, ∀ q p : ℚ, v + q = w + p → v = w ∧ q = p := by
  have pick (K : Quotient rationalClass) : ∃ v ∈ Ico (0 : ℝ) 1, cls v = K := by
    induction K using Quotient.inductionOn with
    | _ x =>
      refine ⟨x - ⌊x⌋, ⟨sub_nonneg.mpr (Int.floor_le x), ?_⟩, ?_⟩
      · linarith [Int.lt_floor_add_one x]
      · apply Quotient.sound
        exact ⟨-(⌊x⌋ : ℚ),by push_cast; ring⟩
  choose r hr he using pick
  refine ⟨range r, range_subset_iff.mpr hr, ?_, ?_⟩
  · intro x
    have h : ∃ q : ℚ, x - r (cls x) = q :=
      @Quotient.exact _ rationalClass _ _ (he (cls x)).symm
    obtain ⟨q,hq⟩ := h
    exact ⟨_,mem_range_self _,q,by linarith⟩
  · rintro _ ⟨K,rfl⟩ _ ⟨L,rfl⟩ q p h
    have eq : cls (r K) = cls (r L) :=
      Quotient.sound ⟨p-q,by push_cast; linarith⟩
    rw [he,he] at eq
    subst L
    exact ⟨rfl,Rat.cast_injective (add_left_cancel h)⟩

structure Length (m : Set ℝ → ℝ≥0∞) : Prop where
  unit : m (Ico 0 1) = 1
  translate : ∀ A t, m (shift A t) = m A
  add : ∀ f : ℕ → Set ℝ, Pairwise (fun i j => Disjoint (f i) (f j)) →
    m (⋃ i, f i) = ∑' i, m (f i)

variable {m : Set ℝ → ℝ≥0∞}

lemma Length.pairTail (h : Length m) {A B : Set ℝ} (hd : Disjoint A B) :
    m (A ∪ B) = m A + (m B + ∑' _ : ℕ, m ∅) := by
  let f : ℕ → Set ℝ := fun n => if n = 0 then A else if n = 1 then B else ∅
  have pw : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j ne
    unfold f
    split_ifs <;> first | exact hd | exact hd.symm | simp_all
  have un : ⋃ i, f i = A ∪ B := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      unfold f
      split_ifs <;> simp
    · exact union_subset (subset_iUnion f 0) (subset_iUnion f 1)
  rw [← un,h.add f pw,tsum_eq_zero_add' CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun n => m (f (n+1))) CompleteLattice.summable]
  simp [f]

lemma Length.binary (h : Length m) {A B : Set ℝ} (hd : Disjoint A B) :
    m (A ∪ B) = m A + m B := by
  have empty : m ∅ = 0 := by
    by_contra hn
    have bad := h.pairTail (A := Ico 0 1) (B := ∅) (by simp)
    simp [h.unit, ENNReal.tsum_const_eq_top_of_ne_zero hn] at bad
  simp [h.pairTail hd, empty]

lemma Length.mono (h : Length m) {A B : Set ℝ} (s : A ⊆ B) : m A ≤ m B := by
  have eq := h.binary (A := A) (B := B \ A) (by exact disjoint_sdiff_right)
  rw [union_sdiff_cancel s] at eq
  rw [eq]
  exact le_add_right le_rfl

lemma Length.three (h : Length m) : m (Ico (-1) 2) = 3 := by
  have one (a : ℝ) : m (Ico a (a+1)) = 1 := by
    have e : shift (Ico 0 1) a = Ico a (a+1) := by
      ext x
      constructor
      · rintro ⟨y,⟨hy,hz⟩,rfl⟩
        exact ⟨by linarith,by linarith⟩
      · rintro ⟨hx,hy⟩
        exact ⟨x-a,⟨by linarith,by linarith⟩,by ring⟩
    rw [← e,h.translate,h.unit]
  have join (a b c : ℝ) (ab : a ≤ b) (bc : b ≤ c) :
      m (Ico a c) = m (Ico a b) + m (Ico b c) := by
    rw [← Ico_union_Ico_eq_Ico ab bc]
    exact h.binary (disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1)
  have l := one (-1)
  have r := one 1
  norm_num at l r
  rw [join (-1) 0 2 (by norm_num) (by norm_num),join 0 1 2 (by norm_num) (by norm_num),
    l,h.unit,r]
  norm_num

/-- set.size.vitali.proof. Rational translates sandwich a countable sum between one and three. -/
theorem vitali : ¬ ∃ m, Length m := by
  obtain ⟨V,hV,cover,uniq⟩ := transversal
  rintro ⟨m,h⟩
  let Q := Ioo (-1 : ℚ) 1
  have : Infinite Q := Ioo.infinite (by norm_num : (-1 : ℚ) < 1)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Q)
  let t (i : ℕ) : ℝ := (e i).val
  have bounds (i : ℕ) : -1 < t i ∧ t i < 1 := by
    unfold t
    exact_mod_cast (show -1 < (e i).val ∧ (e i).val < 1 from (e i).property)
  let f (i : ℕ) := shift V (t i)
  have pw : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
    exact ne (e.injective (Subtype.ext (uniq v hv w hw _ _ eq.symm).2))
  have lower : Ico (0 : ℝ) 1 ⊆ ⋃ i, f i := by
    intro x hx
    obtain ⟨v,hv,q,eq⟩ := cover x
    obtain ⟨a,b⟩ := hV hv
    obtain ⟨c,d⟩ := hx
    have hq : q ∈ Q := by
      have : -1 < (q : ℝ) ∧ (q : ℝ) < 1 := ⟨by linarith,by linarith⟩
      exact_mod_cast this
    obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
    exact mem_iUnion.mpr ⟨i,v,hv,by simp [t,hi,eq]⟩
  have upper : (⋃ i, f i) ⊆ Ico (-1 : ℝ) 2 := by
    apply iUnion_subset
    rintro i _ ⟨v,hv,rfl⟩
    obtain ⟨a,b⟩ := hV hv
    obtain ⟨c,d⟩ := bounds i
    exact ⟨by linarith,by linarith⟩
  have lo := h.mono lower
  have hi := h.mono upper
  rw [h.unit,h.add f pw] at lo
  rw [h.three,h.add f pw] at hi
  simp only [f,h.translate] at lo hi
  by_cases z : m V = 0
  · simp [z] at lo
  · simp [ENNReal.tsum_const_eq_top_of_ne_zero z] at hi

end Arche.Lessons.InfiniteSets.Vitali
