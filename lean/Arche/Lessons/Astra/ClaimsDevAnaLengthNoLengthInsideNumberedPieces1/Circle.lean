import Mathlib
open MeasureTheory Set
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces1.Circle
noncomputable section

abbrev U := Ico (0:ℝ) 1
abbrev Q := Ico (0:ℚ) 1
def turn (V : Set ℝ) (q : ℝ) := (fun v => Int.fract (v+q)) '' V

def Selector (V : Set ℝ) (R : ℝ → ℝ → Prop) :=
  V ⊆ U ∧ ∀ x ∈ U, ∃! v, v ∈ V ∧ R x v

def RationalDiff (x v : ℝ) := ∃ q : ℚ, x-v = q
def RootDiff (x v : ℝ) := ∃ m k : ℤ, x-v = m*Real.sqrt 2 + k

variable {ι : Type*} {V : Set ℝ} {R : ℝ → ℝ → Prop}

lemma partition (h : Selector V R) (d : ι → ℝ)
    (inj : Function.Injective (Int.fract ∘ d))
    (rel : ∀ x ∈ U, ∀ v : ℝ, R x v ↔ ∃ i, Int.fract (v+d i) = x) :
    Pairwise (fun i j => Disjoint (turn V (d i)) (turn V (d j))) ∧
    (⋃ i, turn V (d i)) = U := by
  have mem (i) : turn V (d i) ⊆ U := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  constructor
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have hx := mem i hi
    obtain ⟨v,hv,ev⟩ := hi
    obtain ⟨w,hw,ew⟩ := hj
    have eq := (h.2 x hx).unique ⟨hv,(rel x hx v).mpr ⟨i,ev⟩⟩ ⟨hw,(rel x hx w).mpr ⟨j,ew⟩⟩
    subst w
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp (ev.trans ew.symm)
    exact hij (inj (Int.fract_eq_fract.mpr ⟨k,by linarith⟩))
  · refine Subset.antisymm (iUnion_subset mem) ?_
    intro x hx
    obtain ⟨v,⟨hv,rv⟩,_⟩ := h.2 x hx
    obtain ⟨i,e⟩ := (rel x hx v).mp rv
    exact mem_iUnion.mpr ⟨i,v,hv,e⟩

lemma obstruction [Countable ι] [Infinite ι] (sub : V ⊆ U) (d : ι → ℝ)
    (hd : ∀ i, d i ∈ U) (part : Pairwise (fun i j => Disjoint (turn V (d i)) (turn V (d j))) ∧
      (⋃ i, turn V (d i)) = U) :
    0 < volume V ∧ ¬ NullMeasurableSet V volume := by
  have pos : 0 < volume V := by
    by_contra! hn
    have null (i : ι) : volume (turn V (d i)) = 0 := by
      have cover : turn V (d i) ⊆ ⋃ k : ℤ, (fun x : ℝ => x + (k-d i)) ⁻¹' V := by
        rintro _ ⟨v,hv,rfl⟩
        refine mem_iUnion.mpr ⟨⌊v+d i⌋,?_⟩
        simp only [mem_preimage,Int.fract]
        convert hv using 2
        ring
      exact measure_mono_null cover (measure_iUnion_null fun k => by
        rw [measure_preimage_add_right]; exact nonpos_iff_eq_zero.mp hn)
    have e := measure_iUnion_null null
    rw [part.2] at e
    norm_num [U,Real.volume_Ico] at e
  refine ⟨pos,fun hv => ?_⟩
  let S (i : ι) := (fun x : ℝ => x + (-d i)) ⁻¹' V
  have dis : Pairwise (Function.onFun (AEDisjoint volume) S) := by
    intro i j hij
    apply Disjoint.aedisjoint
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (part.1 hij) (show Int.fract x ∈ turn V (d i) from
      ⟨x + (-d i),hx,by simp⟩) ⟨x + (-d j),hy,by simp⟩
  have eq := measure_iUnion₀ dis (fun i => hv.preimage
    (measurePreserving_add_right volume (-d i)).quasiMeasurePreserving)
  have m (i) : volume (S i) = volume V := measure_preimage_add_right _ _ _
  simp only [m,ENNReal.tsum_const_eq_top_of_ne_zero pos.ne'] at eq
  have cover : (⋃ i, S i) ⊆ Icc (0:ℝ) 2 := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have h : x + (-d i) ∈ U := sub hi
    exact ⟨by linarith [h.1,(hd i).1],by linarith [h.2,(hd i).2]⟩
  exact (ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ := volume)).ne (measure_mono cover)) eq

theorem rational (h : Selector V RationalDiff) :
    Pairwise (fun i j : Q => Disjoint (turn V i.val) (turn V j.val)) ∧
    (⋃ i : Q, turn V i.val) = U := by
  refine partition h (fun i : Q => i.val) ?_ ?_
  · intro i j e
    have hq (i : Q) : Int.fract (i.val:ℝ) = i.val :=
      Int.fract_eq_self.mpr ⟨by exact_mod_cast i.property.1,by exact_mod_cast i.property.2⟩
    simp only [Function.comp_apply,hq] at e
    exact Subtype.ext (Rat.cast_injective e)
  · intro x hx v
    constructor
    · rintro ⟨q,eq⟩
      let k := ⌊(q:ℝ)⌋
      have hk : ((q-k:ℚ):ℝ) = Int.fract (q:ℝ) := by unfold Int.fract k; push_cast; rfl
      have lo : 0 ≤ ((q-k:ℚ):ℝ) := hk.symm ▸ Int.fract_nonneg _
      have hi : ((q-k:ℚ):ℝ) < 1 := hk.symm ▸ Int.fract_lt_one _
      refine ⟨⟨q-k,by exact_mod_cast lo,by exact_mod_cast hi⟩,?_⟩
      dsimp only
      rw [hk,Int.fract_add_fract,← eq,add_sub_cancel,Int.fract_eq_self.mpr hx]
    · rintro ⟨i,rfl⟩
      refine ⟨i.val-⌊v+(i.val:ℝ)⌋,?_⟩
      unfold Int.fract
      push_cast
      ring

theorem outer (h : Selector V RationalDiff) : 0 < volume V ∧ ¬ NullMeasurableSet V volume := by
  have : Infinite Q := infinite_coe_iff.mpr (Ico_infinite zero_lt_one)
  exact obstruction h.1 (fun i : Q => i.val)
    (fun i => ⟨by exact_mod_cast i.property.1,by exact_mod_cast i.property.2⟩) (rational h)

theorem root (h : Selector V RootDiff) : ¬ NullMeasurableSet V volume := by
  let d (i : ℤ) := Int.fract (i*Real.sqrt 2)
  refine (obstruction h.1 d (fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    (partition h d ?_ ?_)).2
  · intro i j e
    simp only [Function.comp_apply,d,Int.fract_fract] at e
    obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp e
    by_contra ne
    apply (irrational_sqrt_two.intCast_mul (sub_ne_zero.mpr ne)).ne_int k
    rw [Int.cast_sub,sub_mul,hk]
  · intro x hx v
    constructor
    · rintro ⟨m,k,eq⟩
      refine ⟨m,?_⟩
      unfold d
      rw [Int.fract_add_fract,show v + m*Real.sqrt 2 = x-k by linarith,
        Int.fract_sub_intCast,Int.fract_eq_self.mpr hx]
    · rintro ⟨m,e⟩
      unfold d at e
      rw [Int.fract_add_fract] at e
      refine ⟨m,-⌊v+m*Real.sqrt 2⌋,?_⟩
      unfold Int.fract at e
      rw [Int.cast_neg]
      linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces1.Circle
