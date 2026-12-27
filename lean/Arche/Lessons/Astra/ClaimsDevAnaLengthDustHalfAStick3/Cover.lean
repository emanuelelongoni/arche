import Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick3.Count
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick3.Cover
open Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust
open Set MeasureTheory
noncomputable section

abbrev h : ℝ := 1/2
def gap (n : ℕ) (w : Word n) :=
  Ioo (start h n w + len h (n+1)) (start h n w + len h (n+1) + cut h (n+1))

lemma removed (n : ℕ) (w : Word n) :
    gap n w = stick h n w \ stage h (n+1) := by
  have hp : 0 < h := by norm_num [h]
  have hu : h < 1 := by norm_num [h]
  have hs := (sizes hp hu n).1
  have hl := split_len (s := h) n
  obtain ⟨l,r⟩ := children (s := h) n w
  ext x
  constructor
  · intro hx
    have mem : x ∈ stick h n w := by
      simp only [gap, mem_Ioo] at hx
      simp only [stick, mem_Icc]
      constructor <;> linarith
    refine ⟨mem, ?_⟩
    intro hy
    obtain ⟨u,hu'⟩ := mem_iUnion.mp hy
    have eq : Fin.tail u = w := by
      by_contra ne
      exact disjoint_left.mp (apart hp hu n ne) (sub hp hu n u hu') mem
    have e : u = Fin.cons (u 0) w := by rw [← eq, Fin.cons_self_tail]
    rw [e] at hu'
    cases hh : u 0
    · rw [hh,l] at hu'
      exact hx.1.not_ge hu'.2
    · rw [hh,r] at hu'
      exact hx.2.not_ge hu'.1
  · rintro ⟨hx,hy⟩
    constructor
    · by_contra! hn
      apply hy
      exact mem_iUnion.mpr ⟨Fin.cons false w, l.symm ▸ (show x ∈ Icc _ _ from ⟨hx.1,hn⟩)⟩
    · by_contra! hn
      apply hy
      exact mem_iUnion.mpr ⟨Fin.cons true w, r.symm ▸ (show x ∈ Icc _ _ from ⟨hn,hx.2⟩)⟩

def bought (n : ℕ) := stage h n ∪ ⋃ k < n, ⋃ w, gap k w

lemma cover (n : ℕ) : bought n = Icc 0 1 := by
  induction n with
  | zero => simp [bought]
  | succ n ih =>
    rw [← ih]
    ext x
    simp only [bought, mem_union, mem_iUnion]
    constructor
    · rintro (a|⟨k,hk,w,hw⟩)
      · exact Or.inl (decreasing (by norm_num [h] : 0 < h) (by norm_num [h])
          (Nat.le_succ n) a)
      · rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with rfl|lt
        · rw [removed] at hw
          exact Or.inl (mem_iUnion.mpr ⟨w, hw.1⟩)
        · exact Or.inr ⟨k,lt,w,hw⟩
    · rintro (a|⟨k,hk,w,hw⟩)
      · by_cases hx : x ∈ stage h (n+1)
        · exact Or.inl hx
        · obtain ⟨w,hw⟩ := mem_iUnion.mp a
          exact Or.inr ⟨n,Nat.lt_succ_self n,w, by rw [removed]; exact ⟨hw,hx⟩⟩
      · exact Or.inr ⟨k,Nat.lt_succ_of_lt hk,w,hw⟩


theorem certificate (n : ℕ) :
    Fintype.card (Word n) = 2^n ∧
    (∑ k ∈ Finset.range n, Fintype.card (Word k)) = 2^n - 1 ∧
    (∀ k w, gap k w = stick h k w \ stage h (k+1)) ∧
    (∑ w : Word n, volume.real (stick h n w)) +
      (∑ k ∈ Finset.range n, ∑ w : Word k, volume.real (gap k w)) = 1 ∧
    bought n = Icc 0 1 ∧ cuts h ⊆ bought n ∧
    ∀ k ≥ n, ∀ w, gap k w ⊆ stage h n := by
  obtain ⟨a,b,c⟩ := Count.counts n
  have hp : 0 < h := by norm_num [h]
  have hu : h < 1 := by norm_num [h]
  refine ⟨a,b,removed,?_,cover n,?_,?_⟩
  · have l (w : Word n) : volume.real (stick h n w) = len h n := by
      have q : 0 ≤ len h n := by unfold len h; positivity
      rw [measureReal_def, stick, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal q]
    have g (k : ℕ) (w : Word k) : volume.real (gap k w) = cut h (k+1) := by
      rw [measureReal_def, gap, Real.volume_Ioo, add_sub_cancel_left,
        ENNReal.toReal_ofReal (sizes hp hu k).2.1.le]
    simp only [l,g]
    exact c
  · rw [cover,unit_partition hp hu]
    exact sdiff_subset
  · intro k hk w
    rw [removed]
    exact sdiff_subset.trans ((subset_iUnion (stick h k) w).trans (decreasing hp hu hk))

end
end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick3.Cover
