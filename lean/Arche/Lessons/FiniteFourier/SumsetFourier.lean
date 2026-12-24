import Mathlib
import Arche.Lessons.FiniteFourier.PrimeUncertainty
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.SumsetFourier
open PrimeUncertainty
open scoped Classical Pointwise
variable {p : ℕ} [Fact p.Prime]

def initial (p n : ℕ) := (range n).image (Nat.cast : ℕ → ZMod p)

omit [Fact p.Prime] in
lemma size {n : ℕ} (h : n ≤ p) : #(initial p n) = n := by
  unfold initial
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  rw [mem_coe,mem_range] at hi hj
  simpa only [ZMod.val_natCast_of_lt (by omega : i < p),
    ZMod.val_natCast_of_lt (by omega : j < p)] using congrArg ZMod.val eq

lemma zero {n : ℕ} (h : 0 < n) : (0 : ZMod p) ∈ initial p n :=
  mem_image.mpr ⟨0,mem_range.mpr h,Nat.cast_zero⟩

lemma mem_initial {n : ℕ} (h : n ≤ p) (x : ZMod p) :
    x ∈ initial p n ↔ x.val < n := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rwa [ZMod.val_natCast_of_lt (hi.trans_le h)]
  exact fun hx => mem_image.mpr ⟨x.val,mem_range.mpr hx,ZMod.natCast_zmod_val _⟩

lemma chooseSets (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (mp : m ≤ p) (np : n ≤ p) :
    ∃ X Y : Finset (ZMod p), #X = m ∧ #Y = n ∧ 0 ∈ X ∩ Y ∧
      #(X ∩ Y) = max 1 (m+n-p) := by
  let X := initial p m
  let Y := (initial p n).image Neg.neg
  have sx : #X = m := size mp
  have sy : #Y = n := (card_image_of_injective _ neg_injective).trans (size np)
  have mem (x : ZMod p) : x ∈ Y ↔ (-x).val < n := by
    rw [← mem_initial np]
    simp [Y,mem_image,neg_eq_iff_eq_neg]
  have z : 0 ∈ X ∩ Y := mem_inter.mpr ⟨zero hm,(mem 0).mpr (by simpa)⟩
  refine ⟨X,Y,sx,sy,z,?_⟩
  by_cases h : m+n ≤ p+1
  · have eq : X ∩ Y = {0} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨z,fun x hx => ?_⟩
      by_contra ne
      let : NeZero x := ⟨ne⟩
      have l := (mem_initial mp x).mp (mem_inter.mp hx).1
      have r := (mem x).mp (mem_inter.mp hx).2
      rw [ZMod.val_neg_of_ne_zero] at r
      omega
    rw [eq,card_singleton]; omega
  have full : X ∪ Y = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases ne : x = 0
    · subst x; exact mem_union_left _ (zero hm)
    let : NeZero x := ⟨ne⟩
    rw [mem_union,mem, ZMod.val_neg_of_ne_zero]
    unfold X
    rw [mem_initial mp]; omega
  have eq := card_union_add_card_inter X Y
  rw [full,card_univ,ZMod.card] at eq
  omega

def conv (f g : ZMod p → ℂ) (x : ZMod p) := ∑ y, f y * g (x-y)

lemma convolution (f g : ZMod p → ℂ) (k : ZMod p) :
    ft (conv f g) k = ft f k * ft g k := by
  unfold ft conv
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  change _ = _ * (g (x-y) * ZMod.stdAddChar (-k * (x-y)))
  rw [show -k*x = -k*y + -k*(x-y) by ring,AddChar.map_add_eq_mul]
  ring

/-- ana.finfourier.cauchy-davenport.proof-by-fourier-transform -/
theorem sumset (A B : Finset (ZMod p)) (ha : A.Nonempty) (hb : B.Nonempty) :
    min p (#A+#B-1) ≤ #(A+B) := by
  have a := card_le_univ A
  have b := card_le_univ B
  rw [ZMod.card] at a b
  have := card_pos.mpr ha
  have := card_pos.mpr hb
  obtain ⟨X,Y,sx,sy,z,h⟩ := chooseSets (p := p) (p+1-#A) (p+1-#B)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f,fa,fx⟩ := realize A X (by omega)
  obtain ⟨g,gb,gy⟩ := realize B Y (by omega)
  have freq : supp (ft (conv f g)) = X ∩ Y := by
    rw [← fx,← gy]
    ext k
    simp [supp,convolution]
  have nz : conv f g ≠ 0 := by
    intro eq
    rw [← freq,eq] at z
    simp [supp,ft] at z
  have sub : supp (conv f g) ⊆ A+B := by
    rw [← fa,← gb]
    intro x hx
    obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hx).2
    exact mem_add.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hy⟩,
      x-y,mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul hy⟩,by abel⟩
  have bd := uncertainty _ nz
  rw [freq,h] at bd
  have := card_le_card sub
  omega


/-- ana.finfourier.cauchy-davenport.proof-by-fourier-transform, interval equality in the target statement. -/
theorem intervals (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (kp : k ≤ p) (lp : l ≤ p) :
    #(initial p k + initial p l) = min p (k+l-1) := by
  have lower := sumset (initial p k) (initial p l) ⟨0,zero hk⟩ ⟨0,zero hl⟩
  rw [size kp,size lp] at lower
  apply le_antisymm _ lower
  apply le_min
  · simpa [ZMod.card] using card_le_univ (initial p k + initial p l)
  have sub : initial p k + initial p l ⊆ initial p (k+l-1) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [mem_range] at hi hj
    exact mem_image.mpr ⟨i+j,mem_range.mpr (by omega),Nat.cast_add _ _⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

