import Mathlib
open Finset Filter
open scoped Classical Pointwise
namespace Arche.Lessons.Additive.FalseBasis

noncomputable def seg (A : Set ℕ) (n : ℕ) := (Icc 1 n).filter (· ∈ A)
noncomputable def σ (A : Set ℕ) : ℝ :=
  sInf (Set.range fun n : ℕ => (#(seg A (n+1)) : ℝ) / (n+1))

lemma nonneg (A : Set ℕ) : 0 ≤ σ A := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  positivity

lemma lower (A : Set ℕ) (n : ℕ) : σ A * n ≤ #(seg A n) := by
  cases n with
  | zero => simp
  | succ n =>
    push_cast
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp
    apply csInf_le _ (Set.mem_range_self n)
    exact ⟨0, by rintro _ ⟨i,rfl⟩; positivity⟩

-- A base-four digit 0 or 1 places its possible bit at an even position.
inductive E : ℕ → Prop
  | zero : E 0
  | bit {n b : ℕ} : E n → b ≤ 1 → E (4*n+b)

def A : Set ℕ := {n | E n ∨ ∃ b, E b ∧ n = 2*b}

lemma splitBits (n : ℕ) : ∃ a b, E a ∧ E b ∧ n = a+2*b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · exact ⟨0,0,.zero,.zero,h⟩
    obtain ⟨a,b,ha,hb,e⟩ := ih (n/4) (by omega)
    exact ⟨4*a+n%2,4*b+n%4/2,.bit ha (by omega),.bit hb (by omega),by omega⟩

def digits : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => ((digits k) ×ˢ range 2).image fun p => 4*p.1+p.2

lemma size (k : ℕ) : #(digits k) = 2^k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,card_image_of_injOn,card_product,ih,card_range,pow_succ]
    simp only [Set.InjOn,mem_coe,mem_product,mem_range]
    rintro ⟨a,b⟩ ⟨_,hb⟩ ⟨c,d⟩ ⟨_,hd⟩ eq
    dsimp at *
    ext <;> dsimp <;> omega

lemma digitBound (k : ℕ) : ∀ a ∈ digits k, E a ∧ 2*a < 4^k := by
  induction k with
  | zero => simp [digits,E.zero]
  | succ k ih =>
    simp only [digits,mem_image,mem_product,mem_range,pow_succ]
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    obtain ⟨ea,lt⟩ := ih a ha
    dsimp at *
    exact ⟨.bit ea (by omega),by omega⟩

lemma capture (k a : ℕ) (ea : E a) (lt : a < 4^k) : a ∈ digits k := by
  induction k generalizing a with
  | zero => simp at lt; simp [digits,lt]
  | succ k ih =>
    rw [pow_succ] at lt
    rw [digits,mem_image]
    cases ea with
    | zero => exact ⟨(0,0),mem_product.mpr ⟨ih 0 .zero (by positivity),by simp⟩,rfl⟩
    | @bit n b h l =>
      exact ⟨(n,b),mem_product.mpr ⟨ih n h (by omega),mem_range.mpr (by dsimp; omega)⟩,rfl⟩

lemma sparse (k : ℕ) : #(seg A (4^k-1)) < 2*2^k := by
  let s := digits k ∪ (digits k).image (2*·)
  have sub : seg A (4^k-1) ⊂ s := by
    constructor
    · intro a ha
      obtain ⟨⟨l,u⟩,h⟩ := (show (1 ≤ a ∧ a ≤ 4^k-1) ∧ a ∈ A by simpa [seg] using ha)
      rcases h with e|⟨b,e,rfl⟩
      · exact mem_union_left _ (capture k a e (by omega))
      · exact mem_union_right _ (mem_image.mpr ⟨b,capture k b e (by omega),rfl⟩)
    · intro rev
      have := rev (show 0 ∈ s from mem_union_left _ (capture k 0 .zero (by positivity)))
      simp [seg] at this
  apply lt_of_lt_of_le (card_lt_card sub)
  unfold s
  apply (card_union_le _ _).trans
  rw [two_mul,← size]
  exact Nat.add_le_add_left card_image_le _

lemma limit : Tendsto (fun k : ℕ => (#(seg A (4^k-1)) : ℝ) / ↑(4^k-1 : ℕ)) atTop (nhds 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul 4
  rw [mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [eventually_ge_atTop 1] with k hk
  have p : 4 ≤ (4:ℕ)^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hk
  have r : (4:ℝ) ≤ 4^k := by exact_mod_cast p
  have c : (#(seg A (4^k-1)) : ℝ) < 2*2^k := by exact_mod_cast sparse k
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [show (1:ℝ)/2 = 2/4 by norm_num, div_pow,← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ 2^k by positivity),
    mul_lt_mul_of_pos_right c (show (0:ℝ) < 4^k by positivity)]

/-- nt.additive.false-basis.witness, the alternating binary places. -/
theorem witness : 0 ∈ A ∧ A+A = Set.univ ∧ σ A = 0 := by
  refine ⟨Or.inl E.zero,Set.eq_univ_of_forall ?_,le_antisymm ?_ (nonneg A)⟩
  · intro n
    obtain ⟨a,b,ea,eb,e⟩ := splitBits n
    exact ⟨a,Or.inl ea,2*b,Or.inr ⟨b,eb,rfl⟩,e.symm⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  filter_upwards [eventually_ge_atTop 1] with k hk
  have p : 4 ≤ (4:ℕ)^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hk
  exact (le_div_iff₀ (by exact_mod_cast (show 0 < 4^k-1 by omega) : (0:ℝ) < ↑(4^k-1 : ℕ))).mpr (lower _ _)

/-- nt.additive.false-basis.witness, the necessary unordered-pair count. -/
theorem necessary (B : Set ℕ) (h : B+B = Set.univ) (n : ℕ) :
    n+1 ≤ (#(seg B n)+1)*(#(seg B n)+2)/2 := by
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨(·+·),Nat.add_comm⟩
  let s := insert 0 (seg B n)
  have sub : range (n+1) ⊆ s.sym2.image f := by
    intro x hx
    have le := mem_range.mp hx
    obtain ⟨a,ha,b,hb,e⟩ := (show x ∈ B+B by rw [h]; trivial)
    refine mem_image.mpr ⟨s(a,b),?_,e⟩
    simp [s,seg]
    grind
  have c := (card_le_card sub).trans card_image_le
  rw [card_range,card_sym2,show #s = #(seg B n)+1 from card_insert_of_notMem (by simp [seg]),
    Nat.choose_two_right] at c
  simpa [Nat.mul_comm] using c
end Arche.Lessons.Additive.FalseBasis

