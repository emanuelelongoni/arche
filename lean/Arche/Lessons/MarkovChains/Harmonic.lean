import Mathlib
import Arche.Lessons.MarkovChains.HittingFinite

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Harmonic
open HittingFinite (Chain Reach upper strict q bounds geometric)

variable {S : Type} [Fintype S] [DecidableEq S]

variable (C : Chain S)

variable (A : Finset S)

variable [Nonempty S]

def Harm (f : S → ℝ) := ∀ x, x ∉ A → f x = ∑ y, C.p x y * f y

lemma maximum (reach : ∀ x, ∃ a ∈ A, Reach C x a) (f : S → ℝ) (hf : Harm C A f) :
    ∃ a ∈ A, ∀ y, f y ≤ f a := by
  obtain ⟨x,hmem,hx⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨a,ha,path⟩ := reach x
  have top : ∀ y, f y ≤ f x := fun y => hx y (mem_univ _)
  clear hx hmem
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,ha,top⟩
  | @head u v edge _ ih =>
    by_cases h : u ∈ A
    · exact ⟨u,h,top⟩
    have eq : f v = f u := (top v).eq_or_lt.resolve_right fun lt =>
      (strict C u v top edge lt).ne (hf u h).symm
    exact ih fun y => (top y).trans_eq eq.symm

lemma extrema (reach : ∀ x, ∃ a ∈ A, Reach C x a) (f : S → ℝ) (hf : Harm C A f) :
    (∃ a ∈ A, ∀ y, f y ≤ f a) ∧ (∃ a ∈ A, ∀ y, f a ≤ f y) := by
  refine ⟨maximum C A reach f hf, ?_⟩
  have neg : Harm C A (fun x => -f x) := by
    intro x h
    simp only [mul_neg, sum_neg_distrib, ← hf x h]
  simpa using maximum C A reach _ neg

def extendsData (g : A → ℝ) (f : S → ℝ) := (∀ a : A, f a = g a) ∧ Harm C A f

lemma unique (reach : ∀ x, ∃ a ∈ A, Reach C x a) (g : A → ℝ)
    (f k : S → ℝ) (hf : extendsData C A g f) (hk : extendsData C A g k) : f = k := by
  have diff : Harm C A (fun y => f y - k y) := by
    intro x h
    simp only [mul_sub, sum_sub_distrib, ← hf.2 x h, ← hk.2 x h]
  obtain ⟨⟨a,ha,up⟩,⟨b,hb,lo⟩⟩ := extrema C A reach _ diff
  have zero (z) (hz : z ∈ A) : f z - k z = 0 :=
    sub_eq_zero.mpr ((hf.1 ⟨z,hz⟩).trans (hk.1 ⟨z,hz⟩).symm)
  funext y
  exact sub_eq_zero.mp (le_antisymm ((up y).trans_eq (zero a ha))
    ((zero b hb).symm.trans_le (lo y)))

/-- First entry at a at precisely time t. -/
def hit (a : A) : ℕ → S → ℝ
  | 0, x => if x = a.val then 1 else 0
  | t+1, x => if x ∈ A then 0 else ∑ y, C.p x y * hit a t y

def mass (a : A) (x : S) := ∑' t, hit C A a t x

omit [Nonempty S] in
lemma hitBound (a : A) (t : ℕ) (x : S) :
    0 ≤ hit C A a t x ∧ hit C A a t x ≤ (match t with
      | 0 => (1 : ℝ)
      | n+1 => q C A n x) := by
  induction t generalizing x with
  | zero => simp [hit]; split <;> simp
  | succ t ih =>
    rw [hit]
    constructor
    · split
      · exact le_rfl
      exact sum_nonneg fun y _ => mul_nonneg (C.pos x y) (ih y).1
    change _ ≤ q C A t x
    split
    · exact (bounds C A t x).1
    next hx =>
      cases t with
      | zero => rw [q, ite_eq_right hx]; exact upper C x fun y => (ih y).2
      | succ t =>
        rw [q, ite_eq_right hx]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y).2 (C.pos x y)

/-- prob.chains.harmonic.proof. First-entry expectation, extrema and uniqueness. -/
theorem dirichlet (reach : ∀ x, ∃ a ∈ A, Reach C x a) (g : A → ℝ) :
    let f := fun x => ∑ a : A, g a * mass C A a x
    extendsData C A g f ∧ (∀ k, extendsData C A g k → k = f) ∧
    (∃ a ∈ A, ∀ y, f y ≤ f a) ∧ (∃ a ∈ A, ∀ y, f a ≤ f y) := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := (geometric C A reach).1
  have sm (a : A) (x : S) : Summable fun t => hit C A a t x := by
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_nonneg_of_le (fun n => (hitBound C A a (n+1) x).1)
      (fun n => (hitBound C A a (n+1) x).2) (hs x)
  have bd (b a : A) : mass C A a b = if b = a then 1 else 0 := by
    rw [mass, (sm a b).tsum_eq_zero_add]
    simp [hit]
  have first (x) (hx : x ∉ A) (a : A) :
      mass C A a x = ∑ y, C.p x y * mass C A a y := by
    have ne : x ≠ a.val := by rintro rfl; exact hx a.property
    rw [mass, (sm a x).tsum_eq_zero_add]
    simp only [hit, ne, hx, ite_false, zero_add]
    rw [Summable.tsum_finsetSum (fun y _ => (sm a y).mul_left (C.p x y))]
    simp only [mass, tsum_mul_left]
  let f := fun x => ∑ a : A, g a * mass C A a x
  have sol : extendsData C A g f := by
    constructor
    · intro b
      simp [f, bd]
    intro x hx
    dsimp [f]
    simp_rw [first x hx, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  exact ⟨sol,fun k hk => unique C A reach g k f hk sol,extrema C A reach f sol.2⟩

end Arche.Lessons.MarkovChains.Harmonic
