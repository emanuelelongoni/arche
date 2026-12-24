import Mathlib

namespace Arche.Lessons.InfiniteSets.Continuum

open Function Set Cardinal
open scoped Classical Cardinal

private noncomputable def digit (A : Set ℕ) (n : ℕ) : ℝ :=
  if n ∈ A then (1/10 : ℝ)^n else 0

private lemma bounds (A : Set ℕ) (n : ℕ) :
    0 ≤ digit A n ∧ digit A n ≤ (1/10 : ℝ)^n := by
  unfold digit; split <;> constructor <;> first | exact le_rfl | positivity

private lemma series (A) : Summable (digit A) :=
  .of_nonneg_of_le (fun n => (bounds A n).1) (fun n => (bounds A n).2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma tail (A) (n : ℕ) :
    (∑' i, digit A (i+(n+1))) < (1/10 : ℝ)^n := by
  have g := summable_geometric_of_lt_one (r := (1/10 : ℝ)) (by norm_num) (by norm_num)
  have t := (summable_nat_add_iff (n+1)).mpr (series A)
  apply lt_of_le_of_lt (t.tsum_le_tsum (by
    intro i; simpa only [pow_add] using (bounds A (i+(n+1))).2) (g.mul_right ((1/10 : ℝ)^(n+1))))
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num),pow_succ]
  linarith [show 0 < (1/10 : ℝ)^n by positivity]

private lemma different {A B : Set ℕ} (n : ℕ) (h : ∀ i < n, i ∈ A ↔ i ∈ B)
    (a : n ∈ A) (b : n ∉ B) : (∑' i, digit B i) < ∑' i, digit A i := by
  have p : ∑ i ∈ Finset.range n, digit B i = ∑ i ∈ Finset.range n, digit A i :=
    Finset.sum_congr rfl fun i hi => by simp [digit,h i (Finset.mem_range.mp hi)]
  rw [← (series B).sum_add_tsum_nat_add (n+1),← (series A).sum_add_tsum_nat_add (n+1),
    Finset.sum_range_succ,Finset.sum_range_succ,p]
  have z : 0 ≤ ∑' i, digit A (i+(n+1)) := tsum_nonneg fun _ => (bounds _ _).1
  rw [show digit A n = (1/10 : ℝ)^n by simp [digit,a],show digit B n = 0 by simp [digit,b]]
  linarith [tail B n]

private lemma decimal : Injective (fun A => ∑' n, digit A n) := by
  intro A B e
  by_contra ne
  have ex : ∃ n, ¬ (n ∈ A ↔ n ∈ B) := by
    by_contra! h; exact ne (Set.ext h)
  let n := Nat.find ex
  have h : ∀ i < n, i ∈ A ↔ i ∈ B := fun i hi => not_not.mp (Nat.find_min ex hi)
  have d := Nat.find_spec ex
  change ¬ (n ∈ A ↔ n ∈ B) at d
  by_cases a : n ∈ A
  · exact (different n h a (fun b => d (iff_of_true a b))).ne e.symm
  · exact (different n (fun i l => (h i l).symm) (by tauto) a).ne e

private lemma cuts (q : ℕ ≃ ℚ) : StrictMono (fun x : ℝ => {i | (q i : ℝ) < x}) := by
  intro x y l
  obtain ⟨r,h,k⟩ := exists_rat_btwn l
  refine ⟨fun i hi => lt_trans (show (q i : ℝ) < x from hi) l,fun back => ?_⟩
  have t : (q (q.symm r) : ℝ) < x := back (show (q (q.symm r) : ℝ) < y by simpa)
  exact h.not_ge (by simpa using t.le)

private noncomputable def bits {X : Type} {Y : Type} [Zero Y] [One Y] [NeZero (1 : Y)] :
    Set X ↪ (X → Y) where
  toFun s x := if x ∈ s then 1 else 0
  inj' := by
    intro s t e
    ext x
    have := congrFun e x
    by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp_all

/-- set.size.continuum.proof — lower cuts, decimal digits, pairing, density and Cantor. -/
theorem sizes (n : ℕ) (hn : 0 < n) :
    Nonempty (ℝ ≃ Set ℕ) ∧ Nonempty ((ℕ → ℕ) ≃ ℝ) ∧ Nonempty ((Fin n → ℝ) ≃ ℝ) ∧
    Nonempty ((ℕ → ℝ) ≃ ℝ) ∧ Nonempty (C(ℝ,ℝ) ≃ ℝ) ∧ #ℝ < #(ℝ → ℝ) := by
  obtain ⟨q⟩ : Nonempty (ℕ ≃ ℚ) := nonempty_equiv_of_countable
  obtain ⟨e⟩ := Embedding.antisymm ⟨_,(cuts q).injective⟩ ⟨_,decimal⟩
  obtain ⟨p⟩ : Nonempty ((ℕ × ℕ) ≃ ℕ) := nonempty_equiv_of_countable
  let encode : (ℕ → Set ℕ) ≃ Set ℕ :=
    ⟨fun s => {i | (p.symm i).2 ∈ s (p.symm i).1},fun t i => {j | p (i,j) ∈ t},
      by intro s; funext i; ext j; simp,by intro t; ext i; simp⟩
  let seq := ((Equiv.arrowCongr (Equiv.refl ℕ) e).trans encode).trans e.symm
  have fin : Nonempty ((Fin n → ℝ) ≃ ℝ) := by
    let j (f : Fin n → ℝ) (i : ℕ) := f ⟨i % n,Nat.mod_lt _ hn⟩
    have hj : Injective j := by
      intro f g h; funext i; simpa [j,Nat.mod_eq_of_lt i.isLt] using congrFun h i.val
    exact Embedding.antisymm (Embedding.trans ⟨j,hj⟩ seq.toEmbedding)
      ⟨fun x _ => x,fun _ _ h => congrFun h ⟨0,hn⟩⟩
  have nat : Nonempty ((ℕ → ℕ) ≃ ℝ) := by
    have j : Injective (fun (f : ℕ → ℕ) i => (f i : ℝ)) := by
      intro f g h; funext i; exact Nat.cast_injective (congrFun h i)
    exact Embedding.antisymm (Embedding.trans ⟨_,j⟩ seq.toEmbedding) (e.toEmbedding.trans bits)
  have cont : Nonempty (C(ℝ,ℝ) ≃ ℝ) := by
    have j : Injective (fun (f : C(ℝ,ℝ)) (i : ℕ) => f (q i)) := by
      intro f g h
      apply DFunLike.coe_injective
      apply Rat.denseRange_cast.equalizer f.continuous g.continuous
      funext r
      obtain ⟨i,rfl⟩ := q.surjective r
      exact congrFun h i
    exact Embedding.antisymm (Embedding.trans ⟨_,j⟩ seq.toEmbedding)
      ⟨ContinuousMap.const ℝ,fun _ _ h => DFunLike.congr_fun h (0 : ℝ)⟩
  refine ⟨⟨e⟩,nat,fin,⟨seq⟩,cont,?_⟩
  apply lt_of_lt_of_le _ (Cardinal.mk_le_of_injective (bits (X := ℝ) (Y := ℝ)).injective)
  rw [Cardinal.mk_set]; exact Cardinal.cantor _

end Arche.Lessons.InfiniteSets.Continuum
