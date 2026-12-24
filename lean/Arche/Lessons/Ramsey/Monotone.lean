import Mathlib

namespace Arche.Lessons.Ramsey.Monotone
open Finset

variable {n : ℕ}

def Ends (x : Fin n → ℝ) (i : Fin n) (S : Finset (Fin n)) :=
  i ∈ S ∧ (∀ j ∈ S, j ≤ i) ∧ StrictMonoOn x S

private lemma longest (x : Fin n → ℝ) :
    ∃ L : Fin n → ℕ, (∀ i, 0 < L i ∧ ∃ S, Ends x i S ∧ S.card = L i) ∧
      ∀ i j, i < j → x i < x j → L i < L j := by
  classical
  have best (i : Fin n) : ∃ S, Ends x i S ∧ ∀ T, Ends x i T → T.card ≤ S.card := by
    have one : Ends x i {i} := by simp [Ends]
    obtain ⟨S,h,m⟩ := exists_max_image (univ.filter (Ends x i)) card
      ⟨{i},mem_filter.mpr ⟨mem_univ _,one⟩⟩
    exact ⟨S,(mem_filter.mp h).2,fun T e => m T (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  choose S hs hm using best
  refine ⟨fun i => (S i).card,fun i => ⟨card_pos.mpr ⟨i,(hs i).1⟩,S i,hs i,rfl⟩,?_⟩
  intro i j ij lt
  have out : j ∉ S i := fun h => ij.not_ge ((hs i).2.1 j h)
  have extn : Ends x j (insert j (S i)) := by
    refine ⟨mem_insert_self ..,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|e
      · exact le_rfl
      · exact ((hs i).2.1 a e).trans ij.le
    · intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|ea
      · have eb := (mem_insert.mp hb).resolve_left ab.ne'
        exact (ab.not_ge (((hs i).2.1 b eb).trans ij.le)).elim
      rcases mem_insert.mp hb with rfl|eb
      · exact lt_of_le_of_lt ((hs i).2.2.monotoneOn ea (hs i).1 ((hs i).2.1 a ea)) lt
      · exact (hs i).2.2 ea eb ab
  simpa [card_insert_of_notMem out, Nat.succ_le_iff] using hm j _ extn

/-- comb.ramsey.monotone.proof. A subsequence is its set of indices in natural order. -/
theorem monotone (a b : ℕ) (x : Fin (a*b+1) → ℝ) (h : Function.Injective x) :
    (∃ S : Finset (Fin (a*b+1)), S.card = a+1 ∧ StrictMonoOn x S) ∨
    (∃ S : Finset (Fin (a*b+1)), S.card = b+1 ∧ StrictAntiOn x S) := by
  obtain ⟨u,hu,inc⟩ := longest x
  obtain ⟨d,hd,dec⟩ := longest (fun i => -x i)
  have diff (i j : Fin (a*b+1)) (ij : i < j) : (u i,d i) ≠ (u j,d j) := by
    intro e
    rcases lt_or_gt_of_ne (h.ne ij.ne) with l|l
    · exact (inc i j ij l).ne (congrArg Prod.fst e)
    · exact (dec i j ij (neg_lt_neg l)).ne (congrArg Prod.snd e)
  by_contra! bad
  have ub (i) : u i ≤ a := by
    by_contra! big
    obtain ⟨S,e,m⟩ := (hu i).2
    obtain ⟨T,sub,k⟩ := exists_subset_card_eq (show a+1 ≤ S.card by omega)
    exact bad.1 T k (e.2.2.mono sub)
  have db (i) : d i ≤ b := by
    by_contra! big
    obtain ⟨S,e,m⟩ := (hd i).2
    obtain ⟨T,sub,k⟩ := exists_subset_card_eq (show b+1 ≤ S.card by omega)
    exact bad.2 T k (fun _ p _ q l => neg_lt_neg_iff.mp (e.2.2 (sub p) (sub q) l))
  let label : Fin (a*b+1) → Fin a × Fin b := fun i =>
    (⟨u i-1,by have := (hu i).1; specialize ub i; omega⟩,
     ⟨d i-1,by have := (hd i).1; specialize db i; omega⟩)
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simp)
  have f := congrArg (fun z => z.1.val) e
  have g := congrArg (fun z => z.2.val) e
  simp only [label] at f g
  have eq : (u i,d i) = (u j,d j) := by
    have := (hu i).1
    have := (hu j).1
    have := (hd i).1
    have := (hd j).1
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  exact (lt_or_gt_of_ne ne).elim (fun l => diff i j l eq) (fun l => diff j i l eq.symm)

end Arche.Lessons.Ramsey.Monotone
