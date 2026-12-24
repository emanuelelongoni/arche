import Mathlib
import Arche.Lessons.Geometric.Heisenberg

namespace Arche.Lessons.Geometric.Shortcut
open Heisenberg (U Z powZ S unitPower cost)

abbrev H := Subgroup.zpowers (Z 1)
def z : H := ⟨Z 1,Subgroup.mem_zpowers _⟩
def T : Group.Generators H Unit where
  val _ := z
  closure_eq_top := by
    apply top_unique
    intro p _
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp p.property
    have e : p = z ^ i := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hi.symm)
    rw [e]
    apply Subgroup.zpow_mem
    exact Subgroup.subset_closure ⟨(),rfl⟩

lemma inside (i : ℤ) : T.wordLength (z ^ i) = i.natAbs := by
  refine le_antisymm (unitPower T () i) ?_
  change i.natAbs ≤ T.wordLength (z ^ i)
  obtain ⟨w,hw,he⟩ := T.exists_isGeodesic (z ^ i)
  have readWord (l : List (Unit × Bool)) : ∃ j : ℤ, j.natAbs ≤ l.length ∧
      T.wordProd l = z ^ j := by
    induction l with
    | nil => exact ⟨0,by simp,by simp⟩
    | cons a l ih =>
      obtain ⟨j,hj,e⟩ := ih
      obtain ⟨u,b⟩ := a
      rw [T.wordProd_cons,e,List.length_cons]
      cases b
      · exact ⟨-1+j,by omega,by rw [zpow_add,zpow_neg_one]; rfl⟩
      · exact ⟨1+j,by omega,by rw [zpow_add,zpow_one]; rfl⟩
  obtain ⟨j,hj,e⟩ := readWord w
  have eq := congrArg (fun h : H => (h:U).c) (e.symm.trans he)
  change ((z ^ j : H) : U).c = ((z ^ i : H) : U).c at eq
  rw [Subgroup.coe_zpow,Subgroup.coe_zpow,show (z:U) = Z 1 from rfl,powZ,powZ] at eq
  change j = i at eq
  rw [← he,hw.eq,← eq]
  exact hj

/-- grp.geometric.false-subgroup.witness -/
theorem shortcut : ¬ ∃ C : ℝ, ∀ h : H,
    (T.wordLength h : ℝ) ≤ C * S.wordLength (h:U) := by
  rintro ⟨C,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max (4*C) 0)
  obtain ⟨large,pos⟩ := max_lt_iff.mp hn
  have hc : 0 ≤ C := by
    have a := h (z ^ (1:ℤ))
    rw [inside] at a
    norm_num at a
    by_contra! neg
    linarith [mul_nonpos_of_nonpos_of_nonneg neg.le
      (Nat.cast_nonneg (α := ℝ) (S.wordLength (z:U)))]
  have a := h (z ^ ((n:ℤ)*n))
  rw [inside,Subgroup.coe_zpow,show (z:U) = Z 1 from rfl,powZ] at a
  have b : (S.wordLength (Z ((n:ℤ)*n)) : ℝ) ≤ 2*((n:ℝ)+n) := by
    exact_mod_cast (by simpa using cost n n : S.wordLength (Z ((n:ℤ)*n)) ≤ 2*(n+n))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul] at a
  nlinarith [a.trans (mul_le_mul_of_nonneg_left b hc)]

-- The automatic direction in the closing observation.
lemma ambient {G I J : Type} [Group G] (K : Subgroup G)
    (P : Group.Generators G I) (Q : Group.Generators K J) [Finite J] :
    ∃ C : ℕ, ∀ h : K, P.wordLength (h:G) ≤ C * Q.wordLength h := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => P.wordLength (Q.val j : G)).bddAbove
  refine ⟨C, fun h => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Q.exists_isGeodesic h
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    have hj : P.wordLength (Q.val j : G) ≤ C := hC ⟨j,rfl⟩
    rw [Q.wordProd_cons, Subgroup.coe_mul, List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply (P.wordLength_mul_le _ _).trans
    exact Nat.add_le_add (by cases b <;> simpa using hj) ih

end Arche.Lessons.Geometric.Shortcut
