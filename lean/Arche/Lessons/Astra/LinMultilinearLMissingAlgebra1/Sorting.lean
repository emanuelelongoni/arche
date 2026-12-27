import Arche.Lessons.Symmetric.MurnaghanNakayama
import Arche.Lessons.TableauxAndPaths.SchurDefinition

namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Sorting

open Arche.Lessons.Symmetric.RimHooks Arche.Lessons.Symmetric.MurnaghanNakayama
open Arche.Lessons.TableauxAndPaths.Tableaux (Shape sz byRows)
open Arche.Lessons.TableauxAndPaths.SchurDefinition (Tableau)
open YoungDiagram

variable {m n : ℕ}

lemma bound (a : YoungDiagram) : a.rowLens.length ≤ m ↔ ∀ i, m ≤ i → a.rowLen i = 0 := by
  rw [length_rowLens]
  constructor
  · intro h i hi
    by_contra! ne
    have hm := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero ne)
    have := mem_iff_lt_colLen.mp hm
    omega
  · intro h
    by_contra! lt
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr lt)
    rw [h m le_rfl] at this
    omega

lemma one (a : Shape n) : Nonempty (Tableau a.val m) ↔ a.val.rowLens.length ≤ m := by
  rw [length_rowLens]
  constructor
  · rintro ⟨T⟩
    have hi (i : ℕ) (h : i < a.val.colLen 0) : i ≤ T.val i 0 := by
      induction i with
      | zero => omega
      | succ i ih =>
        have := T.val.col_strict (Nat.lt_succ_self i) (mem_iff_lt_colLen.mpr h)
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt this)
    by_contra! h
    exact (hi m h).not_gt (T.property m 0 (mem_iff_lt_colLen.mpr h))
  · intro h
    refine ⟨⟨SemistandardYoungTableau.highestWeight a.val, fun i j hij => ?_⟩⟩
    rw [SemistandardYoungTableau.highestWeight_apply, ite_eq_left hij]
    exact (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
      ((Nat.zero_le j).trans_lt (mem_iff_lt_rowLen.mp hij)))).trans_le h

lemma gap {v : Fin m → ℕ} (hv : StrictAnti v) (i j : ℕ) (le : i ≤ j) (hj : j < m) :
    v ⟨j,hj⟩ + j ≤ v ⟨i,le.trans_lt hj⟩ + i := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have jlt : j < m := by omega
    have lt : v ⟨j+1,hj⟩ < v ⟨j,jlt⟩ := hv (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    have := ih jlt
    omega

theorem sorted (e : Fin m → ℕ) (inj : Function.Injective e)
    (sum : ∑ i, e i = n + ∑ i : Fin m, (m-1-i.val)) :
    ∃! z : {a : Shape n // a.val.rowLens.length ≤ m} × Equiv.Perm (Fin m),
      e = level m z.1.val.val.rowLen ∘ z.2 := by
  let σ := Tuple.sortDesc e
  let v := e ∘ σ
  have hv : StrictAnti v := fun i j h => lt_of_le_of_ne (Tuple.antitone_sortDesc e h.le)
    (fun eq => h.ne' ((inj.comp σ.injective) eq))
  have low (i : Fin m) : m-1-i.val ≤ v i := by
    have hi := i.isLt
    have := gap hv i.val (m-1) (by omega) (by omega)
    simp only [Fin.eta] at this
    omega
  let u (i : ℕ) := if hi : i < m then v ⟨i,hi⟩ - (m-1-i) else 0
  have zero (i : ℕ) (h : m ≤ i) : u i = 0 := dite_eq_right h.not_gt
  have anti : Antitone u := by
    intro i j h
    by_cases hj : j < m
    · have hg := gap hv i j h hj
      simp only [u, dite_eq_left hj, dite_eq_left (h.trans_lt hj)]
      omega
    · rw [zero j (by omega)]
      omega
  let a := ofRows u anti m
  have len : ∀ i, a.rowLen i = u i := ofRows_len anti zero
  have short : ∀ i, m ≤ i → a.rowLen i = 0 := fun i h => (len i).trans (zero i h)
  have eq : level m a.rowLen = v := by
    funext i
    rw [level, len]
    simp only [u, dite_eq_left i.isLt, Fin.eta]
    exact Nat.sub_add_cancel (low i)
  have card : sz a = n := by
    have hs := level_sum (⟨a,rfl⟩ : Shape (sz a)) short
    change ∑ j, level m a.rowLen j = _ at hs
    rw [eq, show ∑ j, v j = ∑ j, e j from Equiv.sum_comp σ e, sum] at hs
    exact (Nat.add_right_cancel hs).symm
  refine ⟨(⟨⟨a,card⟩,(bound a).mpr short⟩, σ.symm), ?_, ?_⟩
  · change e = level m a.rowLen ∘ σ.symm
    rw [eq]
    ext i
    simp [v]
  · rintro ⟨⟨b,hb⟩,π⟩ he
    change e = level m b.val.rowLen ∘ π at he
    have hr : Set.range (level m b.val.rowLen) = Set.range (level m a.rowLen) := by
      rw [eq, show v = e ∘ σ from rfl, σ.surjective.range_comp, he, π.surjective.range_comp]
    have hl := ((level_anti (anti_rows b.val)).range_inj_of_wellFoundedGT
      (level_anti (anti_rows a))).mp hr
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply byRows
      intro i
      change b.val.rowLen i = a.rowLen i
      by_cases hi : i < m
      · exact Nat.add_right_cancel (congrFun hl ⟨i,hi⟩)
      · exact ((bound b.val).mp hb i (by omega)).trans (short i (by omega)).symm
    · change π = σ.symm
      apply Equiv.ext
      intro i
      apply (level_anti (anti_rows b.val)).injective
      rw [← Function.comp_apply (f := level m b.val.rowLen) (g := π), ← he, hl, eq]
      simp [v]

end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Sorting
