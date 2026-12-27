import Arche.Lessons.GroupSeries.UnrefinableSeries

namespace Arche.Lessons.Astra.SeriesCompositionSeries1.Shared
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries
universe u
variable {G : Type u} [Group G]

def Refinable (G : Type u) [Group G] : Prop :=
  ∀ S : Series G, S.IsSubnormal → S.Strict → ∃ T : Series G, T.IsComposition ∧ T.Refines S

def Through (H : Subgroup G) : Prop :=
  ∃ T : Series G, T.IsComposition ∧ ∃ i, T.term i = H

def Claim (G : Type u) [Group G] : Prop :=
  Refinable G ∧ (∀ H : Subgroup G, H.IsSubnormal → Through H) ∧
    (∀ H : Subgroup G, H.Normal → Through H)

lemma complete (ref : Refinable G) : Claim G := by
  have sub (H : Subgroup G) (h : H.IsSubnormal) : Through H := by
    obtain ⟨n,f,hf,step,first,last⟩ := Subgroup.IsSubnormal.isSubnormal_iff.mp h
    let a := fun i => if i ≤ n then f (n-i) else ⊥
    let S := mkSeries (n+1) a (by simp [a,last]) (by simp [a]) (by
      intro i hi
      unfold a
      split_ifs with h1 h2 h3
      · exact hf (by omega)
      · omega
      · exact bot_le
      · exact le_rfl)
    have ss : S.IsSubnormal := by
      apply isSubnormal_iff.mpr
      intro i hi
      change i < n+1 at hi
      rw [tm_mkSeries hi,tm_mkSeries hi.le]
      by_cases hi' : i < n
      · unfold a
        rw [ite_eq_left (by omega),ite_eq_left (by omega)]
        have t := step (n-i.succ)
        rw [show n-i.succ+1 = n-i by omega] at t
        exact t
      · have : i = n := by omega
        subst i
        simp [a]
    have he : tm S n = H := by
      rw [tm_mkSeries (by omega)]
      simp [a,first]
    obtain ⟨T,tc,tr⟩ := ref (reduced S) (reduced_isSubnormal ss) (reduced_strict S)
    obtain ⟨j,_,_,_,e⟩ := tr
    let i : Fin ((reduced S).length+1) := ⟨jumps S n,Nat.lt_succ_of_le (jumps_le S n)⟩
    refine ⟨T,tc,j i,?_⟩
    rw [← e,← tm_val]
    exact (tm_reduced_jumps S n).trans he
  exact ⟨ref,sub,fun H hn => sub H hn.isSubnormal⟩

end Arche.Lessons.Astra.SeriesCompositionSeries1.Shared
