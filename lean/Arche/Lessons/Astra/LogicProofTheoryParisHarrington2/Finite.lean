import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Blocks

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Finite
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Blocks Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compare

/-- A finite collection of symbols and a bound for every named
index. Requiring all sentences with these data covers any given
finite collection of demands. -/
abbrev Fragment := Finset Demand × ℕ

structure Values where
  ρ : ℕ
  γ : ℕ
  μ : ℕ
  b : ℕ
  h : ℕ → ℕ

structure Meets (P q : Sym 4) (D : Fragment) (v : Values) : Prop where
  valid : Valid v.ρ v.γ v.μ
  yes : P.ev ![v.ρ,v.γ,v.μ,v.b] = 0
  minimal : ∀ y < v.b, P.ev ![v.ρ,v.γ,v.μ,y] ≠ 0
  extra : q.ev ![v.ρ,v.γ,v.μ,v.b] = 0
  start : 2 ≤ v.h 0
  params : v.ρ < v.h 0 ∧ v.γ < v.h 0 ∧ v.μ < v.h 0
  below : ∀ i ≤ D.2, v.h i < v.b
  inc : ∀ i j, i < j → j ≤ D.2 → v.h i < v.h j
  same : ∀ g ∈ D.1, ∀ i ≤ D.2, ∀ a b : Fin g.1 → ℕ, Later i a → Later i b →
    (∀ j, a j ≤ D.2) → (∀ j, b j ≤ D.2) → ∀ u < v.h i,
    (answer g u (v.h ∘ a) ↔ answer g u (v.h ∘ b))

lemma list_symbols (S : Finset Demand) :
    ∃ (p n : ℕ) (G : Fin p → Demand), 1 ≤ p ∧ 1 ≤ n ∧
      (∀ j, (G j).1 ≤ n) ∧ (∀ g ∈ S, ∃ j, G j = g) := by
  classical
  let T := insert (⟨0,.succ⟩ : Demand) S
  let e := Fintype.equivFinOfCardEq (α := ↥T) (show Fintype.card ↥T = T.card by simp)
  refine ⟨T.card,T.sup Sigma.fst + 1,fun j => (e.symm j).val,?_,by omega,?_,?_⟩
  · exact Finset.card_pos.mpr ⟨_,Finset.mem_insert_self _ _⟩
  · intro j
    exact (Finset.le_sup (f := Sigma.fst) (e.symm j).property).trans (Nat.le_succ _)
  intro g hg
  let t : ↥T := ⟨g,Finset.mem_insert_of_mem hg⟩
  exact ⟨e t,congrArg Subtype.val (e.symm_apply_apply t)⟩

/-- Choose all four parameters and the named part of the sequence
simultaneously. The extra 3n points are used only for the comparisons. -/
theorem finite (P q : Sym 4) (desc : Describes P) (often : Often q) (D : Fragment) :
    ∃ v, Meets P q D v := by
  obtain ⟨p,n,G,hp,hn,le,cover⟩ := list_symbols D.1
  let r := 2*n+2
  let c := 3^p+1
  let ℓ := D.2
  obtain ⟨m,⟨rm,hit⟩,far⟩ := (often r c (by unfold r; omega) (Nat.succ_pos _)).exists_gt
    (max (ℓ+5*n+1) (3^p) + 2*r)
  let s := m-2*r
  let b := R r c m
  have em : s+2*(2*n+2) = m := by unfold s r at *; omega
  have room : ℓ+1+3*n+2*n ≤ s := by unfold s r at *; omega
  have valid : Valid r c m := ⟨by unfold r; omega,Nat.succ_pos _,rm⟩
  obtain ⟨ok,first⟩ := least valid
  have size : Forces (2*n+2) (3^p+1) (s+2*(2*n+2)) b := by rw [em]; exact ok
  obtain ⟨h,reg⟩ := regressive (tests G le) (fun j => bound (G j) (le j)) room size
  rw [em] at reg
  have low := (reg.inside 0 (by omega)).1
  have r2 : 2 ≤ r := by unfold r; omega
  have cm : c ≤ m := by unfold c; omega
  refine ⟨⟨r,c,m,b,h⟩,valid,(desc r c m _ valid).mpr ok,?_,hit,?_,?_,?_,?_,?_⟩
  · exact fun y e v => first _ e ((desc r c m y valid).mp v)
  · exact r2.trans (rm.trans low.le)
  · exact ⟨rm.trans_lt low,cm.trans_lt low,low⟩
  · intro i hi
    exact (reg.inside i (by unfold ℓ; omega)).2
  · intro i j ij jl
    exact reg.inc ij (by unfold ℓ; omega)
  intro g hg i il a b la lb ba bb u hu
  obtain ⟨j,rfl⟩ := cover g hg
  exact (to_last reg j i il a la ba u hu).trans (to_last reg j i il b lb bb u hu).symm

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Finite
