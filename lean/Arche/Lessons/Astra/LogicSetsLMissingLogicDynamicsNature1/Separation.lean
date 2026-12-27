import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Levels
import Arche.Lessons.ModelsOfSetTheory.Reflection

namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Separation

open ZFSet FirstOrder Language Structure Order
open Arche.Lessons.ModelsOfSetTheory Reflection Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Levels

universe u

/-- Reflect a formula (including parameters) down to one sufficiently large level. -/
lemma reflect {n : ℕ} (φ : Code n) (α : Ordinal.{u}) (hne : Nonempty (Cls L.{u})) :
    ∃ β > α, ∀ (v : Fin n → L β) (x : L β),
      φ.Realize (Sum.elim v ![x]) ↔
      φ.Realize (Sum.elim (incl L β ∘ v) ![incl L β x]) := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  obtain ⟨β,_,hβ,_,hr⟩ := reflection_a L (fun _ _ h => mono h)
    (fun _ ho x => ⟨continuous ho x, fun ⟨_,h,m⟩ => mono h.le m⟩)
    hne (k:=1) (fun _ => ⟨n+1,φ.relabel e⟩) α
  refine ⟨β,hβ,fun v x => ?_⟩
  have h : (φ.relabel e).Realize (Sum.elim v ![x] ∘ e.symm) ↔
      (φ.relabel e).Realize (incl L β ∘ (Sum.elim v ![x] ∘ e.symm)) :=
    hr 0 _
  have eq : incl L β ∘ Sum.elim v ![x] = Sum.elim (incl L β ∘ v) ![incl L β x] := by
    funext i
    rcases i with i|i
    · rfl
    · fin_cases i; rfl
  simpa only [Formula.realize_relabel,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id,eq] using h

theorem separation (n : ℕ) (φ : Code n) : Cls L.{u} ⊨ Language.set.separation φ := by
  rw [set.realize_separation]
  intro v z
  let f : Fin n ⊕ Fin 1 → Cls L := Sum.elim v ![z]
  choose a ha using fun i => (f i).property
  obtain ⟨α,hα⟩ := Ordinal.bddAbove_of_small (s := Set.range a)
  obtain ⟨β,hβ,hr⟩ := reflect φ α ⟨z⟩
  have hb (i) : (f i).1 ∈ L β :=
    mono ((hα (Set.mem_range_self i)).trans hβ.le) (ha i)
  let p : Fin n → L β := fun i => ⟨(v i).1,hb (.inl i)⟩
  let q : L β := ⟨z.1,hb (.inr 0)⟩
  let Y := ZFSet.sep (fun x => x ∈ z.1) (Levels.eval (L β) φ p)
  have hy : Y ∈ L (β+1) := by
    rw [succ_L,mem_Def]
    obtain ⟨hs,hd⟩ := mem_Def.mp (eval_Def (L β) φ p)
    refine ⟨fun _ h => hs (mem_sep.mp h).1,?_⟩
    exact (hd.and (Dfb.mem (DfbF.proj 0) (DfbF.const (a := q) trivial))).congr
      (fun _ => mem_sep)
  refine ⟨⟨Y,β+1,hy⟩,fun x => ?_⟩
  change x.1 ∈ Y ↔ x.1 ∈ z.1 ∧ _
  rw [mem_sep,and_comm]
  refine and_congr_right fun hx => ?_
  let y : L β := ⟨x.1,transitive β _ q.property hx⟩
  have h : (fun _ : Fin 1 => y) = ![y] := by funext i; fin_cases i; rfl
  rw [eval_mem (L β) φ p y,h]
  exact hr p y


end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Separation
