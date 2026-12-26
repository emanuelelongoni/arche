import Arche.Lessons.Astra.FreeSchreierIndexFormula1.Trees
import Arche.Lessons.GroupProofs.FreeGraphs1.EdgesOutsideTheTree
import Arche.Lessons.GroupProofs.FreeGraphs1.TreeTransversal
import Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index
open FreeGroup
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
universe u
variable {X : Type u} {H : Subgroup (FreeGroup X)} {r : Cosets H → FreeGroup X}

def inside (r : Cosets H → FreeGroup X) : Set (Cosets H × X) :=
  {p | r p.1 * of p.2 ∈ Set.range r}

theorem bijection (hr : IsSchreier H r) :
    Nonempty (inside r ≃ {c : Cosets H // c ≠ coset H 1}) := by
  classical
  let f (p : inside r) := if (r p.val.1).toWord.getLast? = some (p.val.2,false)
    then p.val.1 else coset H (r p.val.1 * of p.val.2)
  have desc (p : inside r) :
      ((r (f p)).toWord.getLast? = some (p.val.2,false) ∧ f p = p.val.1) ∨
      ((r (f p)).toWord.getLast? = some (p.val.2,true) ∧
        r (f p) = r p.val.1 * of p.val.2) := by
    unfold f
    split
    · exact Or.inl ⟨by assumption, rfl⟩
    · rename_i h
      rw [hr.rep_of_mem p.property]
      right
      refine ⟨?_,rfl⟩
      change (r p.val.1 * FreeGroup.mk [(p.val.2,true)]).toWord.getLast? = _
      rw [toWord_mul_mk_eq, Bool.not_true, ite_eq_right h]
      simp
  have ne (p) : f p ≠ coset H 1 := by
    intro he
    have d := desc p
    simp [he, hr.rep_one] at d
  let g (p : inside r) : {c : Cosets H // c ≠ coset H 1} := ⟨f p, ne p⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro p q eq
    have h : f p = f q := congrArg Subtype.val eq
    have d := desc p
    rw [h] at d
    rcases d with ⟨a,b⟩|⟨a,b⟩ <;> rcases desc q with ⟨c,d⟩|⟨c,d⟩ <;>
      rw [a] at c <;> simp at c
    · exact Subtype.ext (Prod.ext (b.symm.trans d) c)
    · rw [c,d] at b
      exact Subtype.ext (Prod.ext ((Function.LeftInverse.injective hr.mem)
        (mul_right_cancel b).symm) c)
  · rintro ⟨c,hc⟩
    obtain ⟨l,⟨x,b⟩,e⟩ := (List.eq_nil_or_concat (r c).toWord).resolve_left (by
      intro h
      exact hc ((hr.mem c).symm.trans (congrArg (coset H) (toWord_eq_nil_iff.mp h))))
    rw [List.concat_eq_append] at e
    have ht : r c = FreeGroup.mk (l ++ [(x,b)]) := by rw [← e,mk_toWord]
    obtain ⟨d,hd⟩ := hr.pre c l _ (e ▸ isReduced_toWord) ht
    rw [← mul_mk, ← hd] at ht
    cases b
    · have h : r c * of x = r d := by rw [ht]; exact inv_mul_cancel_right _ (of x)
      refine ⟨⟨(c,x),show r c * of x ∈ Set.range r from ⟨d,h.symm⟩⟩, Subtype.ext ?_⟩
      simp [g,f,e]
    · change r c = r d * of x at ht
      refine ⟨⟨(d,x),show r d * of x ∈ Set.range r from ⟨c,ht⟩⟩, Subtype.ext ?_⟩
      have h : (r d).toWord.getLast? ≠ some (x,false) := by
        intro h
        have h1 := toWord_mul_mk_eq x true (r d)
        rw [Bool.not_true, ite_eq_left h] at h1
        change (r d * of x).toWord = _ at h1
        rw [← ht,e] at h1
        have h2 : (r d).toWord = l := eq_of_mk isReduced_toWord
          ((show IsReduced (l ++ [(x,true)]) by rw [← e]; exact isReduced_toWord).infix
            ⟨[],[(x,true)],rfl⟩) (mk_toWord.trans hd)
        rw [h2] at h1
        have hi := congrArg List.length h1
        simp at hi
        omega
      simp [g,f,h,← ht,hr.mem]

theorem finite_cosets (H : Subgroup (FreeGroup X)) [H.FiniteIndex] : Finite (Cosets H) :=
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm

theorem size [H.FiniteIndex] [Finite (inside r)] (h : Nat.card (inside r) + 1 = H.index) :
    (Finite X → Finite (Pairs r) ∧ Nat.card (Pairs r) + H.index = H.index * Nat.card X + 1) ∧
    (Infinite X → Nonempty (Pairs r ≃ X)) := by
  classical
  let _ := finite_cosets H
  let _ : Nonempty (Cosets H) := ⟨coset H 1⟩
  have hc : Nat.card (Cosets H) = H.index := card_vertices H
  constructor
  · intro hx
    refine ⟨inferInstance, ?_⟩
    have e : Nat.card (inside r) + Nat.card (Pairs r) = Nat.card (Cosets H × X) := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (· ∈ inside r))
    rw [Nat.card_prod, hc] at e
    omega
  · intro hx
    apply Cardinal.eq.mp
    change Cardinal.mk ↥((inside r)ᶜ : Set (Cosets H × X)) = _
    rw [Cardinal.mk_compl_of_infinite _ ((Cardinal.mk_lt_aleph0 _).trans_le
      (Cardinal.aleph0_le_mk _)), Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mul_comm]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _)
      ((Cardinal.mk_lt_aleph0 _).le.trans (Cardinal.aleph0_le_mk _)) (Cardinal.mk_ne_zero _)

def Count (r : Cosets H → FreeGroup X) : Prop :=
  Finite (inside r) ∧ Nat.card (inside r) + 1 = H.index ∧
  ∃ b : FreeGroupBasis (Pairs r) H, ∀ p, (b p : FreeGroup X) = gen r p.val.1 p.val.2

theorem words [H.FiniteIndex] (hr : IsSchreier H r) : Count r := by
  classical
  let _ := finite_cosets H
  obtain ⟨e⟩ := bijection hr
  refine ⟨Finite.of_equiv _ e.symm, ?_, hr.exists_basis⟩
  let _ := Fintype.ofFinite (Cosets H)
  have hc : Nat.card (Cosets H) = H.index := card_vertices H
  have hp := H.index_pos
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card] at hc
  simp [Fintype.card_subtype_compl, hc]
  omega

open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.EdgesOutsideTheTree

theorem edges [H.FiniteIndex] (hr : IsSchreier H r) : Count r := by
  classical
  let _ := finite_cosets H
  let _ : Finite (cosetGraph H).V := finite_cosets H
  obtain ⟨h,he⟩ := Trees.from_rep_explicit hr
  have hf : Finite (inside r) := by
    let ends (e : inside r) := (e.val.1, coset H (r e.val.1 * of e.val.2))
    apply Finite.of_injective ends
    intro p q eq
    have e₁ := congrArg Prod.fst eq
    change p.val.1 = q.val.1 at e₁
    have e₂ := congrArg (fun x => r x.2) eq
    unfold ends at e₂
    dsimp only at e₂
    rw [hr.rep_of_mem p.property, hr.rep_of_mem q.property, e₁] at e₂
    exact Subtype.ext (Prod.ext e₁ (of_injective (mul_left_cancel e₂)))
  refine ⟨hf, h.card_add_one.trans (card_vertices H), ?_⟩
  have basis := (basis_from_spanning_tree (cosetGraph_folded H) h).2.2.2.1
  rw [loops_base] at basis
  obtain ⟨b,hb⟩ := basis
  refine ⟨b, fun p => ?_⟩
  refine (hb p).trans ?_
  refine (mk_edgeWord h p.val).trans ?_
  change FreeGroup.mk (treeLabel h p.val.1) * of p.val.2 *
    (FreeGroup.mk (treeLabel h (move H (of p.val.2) p.val.1)))⁻¹ = _
  exact congrArg₂ (· * ·) (congrArg (· * of p.val.2) (he p.val.1)) (congrArg Inv.inv (he (move H (of p.val.2) p.val.1)))

def RankFormula {G : Type*} [Group G] (X : Type u) (H : Subgroup G) : Prop :=
  ∃ α : Type u, Nonempty (FreeGroupBasis α H) ∧
    (Finite X → Finite α ∧ Nat.card α + H.index = H.index * Nat.card X + 1) ∧
    (Infinite X → Nonempty (α ≃ X))

theorem rank_of_count (H : Subgroup (FreeGroup X)) [H.FiniteIndex]
    (count : ∀ {r}, IsSchreier H r → Count r) : RankFormula X H := by
  obtain ⟨r, hr⟩ := Trees.exists_rep H
  obtain ⟨hf, h, b, _⟩ := count hr
  exact ⟨Pairs r, ⟨b⟩, size h⟩

theorem byWords (H : Subgroup (FreeGroup X)) [H.FiniteIndex] : RankFormula X H :=
  rank_of_count H words

theorem transfer {G : Type*} [Group G] (b : FreeGroupBasis X G)
    (K : Subgroup G) [K.FiniteIndex]
    (count : ∀ {H : Subgroup (FreeGroup X)} [H.FiniteIndex] {r}, IsSchreier H r → Count r) :
    RankFormula X K := by
  let L := K.map b.repr.toMonoidHom
  have hL : L.index = K.index := K.index_map_equiv b.repr
  let _ : L.FiniteIndex := ⟨by rw [hL]; exact K.index_ne_zero⟩
  obtain ⟨α,⟨a⟩,h,i⟩ := rank_of_count L count
  rw [hL] at h
  exact ⟨α, ⟨a.map (K.equivMapOfInjective b.repr.toMonoidHom b.repr.injective).symm⟩,h,i⟩

theorem generators {G : Type*} [Group G] (b : FreeGroupBasis X G)
    (K : Subgroup G) [K.FiniteIndex] :
    RankFormula X K ∧ ∀ {H : Subgroup (FreeGroup X)} [H.FiniteIndex] {r},
      IsSchreier H r → Count r :=
  ⟨transfer b K words, words⟩

theorem graph {G : Type*} [Group G] (b : FreeGroupBasis X G)
    (K : Subgroup G) [K.FiniteIndex] :
    RankFormula X K ∧ ∀ {H : Subgroup (FreeGroup X)} [H.FiniteIndex] {r},
      IsSchreier H r → Count r :=
  ⟨transfer b K edges, edges⟩

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index
