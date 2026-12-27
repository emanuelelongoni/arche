import Mathlib.SetTheory.Cardinal.Order
import Arche.Lessons.Astra.FreeNielsenSchreier1.Transversal
import Mathlib.Data.List.Shortlex
namespace Arche.Lessons.Astra.FreeNielsenSchreier2.Least
open FreeGroup
open Arche.Lessons.GroupProofs.FreeWords2.WalkInTree
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
open scoped Classical
variable {X : Type*}

private lemma lexLast {u v : List (X × Bool)} (y : X × Bool)
    (h : List.Lex WellOrderingRel u v) (len : u.length = v.length) :
    List.Lex WellOrderingRel (u ++ [y]) (v ++ [y]) := by
  induction h with
  | nil => simp at len
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using len))

private lemma key {u v : List (X × Bool)} (y : X × Bool)
    (h : List.Shortlex WellOrderingRel u v) :
    List.Shortlex WellOrderingRel (reduce (u ++ [y])) (v ++ [y]) := by
  have sub := (reduce.red (L := u ++ [y])).sublist
  rcases List.shortlex_def.mp h with hlt | ⟨he,hlex⟩
  · exact .of_length_lt (sub.length_le.trans_lt (by simpa using hlt))
  have eq : (u ++ [y]).length = (v ++ [y]).length := by simp [he]
  rcases lt_or_ge (reduce (u ++ [y])).length (u ++ [y]).length with lt | ge
  · exact .of_length_lt (lt.trans_eq eq)
  rw [sub.eq_of_length_le ge]
  exact .of_lex eq (lexLast y hlex he)

theorem shortest (H : Subgroup (FreeGroup X)) :
    ∃ r : Cosets H → FreeGroup X, IsSchreier H r ∧
      ∀ c g, coset H g = c → (r c).toWord.length ≤ g.toWord.length := by
  let W := InvImage.wf (@toWord X _) (List.Shortlex.wf (r := WellOrderingRel) WellOrderingRel.isWellOrder.wf)
  let fiber := fun c => {g | coset H g = c}
  have ne (c : Cosets H) : (fiber c).Nonempty := Quotient.exists_rep c
  let r := fun c => W.min (fiber c) (ne c)
  have mem (c : Cosets H) : coset H (r c) = c := W.min_mem (fiber c) (ne c)
  have least (c : Cosets H) (g : FreeGroup X) (e : coset H g = c) :
      ¬ List.Shortlex WellOrderingRel g.toWord (r c).toWord :=
    W.not_lt_min (fiber c) (x := g) e
  have step (c : Cosets H) (u : List (X × Bool)) (y : X × Bool)
      (hu : IsReduced (u ++ [y])) (hc : r c = mk (u ++ [y])) :
      r (coset H (mk u)) = mk u := by
    let d := coset H (mk u)
    apply toWord_injective
    apply Std.Trichotomous.trichotomous (r := List.Shortlex WellOrderingRel)
    · intro smaller
      rw [toWord_mk, (isReduced_concat.mp hu).1.reduce_eq] at smaller
      have same : coset H (r d * mk [y]) = c := by
        rw [← move_coset, mem, show d = coset H (mk u) from rfl, move_coset, mul_mk, ← hc, mem]
      apply least c _ same
      rw [hc, toWord_mk, hu.reduce_eq, ← mk_toWord (x := r d), mul_mk, toWord_mk]
      exact key y smaller
    · exact least d _ rfl
  refine ⟨r, ⟨mem, ?_⟩, fun c g e => le_of_not_gt fun h =>
    least c g e (.of_length_lt h)⟩
  intro c l s h e
  induction s using List.reverseRecOn generalizing c with
  | nil => exact ⟨c, by simpa using e⟩
  | append_singleton s y ih =>
    rw [← List.append_assoc] at h e
    exact ih _ (isReduced_concat.mp h).1 (step c _ y h e)

end Arche.Lessons.Astra.FreeNielsenSchreier2.Least
