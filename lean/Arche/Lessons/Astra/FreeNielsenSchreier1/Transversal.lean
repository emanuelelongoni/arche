import Arche.Lessons.Astra.FreeNielsenSchreier1.Action
import Arche.Lessons.Astra.FreeNielsenSchreier1.Orbits
import Arche.Lessons.Astra.FreeNielsenSchreier1.Walks

namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Transversal

open FreeGroup SimpleGraph
open Arche.Lessons.Astra.FreeNielsenSchreier1.Action
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
open Arche.Lessons.GroupProofs.FreeWords2.WalkInTree
open scoped Classical

variable {X : Type*} {H : Subgroup (FreeGroup X)} {r : Cosets H → FreeGroup X}
  {D : Set (FreeGroup X)}

def Prefixes (D : Set (FreeGroup X)) :=
  ∀ g ∈ D, ∀ x : FreeGroup X, x.toWord <+: g.toWord → x ∈ D

-- Follow the prefix path backwards, deleting one letter per edge.
lemma road_aux (w : List (X × Bool)) (h : IsReduced w) :
    ∃ p : (tree X).Walk (mk w) 1, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x.toWord <+: w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨.nil, by simp, fun x => ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, List.prefix_nil]
    exact ⟨fun e => e.symm ▸ toWord_one, fun e => by rw [← mk_toWord (x := x), e]⟩
  | append_singleton w y ih =>
    obtain ⟨p,hp,hs⟩ := ih (isReduced_concat.mp h).1
    have e : (tree X).Adj (mk (w ++ [y])) (mk w) :=
      (Action.adj.mpr ⟨y,mul_mk⟩).symm
    refine ⟨.cons e p, ?_, fun x => ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons, hs, toWord_mk, h.reduce_eq]
      refine ⟨fun hc => ?_,hp.support_nodup⟩
      simpa using hc.length_le
    · rw [Walk.support_cons, List.mem_cons, hs, List.prefix_concat_iff]
      apply or_congr_left
      exact ⟨fun he => by rw [he,toWord_mk,h.reduce_eq],
        fun he => by simpa only [mk_toWord] using congrArg mk he⟩

lemma road (g : FreeGroup X) :
    ∃ p : (tree X).Walk g 1, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x.toWord <+: g.toWord := by
  have h := road_aux g.toWord isReduced_toWord
  rw [mk_toWord] at h
  exact h

lemma connected_iff (h1 : 1 ∈ D) : Prefixes D ↔ ((tree X).induce D).Connected := by
  constructor
  · intro h
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨1,h1⟩, ?_⟩
    rintro ⟨g,hg⟩
    obtain ⟨p,_,hs⟩ := road g
    exact Reachable.symm ⟨p.induce D (fun x hx => h g hg x ((hs x).mp hx))⟩
  · intro hc g hg x hx
    obtain ⟨p,hp,hs⟩ := road g
    exact Walks.convex Action.isTree hc hg h1 p ((Walks.path Action.isTree).mpr hp)
      x ((hs x).mpr hx)

theorem tile (h : IsSchreier H r) : ((tree X).induce (Set.range r)).Connected ∧
    ∀ v : FreeGroup X, ∃! d : FreeGroup X, d ∈ Set.range r ∧ v ∈ MulAction.orbit H d := by
  constructor
  · apply (connected_iff (D := Set.range r) ⟨_,h.rep_one⟩).mp
    rintro _ ⟨c,rfl⟩ x ⟨l,hl⟩
    have e : r c = mk (x.toWord ++ l) := by rw [hl,mk_toWord]
    simpa only [mk_toWord] using h.pre c x.toWord l (by rw [hl]; exact isReduced_toWord) e
  · intro v
    refine ⟨r (coset H v), ⟨⟨_,rfl⟩,(Action.orbit H _ _).mpr (h.mem _)⟩, ?_⟩
    rintro d ⟨hd,hv⟩
    rw [← (Action.orbit H d v).mp hv, h.rep_of_mem hd]

lemma equivalence (H : Subgroup (FreeGroup X)) (D : Set (FreeGroup X)) :
    (∃ r : Cosets H → FreeGroup X, IsSchreier H r ∧ Set.range r = D) ↔
      1 ∈ D ∧ ((tree X).induce D).Connected ∧
        ∀ v : FreeGroup X, ∃! d : FreeGroup X, d ∈ D ∧ v ∈ MulAction.orbit H d := by
  constructor
  · rintro ⟨r,h,rfl⟩
    exact ⟨⟨_,h.rep_one⟩,tile h⟩
  · rintro ⟨h1,hc,horb⟩
    have one (c : Cosets H) : ∃! d, d ∈ D ∧ coset H d = c := by
      obtain ⟨g,rfl⟩ := Quotient.exists_rep c
      simpa only [Action.orbit,coset] using horb g
    choose r hr using fun c => (one c).exists
    have ran : Set.range r = D := by
      ext g
      constructor
      · rintro ⟨c,rfl⟩
        exact (hr c).1
      · exact fun hg => ⟨coset H g,(one _).unique (hr _) ⟨hg,rfl⟩⟩
    refine ⟨r,⟨fun c => (hr c).2, ?_⟩,ran⟩
    intro c l l' h e
    rw [ran]
    apply (connected_iff h1).mpr hc (r c) (hr c).1
    have hl := (isReduced_append.mp h).1
    rw [e,toWord_mk,hl.reduce_eq,toWord_mk,h.reduce_eq]
    exact ⟨l',rfl⟩

theorem certificate (H : Subgroup (FreeGroup X)) :
    (∀ D : Set (FreeGroup X), 1 ∈ D → (Prefixes D ↔ ((tree X).induce D).Connected)) ∧
    (∀ D : Set (FreeGroup X),
      (∃ r : Cosets H → FreeGroup X, IsSchreier H r ∧ Set.range r = D) ↔
        1 ∈ D ∧ ((tree X).induce D).Connected ∧
          ∀ v : FreeGroup X, ∃! d : FreeGroup X, d ∈ D ∧ v ∈ MulAction.orbit H d) ∧
    ∃ r : Cosets H → FreeGroup X, IsSchreier H r := by
  refine ⟨fun _ => connected_iff, equivalence H, ?_⟩
  obtain ⟨D,hD⟩ := Orbits.orbit_subtree Action.isTree H Action.act 1
  obtain ⟨r,h,_⟩ := (equivalence H D).mpr hD
  exact ⟨r,h⟩

end Arche.Lessons.Astra.FreeNielsenSchreier1.Transversal
