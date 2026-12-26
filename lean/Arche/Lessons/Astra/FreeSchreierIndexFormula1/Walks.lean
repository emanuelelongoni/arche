import Arche.Lessons.GroupProofs.FreeGraphs1.Shared

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Walks
open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u v w
variable {X : Type u} {Δ : XGraph.{u,v,w} X} {a b c : Δ.V} {l t : List (X × Bool)}

def Reads (Δ : XGraph.{u,v,w} X) (a : Δ.V) (l : List (X × Bool)) (b : Δ.V) :=
  ∃ s, Δ.IsWalk a s b ∧ Δ.label s = l

lemma step (hf : Δ.Folded) (p q : Δ.E × Bool)
    (h : (Δ.lab p.1,p.2) = (Δ.lab q.1,q.2)) :
    (Δ.from' p = Δ.from' q → p = q) ∧ (Δ.to' p = Δ.to' q → p = q) := by
  refine ⟨fun e => XGraph.step_unique hf e h,fun e => ?_⟩
  have eq := XGraph.step_unique hf (p := bar p) (q := bar q)
    (by rw [from_bar,from_bar,e]) (congrArg bar h)
  simpa only [bar_bar] using congrArg bar eq

lemma endpoint (hf : Δ.Folded) (h : Reads Δ a l b) (h' : Reads Δ a l c) : b = c := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,eq⟩ := h'
  exact end_unique hs (XGraph.walk_unique hf ht hs eq ▸ ht)

lemma reverse (h : Reads Δ a l b) : Reads Δ b (invRev l) a := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨_,XGraph.isWalk_invRev hs,label_invRev s⟩

lemma concat : Reads Δ a (l ++ t) b ↔ ∃ z, Reads Δ a l z ∧ Reads Δ z t b := by
  constructor
  · rintro ⟨s,hs,e⟩
    obtain ⟨s₁,s₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp e
    obtain ⟨z,h₁,h₂⟩ := XGraph.isWalk_append.mp hs
    exact ⟨z,⟨_,h₁,e₁⟩,⟨_,h₂,e₂⟩⟩
  · rintro ⟨z,⟨s₁,h₁,rfl⟩,⟨s₂,h₂,rfl⟩⟩
    exact ⟨_,XGraph.isWalk_append.mpr ⟨z,h₁,h₂⟩,XGraph.label_append _ _⟩

lemma cancel [DecidableEq X] (hf : Δ.Folded) (h : Reads Δ a l b) :
    (∀ t, Red.Step l t → Reads Δ a t b) ∧ Reads Δ a (reduce l) b := by
  obtain ⟨s,hs,rfl⟩ := h
  constructor
  · intro t h
    obtain ⟨s',_,hs',e⟩ := XGraph.step_lift hf hs h
    exact ⟨s',hs',e⟩
  · obtain ⟨s',_,hs',e⟩ := XGraph.red_lift hf hs reduce.red
    exact ⟨s',hs',e⟩

lemma transport (h : Reads Δ a l b) {g : FreeGroup X} (hg : g ∈ Δ.loops b) :
    mk l * g * (mk l)⁻¹ ∈ Δ.loops a := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := hg
  refine ⟨s ++ t ++ invRev s,XGraph.isWalk_append.mpr
    ⟨_,XGraph.isWalk_append.mpr ⟨_,hs,ht⟩,XGraph.isWalk_invRev hs⟩,?_⟩
  rw [XGraph.label_append,XGraph.label_append,label_invRev,← inv_mk,← mul_mk,← mul_mk]

lemma conjugate (h : Reads Δ a l b) (g : FreeGroup X) :
    g ∈ Δ.loops b ↔ mk l * g * (mk l)⁻¹ ∈ Δ.loops a := by
  refine ⟨transport h,fun hg => ?_⟩
  simpa only [← inv_mk,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    using transport (reverse h) hg

lemma action (hf : Δ.Folded) (hc : Complete Δ) (l : List (X × Bool)) :
    ∃ e : Equiv.Perm Δ.V, (∀ a, Reads Δ a l (e a)) ∧ (∀ b, Reads Δ b (invRev l) (e.symm b)) ∧
      ∀ t, mk t = mk l → ∀ a b, Reads Δ a t b ↔ b = e a := by
  classical
  choose f hf' using (show ∀ a, ∃ b, Reads Δ a l b from hc.exists_walk l)
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      exact endpoint hf (reverse (hf' a)) (e.symm ▸ reverse (hf' b))
    · intro b
      obtain ⟨a,s,hs,e⟩ := hc.exists_walk (invRev l) b
      have h := reverse (show Reads Δ b (invRev l) a from ⟨s,hs,e⟩)
      rw [invRev_invRev] at h
      exact ⟨a,endpoint hf (hf' a) h⟩
  let e := Equiv.ofBijective f bij
  refine ⟨e,hf',fun b => ?_,fun t eq a b => ?_⟩
  · have h : Reads Δ (e (e.symm b)) (invRev l) (e.symm b) := reverse (hf' _)
    rwa [Equiv.apply_symm_apply] at h
  · have end_eq {b : Δ.V} (h : Reads Δ a t b) : b = e a := by
      have et := (cancel hf h).2
      have el := (cancel hf (hf' a)).2
      have hred := congrArg FreeGroup.toWord eq
      rw [toWord_mk,toWord_mk] at hred
      rw [hred] at et
      exact endpoint hf et el
    refine ⟨end_eq,fun hb => ?_⟩
    obtain ⟨c,s,hs,ls⟩ := hc.exists_walk t a
    have h : Reads Δ a t c := ⟨s,hs,ls⟩
    exact ((end_eq h).trans hb.symm) ▸ h

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Walks
