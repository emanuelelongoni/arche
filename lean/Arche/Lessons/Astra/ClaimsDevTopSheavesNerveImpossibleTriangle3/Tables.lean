import Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Rank
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Tables

open Module LinearMap SimpleGraph
noncomputable section

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- One coordinate per undirected edge. Read the reverse direction with a minus sign. -/
abbrev Edge := {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2}

abbrev Triangle := {t : V × V × V // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2}

variable (T : Finset (Triangle G))

def curl : (Edge G → ℤ) →ₗ[ℤ] (T → ℤ) where
  toFun d t :=
    let ⟨⟨⟨i,j,k⟩,ij,jk,a,b,c⟩,_⟩ := t
    d ⟨(i,j),ij,a⟩ + d ⟨(j,k),jk,b⟩ - d ⟨(i,k),ij.trans jk,c⟩
  map_add' := by
    intro d f; funext t; rcases t with ⟨⟨⟨i,j,k⟩,_⟩,_⟩; simp; ring
  map_smul' := by
    intro r d; funext t; rcases t with ⟨⟨⟨i,j,k⟩,_⟩,_⟩; simp; ring

def grad : (V → ℤ) →ₗ[ℤ] ker (curl G T) where
  toFun h := ⟨fun e => h e.val.2 - h e.val.1, by
    apply mem_ker.mpr
    funext t; rcases t with ⟨⟨⟨i,j,k⟩,_⟩,_⟩
    simp [curl]⟩
  map_add' := by intro h k; apply Subtype.ext; funext e; simp; ring
  map_smul' := by intro r h; apply Subtype.ext; funext e; simp; ring

theorem saturated (n : ℤ) (hn : n ≠ 0) (d : ker (curl G T))
    (hd : n • d ∈ range (grad G T)) : d ∈ range (grad G T) := by
  obtain ⟨h,hh⟩ := hd
  refine ⟨fun i => h i / n, Subtype.ext ?_⟩
  funext e
  have eq : h e.val.2 - h e.val.1 = n * d.val e :=
    congrFun (congrArg Subtype.val hh) e
  change h e.val.2 / n - h e.val.1 / n = d.val e
  rw [show h e.val.2 = h e.val.1 + n * d.val e by omega, Int.add_mul_ediv_left _ _ hn]
  omega

def pull : (G.ConnectedComponent → ℤ) →ₗ[ℤ] ker (grad G T) where
  toFun f := ⟨fun v => f (G.connectedComponentMk v), mem_ker.mpr (by
    apply Subtype.ext
    funext e
    change f _ - f _ = 0
    rw [ConnectedComponent.sound e.property.2.reachable, sub_self])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bij : Function.Bijective (pull G T) := by
  constructor
  · intro f g h
    funext c
    induction c using ConnectedComponent.ind with
    | _ v => exact congrFun (congrArg Subtype.val h) v
  · intro h
    have step {v w : V} (a : G.Adj v w) : h.val v = h.val w := by
      have hh := congrArg Subtype.val (mem_ker.mp h.property)
      rcases lt_or_gt_of_ne a.ne with l|l
      · exact (sub_eq_zero.mp (congrFun hh (⟨(v,w),l,a⟩ : Edge G) :
          h.val w - h.val v = 0)).symm
      · exact sub_eq_zero.mp (congrFun hh (⟨(w,v),l,a.symm⟩ : Edge G) :
          h.val v - h.val w = 0)
    have walk : ∀ v w, G.Walk v w → h.val v = h.val w := by
      intro v w p
      induction p with
      | nil => rfl
      | cons a _ ih => exact (step a).trans ih
    exact ⟨ConnectedComponent.lift h.val (fun v w p _ => walk v w p), Subtype.ext rfl⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem ranks :
    finrank ℤ (ker (curl G T)) - finrank ℤ (range (grad G T)) =
    Fintype.card (Edge G) - (Fintype.card V - Nat.card G.ConnectedComponent) -
      finrank ℤ (range (curl G T)) := by
  let := Fintype.ofFinite G.ConnectedComponent
  have k := (LinearEquiv.ofBijective _ (bij G T)).finrank_eq
  have a := Rank.rank_nullity (curl G T)
  have b := Rank.rank_nullity (grad G T)
  rw [finrank_pi] at k a b
  rw [Nat.card_eq_fintype_card]
  omega

end
end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Tables
