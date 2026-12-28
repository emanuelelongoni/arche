import Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Orientation
import Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Split

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Tree
noncomputable section

open SimpleGraph Module
open scoped Classical
variable {V : Type*} (G T : SimpleGraph V) (R : Type*) [Field R]
  (o : G.edgeSet → G.Dart) (ho : ∀ e, (o e).edge = e.val)

def gradient : (V → R) →ₗ[R] (G.edgeSet → R) where
  toFun g e := g (o e).snd - g (o e).fst
  map_add' a b := by ext; simp; abel
  map_smul' c a := by ext; simp [mul_sub]

def onTree (e : G.edgeSet) := e.val ∈ T.edgeSet

include ho in
lemma constant (sub : T ≤ G) (ht : T.IsTree) (g : V → R)
    (hz : ∀ e, onTree G T e → gradient G R o g e = 0) : ∀ x y, g x = g y := by
  have adj (x y : V) (h : T.Adj x y) : g x = g y := by
    let e : G.edgeSet := ⟨s(x,y), sub h⟩
    have eq : g (o e).snd = g (o e).fst := sub_eq_zero.mp (hz e h)
    have he : s((o e).fst, (o e).snd) = s(x,y) := ho e
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b] at eq
      exact eq.symm
    rw [a,b] at eq
    exact eq
  intro x y
  obtain ⟨w⟩ := ht.connected x y
  induction w with
  | nil => rfl
  | cons h w ih => exact (adj _ _ h).trans ih

variable [Finite V]

lemma treeCard (sub : T ≤ G) (ht : T.IsTree) :
    Nat.card {e // onTree G T e} + 1 = Nat.card V := by
  let k : {e // onTree G T e} ≃ T.edgeSet :=
    { toFun := fun e => ⟨e.val.val, e.property⟩
      invFun := fun t => ⟨⟨t.val, edgeSet_mono sub t.property⟩, t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr k, Nat.card_coe_set_eq]
  exact ht.ncard_edgeSet_add_one

include ho in
lemma rank (sub : T ≤ G) (ht : T.IsTree) :
    finrank R (gradient G R o).range + 1 = Nat.card V := by
  let := Fintype.ofFinite V
  obtain ⟨x⟩ := ht.connected.nonempty
  let c : R →ₗ[R] (V → R) :=
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective c := fun _ _ h => congrFun h x
  have ker : (gradient G R o).ker = c.range := by
    ext g
    constructor
    · intro hg
      have z : gradient G R o g = 0 := hg
      exact ⟨g x, funext (constant G T R o ho sub ht g (fun e _ => congrFun z e) x)⟩
    rintro ⟨a,rfl⟩
    rw [LinearMap.mem_ker]
    ext e
    exact sub_self a
  have h := (gradient G R o).finrank_range_add_finrank_ker
  rw [ker, LinearMap.finrank_range_of_inj inj, finrank_self, finrank_pi] at h
  exact h.trans Nat.card_eq_fintype_card.symm

omit [Finite V] in
include ho in
lemma disjoint (sub : T ≤ G) (ht : T.IsTree) (f : G.edgeSet → R)
    (hz : ∀ e, onTree G T e → f e = 0) (hd : f ∈ (gradient G R o).range) : f = 0 := by
  obtain ⟨g,rfl⟩ := hd
  funext e
  exact sub_eq_zero.mpr (constant G T R o ho sub ht g hz _ _)

lemma dim (E : Type*) [Finite E] : finrank R (E → R) = Nat.card E := by
  let := Fintype.ofFinite E
  rw [finrank_pi, Nat.card_eq_fintype_card]

open Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Orientation

def vanishes (f : cochains G R) := ∀ d : G.Dart, d.edge ∈ T.edgeSet → f.val d = 0

omit [Finite V] in
include ho in
lemma vanish_iff (f : cochains G R) :
    vanishes G T R f ↔ ∀ e, onTree G T e → pick G R o ho f e = 0 := by
  constructor
  · intro h e he
    exact h (o e) (by rwa [ho])
  intro h d hd
  let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have eq : f.val (o e) = 0 := h e hd
  rcases (dart_edge_eq_iff _ _).mp (ho e).symm with a|a
  · exact (congrArg f.val a).trans eq
  rw [a, f.property, eq, neg_zero]

/- We write e + 1 - v in natural numbers so trees give zero. -/
set_option maxHeartbeats 600000 in
include ho in
theorem certificate (sub : T ≤ G) (ht : T.IsTree) :
    finrank R (cochains G R) = Nat.card G.edgeSet ∧
    finrank R (diff G R).range = Nat.card V - 1 ∧
    finrank R ((cochains G R) ⧸ (diff G R).range) = Nat.card G.edgeSet + 1 - Nat.card V ∧
    Nat.card {e // ¬ onTree G T e} = Nat.card G.edgeSet + 1 - Nat.card V ∧
    (∀ q : (cochains G R) ⧸ (diff G R).range, ∃! f : cochains G R,
      (diff G R).range.mkQ f = q ∧ vanishes G T R f) ∧
    ∃ L : ((cochains G R) ⧸ (diff G R).range) ≃ₗ[R] ({e // ¬ onTree G T e} → R),
      ∀ f : cochains G R, vanishes G T R f → ∀ e, L ((diff G R).range.mkQ f) e = f.val (o e) := by
  let A := pick G R o ho
  let D := (gradient G R o).range
  let B := (diff G R).range
  have hm : B.map A.toLinearMap = D := by
    unfold B D
    rw [← LinearMap.range_comp]
    rfl
  let Q := Submodule.Quotient.equiv B D A hm
  have eq (f : cochains G R) : Q (B.mkQ f) = D.mkQ (A f) := rfl
  have r : finrank R D + 1 = Nat.card V := rank G T R o ho sub ht
  have t := treeCard G T sub ht
  obtain ⟨rep,L,res⟩ := Split.split (onTree G T) D
    (disjoint G T R o ho sub ht) (by omega)
  have a : finrank R (cochains G R) = Nat.card G.edgeSet :=
    A.finrank_eq.trans (dim R _)
  have q : finrank R ((cochains G R) ⧸ B) = Nat.card G.edgeSet + 1 - Nat.card V := by
    rw [Q.finrank_eq]
    have w := D.finrank_quotient_add_finrank
    rw [dim] at w
    omega
  have b := B.finrank_quotient_add_finrank
  have n := (Q.trans L).finrank_eq.trans (dim R _)
  refine ⟨a, ?_, q, n.symm.trans q, ?_, Q.trans L, fun f hf =>
    res (A f) ((vanish_iff G T R o ho f).mp hf)⟩
  · change finrank R B = _
    have w := D.finrank_quotient_add_finrank
    rw [dim, ← Q.finrank_eq] at w
    omega
  intro u
  obtain ⟨g,⟨hg,hz⟩,uniq⟩ := rep (Q u)
  refine ⟨A.symm g, ⟨Q.injective ?_, (vanish_iff G T R o ho _).mpr ?_⟩, ?_⟩
  · rw [eq, A.apply_symm_apply, hg]
  · change ∀ e, onTree G T e → A (A.symm g) e = 0
    rwa [A.apply_symm_apply]
  rintro f ⟨hf,hv⟩
  apply A.injective
  rw [A.apply_symm_apply]
  exact uniq (A f) ⟨(eq f).symm.trans (congrArg Q hf), (vanish_iff G T R o ho _).mp hv⟩

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Tree
