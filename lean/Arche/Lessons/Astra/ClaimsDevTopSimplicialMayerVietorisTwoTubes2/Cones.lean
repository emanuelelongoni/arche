import Arche.Lessons.Simplicial.Components
import Arche.Lessons.Simplicial.Cone
import Arche.Lessons.Simplicial.MayerVietoris

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Cones
open Arche.Lessons.Simplicial
open Chains Cone Components MayerVietoris
open Module Function

variable {V : Type} [Finite V] [LinearOrder V] {A D : Chains.Complex V} {a b : V}

private theorem mono {W X Y : Type} [AddCommGroup W] [Module ℤ W]
    [AddCommGroup X] [Module ℤ X] [AddCommGroup Y] [Module ℤ Y]
    [Subsingleton W] {f : W →ₗ[ℤ] X} {g : X →ₗ[ℤ] Y} (e : Exact f g) :
    Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (e x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

theorem two_caps (ha : Apex A a) (hb : Apex D b)
    (ring : Nonempty (H ℤ (meet A D) false 2 ≃ₗ[ℤ] ℤ)) :
    (∃ δ : H ℤ (union A D) false 3 →ₗ[ℤ] H ℤ (meet A D) false 2,
      Exact (sumMap ℤ A D false 3) δ ∧ Exact δ (leftMap ℤ A D false 2)) ∧
    ∀ δ : H ℤ (union A D) false 3 →ₗ[ℤ] H ℤ (meet A D) false 2,
      Exact (sumMap ℤ A D false 3) δ → Exact δ (leftMap ℤ A D false 2) →
      Bijective δ ∧ δ ≠ 0 ∧ Nonempty (H ℤ (union A D) false 3 ≃ₗ[ℤ] ℤ) := by
  constructor
  · obtain ⟨δ,_,e,g⟩ := longExact ℤ A D false 2
    exact ⟨δ,e,g⟩
  intro δ e g
  have := (contraction ℤ ha 1).2
  have := (contraction ℤ hb 1).2
  have := (contraction ℤ ha 0).2
  have := (contraction ℤ hb 0).2
  have bij : Bijective δ := ⟨mono e,fun y => (g y).mp (Subsingleton.elim _ _)⟩
  obtain ⟨i⟩ := ring
  refine ⟨bij,?_,⟨(LinearEquiv.ofBijective δ bij).trans i⟩⟩
  obtain ⟨x,hx⟩ := bij.2 (i.symm 1)
  intro hz
  have eq := congrArg i hx
  simp [hz] at eq

private theorem connected (ha : Apex A a) (hb : Apex D b)
    (v : Vertex (meet A D)) : Nat.card (Parts (edge (union A D))) = 1 := by
  let w : Vertex (union A D) := ⟨v.val, Or.inl v.property.1⟩
  let p := part (edge (union A D))
  have side {K : Chains.Complex V} {c : V} (hc : Apex K c)
      (sub : K.faces ⊆ (union A D).faces) (hw : {w.val} ∈ K.faces)
      (x : Vertex (union A D)) (hx : {x.val} ∈ K.faces) : p x = p w := by
    let u : Vertex (union A D) := ⟨c,sub (hc _ K.empty)⟩
    have toU (y : Vertex (union A D)) (hy : {y.val} ∈ K.faces) : p u = p y := by
      by_cases eq : u = y
      · rw [eq]
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨eq,sub (hc _ hy)⟩)
    exact (toU x hx).symm.trans (toU w hw)
  have unique : ∀ z : Parts (edge (union A D)), z = p w := by
    intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      rcases x.property with hx|hx
      · exact side ha (au A D) v.property.1 x hx
      · exact side hb (du A D) v.property.2 x hx
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (unique x).trans (unique y).symm⟩,⟨p w⟩⟩

theorem glue_two_discs (ha : Apex A a) (hb : Apex D b) {r : ℕ}
    (hr : Nonempty (H ℤ (union A D) false 2 ≃ₗ[ℤ] (Fin r → ℤ)))
    (k : ℕ) (hk : Nat.card (Parts (edge (meet A D))) = k) (pos : 0 < k) :
    r = k - 1 ∧ (k = 1 → r = 0) ∧ (k = 2 → r = 1) ∧ (k = 3 → r = 2) := by
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (Parts (edge (meet A D))) by omega)).1
  obtain ⟨δ,e,g,h⟩ := longExact ℤ A D false 1
  have := (contraction ℤ ha 0).2
  have := (contraction ℤ hb 0).2
  have inj := mono g
  have := Module.Finite.of_basis (homologyBasis ℤ A)
  have := Module.Finite.of_basis (homologyBasis ℤ D)
  have := Module.Free.of_basis (homologyBasis ℤ A)
  have := Module.Free.of_basis (homologyBasis ℤ D)
  have := Module.Finite.of_basis (homologyBasis ℤ (meet A D))
  have t := (sumMap ℤ A D false 1).finrank_range_add_finrank_ker
  rw [e.linearMap_ker_eq, LinearMap.range_eq_top.mpr (endpoint ℤ A D false 1 (.inr ⟨rfl,rfl⟩)),
    finrank_top, (Components.certificate ℤ (union A D)).2 inferInstance, connected ha hb v.out,
    finrank_prod, ← (ordinary ℤ ha).finrank_eq, ← (ordinary ℤ hb).finrank_eq, finrank_self] at t
  have u := (leftMap ℤ A D false 1).finrank_range_add_finrank_ker
  obtain ⟨i⟩ := hr
  rw [h.linearMap_ker_eq, LinearMap.finrank_range_of_inj inj, i.finrank_eq, finrank_pi,
    Fintype.card_fin, (Components.certificate ℤ (meet A D)).2 inferInstance, hk] at u
  omega

end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Cones
