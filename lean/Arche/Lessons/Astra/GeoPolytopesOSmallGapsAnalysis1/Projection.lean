import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tree

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Projection
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared


open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tree

variable {S T U : Type*}

structure Map (G : Sheet S) (H : Sheet T) (f : S → T) : Prop where
  a : Semiconj f G.a.act H.a.act
  b : Semiconj f G.b.act H.b.act
  c : Semiconj f G.c.act H.c.act

theorem Map.onto [Nonempty S] {G : Sheet S} {H : Sheet T} {f : S → T}
    (m : Map G H f) : Surjective f := by
  have inv (s : Flip S) (t : Flip T) (h : Semiconj f s.act t.act) :
      Holds t (fun z => ∃ x, f x = z) := by
    apply holds
    rintro _ ⟨x, rfl⟩
    exact ⟨s x,h x⟩
  let x := Classical.arbitrary S
  exact fun y => (H.connected _ (inv _ _ m.a) (inv _ _ m.b) (inv _ _ m.c) (f x) y).mp ⟨x,rfl⟩

theorem Map.inverse {G : Sheet S} {H : Sheet T} {f : S ≃ T} (m : Map G H f) :
    Map H G f.symm := by
  have back (s : Flip S) (t : Flip T) (h : Semiconj f s.act t.act) :
      Semiconj f.symm t.act s.act := by
    intro x
    apply f.injective
    rw [f.apply_symm_apply, h _, f.apply_symm_apply]
  exact ⟨back _ _ m.a, back _ _ m.b, back _ _ m.c⟩

theorem Map.comp {G : Sheet S} {H : Sheet T} {K : Sheet U} {f : S → T} {g : T → U}
    (mg : Map H K g) (mf : Map G H f) : Map G K (g ∘ f) :=
  ⟨fun x => (congrArg g (mf.a x)).trans (mg.a _),
   fun x => (congrArg g (mf.b x)).trans (mg.b _),
   fun x => (congrArg g (mf.c x)).trans (mg.c _)⟩

/-- The projections are onto by connectedness. Equality of periods and
Euler's identity on the target will force them to be one-to-one. -/
structure Shape (G : Sheet S) (p q : ℕ) : Prop where
  corner : ∀ x, minimalPeriod (turn G.b G.c) x = q
  ridge : ∀ x, minimalPeriod (turn G.a G.c) x = 2
  side : ∀ x, minimalPeriod (turn G.a G.b) x = p

def Euler (G : Sheet S) : Prop :=
  Nat.card (Vtx G) + Nat.card (Side G) = Nat.card (E G) + 2

theorem scale [Finite S] [Finite T] [Nonempty S] (a b : Flip S) (c d : Flip T)
    {k : ℕ} (u : ∀ x, minimalPeriod (turn a b) x = k)
    (v : ∀ x, minimalPeriod (turn c d) x = k) :
    Nat.card S * Nat.card (Block c d) = Nat.card T * Nat.card (Block a b) := by
  have s := count_fibres (key_onto a b) (k := 2*k) (fun x => by rw [size,u])
  have t := count_fibres (key_onto c d) (k := 2*k) (fun x => by rw [size,v])
  rw [s,t]
  ring

theorem single [Finite S] [Finite T] [Nonempty S] {p q : ℕ} (G : Sheet S)
    (H : Sheet T) (s : Shape G p q) (t : Shape H p q) (h : Euler H)
    (f : S → T) (hf : Map G H f) : Bijective f := by
  rw [Nat.bijective_iff_surjective_and_card]
  refine ⟨hf.onto, le_antisymm ?_ (Nat.card_le_card_of_surjective f hf.onto)⟩
  have x := scale _ _ _ _ s.corner t.corner
  have y := scale _ _ _ _ s.ridge t.ridge
  have z := scale _ _ _ _ s.side t.side
  have a := congrArg (Nat.card S * ·) h
  have b := Nat.mul_le_mul_left (Nat.card T) (bound G)
  unfold Vtx E Side at b
  change Nat.card S * (Nat.card (Vtx H) + Nat.card (Side H)) =
    Nat.card S * (Nat.card (E H) + 2) at a
  unfold Vtx E Side at a
  simp only [Nat.mul_add, x, y, z] at a b
  omega
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Projection

