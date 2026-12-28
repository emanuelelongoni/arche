import Mathlib.Tactic
import Mathlib.GroupTheory.GroupAction.ConjAct

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Classes

/-- Two central elements, then the exponents 1 to n−1 for each orbit. -/
abbrev Label := Bool ⊕ Fin (2-1) ⊕ Fin (3-1) ⊕ Fin (5-1)

/-- The poles are numbered separately in each orbit. A central element
has a single index. -/
def count : Label → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 30
  | .inr (.inr (.inl _)) => 20
  | .inr (.inr (.inr _)) => 12

abbrev Pole (l : Label) := Fin (count l)

def corner : Label := .inr (.inr (.inr 0))

private def first (l : Label) : Pole l := ⟨0, by
  rcases l with _ | _ | _ | _ <;> simp [count]⟩

variable {G : Type*} [Group G]

/-- At each pole, list the successive powers of its specified generator. -/
def matrix (z : G) (edge : Fin 30 → G) (face : Fin 20 → G) (vertex : Fin 12 → G) :
    (l : Label) → Pole l → G
  | .inl false, _ => 1
  | .inl true, _ => z
  | .inr (.inl i), p => edge p ^ (i.val + 1)
  | .inr (.inr (.inl i)), p => face p ^ (i.val + 1)
  | .inr (.inr (.inr i)), p => vertex p ^ (i.val + 1)

private theorem total : Nat.card (Σ l, Pole l) = 120 := by
  rw [Nat.card_sigma]
  simp only [Pole, Nat.card_fin]
  decide

/-- Use the pole classification (exhaustion by powers and conjugation
along each transitive orbit). Uniqueness follows here by counting matrices. -/
theorem certificate (hG : Nat.card G = 120) (z : G) (edge : Fin 30 → G)
    (face : Fin 20 → G) (vertex : Fin 12 → G)
    (cover : ∀ g : G, ∃ l p, matrix z edge face vertex l p = g)
    (orbit : ∀ l p g, IsConj (matrix z edge face vertex l p) g ↔
      ∃ q, matrix z edge face vertex l q = g)
    (v : Fin 12) (opp : Fin 12) (hinv : vertex opp = (vertex v)⁻¹) :
    Nat.card (ConjClasses G) = 9 ∧
    Nat.card ↥(ConjClasses.mk (vertex v)).carrier = 12 ∧
    IsConj (vertex v) (vertex v)⁻¹ := by
  let M := matrix z edge face vertex
  let f : (Σ l, Pole l) → G := fun a => M a.1 a.2
  have hf : Function.Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card f).2 ⟨?_, total.trans hG.symm⟩
    intro g
    obtain ⟨l, p, h⟩ := cover g
    exact ⟨⟨l, p⟩, h⟩
  let c : Label → ConjClasses G := fun l => ConjClasses.mk (M l (first l))
  have hc : Function.Bijective c := by
    constructor
    · intro l k h
      obtain ⟨q, hq⟩ := (orbit l (first l) _).1 (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      have e : (⟨l, q⟩ : Σ l, Pole l) = ⟨k, first k⟩ := hf.1 hq
      exact congrArg Sigma.fst e
    · intro b
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective b
      obtain ⟨l, p, rfl⟩ := cover g
      exact ⟨l, ConjClasses.mk_eq_mk_iff_isConj.mpr ((orbit l (first l) _).2 ⟨p, rfl⟩)⟩
  have hcorner (p : Fin 12) : M corner p = vertex p := by
    change vertex p ^ (0 + 1 : ℕ) = _
    rw [zero_add, pow_one]
  have hv : Function.Injective vertex := by
    intro a b h
    have e : (⟨corner, a⟩ : Σ l, Pole l) = ⟨corner, b⟩ :=
      hf.1 ((hcorner a).trans (h.trans (hcorner b).symm))
    exact eq_of_heq (Sigma.mk.inj e).2
  have hcls (g : G) : IsConj (vertex v) g ↔ g ∈ Set.range vertex := by
    rw [← hcorner v, orbit corner v g]
    exact exists_congr fun p => by rw [show matrix z edge face vertex corner p = _ from hcorner p]
  refine ⟨?_, ?_, (hcls _).2 ⟨opp, hinv⟩⟩
  · rw [← Nat.card_congr (Equiv.ofBijective c hc)]
    simp [Label, Nat.card_sum]
  · have eq : (ConjClasses.mk (vertex v)).carrier = Set.range vertex := by
      ext g
      rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj, hcls]
    rw [eq, Nat.card_range_of_injective hv, Nat.card_fin]

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Classes
