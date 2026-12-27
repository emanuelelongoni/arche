import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesSixAlikeLadenburgsPrism2.Counts

set_option maxHeartbeats 250000
set_option maxRecDepth 8000

abbrev V := Fin 6
-- Number the corners as in chem.shapes.six-alike. For the octahedron
-- i and i+3 are the two ends of one coordinate axis.
def move (k : V) (b : Bool) (i : V) : V := if b then k - i else k + i

-- The three axes may be permuted and their signs chosen independently.
-- Modulo three, translations and reversals give all six axis permutations.
def signedMove (k : Fin 3) (b : Bool) (e : Fin 8) (i : V) : V :=
  let j := move ⟨k.val, by omega⟩ b i
  if e.val.testBit (j.val % 3) then j + 3 else j

def hexagon (f : V → V) := ∃ k b, f = move k b
def prism (f : V → V) := ∃ k b, f = move k b
def octahedron (f : V → V) := ∃ k b e, f = signedMove k b e

-- Orbit representatives are four-site subsets, specified by their two
-- omissions. Each four-site subset is in exactly one representative's orbit.
def ExactCount (G : (V → V) → Prop) (n : ℕ) : Prop :=
  ∃ reps : Fin n → Finset V, (∀ j, (reps j).card = 4) ∧
    ∀ S : Finset V, S.card = 4 → ∃! j : Fin n, ∃ f, G f ∧ (reps j).image f = S

def pairHit (f : V → V) (a x y : V) : Prop :=
  (f 0 = x ∧ f a = y) ∨ (f 0 = y ∧ f a = x)

instance (f : V → V) (a x y : V) : Decidable (pairHit f a x y) := by
  unfold pairHit
  infer_instance

theorem by_pairs {G : (V → V) → Prop} {n : ℕ} (a : Fin n → V)
    (hg : ∀ f, G f → Function.Injective f)
    (ha : ∀ j, a j ≠ 0)
    (h : ∀ x y : V, x < y → ∃! j, ∃ f, G f ∧ pairHit f (a j) x y) :
    ExactCount G n := by
  refine ⟨fun j => ({0, a j} : Finset V)ᶜ, ?_, ?_⟩
  · intro j
    simp [Finset.card_compl, Ne.symm (ha j), V]
  intro S hs
  have hc : Sᶜ.card = 2 := by simp [Finset.card_compl, hs, V]
  obtain ⟨x,y,hxy,he⟩ : ∃ x y : V, x < y ∧ Sᶜ = {x,y} := by
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hc
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x,y,hlt,he⟩
    · exact ⟨y,x,hlt,he.trans (Finset.pair_comm _ _)⟩
  have aux : ∀ u v : V, ({u,v} : Finset V) = {x,y} ↔
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u v
    rw [Finset.ext_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hu := (h u).mp (Or.inl rfl)
      have hv := (h v).mp (Or.inr rfl)
      have hx := (h x).mpr (Or.inl rfl)
      have hy := (h y).mpr (Or.inr rfl)
      grind
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [or_comm]
  have transfer (T : Finset V) (f : V → V) :
      (G f ∧ T.image f = S) ↔ (G f ∧ Tᶜ.image f = Sᶜ) := by
    by_cases hf : G f
    · have hi := hg f hf
      have hc' : Tᶜ.image f = (T.image f)ᶜ := by
        ext z
        obtain ⟨w,rfl⟩ := (Finite.surjective_of_injective hi) z
        simp [Finset.mem_image, hi.eq_iff]
      rw [hc', compl_inj_iff]
    · simp [hf]
  simp only [transfer, compl_compl, Finset.image_insert, Finset.image_singleton, he, aux]
  exact h x y hxy


theorem ringCount : ExactCount hexagon 3 := by
  apply by_pairs ![1,2,3]
  · rintro _ ⟨k,b,rfl⟩
    revert k b
    unfold Function.Injective
    decide +kernel
  · decide
  have eq : ∀ a x y, (∃ f, hexagon f ∧ pairHit f a x y) ↔ ∃ k b, pairHit (move k b) a x y := by
    intro a x y
    constructor
    · rintro ⟨_, ⟨k,b,rfl⟩, h⟩
      exact ⟨k,b,h⟩
    · rintro ⟨k,b,h⟩
      exact ⟨_, ⟨k,b,rfl⟩, h⟩
  simp only [eq, ExistsUnique]
  decide +kernel

theorem octCount : ExactCount octahedron 2 := by
  apply by_pairs ![1,3]
  · rintro _ ⟨k,b,e,rfl⟩
    revert k b e
    unfold Function.Injective
    decide +kernel
  · decide
  have eq : ∀ a x y, (∃ f, octahedron f ∧ pairHit f a x y) ↔
      ∃ k b e, pairHit (signedMove k b e) a x y := by
    intro a x y
    constructor
    · rintro ⟨_, ⟨k,b,e,rfl⟩, h⟩
      exact ⟨k,b,e,h⟩
    · rintro ⟨k,b,e,h⟩
      exact ⟨_, ⟨k,b,e,rfl⟩, h⟩
  simp only [eq, ExistsUnique]
  decide +kernel

theorem counts : ExactCount hexagon 3 ∧ ExactCount prism 3 ∧ ExactCount octahedron 2 :=
  ⟨ringCount, ringCount, octCount⟩

end Arche.Lessons.Astra.ClaimsDevChemShapesSixAlikeLadenburgsPrism2.Counts
