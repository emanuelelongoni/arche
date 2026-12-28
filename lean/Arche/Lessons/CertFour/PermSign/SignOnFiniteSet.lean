import Arche.Lessons.CertFour.PermSign.SignFormulas
import Arche.Lessons.CertFour.PermSign.SymmetricGroup

set_option autoImplicit false

/-! `grp.permutations.sign-on-a-finite-set`: the sign of a permutation of any finite set, by
numbering the set. -/

namespace Arche.Lessons.CertFour.PermSign.SignOnFiniteSet

open Equiv Equiv.Perm Shared ParityReduces
open SymmetricGroup (Φ Φ_apply)

variable {X : Type*} [DecidableEq X] {N : ℕ}

/-- A renaming sends transpositions to transpositions. -/
lemma Φ_swap {Y : Type*} [DecidableEq Y] (β : X ≃ Y) {t : Perm X} (h : t.IsSwap) :
    (Φ β t).IsSwap := by
  obtain ⟨a, b, ne, rfl⟩ := h
  refine ⟨β a, β b, β.injective.ne ne, Equiv.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := β.surjective y
  rw [Φ_apply, β.injective.map_swap]

/-- A renaming carries a factorisation to one of the same length. -/
lemma Φ_factorisation {Y : Type*} [DecidableEq Y] (β : X ≃ Y) {l : List (Perm X)}
    (h : Transpositions l) : Transpositions (l.map (Φ β)) ∧
      (l.map (Φ β)).prod = Φ β l.prod ∧ (l.map (Φ β)).length = l.length := by
  refine ⟨fun t ht => ?_, (map_list_prod _ _).symm, List.length_map _⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact Φ_swap β (h s hs)

/-- Part 1: the parity of the number of factors, from part 2 of the parity theorem in `S_N`. -/
lemma part_two (β : X ≃ Fin N) (parity : PartTwo (Fin N)) : PartTwo X := by
  intro l l' h h' e
  obtain ⟨t, p, k⟩ := Φ_factorisation β h
  obtain ⟨t', p', k'⟩ := Φ_factorisation β h'
  rw [← k, ← k']
  exact parity _ _ t t' (by rw [p, p', e])

/-- Existence of a factorisation, brought back from `S_N`. -/
lemma exists_word (β : X ≃ Fin N) (π : Perm X) : ∃ l, Transpositions l ∧ l.prod = π := by
  obtain ⟨l, h, e⟩ := exists_factorisation (Φ β π)
  obtain ⟨t, p, -⟩ := Φ_factorisation β.symm h
  exact ⟨_, t, by rw [p, e]; exact (Φ β).symm_apply_apply π⟩

/-- Part 2: the sign can be read in `S_N` through any numbering. -/
lemma sgn_number (β : X ≃ Fin N) (parity : PartTwo (Fin N)) (π : Perm X) :
    sgn π = sgn (Φ β π) := by
  obtain ⟨l, h, rfl⟩ := exists_word β π
  obtain ⟨t, p, k⟩ := Φ_factorisation β h
  rw [← p, sgn_prod parity t, sgn_prod (part_two β parity) h, k]

omit [DecidableEq X] in
/-- `Φ(π)^j (β x) = β (π^j x)`, so `β` carries cycles to cycles. -/
lemma same_iff (β : X ≃ Fin N) (π : Perm X) (x y : X) :
    π.SameCycle x y ↔ (Φ β π).SameCycle (β x) (β y) := by
  refine exists_congr fun j => ?_
  rw [← map_zpow, Φ_apply, β.injective.eq_iff]

/-- The cycles of `π` correspond to those of `Φ(π)`. -/
def cycEquiv (β : X ≃ Fin N) (π : Perm X) : Cyc π ≃ Cyc (Φ β π) :=
  Quotient.congr β (same_iff β π)

omit [DecidableEq X] in
/-- The correspondence keeps the lengths. -/
lemma len_cycEquiv (β : X ≃ Fin N) (π : Perm X) (o : Cyc π) : len (cycEquiv β π o) = len o := by
  refine (Nat.card_congr (β.subtypeEquiv fun x => ?_)).symm
  exact (cycEquiv β π).injective.eq_iff.symm

/-- Source: grp.permutations.sign-on-a-finite-set.proof-transport-by-a-numbering. -/
theorem byNumbering (X : Type*) [Fintype X] [DecidableEq X] :
    (∀ l l' : List (Perm X), Transpositions l → Transpositions l' → l.prod = l'.prod →
      l.length ≡ l'.length [MOD 2]) ∧
    (∀ l : List (Perm X), Transpositions l → sgn l.prod = (-1) ^ l.length) ∧
    (∀ π : Perm X, ∃ l, Transpositions l ∧ l.prod = π) ∧
    (∀ (N : ℕ) (β : X ≃ Fin N) (π : Perm X), sgn π = sgn ((β.symm.trans π).trans β)) ∧
    (∃ ε : Perm X →* ℤˣ, (∀ π, ε π = sgn π) ∧ ∀ t : Perm X, t.IsSwap → ε t = -1) ∧
    (∀ π : Perm X, sgn π = (-1) ^ (Fintype.card X - cycles π) ∧
      (OddPerm π ↔ Odd (Nat.card {o : Cyc π // Even (len o)}))) := by
  classical
  let β : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have parity : ∀ N : ℕ, PartTwo (Fin N) := fun _ => part_two_known
  have two : PartTwo X := part_two β (parity _)
  have number : ∀ π : Perm X, sgn π = sgn (Φ β π) := sgn_number β (parity _)
  refine ⟨two, fun l h => sgn_prod two h, exists_word β,
    fun N β π => sgn_number β (parity N) π, ?_, fun π => ?_⟩
  · -- a composite of two homomorphisms
    refine ⟨(sgnHom (parity _)).comp (Φ β).toMonoidHom, fun π => (number π).symm, fun t h => ?_⟩
    exact (number t).symm.trans (sgn_swap two h)
  · have : Fintype (Cyc (Φ β π)) := Fintype.ofFinite _
    obtain ⟨-, -, count, -, lengths, -, -⟩ := SignFormulas.threeFormulas _ (Φ β π)
    constructor
    · rw [number, count, cycles, cycles, Nat.card_congr (cycEquiv β π)]
    · have odd : OddPerm π ↔ OddPerm (Φ β π) := by
        constructor
        · rintro ⟨l, h, rfl, o⟩
          obtain ⟨t, p, k⟩ := Φ_factorisation β h
          exact ⟨_, t, p, k ▸ o⟩
        · rintro ⟨l, h, e, o⟩
          obtain ⟨t, p, k⟩ := Φ_factorisation β.symm h
          exact ⟨_, t, by rw [p, e]; exact (Φ β).symm_apply_apply π, k ▸ o⟩
      rw [odd, lengths, Nat.card_congr ((cycEquiv β π).subtypeEquiv fun o => ?_)]
      rw [len_cycEquiv]

end Arche.Lessons.CertFour.PermSign.SignOnFiniteSet
