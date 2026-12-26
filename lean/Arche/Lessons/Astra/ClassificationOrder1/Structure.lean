import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrder1.Structure

abbrev C (n : ℕ) := Multiplicative (ZMod n)

def two (d : Fin 2 → ℕ) : ((i : Fin 2) → C (d i)) ≃* C (d 0) × C (d 1) where
  toEquiv := piFinTwoEquiv (fun i => C (d i))
  map_mul' := fun _ _ => rfl

def three (d : Fin 3 → ℕ) : ((i : Fin 3) → C (d i)) ≃* C (d 0) × C (d 1) × C (d 2) :=
  let peel : ((i : Fin 3) → C (d i)) ≃* C (d 0) × ((i : Fin 2) → C (d i.succ)) :=
    { toEquiv := (Fin.consEquiv (fun i => C (d i))).symm
      map_mul' := fun _ _ => rfl }
  peel.trans (MulEquiv.prodCongr (MulEquiv.refl _) (two (fun i => d i.succ)))

-- Decomposing 8 into integers at least two leaves the partitions of 3.
lemma factors {k : ℕ} (d : Fin k → ℕ) (large : ∀ i, 1 < d i) (prod : ∏ i, d i = 8) :
    Nonempty (((i : Fin k) → C (d i)) ≃* C 8) ∨
    Nonempty (((i : Fin k) → C (d i)) ≃* C 4 × C 2) ∨
    Nonempty (((i : Fin k) → C (d i)) ≃* C 2 × C 2 × C 2) := by
  have bound : k ≤ 3 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ k = ∏ _i : Fin k, 2 := by simp
      _ ≤ ∏ i, d i := Finset.prod_le_prod fun i _ => large i
      _ = 2 ^ 3 := prod
  interval_cases k
  · simp at prod
  · left
    have e : d default = 8 := by simpa using prod
    have iso := MulEquiv.piUnique (fun i => C (d i))
    change _ ≃* C (d default) at iso
    rw [e] at iso
    exact ⟨iso⟩
  · right; left
    rw [Fin.prod_univ_two] at prod
    have h := large 0
    have h' := large 1
    have lim : d 0 ≤ 4 := by nlinarith
    have cases' : d 0 = 4 ∧ d 1 = 2 ∨ d 0 = 2 ∧ d 1 = 4 := by
      interval_cases d 0 <;> omega
    have iso := two d
    rcases cases' with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f] at iso; exact ⟨iso⟩
    rw [e,f] at iso
    exact ⟨iso.trans MulEquiv.prodComm⟩
  · right; right
    rw [Fin.prod_univ_three] at prod
    have h := large 0
    have h' := large 1
    have h'' := large 2
    have le : d 0 * d 1 ≤ 4 := by nlinarith
    have a : d 0 = 2 := by nlinarith
    have b : d 1 = 2 := by nlinarith
    rw [a,b] at prod
    have c : d 2 = 2 := by omega
    have iso := three d
    rw [a,b,c] at iso
    exact ⟨iso⟩

theorem abelian {G : Type*} [CommGroup G] (n : Nat.card G = 8) :
    Nonempty (G ≃* C 8) ∨ Nonempty (G ≃* C 4 × C 2) ∨ Nonempty (G ≃* C 2 × C 2 × C 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨ι,inst,d,large,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let f := Fintype.equivFin ι
  let r : ((i : ι) → C (d i)) ≃* ((j : Fin (Fintype.card ι)) → C (d (f.symm j))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => C (d i)) f
      map_mul' := fun _ _ => rfl }
  let iso := e.trans r
  rw [Nat.card_congr iso.toEquiv, Nat.card_pi] at n
  have hc (i : ι) : Nat.card (C (d i)) = d i := Nat.card_zmod _
  simp only [hc] at n
  rcases factors (fun j => d (f.symm j)) (fun j => large (f.symm j)) n with a|a|a
  · exact Or.inl (a.map iso.trans)
  · exact Or.inr (Or.inl (a.map iso.trans))
  exact Or.inr (Or.inr (a.map iso.trans))

end Arche.Lessons.Astra.ClassificationOrder1.Structure
