import Mathlib

namespace Arche.Lessons.Astra.ClaimsCharacters1.Powers

open Equiv MulAction
open scoped Classical

variable {k n : ℕ}

/-- A tuple is fixed precisely when each of its entries is fixed. -/
def fixedTuple (g : Perm (Fin n)) (k : ℕ) :
    fixedBy (Fin k → Fin n) g ≃ (Fin k → {i : Fin n // g i = i}) where
  toFun x i := ⟨x.1 i, congrFun (mem_fixedBy.mp x.property) i⟩
  invFun y := ⟨fun i => (y i).1, mem_fixedBy.mpr (funext fun i => (y i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A relabeling preserves equality patterns. Conversely, a bijection
between the occupied labels extends to a permutation of the deck. -/
lemma patterns : orbitRel (Perm (Fin n)) (Fin k → Fin n) =
    Setoid.ker (fun x : Fin k → Fin n => Setoid.ker x) := by
  ext x y
  rw [orbitRel_apply, mem_orbit_iff, Setoid.ker_def]
  constructor
  · rintro ⟨g,rfl⟩
    apply Setoid.ext
    intro i j
    exact g.injective.eq_iff
  · intro h
    have he : ∀ i j, x i = x j ↔ y i = y j := Setoid.ext_iff.mp h
    let q := Setoid.ker y
    let f : Quotient q → Fin n := fun a => y a.out
    let g : Quotient q → Fin n := fun a => x a.out
    have hf : Function.Injective f := by
      intro a b hab
      simpa using (Quotient.sound (s := q) (a := a.out) (b := b.out) hab)
    have hg : Function.Injective g := by
      intro a b hab
      exact hf ((he _ _).mp hab)
    obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair f g hf hg
    refine ⟨σ, funext fun i => ?_⟩
    have hi : f (Quotient.mk q i) = y i := Setoid.ker_apply_mk_out i
    have hj : g (Quotient.mk q i) = x i := (he _ _).mpr hi
    exact (congrArg σ hi.symm).trans ((hσ _).trans hj)

/-- Every partition occurs, since there are at least as many labels as classes. -/
lemma realized (h : k ≤ n) : Function.Surjective (fun x : Fin k → Fin n => Setoid.ker x) := by
  intro r
  have hc : Fintype.card (Quotient r) ≤ Fintype.card (Fin n) := by
    refine (Fintype.card_quotient_le r).trans ?_
    simpa using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨fun i => f (Quotient.mk r i), Setoid.ext fun _ _ => f.injective.eq_iff.trans Quotient.eq⟩

lemma orbits (h : k ≤ n) :
    Nat.card (Quotient (orbitRel (Perm (Fin n)) (Fin k → Fin n))) =
      Nat.card (Setoid.Partitions (Fin k)) := by
  rw [patterns]
  exact Nat.card_congr ((Setoid.quotientKerEquivOfSurjective _ (realized h)).trans
    (Setoid.Partition.orderIso _).toEquiv)

noncomputable def average (n k : ℕ) : ℚ :=
  (∑ g : Perm (Fin n), (Fintype.card {i : Fin n // g i = i} : ℚ) ^ k) / n.factorial

lemma power_average (h : k ≤ n) : average n k = Nat.card (Setoid.Partitions (Fin k)) := by
  have e := sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin n)) (Fin k → Fin n)
  have he := orbits h
  rw [Nat.card_eq_fintype_card] at he
  have hf (g : Perm (Fin n)) : Fintype.card (fixedBy (Fin k → Fin n) g) =
      Fintype.card {i : Fin n // g i = i} ^ k := by
    rw [Fintype.card_congr (fixedTuple g k), Fintype.card_fun, Fintype.card_fin]
  simp only [hf, he, Fintype.card_perm, Fintype.card_fin] at e
  unfold average
  apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero n)).2
  exact_mod_cast e

lemma two : Nat.card (Setoid.Partitions (Fin 2)) = 2 := by
  let f : Bool → Setoid (Fin 2) := fun b => if b then ⊤ else ⊥
  have hf : Function.Bijective f := by
    constructor
    · intro i j
      have hn : (⊥ : Setoid (Fin 2)) ≠ ⊤ := fun e => by
        have t : (⊥ : Setoid (Fin 2)) 0 1 := by rw [e]; trivial
        exact (by decide : (0 : Fin 2) ≠ 1) t
      cases i <;> cases j <;> simp [f, hn, hn.symm]
    · intro r
      by_cases h : r 0 1
      · refine ⟨true, Setoid.ext fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [f,h,r.symm h]
      · refine ⟨false, Setoid.ext fun i j => ?_⟩
        have hn : ¬r 1 0 := fun e => h (r.symm e)
        fin_cases i <;> fin_cases j <;> simp [f,h,hn]
  rw [← Nat.card_congr ((Equiv.ofBijective f hf).trans
    (Setoid.Partition.orderIso _).toEquiv)]
  simp

theorem certificate :
    (∀ n k : ℕ, 1 ≤ k → k ≤ n → average n k = Nat.card (Setoid.Partitions (Fin k))) ∧
    (∀ n : ℕ, 2 ≤ n → average n 2 = 2) := by
  refine ⟨fun _ _ _ h => power_average h, fun _ h => ?_⟩
  rw [power_average h, two]
  norm_num

end Arche.Lessons.Astra.ClaimsCharacters1.Powers
