import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

open Polynomial
namespace Arche.CubicCount
noncomputable section
variable (F : Type*) [Field F]
abbrev Ir (n : ℕ) := {p : MonicDegreeEq F n // Irreducible p.val}
abbrev Red (n : ℕ) := {p : MonicDegreeEq F n // ¬ Irreducible p.val}

def coefficients (n : ℕ) : (Fin n → F) ≃ MonicDegreeEq F n :=
  Equiv.trans (show (Fin n → F) ≃ (MvPolynomial (Fin n) F →ₐ[F] F) from
    { toFun := MvPolynomial.aeval
      invFun := fun f i => f (MvPolynomial.X i)
      left_inv := by intro a; funext i; simp
      right_inv := by intro f; ext i; simp }) (MvPolynomial.mapEquivMonic F F n)

instance [Finite F] (n : ℕ) : Finite (MonicDegreeEq F n) :=
  Finite.of_equiv _ (coefficients F n)

theorem total [Finite F] (n : ℕ) :
    Nat.card (Ir F n) + Nat.card (Red F n) = Nat.card F ^ n := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun p : MonicDegreeEq F n => Irreducible p.val)),
    ← Nat.card_congr (coefficients F n), Nat.card_fun, Nat.card_fin]

variable {F} {n : ℕ}

private theorem classify (p : Red F n) (lo : 2 ≤ n) (hi : n ≤ 3) :
    p.val.val.roots.card = n ∨
      (n = 3 ∧ ∃ a : F, ∃ q : Ir F 2, p.val.val = (X - C a) * q.val.val) := by
  have hp := p.val.monic
  have hd := p.val.natDegree
  have hr : p.val.val.roots ≠ 0 :=
    mt (hp.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr p.property
  obtain ⟨q, hq, deg, hzero⟩ := p.val.val.exists_prod_multiset_X_sub_C_mul
  have hm := Monic.of_mul_monic_left (monic_multisetProd_X_sub_C p.val.val.roots) (hq.symm ▸ hp)
  have pos := Multiset.card_pos.mpr hr
  by_cases h : q.natDegree = 0
  · left; omega
  have h1 : q.natDegree ≠ 1 := by
    intro he
    rw [hm.eq_X_add_C he, roots_X_add_C] at hzero
    simp at hzero
  have h2 : q.natDegree = 2 := by omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show p.val.val.roots.card = 1 by omega)
  refine Or.inr ⟨by omega, a, ⟨MonicDegreeEq.mk q hm h2,
    (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr hzero⟩, ?_⟩
  rw [ha] at hq
  simpa using hq.symm

def splitPart (lo : 2 ≤ n) (hi : n ≤ 3) (s : Sym F n) : Red F n := by
  let f := ((s : Multiset F).map fun a => X - C a).prod
  have hm : f.Monic := monic_multisetProd_X_sub_C _
  have hd : f.natDegree = n := (natDegree_multiset_prod_X_sub_C_eq_card _).trans Sym.card_coe
  refine ⟨MonicDegreeEq.mk f hm hd, ?_⟩
  change ¬ Irreducible f
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  intro h
  have e := congrArg Multiset.card h
  simp [f, roots_multiset_prod_X_sub_C] at e
  omega

theorem splitRoots (lo : 2 ≤ n) (hi : n ≤ 3) (s : Sym F n) :
    (splitPart lo hi s).val.val.roots = (s : Multiset F) :=
  roots_multiset_prod_X_sub_C _

theorem allSplit (lo : 2 ≤ n) (hi : n ≤ 3) (p : Red F n) (h : p.val.val.roots.card = n) :
    splitPart lo hi (Sym.mk _ h) = p := by
  apply Subtype.ext; apply Subtype.ext
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq p.val.monic (h.trans p.val.natDegree.symm)

def mixed (t : F × Ir F 2) : Red F 3 := by
  have hm := (monic_X_sub_C t.1).mul t.2.val.monic
  have hd : ((X - C t.1) * t.2.val.val).natDegree = 3 := by
    rw [natDegree_mul (monic_X_sub_C _).ne_zero t.2.val.monic.ne_zero,
      natDegree_X_sub_C, t.2.val.natDegree]
  refine ⟨MonicDegreeEq.mk _ hm hd, ?_⟩
  change ¬ Irreducible ((X - C t.1) * t.2.val.val)
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_mul hm.ne_zero, roots_X_sub_C]
  simp

theorem mixedRoots (t : F × Ir F 2) : (mixed t).val.val.roots = {t.1} := by
  change ((X - C t.1) * t.2.val.val).roots = _
  have hd := t.2.val.natDegree
  rw [roots_mul (mul_ne_zero (monic_X_sub_C _).ne_zero t.2.val.monic.ne_zero), roots_X_sub_C,
    (t.2.val.monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mp
      t.2.property, add_zero]

theorem splitInj (lo : 2 ≤ n) (hi : n ≤ 3) :
    Function.Injective (splitPart (F := F) lo hi) := by
  intro s t h
  have e := congrArg (fun p : Red F n => p.val.val.roots) h
  simp only [splitRoots] at e
  exact Subtype.ext e

theorem mixedInj : Function.Injective (mixed (F := F)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  have he := congrArg (fun p : Red F 3 => p.val.val.roots) h
  simp only [mixedRoots, Multiset.singleton_inj] at he
  change a = b at he
  subst b
  have e : (X - C a) * u.val.val = (X - C a) * v.val.val :=
    congrArg (fun p : Red F 3 => p.val.val) h
  exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_left_cancel₀ (monic_X_sub_C a).ne_zero e)))

theorem disjointParts (s : Sym F 3) (t : F × Ir F 2) :
    splitPart (by decide) le_rfl s ≠ mixed t := by
  intro h
  have e := congrArg (fun p : Red F 3 => p.val.val.roots.card) h
  simp [splitRoots, mixedRoots] at e

variable (F)

def quadraticParts : Sym F 2 ≃ Red F 2 :=
  Equiv.ofBijective (splitPart le_rfl (by decide)) ⟨splitInj .., by
    intro p
    have h := (classify p le_rfl (by decide)).resolve_right (by simp)
    exact ⟨_, allSplit _ _ p h⟩⟩

def cubicParts : Sym F 3 ⊕ (F × Ir F 2) ≃ Red F 3 :=
  Equiv.ofBijective (Sum.elim (splitPart (by decide) le_rfl) mixed) ⟨by
    rintro (s|s) (t|t) h
    · exact congrArg Sum.inl (splitInj (by decide) le_rfl h)
    · exact (disjointParts s t h).elim
    · exact (disjointParts t s h.symm).elim
    · exact congrArg Sum.inr (mixedInj h), by
    intro p
    rcases classify p (by decide) le_rfl with h | ⟨_,a,q,hq⟩
    · exact ⟨Sum.inl _, allSplit (by decide) le_rfl p h⟩
    · exact ⟨Sum.inr (a,q), Subtype.ext (Subtype.ext hq.symm)⟩⟩

theorem count [Fintype F] :
    Nat.card (Ir F 3) = (Fintype.card F ^ 3 - Fintype.card F) / 3 := by
  classical
  let p := Fintype.card F
  have q := total F 2
  have c := total F 3
  rw [← Nat.card_congr (quadraticParts F), Nat.card_eq_fintype_card (α := Sym F 2),
    Sym.card_sym_eq_choose, Nat.card_eq_fintype_card (α := F)] at q
  rw [← Nat.card_congr (cubicParts F), Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Sym F 3), Sym.card_sym_eq_choose,
    Nat.card_eq_fintype_card (α := F)] at c
  change Nat.card (Ir F 2) + (p+1).choose 2 = p^2 at q
  change Nat.card (Ir F 3) + ((p+2).choose 3 + p * Nat.card (Ir F 2)) = p^3 at c
  have two := Nat.descFactorial_eq_factorial_mul_choose (p+1) 2
  have three := Nat.descFactorial_eq_factorial_mul_choose (p+2) 3
  simp [Nat.descFactorial, Nat.factorial] at two three
  have e : 2 * (3 * Nat.card (Ir F 3) + p) = 2 * p ^ 3 := by
    zify at q c two three ⊢
    linear_combination 6 * c - 6 * p * q - 3 * p * two + three
  change Nat.card (Ir F 3) = (p^3 - p) / 3
  omega

theorem exercise (p : ℕ) [Fact p.Prime] :
    Nat.card (Ir (ZMod p) 3) = (p^3 - p) / 3 := by
  rw [count, ZMod.card]
end
end Arche.CubicCount
