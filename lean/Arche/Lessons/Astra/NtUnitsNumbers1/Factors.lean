import Arche.Lessons.Astra.NtUnitsNumbers1.Whole
import Arche.Lessons.Frobenius.Factorisation

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Factors
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtUnitsNumbers1.Shared
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors
open Arche.Lessons.Astra.NtUnitsNumbers1.Whole
open Arche.Lessons.Frobenius.Factorisation
open Polynomial

/-! Step 2. Read off the primes and their residue degrees from X³ − 6 modulo p. -/

lemma index_one : index τ = 1 := by
  have H : Algebra.adjoin ℤ {τ} = ⊤ := powers.adjoin_gen_eq_top
  unfold index
  rw [H]
  exact AddSubgroup.index_eq_one.mpr rfl

variable {p : ℕ} [hp : Fact p.Prime]

def Q (p : ℕ) (g : ℤ[X]) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), aeval τ g}

lemma factors (s : Finset (ZMod p)[X]) (e : ℕ) (he : 0 < e)
    (F : (ZMod p)[X] → ℤ[X]) (hs : ∀ g ∈ s, g.Monic ∧ Irreducible g)
    (hf : X^3 - C (6 : ZMod p) = ∏ g ∈ s, g ^ e)
    (hF : ∀ g ∈ s, (F g).map (Int.castRingHom (ZMod p)) = g) :
    (∀ g ∈ s, (Q p (F g)).IsPrime ∧ Ideal.absNorm (Q p (F g)) = p ^ g.natDegree) ∧
    InjOn (fun g => Q p (F g)) s ∧
    ∀ P : Ideal (𝓞 K), P.IsPrime → ((p : 𝓞 K) ∈ P ↔ ∃ g ∈ s, P = Q p (F g)) := by
  have hi : ¬ p ∣ index τ := by rw [index_one]; exact hp.out.not_dvd_one
  have red : (minpoly ℤ τ).map (Int.castRingHom (ZMod p)) = ∏ g ∈ s, g ^ e := by
    rw [min_poly_int, ← hf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
  obtain ⟨-, h, inj, all⟩ := factorisation τ generates hi s hs (fun _ => e)
    (fun _ _ => he) red F hF
  exact ⟨fun g hg => ⟨(h g hg).1, (absNorm_eq _).trans (h g hg).2⟩, inj, all⟩

lemma ramified (h : (6 : ZMod p) = 0) {P : Ideal (𝓞 K)}
    (H : P.IsPrime) (hm : (p : 𝓞 K) ∈ P) : P = Q p X := by
  obtain ⟨-, -, all⟩ := factors (p := p) {X} 3 (by decide) (fun _ => X)
    (by simpa using And.intro (monic_X (R := ZMod p)) irreducible_X)
    (by simp [h]) (by simp)
  obtain ⟨g, -, eq⟩ := (all P H).mp hm
  exact eq

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def L : (ZMod 5)[X] := X - C 1
def D : (ZMod 5)[X] := X^2 + (X + C 1)

lemma degL : L.natDegree = 1 := natDegree_X_sub_C 1
lemma degD : D.natDegree = 2 := by
  rw [D, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_add_C, natDegree_X_pow]; decide

lemma quadratic : D.Monic ∧ Irreducible D := by
  constructor
  · apply monic_X_pow_add
    rw [degree_X_add_C]
    norm_num
  · refine irreducible_of_degree_le_three_of_not_isRoot (p := D) (by rw [degD]; decide) fun x => ?_
    have v : x^2+(x+1) ≠ 0 := by fin_cases x <;> decide
    simpa [IsRoot, D] using v

lemma five {P : Ideal (𝓞 K)} (H : P.IsPrime) (hm : (5 : 𝓞 K) ∈ P)
    (hn : Ideal.absNorm P ≤ 8) : P = Q 5 (X - 1) := by
  let F : (ZMod 5)[X] → ℤ[X] := fun g => if g = L then X - 1 else X^2+(X+1)
  have ne : L ≠ D := by
    intro h
    have := degL
    rw [h, degD] at this
    contradiction
  have hs : ∀ g ∈ ({L,D} : Finset (ZMod 5)[X]), g.Monic ∧ Irreducible g := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro g (rfl|rfl)
    · exact ⟨monic_X_sub_C _, irreducible_X_sub_C _⟩
    · exact quadratic
  have hf : X^3 - C (6 : ZMod 5) = ∏ g ∈ ({L,D} : Finset (ZMod 5)[X]), g ^ 1 := by
    rw [Finset.prod_insert (by simpa using ne), Finset.prod_singleton,
      show (6 : ZMod 5) = 1 by decide, L, D, map_one]
    ring
  obtain ⟨facts, -, all⟩ := factors {L,D} 1 (by decide) F hs hf (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro g (rfl|rfl)
    · simp [F, L]
    · rw [show F D = X^2+(X+1) by simp [F, ne.symm]]
      simp [D])
  obtain ⟨g, hg, rfl⟩ := (all P H).mp (by simpa using hm)
  have N := (facts g hg).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · simp [F]
  · rw [N, degD] at hn
    contradiction
def T (a : ZMod 7) : (ZMod 7)[X] := X + C a

lemma T_inj : Injective T := by
  intro a b h
  exact C_injective (add_left_cancel h)

lemma linear (a : ZMod 7) : (T a).Monic ∧ Irreducible (T a) := by
  refine ⟨monic_X_add_C _, ?_⟩
  simpa [T] using irreducible_X_sub_C (-a)

lemma splitSeven : X^3 - C (6 : ZMod 7) = T 1 * (T 2 * T 4) := by
  calc
    _ = X^3 + C (1+2+4 : ZMod 7)*X^2 + C (1*2+1*4+2*4 : ZMod 7)*X +
        C (1*2*4 : ZMod 7) := by
      rw [show (1+2+4 : ZMod 7) = 0 by decide,
        show (1*2+1*4+2*4 : ZMod 7) = 0 by decide,
        show (1*2*4 : ZMod 7) = -6 by decide, map_neg, map_zero]
      ring
    _ = _ := by simp only [T, map_mul, map_add]; ring

/-- All three primes above seven, with the indicated linear factors. -/
lemma seven {P : Ideal (𝓞 K)} (H : P.IsPrime) (hm : (7 : 𝓞 K) ∈ P) :
    Ideal.absNorm P = 7 ∧
    (P = Ideal.span {(7 : 𝓞 K), τ+1} ∨ P = Ideal.span {(7 : 𝓞 K), τ+2} ∨
      P = Ideal.span {(7 : 𝓞 K), τ+4}) := by
  let F : (ZMod 7)[X] → ℤ[X] := fun g =>
    if g = T 1 then X + 1 else if g = T 2 then X + 2 else X + 4
  let s : Finset (ZMod 7)[X] := {T 1, T 2, T 4}
  have n12 : T 1 ≠ T 2 := T_inj.ne (by decide)
  have n14 : T 1 ≠ T 4 := T_inj.ne (by decide)
  have n24 : T 2 ≠ T 4 := T_inj.ne (by decide)
  have hs : ∀ g ∈ s, g.Monic ∧ Irreducible g := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rintro g (rfl|rfl|rfl) <;> apply linear
  have hf : X^3 - C (6 : ZMod 7) = ∏ g ∈ s, g ^ 1 := by
    simp only [s, Finset.prod_insert (show T 1 ∉ ({T 2,T 4} : Finset _) by simp [n12,n14]),
      Finset.prod_insert (show T 2 ∉ ({T 4} : Finset _) by simp [n24]),
      Finset.prod_singleton, pow_one]
    exact splitSeven
  have hF : ∀ g ∈ s, (F g).map (Int.castRingHom (ZMod 7)) = g := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rintro g (rfl|rfl|rfl) <;> simp only [F, n12.symm, n14.symm, n24.symm] <;>
      simp [T, map_ofNat]
  obtain ⟨facts, -, all⟩ := factors s 1 (by decide) F hs hf hF
  obtain ⟨g, hg, rfl⟩ := (all P H).mp (by simpa using hm)
  have N := (facts g hg).2
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hg
  refine ⟨?_, ?_⟩
  · rw [N]
    rcases hg with rfl|rfl|rfl <;> rw [T, natDegree_X_add_C, pow_one]
  · rcases hg with rfl|rfl|rfl <;> simp [F, n12.symm, n14.symm, n24.symm, Q, map_ofNat]

end
end Arche.Lessons.Astra.NtUnitsNumbers1.Factors

