import Arche.Lessons.FiniteEquations.Shared
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
Steps 1 and 2 of `nt.finite-equations.hasse-davenport.proof`: the weights `λ(f)` of the polynomials
with highest coefficient `1`, and the product over the irreducible ones.
-/

noncomputable section
open Finset Polynomial
open scoped Classical
namespace Arche.Lessons.FiniteEquations.Weights
open Shared

variable {F : Type*} [Field F] (ψ : AddChar F ℂ) (χ : MulChar F ℂ)

/-- For `f = Xⁿ - c₁Xⁿ⁻¹ + ⋯ + (-1)ⁿcₙ` the weight is `λ(f) = χ(cₙ)ψ(c₁)`. -/
def lam (f : F[X]) : ℂ := val χ ((-1) ^ f.natDegree * f.coeff 0) * ψ (-f.nextCoeff)

lemma lam_one : lam ψ χ 1 = 1 := by simp [lam, nextCoeff]

/-- Step 1: the weights are multiplicative. -/
lemma lam_mul {f h : F[X]} (hf : f.Monic) (hh : h.Monic) :
    lam ψ χ (f * h) = lam ψ χ f * lam ψ χ h := by
  rw [lam, lam, lam, hf.natDegree_mul hh, hf.nextCoeff_mul hh, mul_coeff_zero,
    show (-1 : F) ^ (f.natDegree + h.natDegree) * (f.coeff 0 * h.coeff 0) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ h.natDegree * h.coeff 0) by ring,
    val_mul, neg_add, AddChar.map_add_eq_mul]
  ring

/-- The polynomial of degree `n` with highest coefficient `1` and the given lower coefficients. -/
def poly (n : ℕ) (c : Fin n → F) : F[X] := X ^ n + ofFn n c

lemma poly_monic (n : ℕ) (c : Fin n → F) : (poly n c).Monic := monic_X_pow_add (ofFn_degree_lt c)

lemma poly_deg (n : ℕ) (c : Fin n → F) : (poly n c).natDegree = n := by
  rw [poly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact ofFn_degree_lt c

lemma poly_coeff (n : ℕ) (c : Fin n → F) (i : Fin n) : (poly n c).coeff i = c i := by
  rw [poly, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, ofFn_coeff_eq_val_of_lt c i.2]

lemma poly_injective (n : ℕ) : Function.Injective (poly (F := F) n) := fun c d e => by
  funext i; rw [← poly_coeff n c i, e, poly_coeff]

variable [Fintype F]

/-- The polynomials of degree `n` with highest coefficient `1`. -/
def monics (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] := univ.image (poly n)

@[simp] lemma mem_monics {n : ℕ} {f : F[X]} : f ∈ monics F n ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    exact ⟨poly_monic n c, poly_deg n c⟩
  · rintro ⟨hm, rfl⟩
    refine mem_image.mpr ⟨fun i => f.coeff i, mem_univ _, ?_⟩
    ext i
    rcases lt_trichotomy i f.natDegree with h | h | h
    · exact poly_coeff _ _ ⟨i, h⟩
    · have := (poly_monic f.natDegree fun i => f.coeff i).coeff_natDegree
      rw [poly_deg] at this
      rw [h, this, hm.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by rwa [poly_deg])]

lemma sum_monics (n : ℕ) (w : F[X] → ℂ) : ∑ f ∈ monics F n, w f = ∑ c, w (poly n c) :=
  sum_image fun _ _ _ _ e => poly_injective n e

lemma sum_zero : ∑ f ∈ monics F 0, lam ψ χ f = 1 := by
  have : monics F 0 = {1} := by
    ext f; rw [mem_monics, mem_singleton]
    exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, by rintro rfl; simp⟩
  rw [this, sum_singleton, lam_one]

/-- Step 1: the sum of the weights of degree `1` is the Gauss sum. -/
lemma sum_one : ∑ f ∈ monics F 1, lam ψ χ f = g ψ χ := by
  rw [sum_monics, g]
  refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F).trans (Equiv.neg F)) _ _ fun c => ?_
  have c0 := poly_coeff 1 c 0
  change _ = val χ (-(c 0)) * ψ (-(c 0))
  rw [lam, nextCoeff_of_natDegree_pos (by rw [poly_deg]; exact one_pos), poly_deg]
  change (poly 1 c).coeff 0 = _ at c0
  rw [Nat.sub_self, c0, pow_one, neg_one_mul]

/-- Step 1: for `n ≥ 2` the coefficients `c₁` and `cₙ` are independent, so the sum is `0`. -/
lemma sum_large (hχ : χ ≠ 1) {n : ℕ} (hn : 2 ≤ n) : ∑ f ∈ monics F n, lam ψ χ f = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have split (z : F × (Fin (m + 1) → F)) :
      lam ψ χ (poly (m + 2) (Fin.consEquiv (fun _ => F) z)) =
        val χ ((-1) ^ (m + 2) * z.1) * ψ (-z.2 (Fin.last m)) := by
    have c0 := poly_coeff (m + 2) (Fin.cons z.1 z.2) 0
    have c1 := poly_coeff (m + 2) (Fin.cons z.1 z.2) (Fin.last m).succ
    change (poly (m + 2) (Fin.cons z.1 z.2)).coeff 0 = z.1 at c0
    rw [Fin.cons_succ] at c1
    change (poly (m + 2) (Fin.cons z.1 z.2)).coeff (m + 1) = _ at c1
    rw [Fin.consEquiv_apply, lam, nextCoeff_of_natDegree_pos (by rw [poly_deg]; omega), poly_deg, c0]
    change _ * ψ (-(poly (m + 2) (Fin.cons z.1 z.2)).coeff (m + 1)) = _
    rw [c1]
  rw [sum_monics, ← (Fin.consEquiv fun _ => F).sum_comp, sum_congr rfl fun z _ => split z,
    Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, val_mul, sum_val hχ, mul_zero, zero_mul]

/-- All irreducible factors of `f` with highest coefficient `1` lie in `S`. -/
def Over (S : Finset F[X]) (f : F[X]) : Prop := ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ f → Q ∈ S

/-- The series of the weights of the polynomials with factors in `S`. -/
def W (S : Finset F[X]) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ f ∈ monics F n with Over S f, lam ψ χ f

/-- The factor `1 - λ(P)Y^{deg P}`. -/
def fac (P : F[X]) : PowerSeries ℂ :=
  1 - PowerSeries.C (lam ψ χ P) * PowerSeries.X ^ P.natDegree

/-- One more irreducible polynomial `P`: the members divisible by `P` are the `P h`. -/
lemma insertOne {S : Finset F[X]} {P : F[X]} (hm : P.Monic) (hi : Irreducible P) (hP : P ∉ S) :
    fac ψ χ P * W ψ χ (insert P S) = W ψ χ S := by
  have hp : Prime P := hi.prime
  ext n
  have apart : ∑ f ∈ monics F n with Over (insert P S) f, lam ψ χ f =
      (∑ f ∈ monics F n with Over (insert P S) f ∧ P ∣ f, lam ψ χ f) +
        ∑ f ∈ monics F n with Over S f, lam ψ χ f := by
    rw [← sum_filter_add_sum_filter_not _ fun f => P ∣ f, filter_filter, filter_filter]
    congr 1
    refine sum_congr (filter_congr fun f _ => ⟨?_, fun h => ⟨?_, ?_⟩⟩) fun _ _ => rfl
    · rintro ⟨h, no⟩ Q hQ hQi d
      exact (mem_insert.mp (h Q hQ hQi d)).resolve_left fun e => no (e ▸ d)
    · exact fun Q hQ hQi d => mem_insert_of_mem (h Q hQ hQi d)
    · exact fun d => hP (h P hm hi d)
  have divisible : ∑ f ∈ monics F n with Over (insert P S) f ∧ P ∣ f, lam ψ χ f =
      if P.natDegree ≤ n then lam ψ χ P *
        ∑ h ∈ monics F (n - P.natDegree) with Over (insert P S) h, lam ψ χ h else 0 := by
    split_ifs with hd
    · rw [mul_sum]
      symm
      refine sum_bij (fun h _ => P * h) (fun h hh => ?_) (fun a _ b _ e => mul_left_cancel₀ hm.ne_zero e)
        (fun f hf => ?_) fun h hh => ?_
      · obtain ⟨hh, ho⟩ := mem_filter.mp hh
        obtain ⟨h1, h2⟩ := mem_monics.mp hh
        refine mem_filter.mpr ⟨mem_monics.mpr ⟨hm.mul h1, ?_⟩, ?_, dvd_mul_right P h⟩
        · rw [hm.natDegree_mul h1, h2]; omega
        · intro Q hQ hQi d
          rcases hQi.prime.dvd_or_dvd d with d | d
          · rw [eq_of_monic_of_associated hQ hm (hQi.associated_of_dvd hi d)]
            exact mem_insert_self P S
          · exact ho Q hQ hQi d
      · obtain ⟨hf, ho, h, rfl⟩ := mem_filter.mp hf
        obtain ⟨h1, h2⟩ := mem_monics.mp hf
        have h3 := hm.of_mul_monic_left h1
        refine ⟨h, mem_filter.mpr ⟨mem_monics.mpr ⟨h3, ?_⟩, ?_⟩, rfl⟩
        · rw [hm.natDegree_mul h3] at h2; omega
        · exact fun Q hQ hQi d => ho Q hQ hQi (d.mul_left P)
      · exact (lam_mul ψ χ hm (mem_monics.mp (mem_filter.mp hh).1).1).symm
    · refine sum_eq_zero fun f hf => absurd ?_ hd
      obtain ⟨hf, _, d⟩ := mem_filter.mp hf
      obtain ⟨h1, h2⟩ := mem_monics.mp hf
      exact h2 ▸ natDegree_le_of_dvd d h1.ne_zero
  rw [fac, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ _),
    PowerSeries.coeff_mul_X_pow']
  simp only [W, PowerSeries.coeff_mk]
  rw [apart, divisible]
  split_ifs <;> ring

lemma W_empty : W ψ χ (∅ : Finset F[X]) = 1 := by
  ext n
  have only (f : F[X]) (h : Over ∅ f) : IsUnit f := by
    by_contra hu
    by_cases h0 : f = 0
    · exact notMem_empty _ (h X monic_X irreducible_X (h0 ▸ dvd_zero X))
    · obtain ⟨Q, hQm, hQ, d⟩ := exists_monic_irreducible_factor f hu
      exact notMem_empty _ (h Q hQm hQ d)
  rw [W, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn
    rw [← sum_zero ψ χ]
    refine sum_congr (filter_eq_self.mpr fun f hf Q hQ hQi d => absurd ?_ hQi.not_isUnit) fun _ _ => rfl
    obtain ⟨h1, h2⟩ := mem_monics.mp hf
    rw [h1.natDegree_eq_zero.mp h2] at d
    exact isUnit_of_dvd_one d
  · refine sum_eq_zero fun f hf => absurd ?_ hn
    obtain ⟨hf, ho⟩ := mem_filter.mp hf
    obtain ⟨h1, h2⟩ := mem_monics.mp hf
    rw [← h2, h1.isUnit_iff.mp (only f ho), natDegree_one]

/-- Step 2: multiply out a finite part of the product, by unique factorisation. -/
lemma finiteProduct (S : Finset F[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (∏ P ∈ S, fac ψ χ P) * W ψ χ S = 1 := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, one_mul, W_empty]
  | insert P S hP ih =>
    obtain ⟨hm, hi⟩ := hS P (mem_insert_self P S)
    rw [prod_insert hP, mul_comm (fac ψ χ P), mul_assoc, insertOne ψ χ hm hi hP]
    exact ih fun Q hQ => hS Q (mem_insert_of_mem hQ)

/-- The irreducible polynomials with highest coefficient `1` and degree at most `N`. -/
def irr (F : Type*) [Field F] [Fintype F] (N : ℕ) : Finset F[X] :=
  ((range (N + 1)).biUnion (monics F)).filter Irreducible

@[simp] lemma mem_irr {N : ℕ} {P : F[X]} :
    P ∈ irr F N ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N := by
  simp only [irr, mem_filter, mem_biUnion, mem_range, mem_monics, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨n, hn, hm, rfl⟩, hi⟩; exact ⟨hm, hi, hn⟩
  · rintro ⟨hm, hi, hn⟩; exact ⟨⟨_, hn, hm, rfl⟩, hi⟩

/-- Step 2: up to degree `N` the part of the product is `1 + g(χ)Y`. -/
lemma coefficients (hχ : χ ≠ 1) {N : ℕ} {S : Finset F[X]} (hS : irr F N ⊆ S) {n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (W ψ χ S) =
      PowerSeries.coeff n (1 + PowerSeries.C (g ψ χ) * PowerSeries.X) := by
  have all : (monics F n).filter (Over S) = monics F n :=
    filter_eq_self.mpr fun f hf Q hQ hQi d => hS (mem_irr.mpr ⟨hQ, hQi, by
      obtain ⟨h1, h2⟩ := mem_monics.mp hf
      exact (natDegree_le_of_dvd d h1.ne_zero).trans (h2.trans_le hn)⟩)
  rw [W, PowerSeries.coeff_mk, all, map_add, PowerSeries.coeff_one]
  match n with
  | 0 => rw [sum_zero]; simp
  | 1 => rw [sum_one]; simp
  | n + 2 => rw [sum_large ψ χ hχ (by omega)]; simp

omit [Fintype F] in
lemma fac_constant {P : F[X]} (hi : Irreducible P) :
    PowerSeries.constantCoeff (fac ψ χ P) = 1 := by
  simp [fac, hi.natDegree_pos.ne']

open scoped PowerSeries.WithPiTopology in
/-- Step 2: `1 + g(χ)Y = ∏ (1 - λ(P)Y^{deg P})⁻¹` over all irreducible `P` with highest
coefficient `1`; the infinite product converges in each coefficient. -/
theorem series (hχ : χ ≠ 1) :
    HasProd (fun P : {P : F[X] // P.Monic ∧ Irreducible P} => (fac ψ χ P.1)⁻¹)
      (1 + PowerSeries.C (g ψ χ) * PowerSeries.X) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_const_nhds.congr' ?_
  rw [SummationFilter.unconditional_filter]
  let S₀ : Finset {P : F[X] // P.Monic ∧ Irreducible P} := (irr F n).subtype _
  filter_upwards [Filter.eventually_ge_atTop S₀] with S hS
  have sub : irr F n ⊆ S.map (Function.Embedding.subtype _) := by
    intro P hP
    obtain ⟨h1, h2, _⟩ := mem_irr.mp hP
    exact mem_map.mpr ⟨⟨P, h1, h2⟩, hS (mem_subtype.mpr hP), rfl⟩
  rw [← coefficients ψ χ hχ sub le_rfl]
  congr 1
  have e := finiteProduct ψ χ (S.map (Function.Embedding.subtype _)) fun P hP => by
    obtain ⟨Q, _, rfl⟩ := mem_map.mp hP; exact Q.2
  rw [prod_map] at e
  have inv : (∏ P ∈ S, fac ψ χ P.1) * ∏ P ∈ S, (fac ψ χ P.1)⁻¹ = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun P _ => PowerSeries.mul_inv_cancel _ (by
      rw [fac_constant ψ χ P.2.2]; exact one_ne_zero)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one inv) (e.trans inv.symm)

end Arche.Lessons.FiniteEquations.Weights
