import Arche.Lessons.Frobenius.Factorisation
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Four prime numbers in the cubic field of `X ^ 3 - X - 1` -/

namespace Arche.Lessons.First.W8Whole.CubicSplitting
open NumberField Polynomial Module
open Arche.Lessons.Frobenius.Factorisation

section general
variable {K : Type*} [Field K] [NumberField K]

/-- What becomes of `p`, as in `nt.whole.splitting`: the ideals `Q i` are the different prime ideals
that contain `p`, `p𝓞` is the product of the `Q i ^ e i`, the field `𝓞 / Q i` has `p ^ f i`
elements, and the sum of the `e i * f i` is the degree. -/
def Splitting (p : ℕ) {r : ℕ} (Q : Fin r → Ideal (𝓞 K)) (e f : Fin r → ℕ) : Prop :=
  Ideal.span {(p : 𝓞 K)} = ∏ i, Q i ^ e i ∧
  (∀ i, (Q i).IsPrime ∧ Nat.card (𝓞 K ⧸ Q i) = p ^ f i) ∧ Function.Injective Q ∧
  (∀ P : Ideal (𝓞 K), P.IsPrime → ((p : 𝓞 K) ∈ P ↔ ∃ i, P = Q i)) ∧
  ∑ i, e i * f i = finrank ℚ K

/-- `nt.frobenius.factorisation` for a list of factors, when the powers of `θ` generate `𝓞`. -/
theorem kummer {p : ℕ} [Fact p.Prime] (θ : 𝓞 K) (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (top : Algebra.adjoin ℤ {θ} = ⊤) {r : ℕ} (G : Fin r → ℤ[X]) (e : Fin r → ℕ)
    (he : ∀ i, 0 < e i)
    (hG : ∀ i, ((G i).map (Int.castRingHom (ZMod p))).Monic ∧
      Irreducible ((G i).map (Int.castRingHom (ZMod p))))
    (inj : Function.Injective fun i => (G i).map (Int.castRingHom (ZMod p)))
    (hf : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) =
      ∏ i, (G i).map (Int.castRingHom (ZMod p)) ^ e i) :
    Splitting p (fun i => Ideal.span {(p : 𝓞 K), aeval θ (G i)}) e
      (fun i => ((G i).map (Int.castRingHom (ZMod p))).natDegree) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Fin r → (ZMod p)[X], ∀ i, (G i).map (Int.castRingHom (ZMod p)) = g i :=
    ⟨_, fun _ => rfl⟩
  have index1 : index θ = 1 := by
    rw [index, top]; exact AddSubgroup.index_top
  simp only [hg] at hG inj hf ⊢
  have inj : Function.Injective g := inj
  have back (i) : Function.extend g e 0 (g i) = e i := inj.extend_apply _ _ _
  have back' (i) : Function.extend g G 0 (g i) = G i := inj.extend_apply _ _ _
  have h := factorisation (p := p) θ hθ (by rw [index1]; exact (Fact.out : p.Prime).not_dvd_one)
    (Finset.univ.image g) (by simpa using hG) (Function.extend g e 0)
    (by simpa [back] using he)
    (by rw [Finset.prod_image fun _ _ _ _ h => inj h]; simpa only [back] using hf)
    (Function.extend g G 0) (by simp [back', hg])
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Finset.prod_image fun _ _ _ _ h => inj h] at h1
  simp only [back, back'] at h1
  refine ⟨h1, fun i => ?_, fun i j h => ?_, fun P hP => ?_, ?_⟩
  · simpa [back'] using h2 (g i) (by simp)
  · exact inj (h3 (by simp) (by simp) (by simpa only [back'] using h))
  · simpa [back'] using h4 P hP
  · rw [← degree θ hθ, ← (minpoly.monic θ.isIntegral).natDegree_map (Int.castRingHom (ZMod p)), hf,
      natDegree_prod_of_monic _ _ fun i _ => (hG i).1.pow _]
    exact Finset.sum_congr rfl fun i _ => ((hG i).1.natDegree_pow _).symm

/-- The factor `X - a`. -/
noncomputable def lin (a : ℤ) : ℤ[X] := X - C a

variable (p : ℕ) [Fact p.Prime] (a b : ℤ)

lemma lin_map : (lin a).map (Int.castRingHom (ZMod p)) = X - C (a : ZMod p) := by simp [lin]

lemma lin_ok : ((lin a).map (Int.castRingHom (ZMod p))).Monic ∧
    Irreducible ((lin a).map (Int.castRingHom (ZMod p))) := by
  rw [lin_map]; exact ⟨monic_X_sub_C _, irreducible_X_sub_C _⟩

lemma lin_deg : ((lin a).map (Int.castRingHom (ZMod p))).natDegree = 1 := by
  rw [lin_map, natDegree_X_sub_C]

lemma lin_ne (h : (a : ZMod p) ≠ b) : (lin a).map (Int.castRingHom (ZMod p)) ≠
    (lin b).map (Int.castRingHom (ZMod p)) := by
  rw [lin_map, lin_map]; exact fun e => h (C_injective (sub_right_injective e))

omit [NumberField K] in
lemma lin_aeval (θ : 𝓞 K) : aeval θ (lin a) = θ - a := by simp [lin]

/-- Two polynomials over `ℤ` that differ by a multiple of `p` are equal modulo `p`. -/
lemma map_eq {g h k : ℤ[X]} (e : g = h + C (p : ℤ) * k) :
    g.map (Int.castRingHom (ZMod p)) = h.map (Int.castRingHom (ZMod p)) := by
  rw [e, Polynomial.map_add, Polynomial.map_mul, map_C]; simp
end general

/-- The polynomial of the example. -/
noncomputable def f : ℤ[X] := X ^ 3 - X - 1

lemma f_deg : f.natDegree = 3 := by unfold f; compute_degree!

lemma f_monic : f.Monic := by unfold f; monicity!

/-- A polynomial of degree `2` or `3` without a root is irreducible. -/
lemma no_root {F : Type*} [Field F] {g : F[X]} (h2 : 2 ≤ g.natDegree) (h3 : g.natDegree ≤ 3)
    (h : ∀ x, g.eval x ≠ 0) : Irreducible g := by
  have g0 : g ≠ 0 := by rintro rfl; simp at h2
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3, Multiset.eq_zero_iff_forall_notMem]
  exact fun x hx => h x ((mem_roots g0).mp hx)

/-- Modulo `2` there is no root, so `f` is irreducible modulo `2`. -/
theorem mod_two : Irreducible (f.map (Int.castRingHom (ZMod 2))) := by
  have d : (f.map (Int.castRingHom (ZMod 2))).natDegree = 3 := by rw [f_monic.natDegree_map, f_deg]
  refine no_root (by omega) (by omega) ?_
  have e (x : ZMod 2) : (f.map (Int.castRingHom (ZMod 2))).eval x = x ^ 3 - x - 1 := by simp [f]
  simp only [e]
  decide

theorem f_irreducible : Irreducible (f.map (Int.castRingHom ℚ)) :=
  (f_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) f f_monic mod_two)

/-- `4 - 12 = 2` is not a square modulo `5`. -/
lemma mod_five : (4 - 12 : ZMod 5) = 2 ∧ ∀ y : ZMod 5, y ^ 2 ≠ 2 := by decide

lemma mod_23 : ((3 : ℤ) : ZMod 23) ≠ (10 : ℤ) := by decide

lemma mod_59 : ∀ i j : Fin 3, i ≠ j →
    ((![4, 13, 42] i : ℤ) : ZMod 59) ≠ (![4, 13, 42] j : ℤ) := by decide

section field
variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} (root : θ ^ 3 - θ - 1 = 0)
include root

theorem minpoly_eq : minpoly ℤ θ = f := by
  have irr : Irreducible f :=
    (f_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr f_irreducible
  have int : IsIntegral ℤ θ := θ.isIntegral
  have d := minpoly.isIntegrallyClosed_dvd int (p := f) (by simpa [f] using root)
  exact eq_of_monic_of_associated (minpoly.monic int) f_monic
    ((minpoly.irreducible int).associated_of_dvd irr d)

variable (gen : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
include gen

theorem finrank_eq : finrank ℚ K = 3 := by
  rw [← degree θ gen, minpoly_eq root, f_deg]

/-- The powers `1, θ, θ ^ 2` have the discriminant `-23`: the traces of `1, θ, …, θ ^ 4` are
`3, 0, 2, 3, 2`. -/
theorem discr_powers : Algebra.discr ℤ (fun j : Fin 3 => θ ^ (j : ℕ)) = -23 := by
  have rt : (θ : K) ^ 3 = θ + 1 := by
    have := congrArg (algebraMap (𝓞 K) K) root
    simp only [map_sub, map_pow, map_one, map_zero] at this
    linear_combination this
  have three := finrank_eq root gen
  have int : IsIntegral ℚ (θ : K) := Algebra.IsIntegral.isIntegral _
  have li : LinearIndependent ℚ (fun j : Fin 3 => (θ : K) ^ (j : ℕ)) := by
    have := linearIndependent_pow (K := ℚ) (θ : K)
    rwa [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp gen, three] at this
  let b : Basis (Fin 3) ℚ K := basisOfLinearIndependentOfCardEqFinrank li (by simp [three])
  have hb (j : Fin 3) : b j = (θ : K) ^ (j : ℕ) := by simp [b]
  -- the matrix of the multiplication by `θ`
  have M : Algebra.leftMulMatrix b (θ : K) = !![0, 0, 1; 1, 0, 1; 0, 1, 0] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have c0 : (θ : K) * b 0 = b 1 := by simp [hb]
    have c1 : (θ : K) * b 1 = b 2 := by simp [hb]; ring
    have c2 : (θ : K) * b 2 = b 0 + b 1 := by
      simp only [hb]; simp; linear_combination rt
    fin_cases j
    · simp only [Fin.zero_eta, c0]; fin_cases i <;> simp
    · simp only [Fin.mk_one, c1]; fin_cases i <;> simp
    · simp only [Fin.reduceFinMk, c2]; fin_cases i <;> simp
  have tr (k : ℕ) : ((Algebra.trace ℤ (𝓞 K) (θ ^ k) : ℤ) : ℚ) =
      ((!![0, 0, 1; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℚ) ^ k).trace := by
    rw [← M, ← map_pow, ← Algebra.trace_eq_matrix_trace, ← map_pow]
    exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (θ ^ k)).symm
  have val (k : ℕ) (n : ℤ)
      (h : ((!![0, 0, 1; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℚ) ^ k).trace = n) :
      Algebra.trace ℤ (𝓞 K) (θ ^ k) = n := by
    have := tr k; rw [h] at this; exact_mod_cast this
  have t0 := val 0 3 (by simp)
  have t1 := val 1 0 (by simp [Matrix.trace_fin_three])
  have t2 := val 2 2 (by simp [Matrix.trace_fin_three, pow_succ]; norm_num)
  have t3 := val 3 3 (by simp [Matrix.trace_fin_three, pow_succ]; norm_num)
  have t4 := val 4 2 (by simp [Matrix.trace_fin_three, pow_succ]; norm_num)
  have mat : Algebra.traceMatrix ℤ (fun j : Fin 3 => θ ^ (j : ℕ)) =
      !![3, 0, 2; 0, 2, 3; 2, 3, 2] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add]
    fin_cases i <;> fin_cases j
    exacts [t0, t1, t2, t1, t2, t3, t2, t3, t4]
  rw [Algebra.discr_def, mat, Matrix.det_fin_three]
  simp

/-- The powers of `θ` are an integral basis: `-23` is the square of a determinant times the
discriminant of an integral basis, and no square greater than `1` divides `23`. -/
theorem adjoin_top : Algebra.adjoin ℤ {θ} = ⊤ := by
  classical
  have three : finrank ℤ (𝓞 K) = 3 := by rw [RingOfIntegers.rank, finrank_eq root gen]
  let b : Basis (Fin 3) ℤ (𝓞 K) := finBasisOfFinrankEq ℤ (𝓞 K) three
  let v : Fin 3 → 𝓞 K := fun j => θ ^ (j : ℕ)
  let P := b.toMatrix v
  have h : Algebra.discr ℤ v = P.det ^ 2 * Algebra.discr ℤ b := by
    rw [← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
  rw [discr_powers root gen] at h
  have u : IsUnit P.det := by
    have sf : Squarefree (-23 : ℤ) := by
      rw [← Int.squarefree_natAbs]; exact (by norm_num : Nat.Prime 23).prime.irreducible.squarefree
    exact sf _ ⟨Algebra.discr ℤ b, by rw [← sq]; exact h⟩
  have span := (Module.Basis.is_basis_iff_det b (v := v)).mpr (by rwa [Basis.det_apply])
  rw [eq_top_iff]
  intro z _
  have : z ∈ Submodule.span ℤ (Set.range v) := span.2 ▸ Submodule.mem_top
  refine (Submodule.span_le (p := (Algebra.adjoin ℤ {θ}).toSubmodule)).mpr ?_ this
  rintro _ ⟨j, rfl⟩
  exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) _

/-- The prime `2` is inert, and the quotient has `8` elements. -/
theorem two : Splitting 2 ![Ideal.span {(2 : 𝓞 K)}] ![1] ![3] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := kummer (p := 2) θ gen (adjoin_top root gen) ![f] ![1] (by simp)
    (by simpa using ⟨f_monic.map _, mod_two⟩) (Function.injective_of_subsingleton _)
    (by simp [minpoly_eq root])
  have z : aeval θ f = 0 := by simpa [f] using root
  convert h using 1
  · funext i; fin_cases i
    change Ideal.span {(2 : 𝓞 K)} = Ideal.span {((2 : ℕ) : 𝓞 K), aeval θ f}
    rw [z, Set.pair_comm, Ideal.span_insert_zero, Nat.cast_ofNat]
  · funext i; fin_cases i
    exact ((f_monic.natDegree_map _).trans f_deg).symm

/-- The prime `5` is a product of two prime ideals with the residue degrees `1` and `2`. -/
theorem five : Splitting 5 ![Ideal.span {(5 : 𝓞 K), θ - 2}, Ideal.span {(5 : 𝓞 K), θ ^ 2 + 2 * θ + 3}]
    ![1, 1] ![1, 2] := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let φ := Int.castRingHom (ZMod 5)
  let g : ℤ[X] := X ^ 2 + C 2 * X + C 3
  have gm : g.Monic := by unfold g; monicity!
  have gd : (g.map φ).natDegree = 2 := by
    rw [gm.natDegree_map]; unfold g; compute_degree!
  -- the second factor has no root: its discriminant `4 - 12 = 2` is not a square
  have gi : Irreducible (g.map φ) := by
    refine no_root gd.ge (by omega) fun x hx => ?_
    have e : x ^ 2 + 2 * x + 3 = 0 := by simpa [g, φ] using hx
    have sq : (2 * x + 2) ^ 2 = 2 := by
      linear_combination 4 * e + mod_five.1
    exact mod_five.2 _ sq
  have ne : (lin 2).map φ ≠ g.map φ := fun h => by
    have := lin_deg 5 2
    rw [h, gd] at this; omega
  have h := kummer (p := 5) θ gen (adjoin_top root gen) ![lin 2, g] ![1, 1] (by decide)
    (by intro i; fin_cases i; exacts [lin_ok 5 2, ⟨gm.map _, gi⟩])
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd h ne) |
          (exact absurd h ne.symm))
    (by
      rw [minpoly_eq root, map_eq 5 (h := lin 2 * g) (k := 1) (by simp [f, lin, g]; ring)]
      simp [Fin.prod_univ_two])
  convert h using 1
  · funext i; fin_cases i
    · simp [lin_aeval]
    · simp [g, -eq_intCast, aeval_C]
  · funext i; fin_cases i
    exacts [(lin_deg 5 2).symm, gd.symm]

/-- The prime `23` is ramified. -/
theorem twentythree : Splitting 23 ![Ideal.span {(23 : 𝓞 K), θ - 3}, Ideal.span {(23 : 𝓞 K), θ - 10}]
    ![1, 2] ![1, 1] := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have ne : (lin 3).map (Int.castRingHom (ZMod 23)) ≠ (lin 10).map (Int.castRingHom (ZMod 23)) :=
    lin_ne 23 3 10 mod_23
  have h := kummer (p := 23) θ gen (adjoin_top root gen) ![lin 3, lin 10] ![1, 2] (by decide)
    (by intro i; fin_cases i; exacts [lin_ok 23 3, lin_ok 23 10])
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd h ne) |
          (exact absurd h ne.symm))
    (by
      rw [minpoly_eq root, map_eq 23 (h := lin 3 * lin 10 ^ 2) (k := X ^ 2 - 7 * X + 13)
        (by simp [f, lin]; ring)]
      simp [Fin.prod_univ_two])
  convert h using 1
  · funext i; fin_cases i <;> simp [lin_aeval]
  · funext i; fin_cases i
    exacts [(lin_deg 23 3).symm, (lin_deg 23 10).symm]

/-- The prime `59` splits completely. -/
theorem fiftynine : Splitting 59 ![Ideal.span {(59 : 𝓞 K), θ - 4}, Ideal.span {(59 : 𝓞 K), θ - 13},
    Ideal.span {(59 : 𝓞 K), θ - 42}] ![1, 1, 1] ![1, 1, 1] := by
  have : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  have h := kummer (p := 59) θ gen (adjoin_top root gen) (fun i => lin (![4, 13, 42] i)) ![1, 1, 1]
    (by decide) (fun i => lin_ok 59 _)
    (fun i j h => by_contra fun ne => lin_ne 59 _ _ (mod_59 i j ne) h)
    (by
      rw [minpoly_eq root, map_eq 59 (h := lin 4 * lin 13 * lin 42) (k := X ^ 2 - 13 * X + 37)
        (by simp [f, lin]; ring)]
      simp [Fin.prod_univ_three])
  convert h using 1
  · funext i; fin_cases i <;> simp [lin_aeval]
  · funext i
    rw [lin_deg]; fin_cases i <;> rfl

end field

/-- The discriminant of `f`. -/
theorem f_discr : f.discr = -23 := by
  rw [discr_of_degree_eq_three (by rw [degree_eq_natDegree f_monic.ne_zero, f_deg]; rfl)]
  simp [f, coeff_X, coeff_one]

/-- `23` is the only prime number `p` for which `f` has a multiple root in a field of the
characteristic `p`. -/
theorem multiple_root {p : ℕ} (hp : p.Prime) (F : Type*) [Field F] [CharP F p] :
    (∃ a : F, 1 < (f.map (Int.castRingHom F)).rootMultiplicity a) ↔ p = 23 := by
  have ne : f.map (Int.castRingHom F) ≠ 0 := (f_monic.map _).ne_zero
  have iff (a : F) : 1 < (f.map (Int.castRingHom F)).rootMultiplicity a ↔
      a ^ 3 - a - 1 = 0 ∧ 3 * a ^ 2 - 1 = 0 := by
    rw [one_lt_rootMultiplicity_iff_isRoot ne]
    simp [f, IsRoot]; norm_num
  simp only [iff]
  constructor
  · rintro ⟨a, h, h'⟩
    -- the discriminant is a combination of `f` and its derivative
    have : ((23 : ℕ) : F) = 0 := by
      push_cast
      linear_combination (18 * a - 27) * h + (4 - a * (6 * a - 9)) * h'
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp ((CharP.cast_eq_zero_iff F p 23).mp this)
  · rintro rfl
    have : (23 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 23
    exact ⟨10, by linear_combination 43 * this, by linear_combination 13 * this⟩

/-- There is such a field: `ℚ(θ)` for a complex root `θ`. -/
theorem exists_field : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
    θ ^ 3 - θ - 1 = 0 ∧ IntermediateField.adjoin ℚ {(θ : K)} = ⊤ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f.map (Int.castRingHom ℂ)) (by
    rw [degree_map_eq_of_injective Int.cast_injective, degree_eq_natDegree f_monic.ne_zero, f_deg]
    norm_num)
  have hz : z ^ 3 - z - 1 = 0 := by simpa [f, IsRoot] using hz
  have int : IsIntegral ℤ z := ⟨f, f_monic, by simpa [f, eval₂_sub] using hz⟩
  have fin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z}) :=
    IntermediateField.adjoin.finiteDimensional int.tower_top
  have nf : NumberField (IntermediateField.adjoin ℚ {z}) := { }
  let g := IntermediateField.AdjoinSimple.gen ℚ z
  have gi : IsIntegral ℤ g := by
    refine ⟨f, f_monic, ?_⟩
    have : g ^ 3 - g - 1 = 0 := Subtype.ext (by simpa [g] using hz)
    simpa [f, eval₂_sub] using this
  refine ⟨_, _, nf, ⟨g, gi⟩, ?_, ?_⟩
  · apply RingOfIntegers.ext
    have : g ^ 3 - g - 1 = 0 := Subtype.ext (by simpa [g] using hz)
    exact this
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rfl

/-- nt.whole.eg-cubic-splitting, for every number field `K = ℚ(θ)` with `θ ^ 3 - θ - 1 = 0`. -/
theorem cubic_splitting (K : Type*) [Field K] [NumberField K] (θ : 𝓞 K)
    (root : θ ^ 3 - θ - 1 = 0) (gen : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) :
    minpoly ℤ θ = f ∧ finrank ℚ K = 3 ∧ Algebra.adjoin ℤ {θ} = ⊤ ∧
    -- the prime `2`
    ((∀ x : ZMod 2, x ^ 3 - x - 1 ≠ 0) ∧ Irreducible (f.map (Int.castRingHom (ZMod 2))) ∧
      (Ideal.span {(2 : 𝓞 K)}).IsPrime ∧ IsField (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) ∧
      Nat.card (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = 8 ∧
      Splitting 2 ![Ideal.span {(2 : 𝓞 K)}] ![1] ![3]) ∧
    -- the prime `5`
    Splitting 5 ![Ideal.span {(5 : 𝓞 K), θ - 2}, Ideal.span {(5 : 𝓞 K), θ ^ 2 + 2 * θ + 3}]
      ![1, 1] ![1, 2] ∧
    -- the prime `23`
    (Splitting 23 ![Ideal.span {(23 : 𝓞 K), θ - 3}, Ideal.span {(23 : 𝓞 K), θ - 10}]
        ![1, 2] ![1, 1] ∧
      f.discr = -23 ∧ ∀ p : ℕ, p.Prime → ∀ (F : Type) [Field F] [CharP F p],
        (∃ a : F, 1 < (f.map (Int.castRingHom F)).rootMultiplicity a) ↔ p = 23) ∧
    -- the prime `59`
    Splitting 59 ![Ideal.span {(59 : 𝓞 K), θ - 4}, Ideal.span {(59 : 𝓞 K), θ - 13},
      Ideal.span {(59 : 𝓞 K), θ - 42}] ![1, 1, 1] ![1, 1, 1] := by
  have h2 := two root gen
  have pr : (Ideal.span {(2 : 𝓞 K)}).IsPrime := (h2.2.1 0).1
  have mx := pr.isMaximal (by simp)
  exact ⟨minpoly_eq root, finrank_eq root gen, adjoin_top root gen,
    ⟨by decide, mod_two, pr, (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp mx,
      by simpa using (h2.2.1 0).2, h2⟩, five root gen,
    ⟨twentythree root gen, f_discr, fun p hp F => multiple_root hp F⟩, fiftynine root gen⟩

end Arche.Lessons.First.W8Whole.CubicSplitting
