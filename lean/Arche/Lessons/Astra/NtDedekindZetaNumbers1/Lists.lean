import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimeField
import Mathlib.Tactic
import Arche.Lessons.DedekindZeta.FalseZetaGalois
import Arche.Lessons.Frobenius.Cyclotomic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Arche.Lessons.Frobenius.Factorisation
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! Which lists of residue classes detect complete splitting?
The first two calculations use Frobenius in an algebraic closure of a prime field.
For the third, compare the quartic splitting field with every cyclotomic field by
Bauer's theorem. For each modulus we find arbitrarily large primes of both kinds
in the single class of 1. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaNumbers1.Lists
open Set Filter Polynomial
open NumberField Ideal Module IsDedekindDomain IntermediateField
open Arche.Lessons.DedekindZeta Split FalseZetaGalois
open Arche.Lessons.Frobenius
open scoped Pointwise ComplexConjugate

section Descent

/-- A set of roots in an extension is already visible over the prime field
exactly when Frobenius fixes all of it. Multiplicities do not enter the count. -/
lemma descent {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (A : Set (ZMod p)) (B : Set K) {n : ℕ} (hn : 0 < n) (hB : B.ncard = n)
    (h : ∀ a, a ∈ A ↔ algebraMap (ZMod p) K a ∈ B) :
    A.ncard = n ↔ ∀ b ∈ B, b ^ p = b := by
  let ι := algebraMap (ZMod p) K
  have sub : ι '' A ⊆ B := by rintro _ ⟨x, hx, rfl⟩; exact (h x).mp hx
  have size := ncard_image_of_injective A ι.injective
  simp_rw [← Subfield.mem_bot_iff_pow_eq_self K p, Subfield.bot_eq_of_zmod_algebra p]
  constructor
  · intro ha b hb
    have e : ι '' A = B := eq_of_subset_of_ncard_le sub (by rw [size, ha, hB])
      (finite_of_ncard_pos (hB.symm ▸ hn))
    obtain ⟨x, _, rfl⟩ := (show b ∈ ι '' A by rw [e]; exact hb)
    exact ⟨x, rfl⟩
  · intro hall
    have e : ι '' A = B := Subset.antisymm sub fun b hb => by
      obtain ⟨x, hx⟩ := hall b hb
      exact ⟨x, (h x).mpr (hx.symm ▸ hb), hx⟩
    rw [← size, e, hB]

variable {K : Type*} [Field K]

/-- Equality of the two traces means equality up to inversion. -/
lemma sumInv_eq {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    u + u⁻¹ = v + v⁻¹ ↔ u = v ∨ u * v = 1 := by
  constructor
  · intro h
    have e : (u - v) * (u * v - 1) = 0 := by
      field_simp at h
      linear_combination h
    rwa [mul_eq_zero, sub_eq_zero, sub_eq_zero] at e
  · rintro (rfl | h)
    · rfl
    · have : u = v⁻¹ := by field_simp; exact h
      rw [this, inv_inv, add_comm]

lemma ninth_root {u : K} (h : IsPrimitiveRoot u 9) :
    (u + u⁻¹) ^ 3 - 3 * (u + u⁻¹) + 1 = 0 := by
  have hn := h.ne_zero (by decide)
  have hc : u ^ 3 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  field_simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hc)
  rw [mul_zero]
  linear_combination h.pow_eq_one

lemma trace_powers {u : K} (h : IsPrimitiveRoot u 9) (i j : ℕ) :
    u ^ i + (u ^ i)⁻¹ = u ^ j + (u ^ j)⁻¹ ↔ i % 9 = j % 9 ∨ 9 ∣ i + j := by
  have hn := h.ne_zero (by decide)
  rw [sumInv_eq (pow_ne_zero i hn) (pow_ne_zero j hn), ← pow_add,
    h.pow_eq_one_iff_dvd, (h.isOfFinOrder (by decide)).pow_inj_mod, ← h.eq_orderOf]

end Descent

section Cubic

variable {K : Type*} [Field K]

/-- Three distinct traces exhaust the cubic, by its degree. -/
lemma cubic_roots {u : K} (h : IsPrimitiveRoot u 9) :
    {x : K | x ^ 3 - 3 * x + 1 = 0} =
      {u + u⁻¹, u ^ 2 + (u ^ 2)⁻¹, u ^ 4 + (u ^ 4)⁻¹} ∧
    {x : K | x ^ 3 - 3 * x + 1 = 0}.ncard = 3 := by
  let f : K[X] := X ^ 3 - 3 * X + 1
  have hd : f.natDegree = 3 := by unfold f; compute_degree!
  have hf : f ≠ 0 := by intro hf; simp [hf] at hd
  have he : {x : K | x ^ 3 - 3 * x + 1 = 0} = f.rootSet K := by
    ext x; simp [mem_rootSet, hf, f]
  let T : Set K := {u + u⁻¹, u ^ 2 + (u ^ 2)⁻¹, u ^ 4 + (u ^ 4)⁻¹}
  have sub : T ⊆ {x : K | x ^ 3 - 3 * x + 1 = 0} := by
    rintro x (rfl | rfl | rfl)
    · exact ninth_root h
    · exact ninth_root (h.pow_of_coprime 2 (by decide))
    · exact ninth_root (h.pow_of_coprime 4 (by decide))
  have ne12 := (trace_powers h 1 2).not.mpr (by decide)
  have ne14 := (trace_powers h 1 4).not.mpr (by decide)
  have ne24 := (trace_powers h 2 4).not.mpr (by decide)
  rw [pow_one] at ne12 ne14
  have hc : T.ncard = 3 := by
    unfold T
    rw [ncard_insert_of_notMem (by simp [ne12, ne14]),
      ncard_insert_of_notMem (by simp [ne24]), ncard_singleton]
  have e : T = {x : K | x ^ 3 - 3 * x + 1 = 0} := by
    rw [he] at sub ⊢
    exact eq_of_subset_of_ncard_le sub (by rw [hc, ← hd]; exact ncard_rootSet_le f K)
  exact ⟨e.symm, by rw [← e, hc]⟩

lemma trace_frob {p : ℕ} [Fact p.Prime] [CharP K p] {u : K} (h : IsPrimitiveRoot u 9) :
    (u + u⁻¹) ^ p = u + u⁻¹ ↔ p % 9 = 1 ∨ p % 9 = 8 := by
  have e := trace_powers h p 1
  rw [pow_one] at e
  rw [add_pow_char, inv_pow, e]
  omega

theorem cubic {p : ℕ} [Fact p.Prime] (hp : 9 < p) :
    {x : ZMod p | x ^ 3 - 3 * x + 1 = 0}.ncard = 3 ↔ p % 9 = 1 ∨ p % 9 = 8 := by
  let F := AlgebraicClosure (ZMod p)
  have : NeZero ((9 : ℕ) : ZMod p) :=
    NeZero.of_not_dvd _ (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F 9
  obtain ⟨he, hc⟩ := cubic_roots hu
  rw [descent _ _ (by decide) hc (fun x => by
    simp only [mem_ofPred_eq]
    rw [← (algebraMap (ZMod p) F).injective.eq_iff]
    simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero,
      show (3 : ZMod p) = 1 + 1 + 1 by ring, show (3 : F) = 1 + 1 + 1 by ring]), he]
  constructor
  · intro h
    exact (trace_frob (p := p) hu).mp (h _ (mem_insert _ _))
  · rintro h x (rfl | rfl | rfl)
    · exact (trace_frob (p := p) hu).mpr h
    · exact (trace_frob (p := p) (hu.pow_of_coprime 2 (by decide))).mpr h
    · exact (trace_frob (p := p) (hu.pow_of_coprime 4 (by decide))).mpr h

end Cubic

section Eighth

variable {K : Type*} [Field K]

lemma fourth_rootset (a : K) :
    {x : K | x ^ 4 = a} = (X ^ 4 - C a).rootSet K := by
  ext x
  rw [mem_rootSet, and_iff_right (monic_X_pow_sub_C a (by decide : (4 : ℕ) ≠ 0)).ne_zero]
  simp [sub_eq_zero]

lemma fourth_roots {a : K} (ha : a ≠ 0) (h4 : ((4 : ℕ) : K) ≠ 0)
    (hs : (X ^ 4 - C a).Splits) : {x : K | x ^ 4 = a}.ncard = 4 := by
  have he := fourth_rootset a
  have sp : ((X ^ 4 - C a).map (algebraMap K K)).Splits := by simpa using hs
  rw [he, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (separable_X_pow_sub_C a h4 ha) sp, natDegree_X_pow_sub_C]

lemma fourth_upper (a : K) : {x : K | x ^ 4 = a}.Finite ∧ {x : K | x ^ 4 = a}.ncard ≤ 4 := by
  have he := fourth_rootset a
  rw [he]
  exact ⟨toFinite _, (ncard_rootSet_le (X ^ 4 - C a) K).trans_eq (natDegree_X_pow_sub_C a)⟩

theorem eighth {p : ℕ} [Fact p.Prime] (hp : 8 < p) :
    {x : ZMod p | x ^ 4 + 1 = 0}.ncard = 4 ↔ p % 8 = 1 := by
  let F := AlgebraicClosure (ZMod p)
  have : NeZero ((8 : ℕ) : ZMod p) :=
    NeZero.of_not_dvd _ (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hn : NeZero ((4 : ℕ) : F) :=
    NeZero.of_not_dvd _ (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 4 < p))
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F 8
  have hc := fourth_roots (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) hn.out
    (IsAlgClosed.splits _)
  rw [descent _ _ (by decide) hc (fun x => by
    simp only [mem_ofPred_eq, eq_neg_iff_add_eq_zero]
    rw [← (algebraMap (ZMod p) F).injective.eq_iff]
    simp)]
  constructor
  · intro h
    have hu4 : u ^ 4 = -1 := IsPrimitiveRoot.eq_neg_one_of_two_right
      (hu.pow (by decide) (show 8 = 4 * 2 by decide))
    have fix : u ^ p = u ^ 1 := by rw [pow_one]; exact h u hu4
    rw [(hu.isOfFinOrder (by decide)).pow_inj_mod, ← hu.eq_orderOf] at fix
    exact fix
  · intro h x hx
    have h8 : x ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, show x ^ 4 = -1 from hx]; norm_num
    exact (pow_eq_pow_of_modEq (show p ≡ 1 [MOD 8] from h) h8).trans (pow_one x)

end Eighth

section Bridge

variable (L : Type*) [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]
    {P : HeightOneSpectrum (𝓞 ℚ)}

omit [Fact p.Prime] in
/-- In the two conventions for rational primes, extending the ideal to the
ring of integers of L gives the same principal ideal. -/
lemma extend_prime (hN : absNorm P.asIdeal = p) :
    P.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 L)) = span {(p : 𝓞 L)} := by
  rw [(prime_norm P).2, hN, map_span, Set.image_singleton, map_natCast]

omit [Fact p.Prime] in
/-- Counting primes above P is equivalent to factoring (p) into that many
distinct prime ideals. -/
lemma split_product (hN : absNorm P.asIdeal = p) :
    P ∈ Spl ℚ L ↔ (∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧
      (∀ Q ∈ T, Q.IsPrime) ∧ span {(p : 𝓞 L)} = ∏ Q ∈ T, Q) := by
  classical
  have := P.isPrime.isMaximal P.ne_bot
  constructor
  · intro hs
    have e := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) (p := P.asIdeal) P.ne_bot
    rw [extend_prime L hN] at e
    refine ⟨(P.asIdeal.primesOver (𝓞 L)).toFinset, ?_, ?_, e.trans ?_⟩
    · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hs
    · intro Q hQ; exact (Set.mem_toFinset.mp hQ).1
    · exact Finset.prod_congr rfl fun Q hQ => by
        rw [((mem_spl_iff ℚ L P).mp hs _ (Set.mem_toFinset.mp hQ)).1, pow_one]
  · rintro ⟨T, hc, hq, fac⟩
    have sub : (T : Set (Ideal (𝓞 L))) ⊆ P.asIdeal.primesOver (𝓞 L) := by
      intro Q hQ
      refine ⟨hq Q hQ, (Ideal.liesOver_iff_dvd_map (hq Q hQ).ne_top).mpr ?_⟩
      rw [extend_prime L hN, fac]
      exact Finset.dvd_prod_of_mem _ hQ
    have h := ncard_le_ncard sub (finite_over ℚ L P)
    rw [Set.ncard_coe_finset, hc] at h
    exact le_antisymm (card_over ℚ L P).2 h

lemma split_cyclo {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ L]
    (hN : absNorm P.asIdeal = p) (hp : m < p) :
    P ∈ Spl ℚ L ↔ p ≡ 1 [MOD m] := by
  rw [split_product L hN]
  exact Arche.Lessons.Frobenius.Cyclotomic.split_iff (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hp)

end Bridge

section Reduction

/-- The quartic over the rationals. -/
def quartic : ℚ[X] := X ^ 4 - C 2

lemma quartic_sep : quartic.Separable :=
  separable_X_pow_sub_C _ (by norm_num) (by norm_num)

variable {L : Type*} [Field L] [NumberField L] [IsSplittingField ℚ L quartic]

omit [IsSplittingField ℚ L quartic] in
lemma lift_fourth {x : L} (hx : x ^ 4 = 2) :
    ∃ a : 𝓞 L, (a : L) = x ∧ a ^ 4 = 2 := by
  have int : IsIntegral ℤ x :=
    ⟨X ^ 4 - C 2, monic_X_pow_sub_C _ (by decide), by norm_num [hx]⟩
  let a : 𝓞 L := ⟨x, int⟩
  refine ⟨a, rfl, ?_⟩
  apply IsFractionRing.injective (𝓞 L) L
  rw [map_pow, map_ofNat]
  exact hx

lemma integral_card (L : Type*) [Field L] [NumberField L] [IsSplittingField ℚ L quartic] :
    {a : 𝓞 L | a ^ 4 = 2}.ncard = 4 := by
  have eq : (algebraMap (𝓞 L) L) '' {a : 𝓞 L | a ^ 4 = 2} = {x : L | x ^ 4 = 2} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      change a ^ 4 = 2 at ha
      change (algebraMap (𝓞 L) L a) ^ 4 = 2
      rw [← map_pow, ha, map_ofNat]
    · intro hx
      obtain ⟨a, hax, ha⟩ := lift_fourth hx
      exact ⟨a, ha, hax⟩
  rw [← ncard_image_of_injective _ (IsFractionRing.injective (𝓞 L) L), eq]
  apply fourth_roots (by norm_num) (by norm_num)
  simpa [quartic, map_ofNat] using IsSplittingField.splits L quartic

/-- Reduction is injective on the four roots, since the reduced polynomial
is separable. Thus the residue field contains exactly their four images. -/
lemma reduce_fourth {k : Type*} [Field k] (r : 𝓞 L →+* k)
    (h2 : (2 : k) ≠ 0) (h4 : ((4 : ℕ) : k) ≠ 0) :
    {z : k | z ^ 4 = 2}.ncard = 4 ∧ Set.InjOn r {a : 𝓞 L | a ^ 4 = 2} := by
  let A := {a : 𝓞 L | a ^ 4 = 2}
  let B := {z : k | z ^ 4 = 2}
  have inj : Set.InjOn r A := by
    intro a ha b hb e
    have sep : ((X ^ 4 - C 2 : (𝓞 L)[X]).map r).Separable := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]
      exact separable_X_pow_sub_C _ h4 h2
    exact Arche.Lessons.Frobenius.Shared.roots_stay_different r sep
      (by simp [show a ^ 4 = 2 from ha]) (by simp [show b ^ 4 = 2 from hb]) e
  have card : A.ncard = 4 := integral_card L
  have fin : A.Finite := finite_of_ncard_pos (by rw [card]; decide)
  have sub : r '' A ⊆ B := by
    rintro _ ⟨a, ha, rfl⟩
    change r a ^ 4 = 2
    rw [← map_pow, show a ^ 4 = 2 from ha, map_ofNat]
  have hi := ncard_le_ncard sub (fourth_upper (2 : k)).1
  rw [(ncard_image_iff fin).mpr inj, card] at hi
  exact ⟨le_antisymm (fourth_upper (2 : k)).2 hi, inj⟩

end Reduction

section Quartic

variable (L : Type*) [Field L] [NumberField L] [IsSplittingField ℚ L quartic]

omit [IsSplittingField ℚ L quartic] in
/-- Every element of the decomposition group fixes a root if its
reduction belongs to the prime field. -/
lemma fix_red {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [CharP (𝓞 L ⧸ Q) p] (σ : Gal(L/ℚ)) (hσ : σ • Q = Q)
    {a : 𝓞 L} (ha : Ideal.Quotient.mk Q a ^ p = Ideal.Quotient.mk Q a) :
    Ideal.Quotient.mk Q (σ • a) = Ideal.Quotient.mk Q a := by
  let := Ideal.Quotient.field Q
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p (𝓞 L ⧸ Q)).mp
    ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr ha)
  have diff : a - n ∈ Q := Ideal.Quotient.eq.mp ((map_intCast _ n).trans hn).symm
  have move := Ideal.smul_mem_pointwise_smul σ _ Q diff
  rw [hσ, Element.act_sub] at move
  have fixed : σ • (n : 𝓞 L) = (n : 𝓞 L) :=
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) σ) n
  rw [fixed] at move
  exact (Ideal.Quotient.eq.mpr move).trans ((map_intCast _ n).trans hn)

/-- For a prime p > 4, the four roots
are visible modulo p exactly at the completely split primes of the
splitting field. -/
theorem quartic_split {P : HeightOneSpectrum (𝓞 ℚ)} {p : ℕ} [Fact p.Prime]
    (hN : absNorm P.asIdeal = p) (hp : 4 < p) :
    {x : ZMod p | x ^ 4 = 2}.ncard = 4 ↔ P ∈ Spl ℚ L := by
  classical
  have gal : IsGalois ℚ L := IsGalois.of_separable_splitting_field quartic_sep
  have maxP := P.isPrime.isMaximal P.ne_bot
  obtain ⟨⟨Q, hQ⟩⟩ := P.asIdeal.nonempty_primesOver (S := 𝓞 L)
  have hOver := hQ.2
  have pr := hQ.1
  have q0 : Q ≠ ⊥ := ne_bot_of_mem_primesOver P.ne_bot hQ
  have mx := pr.isMaximal q0
  have mem : (p : 𝓞 L) ∈ Q := by
    have d := (Ideal.liesOver_iff_dvd_map pr.ne_top).mp hQ.2
    rw [extend_prime L hN] at d
    exact Ideal.le_of_dvd d (mem_span_singleton_self _)
  let := Ideal.Quotient.field Q
  let k := 𝓞 L ⧸ Q
  have cp : CharP k p := Arche.Lessons.Frobenius.Shared.charP_quotient L p Q pr.ne_top mem
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let r : 𝓞 L →+* k := Ideal.Quotient.mk Q
  have h2 : (2 : k) ≠ 0 := by
    have hn : NeZero ((2 : ℕ) : k) := NeZero.of_not_dvd _ (Nat.not_dvd_of_pos_of_lt
      (by decide) (by omega : 2 < p))
    exact_mod_cast hn.out
  have h4 : NeZero ((4 : ℕ) : k) :=
    NeZero.of_not_dvd _ (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  obtain ⟨cb, inj⟩ := reduce_fourth r h2 h4.out
  rw [descent _ _ (by decide) cb (fun x => by
    simp only [mem_ofPred_eq]
    rw [← (algebraMap (ZMod p) k).injective.eq_iff, map_pow, map_ofNat])]
  constructor
  · intro fixes
    have bot : MulAction.stabilizer Gal(L/ℚ) Q = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ => ?_
      have e : σ.toAlgHom = AlgHom.id ℚ L := by
        apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L quartic)
        intro x hx
        have hx' := aeval_eq_zero_of_mem_rootSet hx
        simp [quartic, map_ofNat, sub_eq_zero] at hx'
        obtain ⟨a, rfl, ha⟩ := lift_fourth hx'
        have ha' : r a ^ 4 = 2 := by rw [← map_pow, ha, map_ofNat]
        have eq := fix_red L Q σ hσ (fixes (r a) ha')
        have moved : (σ • a) ^ 4 = 2 := by
          let ψ := MulSemiringAction.toRingHom _ (𝓞 L) σ
          change (ψ a) ^ 4 = 2
          rw [← map_pow, ha, map_ofNat]
        have eq' : σ • a = a := inj moved ha eq
        exact congrArg (algebraMap (𝓞 L) L) eq'
      exact AlgEquiv.ext fun x => DFunLike.congr_fun e x
    have d := Split.card_decomposition ℚ L P hQ
    rw [bot, Subgroup.card_bot] at d
    refine (mem_spl_iff ℚ L P).mpr fun Q' hQ' => ?_
    have := hQ'.1
    have := hQ'.2
    rw [ramificationIdx_eq_of_isGaloisGroup P.asIdeal Q' Q Gal(L/ℚ),
      inertiaDeg_eq_of_isGaloisGroup P.asIdeal Q' Q Gal(L/ℚ)]
    exact mul_eq_one.mp d.symm
  · intro hs z _
    have hf := ((mem_spl_iff ℚ L P).mp hs _ hQ).2
    have hc : Nat.card k = p := by
      rw [← Factorisation.absNorm_eq, ← absNorm_pow_inertiaDeg P.asIdeal Q, hf, pow_one, hN]
    have : Finite k := Ring.HasFiniteQuotients.finiteQuotient q0
    have : Fintype k := Fintype.ofFinite k
    simpa [← Nat.card_eq_fintype_card, hc] using FiniteField.pow_card z

end Quartic

section Kummer

/-- Eisenstein at 2 over the integers, followed by Gauss's lemma. -/
lemma quartic_irreducible : Irreducible quartic := by
  let f : ℤ[X] := X ^ 4 - C 2
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : f.IsEisensteinAt (span {(2 : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.leadingCoeff, mem_span_singleton]; decide
    · intro i hi
      have d : f.natDegree = 4 := natDegree_X_pow_sub_C _
      rw [d] at hi
      unfold f
      rw [mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (by omega)]
      split <;> decide
    · rw [span_singleton_pow, mem_span_singleton]
      norm_num [f]
  have hp : (span {(2 : ℤ)}).IsPrime := (span_singleton_prime (by decide)).mpr
    (by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two)
  have hi := he.irreducible hp hm.isPrimitive (by unfold f; rw [natDegree_X_pow_sub_C]; decide)
  simpa [f, quartic, map_ofNat] using
    (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi

lemma min_quartic {K : Type*} [Field K] [CharZero K] {x : K} (hx : x ^ 4 = 2) :
    minpoly ℚ x = quartic := by
  exact (minpoly.eq_of_irreducible_of_monic quartic_irreducible
    (by simp [quartic, hx, map_ofNat]) (monic_X_pow_sub_C _ (by decide))).symm

/-- A cyclotomic field cannot contain all the roots of the quartic.
Complex conjugation fixes the positive real root but moves its conjugate iβ. -/
lemma not_cyclo {m : ℕ} [NeZero m] (M : IntermediateField ℚ ℂ)
    [IsCyclotomicExtension {m} ℚ M] :
    ¬ IntermediateField.adjoin ℚ (quartic.rootSet ℂ) ≤ M := by
  intro le
  have : NumberField M := IsCyclotomicExtension.numberField {m} ℚ M
  have := IsCyclotomicExtension.isGalois {m} ℚ M
  have mem (z : ℂ) (hz : z ^ 4 = 2) : z ∈ M := by
    refine le (IntermediateField.subset_adjoin ℚ _ ?_)
    rw [mem_rootSet, and_iff_right quartic_irreducible.ne_zero]
    simp [quartic, hz, map_ofNat]
  let b := Real.sqrt (Real.sqrt 2)
  have hb : b ^ 4 = 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    exact (congrArg (· ^ 2) (Real.sq_sqrt (Real.sqrt_nonneg (2 : ℝ)))).trans
      (Real.sq_sqrt (by norm_num))
  have hb' : (b : ℂ) ^ 4 = 2 := by exact_mod_cast hb
  have hi : (Complex.I * b) ^ 4 = 2 := by rw [mul_pow, hb', Complex.I_pow_four, one_mul]
  let x : M := ⟨b, mem _ hb'⟩
  let y : M := ⟨Complex.I * b, mem _ hi⟩
  have hx : x ^ 4 = 2 := by
    apply (algebraMap M ℂ).injective; rw [map_pow, map_ofNat]; exact hb'
  have hy : y ^ 4 = 2 := by
    apply (algebraMap M ℂ).injective; rw [map_pow, map_ofNat]; exact hi
  have hc : IsConjRoot ℚ y x := (min_quartic hy).trans (min_quartic hx).symm
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  let c := Complex.conjAe.restrictScalars ℚ
  let τ := c.restrictNormal M
  have body (z : M) : (τ z : ℂ) = conj (z : ℂ) := c.restrictNormal_commutes M z
  have fix : τ x = x := Subtype.ext ((body x).trans (Complex.conj_ofReal b))
  have comm : τ * σ = σ * τ := by
    apply (IsCyclotomicExtension.Rat.galEquivZMod m M).injective
    rw [map_mul, map_mul, mul_comm]
  have fix' : τ y = y := by
    rw [← hσ, ← AlgEquiv.mul_apply, comm, AlgEquiv.mul_apply, fix]
  have e := body y
  rw [fix'] at e
  change Complex.I * b = conj (Complex.I * b) at e
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal] at e
  have hb0 : (b : ℂ) ≠ 0 := by intro h; rw [h] at hb'; norm_num at hb'
  exact Complex.I_ne_zero (by linear_combination (mul_right_cancel₀ hb0 e) / 2)

end Kummer

section Pairs

/-- The norms of distinct primes of the rationals are distinct. -/
lemma large_norm {S : Set (HeightOneSpectrum (𝓞 ℚ))} (h : S.Infinite) (N : ℕ) :
    ∃ P ∈ S, N < absNorm P.asIdeal := by
  let f := fun P : HeightOneSpectrum (𝓞 ℚ) => absNorm P.asIdeal
  have inj : Function.Injective f := fun _ _ he => norm_injective he
  obtain ⟨_, ⟨P, hP, rfl⟩, gt⟩ := (h.image inj.injOn).exists_gt N
  exact ⟨P, hP, gt⟩

/-- For every cyclotomic field, arbitrarily large rational primes split
there and in the quartic splitting field, and arbitrarily large ones
split there but fail to split in the quartic splitting field. -/
lemma both_types (m : ℕ) [NeZero m] (N : ℕ) :
    (∃ p : ℕ, N < p ∧ p.Prime ∧ (p : ZMod m) = 1 ∧ {x : ZMod p | x ^ 4 = 2}.ncard = 4) ∧
    (∃ p : ℕ, N < p ∧ p.Prime ∧ (p : ZMod m) = 1 ∧ {x : ZMod p | x ^ 4 = 2}.ncard ≠ 4) := by
  let L := IntermediateField.adjoin ℚ (quartic.rootSet ℂ)
  have sp : IsSplittingField ℚ L quartic :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have fd : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L quartic
  have nl : NumberField L := NumberField.of_module_finite ℚ L
  have gl : IsGalois ℚ L := IsGalois.of_separable_splitting_field quartic_sep
  let M := ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯
  have hM : IsCyclotomicExtension {m} ℚ M := (Arche.Lessons.Frobenius.Cyclotomic.complex m).1
  have nm : NumberField M := (Arche.Lessons.Frobenius.Cyclotomic.complex m).2
  have gm := IsCyclotomicExtension.isGalois {m} ℚ M
  let E := (L ⊔ M : IntermediateField ℚ ℂ)
  have ne : NumberField E := NumberField.of_module_finite ℚ E
  have both : (Spl ℚ L ∩ Spl ℚ M).Infinite := by
    rw [← spl_sup L M]
    intro fin
    have e := (spl_isLogSum ℚ E).hasDensity.unique (Primes.density_finite fin)
    have pos : 0 < (1 : ℝ) / finrank ℚ E := div_pos one_pos (Nat.cast_pos.mpr finrank_pos)
    exact pos.ne' e
  have miss : (Spl ℚ M \ Spl ℚ L).Infinite := fun fin =>
    not_cyclo (m := m) M ((bauer L M).mpr fin)
  have congr (P : HeightOneSpectrum (𝓞 ℚ)) (h : P ∈ Spl ℚ M) (hgt : m < absNorm P.asIdeal) :
      (absNorm P.asIdeal : ZMod m) = 1 := by
    have : Fact (absNorm P.asIdeal).Prime := ⟨(prime_norm P).1⟩
    rw [← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff]
    exact (split_cyclo M (P := P) rfl hgt).mp h
  constructor
  · obtain ⟨P, ⟨hL, hM'⟩, h⟩ := large_norm both (N + m + 4)
    have : Fact (absNorm P.asIdeal).Prime := ⟨(prime_norm P).1⟩
    exact ⟨_, by omega, (prime_norm P).1, congr P hM' (by omega),
      (quartic_split L (P := P) rfl (by omega)).mpr hL⟩
  · obtain ⟨P, ⟨hM', hL⟩, h⟩ := large_norm miss (N + m + 4)
    have : Fact (absNorm P.asIdeal).Prime := ⟨(prime_norm P).1⟩
    exact ⟨_, by omega, (prime_norm P).1, congr P hM' (by omega),
      (quartic_split L (P := P) rfl (by omega)).not.mpr hL⟩

end Pairs

section Conclusion

/-- The answer to x.nt.dedekind-zeta.which-lists. On the natural
numbers, “eventually” at infinity omits only a finite initial segment.
Each count is the cardinality of a set of distinct solutions. -/
theorem certificate :
    (∀ᶠ p : ℕ in atTop, p.Prime →
      ({x : ZMod p | x ^ 3 - 3 * x + 1 = 0}.ncard = 3 ↔ p % 9 = 1 ∨ p % 9 = 8)) ∧
    (∀ᶠ p : ℕ in atTop, p.Prime →
      ({x : ZMod p | x ^ 4 + 1 = 0}.ncard = 4 ↔ p % 8 = 1)) ∧
    ¬ ∃ m : ℕ, 0 < m ∧ ∃ R : Set (ZMod m), ∀ᶠ p : ℕ in atTop, p.Prime →
      ({x : ZMod p | x ^ 4 = 2}.ncard = 4 ↔ (p : ZMod m) ∈ R) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 9] with p h hp
    have : Fact p.Prime := ⟨hp⟩
    exact cubic h
  · filter_upwards [eventually_gt_atTop 8] with p h hp
    have : Fact p.Prime := ⟨hp⟩
    exact eighth h
  · rintro ⟨m, hm, R, he⟩
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    obtain ⟨⟨p, gp, hp, cp, yes⟩, ⟨q, gq, hq, cq, no⟩⟩ := both_types m N
    have mem := (hN p gp.le hp).mp yes
    rw [cp, ← cq] at mem
    exact no ((hN q gq.le hq).mpr mem)

end Conclusion

end Arche.Lessons.Astra.NtDedekindZetaNumbers1.Lists
