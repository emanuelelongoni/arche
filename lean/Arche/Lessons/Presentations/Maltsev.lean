import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Tactic

namespace Arche.Lessons.Presentations.Maltsev
open Matrix

section residue

/-- The ring `ℤ[1/m]` inside `ℚ`. -/
abbrev B (m : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(m : ℚ)⁻¹}

lemma ratMem {m : ℕ} (hm : m ≠ 0) (r : ℚ) (h : r.den ∣ m) : r ∈ B m := by
  obtain ⟨c, hc⟩ := h
  have e : r = ((r.num * c : ℤ) : ℚ) * (m : ℚ)⁻¹ := by
    have h1 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have h2 : (c : ℚ) ≠ 0 := by
      rintro h; exact hm (by simp [hc, show c = 0 by exact_mod_cast h])
    rw [hc]
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (intCast_mem _ _) (Algebra.subset_adjoin (Set.mem_singleton _))

lemma denominators {m : ℕ} (hm : m ≠ 0) (y : ℚ) (hy : y ∈ B m) :
    ∃ (N : ℕ) (z : ℤ), (m : ℚ) ^ N * y = z := by
  have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, 1, by simp [h0]⟩
  | algebraMap r => exact ⟨0, r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, u, hu⟩ := hx
    obtain ⟨b, v, hv⟩ := hy
    refine ⟨a + b, m ^ b * u + m ^ a * v, ?_⟩
    push_cast
    rw [← hu, ← hv]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, u, hu⟩ := hx
    obtain ⟨b, v, hv⟩ := hy
    refine ⟨a + b, u * v, ?_⟩
    push_cast
    rw [← hu, ← hv]; ring

/-- Multiply the integral equation of `x` of degree `k` by the power `k - 1` of `1/x`. -/
lemma clear (A : Subalgebra ℤ ℚ) (x : ℚ) (hx : x ≠ 0) (inv : x⁻¹ ∈ A) (int : IsIntegral A x) :
    x ∈ A := by
  obtain ⟨p, monic, hp⟩ := int
  rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    monic.coeff_natDegree, one_smul] at hp
  rcases hk : p.natDegree with _ | j
  · simp [hk] at hp
  · rw [hk] at hp
    have e : x = -∑ i ∈ Finset.range (j + 1), (p.coeff i : ℚ) * x⁻¹ ^ (j - i) := by
      have h1 : x = x ^ (j + 1) * x⁻¹ ^ j := by
        rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
      rw [eq_neg_of_add_eq_zero_right hp, neg_mul, Finset.sum_mul] at h1
      conv_lhs => rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Algebra.smul_def, mul_assoc, Nat.add_sub_cancel_left, pow_add, ← mul_assoc (x ^ i),
        ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]
      rfl
    rw [e]
    exact neg_mem (sum_mem fun i _ => mul_mem (p.coeff i).2 (pow_mem inv _))

variable (F : Type*) [Field F] [Algebra.FiniteType ℤ F]

/-- A field of characteristic `0` is not finitely generated as a ring. -/
lemma noCharZero [CharZero F] : False := by
  classical
  -- Zariski: finite degree over `ℚ`
  have : Algebra.FiniteType ℚ F := Algebra.FiniteType.of_restrictScalars_finiteType ℤ ℚ F
  have : Module.Finite ℚ F := finite_of_finite_type_of_isJacobsonRing ℚ F
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ F).out
  -- a common denominator of the coefficients of the monic equations
  let m : ℕ := ∏ x ∈ s, ∏ i ∈ (minpoly ℚ x).support, ((minpoly ℚ x).coeff i).den
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_nz _
  -- the generators, and so `F`, are integral over `ℤ[1/m]`
  have gen : ∀ x ∈ s, IsIntegral (B m) x := by
    intro x hx
    have mon : (minpoly ℚ x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have lift : minpoly ℚ x ∈ Polynomial.lifts (algebraMap (B m) ℚ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      by_cases hi : (minpoly ℚ x).coeff i = 0
      · exact ⟨0, by simp [hi]⟩
      · exact ⟨⟨_, ratMem hm _ ((Finset.dvd_prod_of_mem _ (Polynomial.mem_support_iff.mpr hi)).trans
          (Finset.dvd_prod_of_mem (fun x => ∏ i ∈ (minpoly ℚ x).support,
            ((minpoly ℚ x).coeff i).den) hx))⟩, rfl⟩
    obtain ⟨q, hq, -, monq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic lift mon
    refine ⟨q, monq, ?_⟩
    have := minpoly.aeval ℚ x
    rwa [← hq, Polynomial.aeval_map_algebraMap] at this
  have int : ∀ x : F, IsIntegral (B m) x := by
    intro x
    have hx : x ∈ Algebra.adjoin ℤ (s : Set F) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact gen x hx
    | algebraMap r => simpa using isIntegral_algebraMap (R := B m) (A := F) (x := (r : B m))
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  -- a prime that does not divide `m`
  obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes (m + 1)
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast pq.ne_zero
  have iq : IsIntegral (B m) (q : ℚ)⁻¹ := by
    have := int (algebraMap ℚ F (q : ℚ)⁻¹)
    exact isIntegral_algebraMap_iff.mp this
  have mem := clear (B m) _ (inv_ne_zero q0) (by simp) iq
  obtain ⟨N, z, hz⟩ := denominators hm _ mem
  have e : (m : ℤ) ^ N = z * q := by
    have : (m : ℚ) ^ N = z * q := by rw [← hz]; field_simp
    exact_mod_cast this
  have d : q ∣ m ^ N := by
    have : (q : ℤ) ∣ ((m ^ N : ℕ) : ℤ) := ⟨z, by push_cast; rw [e]; ring⟩
    exact_mod_cast this
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pq.dvd_of_dvd_pow d)
  omega

/-- Step 1. A field that is finitely generated as a ring is finite. -/
theorem finiteField : Finite F := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with pp | rfl
  · have : Fact p.Prime := ⟨pp⟩
    let : Algebra (ZMod p) F := ZMod.algebra F p
    have : Algebra.FiniteType (ZMod p) F :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) F
    have : Module.Finite (ZMod p) F := finite_of_finite_type_of_isJacobsonRing (ZMod p) F
    exact Module.finite_of_finite (ZMod p)
  · have : CharZero F := CharP.charP_to_charZero F
    exact (noCharZero F).elim

/-- Step 1, for the residue fields of a finitely generated ring. -/
theorem residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R] (m : Ideal R) [m.IsMaximal] :
    Finite (R ⧸ m) := by
  have : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m).toIntAlgHom Ideal.Quotient.mk_surjective
  exact @finiteField (R ⧸ m) (Ideal.Quotient.field m) this

end residue

/-! Steps 2 to 5 use only this: a group `G` with an injective homomorphism to the invertible
matrices over a domain `R` that is finitely generated as a ring. -/

section ring
universe u
variable {n : ℕ} {R : Type u} [CommRing R]

/-- Reduction of the entries modulo an ideal. -/
abbrev red (m : Ideal R) : GL (Fin n) R →* GL (Fin n) (R ⧸ m) :=
  GeneralLinearGroup.map (Ideal.Quotient.mk m)

lemma red_eq_one {m : Ideal R} {A : GL (Fin n) R} :
    red m A = 1 ↔ ∀ i j, (A.val - 1) i j ∈ m := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
  by_cases h : i = j <;> simp [red, Matrix.one_apply, h]

/-- `R[1/a]` is finitely generated as a ring if `R` is. -/
lemma away [Algebra.FiniteType ℤ R] (a : R) :
    @Algebra.FiniteType ℤ (Localization.Away a) _ _ (Ring.toIntAlgebra _) := by
  have : Algebra.FiniteType R (Localization.Away a) := inferInstance
  convert Algebra.FiniteType.trans (R := ℤ) (S := R) (A := Localization.Away a) inferInstance this
  exact Subsingleton.elim _ _

lemma awayResidue [Algebra.FiniteType ℤ R] (a : R) (m : Ideal (Localization.Away a))
    [m.IsMaximal] : Finite (Localization.Away a ⧸ m) := @residue _ _ (away a) m _

/-- The binomial expansion of `(1 + N) ^ l` up to a multiple of `N ^ 2`. -/
lemma expand (N : Matrix (Fin n) (Fin n) R) (l : ℕ) :
    ∃ X, (1 + N) ^ l = 1 + (l : R) • N + N * N * X := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨X + X * N + (l : R) • 1, ?_⟩
    rw [pow_succ, hX]
    push_cast
    simp only [add_smul, one_smul, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    abel

/-- The computation in the local ring: a matrix `1 + N` with `N` over the maximal ideal and with
`(1 + N) ^ l = 1` for an invertible number `l` is `1`. -/
lemma localTorsion {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (N : Matrix (Fin n) (Fin n) S) (hN : ∀ i j, N i j ∈ IsLocalRing.maximalIdeal S) (l : ℕ)
    (hl : IsUnit (l : S)) (h : (1 + N) ^ l = 1) : N = 0 := by
  set 𝔫 := IsLocalRing.maximalIdeal S
  by_contra ne
  -- by Krull's theorem there is a last power that contains all entries
  obtain ⟨k, hk1, hk, hk'⟩ : ∃ k, 1 ≤ k ∧ (∀ i j, N i j ∈ 𝔫 ^ k) ∧ ¬ ∀ i j, N i j ∈ 𝔫 ^ (k + 1) := by
    by_contra! H
    have all (k : ℕ) : ∀ i j, N i j ∈ 𝔫 ^ (k + 1) := by
      induction k with
      | zero => simpa using hN
      | succ k ih => exact H _ (by omega) ih
    apply ne
    ext i j
    have : N i j ∈ ⨅ k : ℕ, 𝔫 ^ k := (Ideal.mem_iInf).mpr fun k =>
      Ideal.pow_le_pow_right (Nat.le_succ k) (all k i j)
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔫 Ideal.IsPrime.ne_top', Ideal.mem_bot] at this
  apply hk'
  obtain ⟨X, hX⟩ := expand N l
  rw [h, add_assoc, left_eq_add, add_eq_zero_iff_eq_neg] at hX
  intro i j
  have e := congrFun₂ hX i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at e
  have mem : (N * N * X) i j ∈ 𝔫 ^ (k + 1) := by
    rw [Matrix.mul_apply]
    refine sum_mem fun a _ => Ideal.mul_mem_right _ _ ?_
    rw [Matrix.mul_apply]
    refine sum_mem fun b _ => Ideal.pow_le_pow_right (show k + 1 ≤ k + k by omega) ?_
    rw [pow_add]
    exact Ideal.mul_mem_mul (hk i b) (hk b a)
  exact (Ideal.unit_mul_mem_iff_mem _ hl).mp (e ▸ neg_mem mem)

variable [IsDomain R] [IsNoetherianRing R]

lemma twoPrimes {c p q a b : ℕ} (ha : c = p ^ a) (hb : c = q ^ b)
    (ne : p ≠ q) (pp : p.Prime) (pq : q.Prime) : c = 1 := by
  have : Nat.Coprime (p ^ a) (q ^ b) := Nat.Coprime.pow _ _ ((Nat.coprime_primes pp pq).mpr ne)
  rwa [← ha, ← hb, Nat.coprime_self] at this

/-- Step 3. An invertible matrix of finite order that reduces to `1` modulo a maximal ideal with
residue characteristic `p` has an order that is a power of `p`. -/
theorem kernelTorsion (m : Ideal R) [m.IsMaximal] (p : ℕ) [Fact p.Prime] [CharP (R ⧸ m) p]
    (A : GL (Fin n) R) (hA : red m A = 1) (fin : IsOfFinOrder A) : ∃ k, orderOf A = p ^ k := by
  have pos : orderOf A ≠ 0 := orderOf_ne_zero_iff.mpr fin
  by_contra H
  -- otherwise a power has a prime order different from `p`
  obtain ⟨l, pl, hd, hlp⟩ : ∃ l, l.Prime ∧ l ∣ orderOf A ∧ l ≠ p := by
    by_contra! h
    exact H ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd pos fun {d} hd hdv => h d hd hdv⟩
  obtain ⟨c, hc⟩ := hd
  let C := A ^ c
  have ordC : orderOf C = l := by
    have : c ≠ 0 := by rintro rfl; exact pos (by simpa using hc)
    rw [orderOf_pow_of_dvd this ⟨l, by rw [hc, mul_comm]⟩, hc,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero this)]
  have hC : red m C = 1 := by simp [C, hA]
  let N := C.val - 1
  have hN := red_eq_one.mp hC
  have lu : (l : R) ∈ m.primeCompl := by
    intro hl
    have : ((l : ℕ) : R ⧸ m) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := m)).mpr hl
    rw [CharP.cast_eq_zero_iff (R ⧸ m) p] at this
    exact hlp ((Nat.prime_dvd_prime_iff_eq Fact.out pl).mp this).symm
  let S := Localization.AtPrime m
  let f := algebraMap R S
  have inj : Function.Injective f := IsLocalization.injective S m.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing m.primeCompl S inferInstance
  have z : N.map f = 0 := by
    apply localTorsion (N.map f) (l := l)
    · intro i j
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S m _).mpr (hN i j)
    · simpa using IsLocalization.map_units S (⟨(l : R), lu⟩ : m.primeCompl)
    · have e : (1 : Matrix (Fin n) (Fin n) R) + N = C.val := by simp [N]
      have e1 : (1 : Matrix (Fin n) (Fin n) S) + N.map f = f.mapMatrix C.val := by
        rw [← e, map_add, map_one]; rfl
      rw [e1, ← map_pow, ← Units.val_pow_eq_pow_val, ← ordC, pow_orderOf_eq_one]
      simp
  have : C = 1 := by
    apply Units.ext
    have : N = 0 := Matrix.map_injective inj (z.trans (by ext; simp))
    simpa [N, sub_eq_zero] using this
  rw [this, orderOf_one] at ordC
  exact pl.one_lt.ne ordC

variable [Algebra.FiniteType ℤ R] {G : Type*} [Group G] (ρ : G →* GL (Fin n) R)

omit [IsNoetherianRing R] in
/-- Step 2. -/
theorem separate (inj : Function.Injective ρ) (g : G) (hg : g ≠ 1) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Finite R') (p : G →* GL (Fin n) R'), p g ≠ 1 := by
  obtain ⟨i, j, ha⟩ : ∃ i j, ((ρ g).val - 1) i j ≠ 0 := by
    by_contra! h
    exact hg (inj (by
      rw [map_one]; exact Units.ext (sub_eq_zero.mp (Matrix.ext h))))
  set a := ((ρ g).val - 1) i j
  let L := Localization.Away a
  have : Nontrivial L := (IsLocalization.injective L
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L
  refine ⟨L ⧸ m, inferInstance, awayResidue _ m,
    (red m).comp ((GeneralLinearGroup.map (algebraMap R L)).comp ρ), fun h => ?_⟩
  have mem := red_eq_one.mp h i j
  have e : ((GeneralLinearGroup.map (algebraMap R L) (ρ g)).val - 1) i j = algebraMap R L a := by
    by_cases h : i = j <;> simp [a, Matrix.one_apply, h]
  rw [MonoidHom.comp_apply, e] at mem
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ mem
    (IsLocalization.map_units L (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)))

/-- Step 4. Reduction modulo two maximal ideals with different residue characteristics. -/
theorem torsionFree [CharZero R] (inj : Function.Injective ρ) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, IsOfFinOrder g → g = 1 := by
  obtain ⟨m₁, hm₁⟩ := Ideal.exists_maximal R
  have f₁ := residue R m₁
  let := Ideal.Quotient.field m₁
  obtain ⟨p, hp⟩ := CharP.exists (R ⧸ m₁)
  have pp : p.Prime := (CharP.char_is_prime_or_zero (R ⧸ m₁) p).resolve_right
    (CharP.char_ne_zero_of_finite (R ⧸ m₁) p)
  have p0 : (p : R) ≠ 0 := by exact_mod_cast pp.ne_zero
  let L := Localization.Away (p : R)
  have : Nontrivial L := (IsLocalization.injective L
    (powers_le_nonZeroDivisors_of_noZeroDivisors p0)).nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal L
  have fM := awayResidue _ M
  -- the intersection with `R`
  let m₂ : Ideal R := M.comap (algebraMap R L)
  let e : R ⧸ m₂ →+* L ⧸ M := Ideal.quotientMap M (algebraMap R L) le_rfl
  have ei : Function.Injective e := Ideal.quotientMap_injective
  have f₂ : Finite (R ⧸ m₂) := Finite.of_injective e ei
  have hm₂ : m₂.IsMaximal := by
    have : IsDomain (R ⧸ m₂) := ei.isDomain
    exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  let := Ideal.Quotient.field m₂
  obtain ⟨q, hq⟩ := CharP.exists (R ⧸ m₂)
  have pq : q.Prime := (CharP.char_is_prime_or_zero (R ⧸ m₂) q).resolve_right
    (CharP.char_ne_zero_of_finite (R ⧸ m₂) q)
  have ne : p ≠ q := by
    rintro rfl
    have h' : (algebraMap R L) (p : R) ∈ M := by
      have : Ideal.Quotient.mk m₂ (p : R) = 0 := by simp
      exact Ideal.mem_comap.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ h'
      (IsLocalization.map_units L (⟨(p : R), Submonoid.mem_powers _⟩ : Submonoid.powers (p : R))))
  let r : G →* GL (Fin n) (R ⧸ m₁) × GL (Fin n) (R ⧸ m₂) :=
    ((red m₁).comp ρ).prod ((red m₂).comp ρ)
  refine ⟨r.ker, inferInstance, Subgroup.finiteIndex_ker r, fun g hg fin => ?_⟩
  have hg' := Prod.ext_iff.mp (MonoidHom.mem_ker.mp hg)
  have : Fact p.Prime := ⟨pp⟩
  have : Fact q.Prime := ⟨pq⟩
  obtain ⟨a, ha⟩ := kernelTorsion m₁ p (ρ g) hg'.1 (ρ.isOfFinOrder fin)
  obtain ⟨b, hb⟩ := kernelTorsion m₂ q (ρ g) hg'.2 (ρ.isOfFinOrder fin)
  have : orderOf (ρ g) = 1 := twoPrimes ha hb ne pp pq
  exact inj ((orderOf_eq_one_iff.mp this).trans (map_one ρ).symm)

end ring

section subgroup
universe v
variable {n : ℕ} {K : Type v} [Field K] (G : Subgroup (GL (Fin n) K))

/-- The idea of the proof: the entries of finitely many generators and of their inverses generate a
ring that contains the entries of all elements of `G`. -/
lemma entries (fg : G.FG) : ∃ R : Subalgebra ℤ K, Algebra.FiniteType ℤ R ∧
    ∃ ρ : G →* GL (Fin n) R, Function.Injective ρ := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp fg
  let E : Finset K := S.biUnion fun g => Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    {g.val i j, g⁻¹.val i j}
  let R : Subalgebra ℤ K := Algebra.adjoin ℤ (E : Set K)
  have gen : ∀ g ∈ S, ∀ i j, g.val i j ∈ R ∧ g⁻¹.val i j ∈ R := fun g hg i j => by
    constructor <;> refine Algebra.subset_adjoin ?_ <;> simp only [E, Finset.coe_biUnion,
      Set.mem_iUnion, Finset.mem_coe, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton] <;>
      exact ⟨g, hg, i, trivial, j, trivial, by simp⟩
  have all : ∀ g ∈ G, ∀ i j, g.val i j ∈ R ∧ g⁻¹.val i j ∈ R := by
    intro g hg
    rw [← hS] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact gen g hg
    | one =>
      intro i j
      rw [inv_one, Units.val_one, Matrix.one_apply]
      split <;> simp
    | mul x y _ _ hx hy =>
      intro i j
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
      exact ⟨sum_mem fun k _ => mul_mem (hx i k).1 (hy k j).1,
        sum_mem fun k _ => mul_mem (hy i k).2 (hx k j).2⟩
    | inv x _ hx => intro i j; rw [inv_inv]; exact (hx i j).symm
  refine ⟨R, R.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset E), ?_⟩
  let f : R →+* K := R.val.toRingHom
  have fi : Function.Injective f := Subtype.val_injective
  have mi : Function.Injective (fun A : Matrix (Fin n) (Fin n) R => A.map f) :=
    Matrix.map_injective fi
  let mat (g : G) : Matrix (Fin n) (Fin n) R := fun i j => ⟨g.1.val i j, (all g g.2 i j).1⟩
  have mat_map (g : G) : (mat g).map f = g.1.val := rfl
  have mat_mul (g h : G) : mat (g * h) = mat g * mat h := by
    apply mi
    change (mat (g * h)).map f = (mat g * mat h).map f
    rw [Matrix.map_mul, mat_map, mat_map, mat_map]; rfl
  have mat_one : mat 1 = 1 := by
    apply mi
    change (mat 1).map f = (1 : Matrix (Fin n) (Fin n) R).map f
    rw [mat_map, Matrix.map_one _ (map_zero f) (map_one f)]; rfl
  let ρ : G →* GL (Fin n) R := MonoidHom.toHomUnits
    { toFun := mat, map_one' := mat_one, map_mul' := mat_mul }
  refine ⟨ρ, fun g h e => Subtype.ext (Units.ext ?_)⟩
  have e' : mat g = mat h := congrArg Units.val e
  rw [← mat_map g, e', mat_map]

/-- Part (a), Mal'cev: homomorphisms to finite groups separate each element from `1`. -/
theorem malcev (fg : G.FG) (g : G) (hg : g ≠ 1) :
    ∃ (Q : Type v) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1 := by
  obtain ⟨R, hR, ρ, inj⟩ := entries G fg
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨R', _, _, p, hp⟩ := separate ρ inj g hg
  exact ⟨GL (Fin n) R', inferInstance, inferInstance, p, hp⟩

/-- Part (a) in the terms of Mathlib. -/
theorem residuallyFinite (fg : G.FG) : Group.ResiduallyFinite G :=
  Group.residuallyFinite_of_forall_exists_finite_monoidHom (malcev G fg)

/-- Part (b), Selberg. -/
theorem selberg [CharZero K] (fg : G.FG) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, IsOfFinOrder g → g = 1 := by
  obtain ⟨R, hR, ρ, inj⟩ := entries G fg
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact torsionFree ρ inj

/-- Part (c), Schur. -/
theorem schur [CharZero K] (fg : G.FG) (tors : ∀ g : G, IsOfFinOrder g) : Finite G := by
  obtain ⟨N, -, fi, h⟩ := selberg G fg
  have : N = ⊥ := (Subgroup.eq_bot_iff_forall N).mpr fun g hg => h g hg (tors g)
  subst this
  exact Nat.finite_of_card_ne_zero (Subgroup.index_bot (G := G) ▸ fi.index_ne_zero)

/-- grp.presentations.maltsev.proof. All three parts. -/
theorem maltsev (fg : G.FG) :
    (∀ g : G, g ≠ 1 → ∃ (Q : Type v) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1) ∧
    (CharZero K →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, IsOfFinOrder g → g = 1) ∧
    (CharZero K → (∀ g : G, IsOfFinOrder g) → Finite G) :=
  ⟨malcev G fg, fun _ => selberg G fg, fun _ => schur G fg⟩

end subgroup


end Arche.Lessons.Presentations.Maltsev
