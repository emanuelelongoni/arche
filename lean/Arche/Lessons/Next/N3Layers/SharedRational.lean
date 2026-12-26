import Arche.Lessons.MissingAlgebra.Descent.EgTwoVariables
import Arche.Lessons.Next.N3Layers.SharedPowers

/-!
# Rational functions over the field of the `p`-th powers of the variables

A field of rational functions in `x₁, …, x_m` over `𝔽_p` is given as a field `L` that is generated
over `ZMod p` by algebraically independent elements `x_i`.
-/

open Module IntermediateField

namespace Arche.Lessons.Next.N3Layers.SharedRational

open Arche.Lessons.MissingAlgebra.Descent.Derivations Arche.Lessons.MissingAlgebra.Descent.Jacobson
  SharedPowers

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ}

section One
variable {L : Type*} [Field L] [Algebra (ZMod p) L] {x : Fin m → L}

/-- The partial derivatives. -/
theorem partials (hi : AlgebraicIndependent (ZMod p) x) (ht : adjoin (ZMod p) (Set.range x) = ⊤)
    (i : Fin m) : ∃ D : Derivation (ZMod p) L L, ∀ j, D (x j) = if j = i then 1 else 0 := by
  classical
  let A := MvPolynomial (Fin m) (ZMod p)
  let : Algebra A L := (MvPolynomial.aeval x : A →ₐ[ZMod p] L).toRingHom.toAlgebra
  have hA : ∀ f : A, algebraMap A L f = MvPolynomial.aeval x f := fun _ => rfl
  have : IsScalarTower (ZMod p) A L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hA, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 hi
  have : IsFractionRing A L := IsFractionRing.of_field A L fun z => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_range_iff (ZMod p) x z).1 (ht ▸ mem_top)
    exact ⟨r, s, h⟩
  obtain ⟨D, hD⟩ := Arche.Lessons.MissingAlgebra.Descent.EgTwoVariables.extend_derivation (L := L)
    ((Algebra.linearMap A L).compDer (MvPolynomial.pderiv i))
  refine ⟨D, fun j => ?_⟩
  have := hD (MvPolynomial.X j)
  rw [hA, MvPolynomial.aeval_X] at this
  rw [this]
  change algebraMap A L (MvPolynomial.pderiv i (MvPolynomial.X j)) = _
  rw [MvPolynomial.pderiv_X, Pi.single_apply, hA]
  split_ifs <;> simp

variable {K : Type*} [Field K] [Algebra K L]

/-- A subfield contains the prime field. -/
theorem prime_mem (S : Subfield L) (c : ZMod p) : algebraMap (ZMod p) L c ∈ S := by
  rw [← ZMod.natCast_zmod_val c, map_natCast]
  exact natCast_mem S _

theorem adjoin_le_subfield {T : Set L} {S : Subfield L} (h : T ⊆ S) {z : L}
    (hz : z ∈ adjoin (ZMod p) T) : z ∈ S :=
  (adjoin_le_iff (T := { S with algebraMap_mem' := prime_mem S })).2 h hz

/-- Let `K = 𝔽_p(x₁^p, …, x_m^p)`. The products `x^k` with `0 ≤ k_i < p` are a basis of `L` over `K`:
they span `L`, and the partial derivatives show that the degree is at least `p^m`. -/
theorem rational (hi : AlgebraicIndependent (ZMod p) x) (ht : adjoin (ZMod p) (Set.range x) = ⊤)
    (hK : ∀ c : K, algebraMap K L c ∈ adjoin (ZMod p) (Set.range fun i => x i ^ p))
    (hx : ∀ i, ∃ c : K, algebraMap K L c = x i ^ p) :
    Powers K L p ∧ FiniteDimensional K L ∧ finrank K L = p ^ m ∧ Gen K p x := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let N := adjoin (ZMod p) (Set.range fun i => x i ^ p)
  have hpow : Powers K L p := fun z => by
    have h1 : adjoin (ZMod p) (Set.range x) ≤ root p N 1 := adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      change x i ^ p ^ 1 ∈ N
      rw [pow_one]
      exact subset_adjoin _ _ ⟨i, rfl⟩)
    have h2 : z ^ p ∈ N := by
      have : z ^ p ^ 1 ∈ N := h1 (ht ▸ mem_top)
      rwa [pow_one] at this
    exact adjoin_le_subfield (S := (algebraMap K L).fieldRange) (by
      rintro _ ⟨i, rfl⟩
      exact hx i) h2
  have htK : adjoin K (Set.range x) = ⊤ := eq_top_iff.2 fun z _ =>
    adjoin_le_subfield (p := p) (S := (adjoin K (Set.range x)).toSubfield)
      (subset_adjoin K (Set.range x)) (ht ▸ mem_top)
  obtain ⟨hfin, hle⟩ := degree_le hpow htK
  have hd : finrank K L = p ^ m := by
    refine le_antisymm hle ?_
    obtain ⟨n, hn, y, hy⟩ := generators hpow
    rw [hn]
    refine Nat.pow_le_pow_right hp.out.pos ?_
    choose D hD using partials hi ht
    -- the partial derivatives are derivations over `K`
    have hc : ∀ i (c : K), D i (algebraMap K L c) = 0 := fun i c => by
      have : N ≤ constants {D i} := adjoin_le_iff.2 (by
        rintro _ ⟨j, rfl⟩ E rfl
        change D i (x j ^ p) = 0
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul])
      exact this (hK c) (D i) rfl
    let E : Fin m → Derivation K L L := fun i => Derivation.mk'
      { toFun := D i
        map_add' := map_add (D i)
        map_smul' := fun c z => by
          rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
            RingHom.id_apply, Algebra.smul_def] } (D i).leibniz
    have hE : ∀ i j, E i (x j) = if j = i then 1 else 0 := hD
    have hli : LinearIndependent L E := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have := DFunLike.congr_fun ha (x j)
      rw [comb_apply] at this
      simpa [hE] using this
    have : Module.Finite L (Derivation K L L) := Module.Finite.equiv (values hpow hy).symm
    simpa [dimension hpow hy] using hli.fintype_card_le_finrank
  exact ⟨hpow, hfin, hd, gen_of_degree hpow htK hd⟩

/-- If the `p`-th powers of the `x_i` are algebraically independent over `𝔽_p`, so are the `x_i`:
`P(x)^p = P(x^p)`. -/
theorem independent (h : AlgebraicIndependent (ZMod p) fun i => x i ^ p) :
    AlgebraicIndependent (ZMod p) x := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have key : ∀ P : MvPolynomial (Fin m) (ZMod p),
      MvPolynomial.aeval (fun i => x i ^ p) P = MvPolynomial.aeval x P ^ p := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← map_pow, ZMod.pow_card]
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_pow_char]
    | mul_X P i hP => rw [map_mul, map_mul, hP, MvPolynomial.aeval_X, MvPolynomial.aeval_X, mul_pow]
  rw [algebraicIndependent_iff] at h ⊢
  exact fun P hP => h P (by rw [key, hP, zero_pow hp.out.ne_zero])

end One

/-- Let `K = 𝔽_p(s₁, …, s_m)`, and let `L` be generated over `K` by `p`-th roots `x_i` of the `s_i`.
Then `L^p ⊆ K` and `[L : K] = p^m`. -/
theorem roots {K L : Type*} [Field K] [Field L] [Algebra (ZMod p) K] [Algebra K L] {s : Fin m → K}
    (hi : AlgebraicIndependent (ZMod p) s) (hs : adjoin (ZMod p) (Set.range s) = ⊤) {x : Fin m → L}
    (hx : ∀ i, x i ^ p = algebraMap K L (s i)) (ht : adjoin K (Set.range x) = ⊤) :
    Powers K L p ∧ FiniteDimensional K L ∧ finrank K L = p ^ m := by
  let : Algebra (ZMod p) L := ((algebraMap K L).comp (algebraMap (ZMod p) K)).toAlgebra
  have : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : K →ₐ[ZMod p] L := IsScalarTower.toAlgHom (ZMod p) K L
  have he : (fun i => x i ^ p) = φ ∘ s := funext hx
  have hi' : AlgebraicIndependent (ZMod p) x :=
    independent (he ▸ hi.map' (f := φ) φ.toRingHom.injective)
  let N := adjoin (ZMod p) (Set.range fun i => x i ^ p)
  have hK : ∀ c : K, algebraMap K L c ∈ N := fun c => by
    have : adjoin (ZMod p) (Set.range s) ≤ N.comap φ := adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      change φ (s i) ∈ N
      exact subset_adjoin (ZMod p) (Set.range fun i => x i ^ p) ⟨i, hx i⟩)
    exact this (hs ▸ mem_top)
  have hN : N ≤ adjoin (ZMod p) (Set.range x) := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact pow_mem (subset_adjoin (ZMod p) (Set.range x) ⟨i, rfl⟩) p)
  have ht' : adjoin (ZMod p) (Set.range x) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    let T : IntermediateField K L :=
      { (adjoin (ZMod p) (Set.range x)).toSubfield with algebraMap_mem' := fun c => hN (hK c) }
    have : adjoin K (Set.range x) ≤ T := adjoin_le_iff.2 (subset_adjoin (ZMod p) (Set.range x))
    exact this (ht ▸ mem_top)
  obtain ⟨h1, h2, h3, -⟩ := rational hi' ht' hK fun i => ⟨s i, (hx i).symm⟩
  exact ⟨h1, h2, h3⟩

end Arche.Lessons.Next.N3Layers.SharedRational
