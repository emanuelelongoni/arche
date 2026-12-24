import Arche.Lessons.MissingAlgebra.KroneckerWeber.RankTwo
import Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian

/-! # Step 5 and the statement of `nt.kronecker-weber.prime-degree.proof` -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Unique

open NumberField Total Abelian IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]

/-- A Galois extension of prime degree has a commutative group. -/
theorem ab_of_prime {Ω : Type*} [Field Ω] [CharZero Ω] {K : IntermediateField ℚ Ω}
    (g : IsGalois ℚ K) (h : Module.finrank ℚ K = p) : Ab K := by
  have hf : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (h ▸ hp.out.pos)
  have hc : Nat.card Gal(K/ℚ) = p := by rw [IsGalois.card_aut_eq_finrank, h]
  have := isCyclic_of_prime_card hc
  exact ⟨hf, g, fun a b => (IsCyclic.commGroup (α := Gal(K/ℚ))).mul_comm a b⟩

/-- Step 4 for subfields of a fixed field. -/
theorem no_rank_two {Ω : Type*} [Field Ω] [CharZero Ω] (h2 : p ≠ 2) {K : IntermediateField ℚ Ω}
    (hK : Ab K) (hd : Module.finrank ℚ K = p ^ 2) (he : ∀ σ : Gal(K/ℚ), σ ^ p = 1)
    (ho : OnlyAt p K) : False := by
  have := hK.nf
  have := hK.gal
  exact RankTwo.step4 h2 hK.comm (hK.card.trans hd) he ho

/-- Two different fields of degree `p` would generate a field with the group `(ℤ/p)²`. -/
theorem unique {Ω : Type*} [Field Ω] [CharZero Ω] (h2 : p ≠ 2) {K₁ K₂ : IntermediateField ℚ Ω}
    (h₁ : Ab K₁) (h₂ : Ab K₂) (d₁ : Module.finrank ℚ K₁ = p) (d₂ : Module.finrank ℚ K₂ = p)
    (o₁ : OnlyAt p K₁) (o₂ : OnlyAt p K₂) : K₁ = K₂ := by
  by_contra hne
  have hE := h₁.sup h₂
  have := hE.fin
  have h3 := finrank_sup_dvd h₁ h₂
  rw [d₁, d₂, ← pow_two] at h3
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp.out).1 h3
  have h4 : p ∣ p ^ j := by
    rw [← hj', ← d₁]; exact finrank_dvd hE le_sup_left
  have hj2 : j = 2 := by
    rcases Nat.lt_or_ge j 2 with h | h
    · exfalso
      have hj1 : j = 1 := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0, pow_zero, Nat.dvd_one] at h4
          exact absurd h4 hp.out.one_lt.ne'
        · omega
      rw [hj1, pow_one] at hj'
      apply hne
      rw [eq_of_le_of_finrank_eq (le_sup_left : K₁ ≤ K₁ ⊔ K₂) (d₁.trans hj'.symm)]
      exact (eq_of_le_of_finrank_eq (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (d₂.trans hj'.symm)).symm
    · omega
  rw [hj2] at hj'
  obtain ⟨r, hr⟩ := exists_prod h₁ h₂
  refine no_rank_two h2 hE hj' (fun σ => hr ?_) (OnlyAt.sup h₁ h₂ o₁ o₂)
  rw [map_pow, map_one]
  refine Prod.ext ?_ ?_
  · rw [Prod.pow_fst, Prod.fst_one, ← d₁, ← h₁.card]; exact pow_card_eq_one'
  · rw [Prod.pow_snd, Prod.snd_one, ← d₂, ← h₂.card]; exact pow_card_eq_one'

/-- `nt.kronecker-weber.prime-degree.proof`. For an odd prime `p` there is exactly one Galois
extension `K ⊂ ℂ` of `ℚ` of degree `p` in which no other prime is ramified; it is the only subfield
of degree `p` of `ℚ(e^(2πi/p²))`. No field with the group `(ℤ/p)²` has this property. -/
theorem primeDegree (h2 : p ≠ 2) :
    (∃ K₀ : IntermediateField ℚ ℂ,
      (∀ K : IntermediateField ℚ ℂ,
        (IsGalois ℚ K ∧ Module.finrank ℚ K = p ∧
          ∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)})) ↔
            K = K₀) ∧
      (∀ K : IntermediateField ℚ ℂ,
        (K ≤ adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (p ^ 2 : ℕ))} ∧
          Module.finrank ℚ K = p) ↔ K = K₀)) ∧
    ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K],
      Nonempty (Gal(K/ℚ) ≃* Multiplicative (ZMod p × ZMod p)) →
      ¬ ∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)}) := by
  constructor
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have hC := ab_cyc (p ^ 2)
    have := cyclic_cyc_pow hp.out h2 2
    have hdvd : p ∣ Module.finrank ℚ (cyc (p ^ 2)) := by
      rw [finrank_cyc, Nat.totient_prime_pow_succ hp.out 1, pow_one]
      exact dvd_mul_right _ _
    obtain ⟨K₀, hle, hd⟩ := cyclic_exists hC hdvd
    have hA := hC.down hle
    have hO : OnlyAt p K₀ := OnlyAt.down' hC hle (onlyAt_cyc p 2)
    refine ⟨K₀, fun K => ⟨?_, ?_⟩, fun K => ⟨?_, ?_⟩⟩
    · rintro ⟨g, d, o⟩
      exact unique h2 (ab_of_prime g d) hA d hd o hO
    · rintro rfl
      exact ⟨hA.gal, hd, hO⟩
    · rintro ⟨hK, d⟩
      exact cyclic_unique hC hK hle (d.trans hd.symm)
    · rintro rfl
      exact ⟨hle, hd⟩
  · rintro K _ _ _ ⟨e⟩ ho
    refine RankTwo.step4 (K := K) h2 (fun a b => e.injective ?_) ?_ (fun σ => e.injective ?_) ho
    · rw [map_mul, map_mul, mul_comm]
    · rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
        Nat.card_zmod, pow_two]
    · rw [map_pow, map_one]
      change Multiplicative.ofAdd (p • (e σ).toAdd) = 1
      rw [ofAdd_eq_one]
      ext <;> simp

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Unique
