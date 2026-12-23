import Mathlib

namespace Arche.Lessons.CommutativeRings.Valuation
open IsLocalRing
variable (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]

def Powers : Prop := ∃ t : R, ¬ IsUnit t ∧
  ∀ r : R, r ≠ 0 → ∃ n : ℕ, ∃ u : Rˣ, r = ↑u * t ^ n

omit [IsDomain R] in
lemma orderOfElement (h : (maximalIdeal R).IsPrincipal) : Powers R := by
  classical
  obtain ⟨t, ht : maximalIdeal R = Ideal.span {t}⟩ := h
  have tm : t ∈ maximalIdeal R := ht.symm ▸ Ideal.subset_span (Set.mem_singleton t)
  refine ⟨t, tm, fun r hr => ?_⟩
  have ex : ∃ n : ℕ, r ∉ maximalIdeal R ^ n := by
    by_contra! h
    have H := (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      Ideal.IsPrime.ne_top').le (Ideal.mem_iInf.mpr h)
    exact hr H
  generalize he : Nat.find ex = k
  have hn := Nat.find_spec ex
  rw [he] at hn
  cases k with
  | zero => simp at hn
  | succ n =>
    have hm := Nat.find_min ex (show n < Nat.find ex by omega)
    rw [not_not, ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
    obtain ⟨u, hu⟩ := hm
    have unit : IsUnit u := by
      by_contra bad
      apply hn
      rw [← hu, pow_succ']
      exact Ideal.mul_mem_mul (show u ∈ maximalIdeal R from bad) (Ideal.pow_mem_pow tm _)
    exact ⟨n, unit.unit, hu.symm⟩

omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] in
lemma leastPower (h : Powers R) : IsPrincipalIdealRing R := by
  classical
  obtain ⟨t, _, ht⟩ := h
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; infer_instance
  obtain ⟨r, hr, nr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨k, u, rfl⟩ := ht r nr
  have ex : ∃ n : ℕ, t ^ n ∈ I := ⟨k, (I.unit_mul_mem_iff_mem u.isUnit).mp hr⟩
  refine ⟨⟨t ^ Nat.find ex, le_antisymm ?_ ?_⟩⟩
  · intro s hs
    by_cases z : s = 0
    · simp [z]
    obtain ⟨j, v, rfl⟩ := ht s z
    rw [Ideal.unit_mul_mem_iff_mem _ v.isUnit] at hs ⊢
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow t (Nat.find_min' ex hs))
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Nat.find_spec ex

def Closed : Prop := IsIntegrallyClosed R ∧
  ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = maximalIdeal R

omit [IsNoetherianRing R] in
lemma pidClosed (h : IsPrincipalIdealRing R) : Closed R := by
  have : UniqueFactorizationMonoid R := inferInstance
  exact ⟨inferInstance, fun P hp pr => eq_maximalIdeal (pr.isMaximal hp)⟩

-- Fraction argument adapted from Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean
-- Copyright (c) 2022 Andrew Yang, Apache 2.0.
lemma fractionGenerator (ne_bot : maximalIdeal R ≠ ⊥) (h : Closed R) :
    (maximalIdeal R).IsPrincipal := by
  have : IsDedekindDomain R := { h.1 with maximalOfPrime := (h.2 _ · · ▸ maximalIdeal.isMaximal R) }
  classical
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a ∈ maximalIdeal R, a ≠ (0 : R) := by
    by_contra! h'; apply ne_bot; rwa [eq_bot_iff]
  have hle : Ideal.span {a} ≤ maximalIdeal R := by rwa [Ideal.span_le, Set.singleton_subset_iff]
  have : (Ideal.span {a}).radical = maximalIdeal R := by
    rw [Ideal.radical_eq_sInf]
    apply le_antisymm
    · exact sInf_le ⟨hle, inferInstance⟩
    · refine
        le_sInf fun I hI =>
          (eq_maximalIdeal <| hI.2.isMaximal (fun e => ha₂ ?_)).ge
      rw [← Ideal.span_singleton_eq_bot, eq_bot_iff, ← e]; exact hI.1
  have : ∃ n, maximalIdeal R ^ n ≤ Ideal.span {a} := by
    rw [← this]; apply Ideal.exists_radical_pow_le_of_fg; exact IsNoetherian.noetherian _
  rcases hn : Nat.find this with - | n
  · have := Nat.find_spec this
    rw [hn, pow_zero, Ideal.one_eq_top] at this
    exact (Ideal.IsMaximal.ne_top inferInstance (eq_top_iff.mpr <| this.trans hle)).elim
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b ∈ maximalIdeal R ^ n, b ∉ Ideal.span {a} := by
    by_contra! h'; rw [Nat.find_eq_iff] at hn; exact hn.2 n n.lt_succ_self fun x hx => h' x hx
  have hb₃ : ∀ m ∈ maximalIdeal R, ∃ k : R, k * a = b * m := by
    intro m hm; rw [← Ideal.mem_span_singleton']; apply Nat.find_spec this
    rw [hn, pow_succ]; exact Ideal.mul_mem_mul hb₁ hm
  have hb₄ : b ≠ 0 := by rintro rfl; apply hb₂; exact zero_mem _
  let K := FractionRing R
  let x : K := algebraMap R K b / algebraMap R K a
  let M := Submodule.map (Algebra.linearMap R K) (maximalIdeal R)
  have ha₃ : algebraMap R K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha₂
  by_cases hx : ∀ y ∈ M, x * y ∈ M
  · have := isIntegral_of_smul_mem_submodule M ?_ ?_ x hx
    · obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
      refine (hb₂ (Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩)).elim
      apply IsFractionRing.injective R K
      rw [map_mul, e, div_mul_cancel₀ _ ha₃]
    · rw [Submodule.ne_bot_iff]; refine ⟨_, ⟨a, ha₁, rfl⟩, ?_⟩
      exact (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha₂
    · apply Submodule.FG.map; exact IsNoetherian.noetherian _
  · have :
        (M.map (DistribSMul.toLinearMap R K x)).comap (Algebra.linearMap R K) = ⊤ := by
      contrapose! hx with h
      rintro m' ⟨m, hm, rfl : algebraMap R K m = m'⟩
      obtain ⟨k, hk⟩ := hb₃ m hm
      have hk' : x * algebraMap R K m = algebraMap R K k := by
        rw [← mul_div_right_comm, ← map_mul, ← hk, map_mul, mul_div_cancel_right₀ _ ha₃]
      exact ⟨k, le_maximalIdeal h ⟨_, ⟨_, hm, rfl⟩, hk'⟩, hk'.symm⟩
    obtain ⟨y, hy₁, hy₂⟩ : ∃ y ∈ maximalIdeal R, b * y = a := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_comap] at this
      obtain ⟨_, ⟨y, hy, rfl⟩, hy' : x * algebraMap R K y = algebraMap R K 1⟩ := this
      rw [map_one, ← mul_div_right_comm, div_eq_one_iff_eq ha₃, ← map_mul] at hy'
      exact ⟨y, hy, IsFractionRing.injective R K hy'⟩
    refine ⟨⟨y, ?_⟩⟩
    apply le_antisymm
    · intro m hm; obtain ⟨k, hk⟩ := hb₃ m hm; rw [← hy₂, mul_comm, mul_assoc] at hk
      rw [← mul_left_cancel₀ hb₄ hk, mul_comm]; exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
    · rwa [Submodule.span_le, Set.singleton_subset_iff]

/-- ring.comm.valuation.proof, in cyclic order starting at (b). -/
theorem equivalences (hm : maximalIdeal R ≠ ⊥) :
    List.TFAE [(maximalIdeal R).IsPrincipal, Powers R, IsPrincipalIdealRing R, Closed R] := by
  tfae_have 1 → 2 := orderOfElement R
  tfae_have 2 → 3 := leastPower R
  tfae_have 3 → 4 := pidClosed R
  tfae_have 4 → 1 := fractionGenerator R hm
  tfae_finish
end Arche.Lessons.CommutativeRings.Valuation
