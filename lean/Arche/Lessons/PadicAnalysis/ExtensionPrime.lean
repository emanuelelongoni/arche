import Arche.Lessons.PadicAnalysis.Shared
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Step 1 of nt.padic-analysis.extension.proof: a Dedekind domain that is a finitely generated free
module over `ℤ_p` has exactly one nonzero prime ideal. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.ExtensionPrime

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_le_iff (x : ℤ_[p]) (n : ℕ) : ‖x‖ ≤ (p:ℝ)^(-n:ℤ) ↔ (p:ℤ_[p])^n ∣ x := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

section lift
variable {S : Type*} [CommRing S] [Algebra ℤ_[p] S]

/-- The sequence `e₁, e₂, …` with `e_{k+1} = 3 e_k² - 2 e_k³`. The index is shifted by one. -/
def seq (e : S) : ℕ → S
  | 0 => e
  | k+1 => 3 * seq e k^2 - 2 * seq e k^3

omit hp [Algebra ℤ_[p] S] in
/-- `e_k² - e_k` is divisible by `p^k`. -/
lemma seq_idem {e : S} (h : (p:S) ∣ e^2 - e) (k : ℕ) : (p:S)^(k+1) ∣ seq e k^2 - seq e k := by
  induction k with
  | zero => simpa [seq] using h
  | succ k ih =>
    have : seq e (k+1)^2 - seq e (k+1) =
        (seq e k^2 - seq e k)^2 * (4 * seq e k^2 - 4 * seq e k - 3) := by simp only [seq]; ring
    rw [this]
    refine Dvd.dvd.mul_right ((pow_dvd_pow _ (by omega)).trans (?_ : (p:S)^((k+1)*2) ∣ _)) _
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ih 2

omit hp [Algebra ℤ_[p] S] in
/-- `e_{k+1} - e_k = (e_k² - e_k)(1 - 2 e_k)` is divisible by `p^k`, and so is `e_m - e_k` for
`m ≥ k`. -/
lemma seq_close {e : S} (h : (p:S) ∣ e^2 - e) {k m : ℕ} (km : k ≤ m) :
    (p:S)^(k+1) ∣ seq e m - seq e k := by
  induction m, km using Nat.le_induction with
  | base => simp
  | succ m km ih =>
    have : seq e (m+1) - seq e m = (seq e m^2 - seq e m) * (1 - 2 * seq e m) := by
      simp only [seq]; ring
    have step : (p:S)^(k+1) ∣ seq e (m+1) - seq e m := by
      rw [this]
      exact Dvd.dvd.mul_right ((pow_dvd_pow _ (by omega)).trans (seq_idem h m)) _
    simpa using dvd_add step ih

/-- With a finite basis, divisibility by `p^k` is tested by the coordinates. -/
lemma dvd_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ_[p] S) (s : S) (k : ℕ) :
    (p:S)^k ∣ s ↔ ∀ i, (p:ℤ_[p])^k ∣ b.repr s i := by
  have cast (t : S) : (p:S)^k * t = (p:ℤ_[p])^k • t := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [cast, map_smul, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    refine ⟨∑ i, c i • b i, ?_⟩
    rw [cast, smul_sum]
    conv_lhs => rw [← b.sum_repr s]
    exact sum_congr rfl fun i _ => by rw [hc, mul_smul]

/-- An idempotent modulo `p` can be lifted: the `e_k` converge, coordinate by coordinate. -/
theorem lift [Module.Finite ℤ_[p] S] [Module.Free ℤ_[p] S] {e : S} (h : (p:S) ∣ e^2 - e) :
    ∃ f : S, f^2 = f ∧ (p:S) ∣ f - e := by
  let b := Module.Free.chooseBasis ℤ_[p] S
  have cauchy (i) : CauchySeq fun k => b.repr (seq e k) i := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p he
    refine ⟨k, fun m hm => lt_of_le_of_lt ?_ hk⟩
    rw [dist_eq_norm, norm_le_iff, ← sub_apply, ← map_sub]
    exact (dvd_coord b _ k).mp ((pow_dvd_pow _ (by omega)).trans (seq_close h hm)) i
  choose a ha using fun i => cauchySeq_tendsto_of_complete (cauchy i)
  let f : S := ∑ i, a i • b i
  have coord (i) : b.repr f i = a i := by
    rw [b.repr_sum_self]
  have close (k : ℕ) : (p:S)^(k+1) ∣ f - seq e k := by
    refine (dvd_coord b _ _).mpr fun i => ?_
    rw [map_sub, sub_apply, coord, ← norm_le_iff]
    refine le_of_tendsto ((ha i).sub_const _).norm ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [norm_le_iff, ← sub_apply, ← map_sub]
    exact (dvd_coord b _ _).mp (seq_close h hm) i
  refine ⟨f, ?_, by simpa [seq] using close 0⟩
  -- `f² - f` is divisible by all powers of `p`
  have all (k : ℕ) : (p:S)^(k+1) ∣ f^2 - f := by
    have : f^2 - f = (f - seq e k) * (f + seq e k - 1) + (seq e k^2 - seq e k) := by ring
    rw [this]
    exact dvd_add ((close k).mul_right _) (seq_idem h k)
  rw [← sub_eq_zero, ← b.repr.map_eq_zero_iff]
  ext i
  rw [zero_apply]
  by_contra ne
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr ne)
  exact hk.not_ge ((norm_le_iff _ k).mpr
    ((dvd_coord b _ k).mp ((pow_dvd_pow _ (by omega)).trans (all k)) i))

end lift

section prime
variable {S : Type*} [CommRing S] [Algebra ℤ_[p] S] [IsDedekindDomain S] [Module.Finite ℤ_[p] S]
  [FaithfulSMul ℤ_[p] S]

omit [IsDedekindDomain S] [Module.Finite ℤ_[p] S] in
lemma p_ne : (p:S) ≠ 0 := by
  rw [← map_natCast (algebraMap ℤ_[p] S), Ne,
    (FaithfulSMul.algebraMap_injective ℤ_[p] S).eq_iff' (map_zero _)]
  exact_mod_cast hp.out.ne_zero

omit [FaithfulSMul ℤ_[p] S] in
/-- Each nonzero prime ideal of `S` contains `p`. -/
lemma mem_prime (Q : Ideal S) (h0 : Q ≠ ⊥) (hQ : Q.IsPrime) : (p:S) ∈ Q := by
  obtain ⟨s, hs, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have int : IsIntegral ℤ_[p] s := Algebra.IsIntegral.isIntegral s
  have comap : Q.comap (algebraMap ℤ_[p] S) ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem ne hs int
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p comap
  have : (p:ℤ_[p])^n ∈ Q.comap (algebraMap ℤ_[p] S) := by
    rw [hn]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_comap, map_pow, map_natCast] at this
  exact hQ.mem_of_pow_mem n this

include p hp in
/-- Step 1. There are no two different nonzero prime ideals: the Chinese remainder theorem would give
an idempotent modulo `p`, and its lift would be an idempotent different from `0` and `1`. -/
lemma at_most_one {Q T : Ideal S} (hQ : Q ≠ ⊥) (pQ : Q.IsPrime) (hT : T ≠ ⊥) (pT : T.IsPrime) :
    Q = T := by
  by_contra ne
  have free : Module.Free ℤ_[p] S := by
    have : Module.IsTorsionFree ℤ_[p] S := inferInstance
    infer_instance
  have maxQ : Q.IsMaximal := pQ.isMaximal hQ
  have maxT : T.IsMaximal := pT.isMaximal hT
  have P0 : Ideal.span {(p:S)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact p_ne (p := p)
  have fin : FiniteMultiplicity Q (Ideal.span {(p:S)}) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hQ pQ) P0
  -- `pS = Q^a J`, and `Q` does not divide `J`
  obtain ⟨J, hJ, notdvd⟩ := fin.exists_eq_pow_mul_and_not_dvd
  set a := multiplicity Q (Ideal.span {(p:S)})
  have a0 : a ≠ 0 := fun h => by
    rw [h, pow_zero, one_mul] at hJ
    refine notdvd (hJ ▸ Ideal.dvd_iff_le.mpr ?_)
    exact (Ideal.span_singleton_le_iff_mem _).mpr (mem_prime Q hQ pQ)
  have JT : J ≤ T := by
    have : Q^a * J ≤ T := by
      rw [← hJ]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (mem_prime T hT pT)
    refine (pT.mul_le.mp this).resolve_left fun h => ?_
    exact ne (maxQ.eq_of_le pT.ne_top (pT.le_of_pow_le h))
  have cop : Q^a ⊔ J = ⊤ := by
    refine Ideal.pow_sup_eq_top ?_
    refine (Ideal.isMaximal_def.mp maxQ).2 _ ((le_sup_left).lt_of_ne fun h => ?_)
    exact notdvd (Ideal.dvd_iff_le.mpr (h ▸ le_sup_right))
  obtain ⟨u, hu, v, hv, sum⟩ := Submodule.mem_sup.mp (cop ▸ Submodule.mem_top : (1:S) ∈ Q^a ⊔ J)
  have idem : (p:S) ∣ v^2 - v := by
    rw [← Ideal.mem_span_singleton, hJ, show v^2 - v = -(u*v) by linear_combination v * sum]
    exact neg_mem (Ideal.mul_mem_mul hu hv)
  obtain ⟨f, hf, d⟩ := lift idem
  have fT : f ∈ T := by
    have := T.add_mem (T.mem_of_dvd d (mem_prime T hT pT)) (JT hv)
    rwa [sub_add_cancel] at this
  have fQ : 1 - f ∈ Q := by
    have := Q.sub_mem (Ideal.pow_le_self a0 hu) (Q.mem_of_dvd d (mem_prime Q hQ pQ))
    rwa [show u - (f - v) = 1 - f by linear_combination sum] at this
  have : f * (1 - f) = 0 := by linear_combination -hf
  rcases mul_eq_zero.mp this with h | h
  · rw [h, sub_zero] at fQ
    exact pQ.ne_top ((Ideal.eq_top_iff_one _).mpr fQ)
  · rw [← sub_eq_zero.mp h] at fT
    exact pT.ne_top ((Ideal.eq_top_iff_one _).mpr fT)

/-- Step 1. `S` has exactly one nonzero prime ideal, and it contains `p`. -/
theorem one_prime (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [Algebra ℤ_[p] S]
    [IsDedekindDomain S] [Module.Finite ℤ_[p] S] [FaithfulSMul ℤ_[p] S] :
    ∃ Q : Ideal S, Q ≠ ⊥ ∧ Q.IsPrime ∧ (p:S) ∈ Q ∧ ∀ T : Ideal S, T ≠ ⊥ → T.IsPrime → T = Q := by
  obtain ⟨Q, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S)
    (IsLocalRing.maximalIdeal ℤ_[p])
  have mem : (p:S) ∈ Q := by
    have : (p:ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _
    rw [lies.over, Ideal.mem_under, map_natCast] at this
    exact this
  have h0 : Q ≠ ⊥ := fun h => p_ne (p := p) (S := S) (by rwa [h, Ideal.mem_bot] at mem)
  exact ⟨Q, h0, max.isPrime, mem, fun T hT pT => at_most_one (p := p) hT pT h0 max.isPrime⟩

end prime

end Arche.Lessons.PadicAnalysis.ExtensionPrime
