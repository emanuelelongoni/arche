import Mathlib

open Filter Topology

noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Cone

abbrev Ambient := (ℂ × ℂ) × (ℂ × ℂ)

def Q (k : ℕ) (p : ℂ × ℂ) : Ambient :=
  ((p.1^k,p.1^(k-1)*p.2),(p.2^(k-1)*p.1,p.2^k))

private theorem invariant (k : ℕ) (hk : 2 ≤ k) (p : ℂ × ℂ) (z : ℂ)
    (hz : z^k = 1) : Q k (z • p) = Q k p := by
  have mixed (x y : ℂ) : (z*x)^(k-1)*(z*y) = x^(k-1)*y := by
    rw [mul_pow, show z^(k-1)*x^(k-1)*(z*y) = (z^(k-1)*z)*(x^(k-1)*y) by ring,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), hz, one_mul]
  simp only [Q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mixed]
  simp only [mul_pow, hz, one_mul]

theorem quotient (k : ℕ) (hk : 2 ≤ k) :
    Topology.IsQuotientMap (Set.rangeFactorization (Q k)) ∧
    ∀ p q : ℂ × ℂ, Q k p = Q k q ↔ ∃ z : ℂ, z^k = 1 ∧ q = z • p := by
  have hpos : 0 < k := by omega
  constructor
  · have hc : Continuous (Q k) := by unfold Q; fun_prop
    have hpr : IsProperMap (Q k) := by
      refine isProperMap_iff_tendsto_cocompact.mpr ⟨hc, tendsto_cocompact_cocompact_of_norm ?_⟩
      intro ε
      refine ⟨max ε 1, fun p hp => ?_⟩
      rw [Prod.norm_def, max_lt_iff] at hp
      simp only [Q, Prod.norm_def, norm_pow]
      rcases le_total ‖p.1‖ ‖p.2‖ with h | h
      · rw [max_eq_right h] at hp
        exact lt_of_lt_of_le (hp.1.trans_le (le_self_pow₀ hp.2.le hpos.ne'))
          (le_max_of_le_right (le_max_right _ _))
      · rw [max_eq_left h] at hp
        exact lt_of_lt_of_le (hp.1.trans_le (le_self_pow₀ hp.2.le hpos.ne'))
          (le_max_of_le_left (le_max_left _ _))
    exact (hpr.isClosedMap.codRestrict (Set.mem_range_self (f := Q k))).isQuotientMap
      hc.rangeFactorization Set.rangeFactorization_surjective
  intro p q
  refine ⟨fun h => ?_, ?_⟩
  · have hx : p.1^k = q.1^k := congrArg (fun w : Ambient => w.1.1) h
    have hy : p.2^k = q.2^k := congrArg (fun w : Ambient => w.2.2) h
    by_cases hp : p.1 = 0
    · have hq : q.1 = 0 := by
        by_contra hn
        exact pow_ne_zero k hn (hx.symm.trans (by rw [hp, zero_pow hpos.ne']))
      by_cases hp' : p.2 = 0
      · have hq' : q.2 = 0 := by
          by_contra hn
          exact pow_ne_zero k hn (hy.symm.trans (by rw [hp', zero_pow hpos.ne']))
        exact ⟨1, one_pow _, by ext <;> simp [hp, hq, hp', hq']⟩
      exact ⟨q.2/p.2, by rw [div_pow, ← hy, div_self (pow_ne_zero _ hp')],
        Prod.ext (by simp [hp,hq]) (div_mul_cancel₀ _ hp').symm⟩
    let z := q.1/p.1
    have hz : z^k = 1 := by unfold z; rw [div_pow, ← hx, div_self (pow_ne_zero _ hp)]
    have he : q.1 = (z • p).1 := (div_mul_cancel₀ _ hp).symm
    have hn : q.1 ≠ 0 := fun hq => pow_ne_zero k hp (hx.trans (by rw [hq, zero_pow hpos.ne']))
    refine ⟨z, hz, Prod.ext he ?_⟩
    have hm : q.1^(k-1)*q.2 = (z • p).1^(k-1)*(z • p).2 :=
      congrArg (fun w : Ambient => w.1.2) (h.symm.trans (invariant k hk p z hz).symm)
    rw [← he] at hm
    exact mul_left_cancel₀ (pow_ne_zero _ hn) hm
  · rintro ⟨z, hz, rfl⟩
    exact (invariant k hk p z hz).symm

theorem local_chart (k : ℕ) (hk : 2 ≤ k) (p : ℂ × ℂ) (hp : p.1 ≠ 0) :
    ∃ g : ℂ × ℂ → ℂ × ℂ, DifferentiableAt ℂ g (p.1^k,p.2/p.1) ∧
    (∀ᶠ q in 𝓝 p, g (q.1^k,q.2/q.1) = q) ∧
    (∀ᶠ w in 𝓝 (p.1^k,p.2/p.1), ((g w).1^k,(g w).2/(g w).1) = w) := by
  have kn : k ≠ 0 := by omega
  have hd := hasStrictDerivAt_pow k p.1
  have hn : (k : ℂ) * p.1^(k-1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr kn) (pow_ne_zero _ hp)
  let r := hd.localInverse _ _ _ hn
  let a : ℂ × ℂ := (p.1^k,p.2/p.1)
  refine ⟨fun w => (r w.1, w.2 * r w.1), ?_, ?_, ?_⟩
  · have hr : DifferentiableAt ℂ r (p.1^k) := (hd.to_localInverse hn).hasDerivAt.differentiableAt
    have hr' : DifferentiableAt ℂ (fun w : ℂ × ℂ => r w.1) a :=
      hr.comp a differentiableAt_fst
    exact hr'.prodMk (differentiableAt_snd.mul hr')
  · filter_upwards [(continuous_fst.tendsto p).eventually (hd.eventually_left_inverse hn),
      (continuous_fst.tendsto p).eventually (eventually_ne_nhds hp)] with q hq hne
    change r (q.1^k) = q.1 at hq
    exact Prod.ext hq (by dsimp; rw [hq, div_mul_cancel₀ _ hne])
  · filter_upwards [(continuous_fst.tendsto a).eventually (hd.eventually_right_inverse hn),
      (continuous_fst.tendsto a).eventually (eventually_ne_nhds (pow_ne_zero k hp))] with w hw hne
    change r w.1 ^ k = w.1 at hw
    have hrw : r w.1 ≠ 0 := fun h => hne (hw.symm.trans (by rw [h, zero_pow kn]))
    exact Prod.ext hw (mul_div_cancel_right₀ _ hrw)

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Cone
