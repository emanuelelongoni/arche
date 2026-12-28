import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains

open Filter Topology Polynomial

/-- A local holomorphic factor by a power of the first coordinate, at (0,q). -/
def DivAt (F : ℂ × ℂ → ℂ) (q : ℂ) (r : ℕ) : Prop :=
  ∃ H : ℂ × ℂ → ℂ, ∀ᶠ p in 𝓝 ((0 : ℂ), q), DifferentiableAt ℂ H p ∧ F p = p.1 ^ r * H p

variable {ι : Type*} [Fintype ι]

def expansion (c : ι → ℂ) (a b : ι → ℕ) (p : ℂ × ℂ) :=
  ∑ i, c i * p.1 ^ a i * p.2 ^ b i

lemma coefficients (c : ι → ℂ) (a : ι → ℕ) {q : ℂ}
    (h : ∀ᶠ x in 𝓝 q, ∑ i, c i * x ^ a i = 0) (k : ℕ) :
    (∑ i, if k = a i then c i else 0) = 0 := by
  let P : ℂ[X] := ∑ i, C (c i) * X ^ a i
  have he : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply infinite_of_mem_nhds q
    filter_upwards [h] with x hx
    simpa [IsRoot, P, eval_finsetSum] using hx
  simpa [P, finsetSum_coeff, coeff_C_mul_X_pow] using congrArg (fun p : ℂ[X] => p.coeff k) he

lemma isolate {c : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    {q : ℂ} {j : ι}
    (h : ∀ᶠ t in 𝓝 q, (∑ i, (if a j = a i then c i else 0) * t ^ b i) = 0) :
    c j = 0 := by
  have e := coefficients _ _ h (b j)
  rw [Finset.sum_eq_single j] at e
  · simpa using e
  · intro i _ ne
    split_ifs with h₁ h₂
    · exact (ne (inj (Prod.ext h₂.symm h₁.symm))).elim
    all_goals rfl
  · simp

lemma unique_coeff {c d : ι → ℂ} {a b : ι → ℕ} (inj : Function.Injective fun i => (a i,b i))
    (h : ∀ p, expansion c a b p = expansion d a b p) (j : ι) : c j = d j := by
  apply sub_eq_zero.mp
  apply isolate (j := j) (c := fun i => c i - d i) (q := 0) inj
  apply Eventually.of_forall
  intro t
  have h' : ∀ᶠ x in 𝓝 (0 : ℂ), ∑ i, ((c i - d i) * t ^ b i) * x ^ a i = 0 := by
    apply Eventually.of_forall
    intro x
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [expansion, mul_right_comm _ (x ^ _) (t ^ _)] using h (x,t)
  simpa [ite_mul] using coefficients _ _ h' (a j)

lemma factor (c : ι → ℂ) (a b : ι → ℕ) (r : ℕ) (h : ∀ i, r ≤ a i) (p : ℂ × ℂ) :
    expansion c a b p = p.1 ^ r * expansion c (fun i => a i - r) b p := by
  unfold expansion
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← Nat.add_sub_of_le (h i), pow_add]
  ring

lemma order (c : ι → ℂ) (a b : ι → ℕ) (inj : Function.Injective fun i => (a i,b i))
    (nz : ∀ i, c i ≠ 0) (j : ι) (h : ∀ i, a j ≤ a i) (q : ℂ) :
    IsGreatest {r | DivAt (expansion c a b) q r} (a j) := by
  let H := expansion c (fun i => a i - a j) b
  have hd : Differentiable ℂ H := by unfold H expansion; fun_prop
  refine ⟨⟨H, Eventually.of_forall fun p => ⟨hd p, factor c a b _ h p⟩⟩, ?_⟩
  rintro r ⟨G, hG⟩
  by_contra! hlt
  apply nz j
  apply isolate (q := q) inj
  rw [nhds_prod_eq] at hG
  obtain ⟨s, hs, u, hu, sub⟩ := Filter.mem_prod_iff.mp hG
  filter_upwards [hu] with t ht
  have hc : ContinuousAt (fun x => G (x,t)) (0 : ℂ) :=
    (sub (show ((0 : ℂ), t) ∈ s ×ˢ u from ⟨mem_of_mem_nhds hs,ht⟩)).1.continuousAt.comp (f := fun x => (x,t))
      (by fun_prop : ContinuousAt (fun x : ℂ => (x,t)) 0)
  have he : (fun x => H (x,t)) =ᶠ[𝓝[≠] (0 : ℂ)] (fun x => x ^ (r - a j) * G (x,t)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with x hx hx0
    apply mul_left_cancel₀ (pow_ne_zero (a j) (show x ≠ 0 from hx0))
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact (factor c a b _ h (x,t)).symm.trans (sub (show (x,t) ∈ s ×ˢ u from ⟨hx,ht⟩)).2
  have h₁ : ContinuousAt (fun x => H (x,t)) (0 : ℂ) := by unfold H expansion; fun_prop
  have h₂ : ContinuousAt (fun x => x ^ (r - a j) * G (x,t)) (0 : ℂ) :=
    (continuousAt_id.pow _).mul hc
  have e := tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds) he
  simp only [zero_pow (show r - a j ≠ 0 by omega), zero_mul] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  by_cases hi : a j = a i
  · simp [hi]
  · simp [hi, zero_pow (show a i - a j ≠ 0 by have := h i; omega)]


/-- The quotient of the blow-up chart by the central involution. -/
def square (p : ℂ × ℂ) := (p.1 ^ 2, p.2)

lemma square_proper : IsProperMap square := by
  have hc : Continuous square := by unfold square; fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hc,
    isBounded_iff_forall_norm_le.mpr ⟨r+1, ?_⟩⟩
  intro p hp
  have h := hr (square p) hp
  simp only [square, Prod.norm_def, norm_pow, max_le_iff] at h ⊢
  constructor
  · nlinarith [h.1, sq_nonneg (‖p.1‖ - 1)]
  · linarith [h.2]

lemma square_quotient : Topology.IsQuotientMap square := by
  refine square_proper.isClosedMap.isQuotientMap square_proper.continuous ?_
  rintro ⟨w,t⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
  exact ⟨(x,t), Prod.ext hx rfl⟩

lemma square_fibres (p q : ℂ × ℂ) :
    square p = square q ↔ (p.1 = q.1 ∨ p.1 = -q.1) ∧ p.2 = q.2 := by
  simp [square, sq_eq_sq_iff_eq_or_eq_neg]

def swap (p : ℂ × ℂ) := (p.1 * p.2 ^ 2, p.2⁻¹)

lemma swap_chart (p : ℂ × ℂ) (h : p.2 ≠ 0) :
    swap (square p) = square (p.1 * p.2, p.2⁻¹) ∧
    swap (swap p) = p ∧ DifferentiableAt ℂ swap p := by
  refine ⟨by simp [swap,square,mul_pow], ?_, ?_⟩
  · ext <;> simp [swap] <;> field_simp
  · unfold swap; fun_prop (disch := assumption)

lemma pole_chart {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*n))
    (p : ℂ × ℂ) :
    IsPrimitiveRoot (ζ^2) n ∧
    square (ζ*p.1,(ζ^2)⁻¹*p.2) = (ζ^2*(square p).1,(ζ^2)⁻¹*(square p).2) ∧
    (ζ*p.1)*((ζ^2)⁻¹*p.2) = ζ⁻¹*(p.1*p.2) := by
  have hn' : 0 < 2*n := by omega
  have hz := hζ.ne_zero hn'.ne'
  exact ⟨hζ.pow hn' rfl, by simp [square,mul_pow], by field_simp⟩

#check IsPrimitiveRoot.ne_zero
#check IsPrimitiveRoot.dvd_of_pow_eq_one
#check IsPrimitiveRoot.pow_eq_one
#check Nat.modEq_iff_dvd
#check Int.ModEq.dvd
#check Int.ModEq.cancel_left_div_gcd
#check IsPrimitiveRoot.pow_eq_neg_one_of_even
#check IsPrimitiveRoot.pow_eq_neg_one
#check Nat.ModEq.of_mul_left

