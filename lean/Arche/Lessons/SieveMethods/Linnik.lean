import Arche.Lessons.AnalyticPrimes.Mertens
import Arche.Lessons.SieveMethods.Squares

namespace Arche.Lessons.SieveMethods.Linnik
open Finset Filter Topology
open Arche.Lessons.AnalyticPrimes.Mertens (primes)

/-- The least positive integer that is a quadratic nonresidue modulo `p`. -/
noncomputable def leastNonresidue (p : ℕ) : ℕ := sInf {n : ℕ | 0 < n ∧ ¬ IsSquare (n : ZMod p)}

open scoped Classical in
/-- The set `Z`: the `n ≤ x` all of whose prime divisors are at most `y`. -/
noncomputable def smooth (x : ℕ) (y : ℝ) : Finset ℕ :=
  (Icc 1 x).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ y

lemma mem_smooth {x : ℕ} {y : ℝ} {n : ℕ} : n ∈ smooth x y ↔
    n ∈ Icc 1 x ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ y := by
  classical
  rw [smooth, mem_filter]

/-- The idea: products of residues are residues. -/
lemma smooth_square {p : ℕ} {y : ℝ} (hp : y < leastNonresidue p) (n : ℕ)
    (hn : ∀ q : ℕ, q.Prime → q ∣ n → (q:ℝ) ≤ y) : IsSquare (n : ZMod p) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q n hq ih =>
    have h1 : IsSquare (q : ZMod p) := by
      by_contra h
      have h2 : leastNonresidue p ≤ q := Nat.sInf_le ⟨hq.pos, h⟩
      have h3 : (leastNonresidue p : ℝ) ≤ q := by exact_mod_cast h2
      linarith [hn q hq (dvd_mul_right _ _)]
    rw [Nat.cast_mul]
    exact h1.mul (ih fun r hr h => hn r hr (h.mul_left q))

/-- nt.sieves.linnik.proof, step 1, for a finite set `E` of exceptional primes. -/
theorem exceptional {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime ∧ p ≠ 2 ∧ p ≤ N ∧ y < leastNonresidue p) :
    (E.card : ℝ) * (smooth (N^2) y).card ≤ 2 * (Real.pi + 1) * (N:ℝ)^2 := by
  let Z : Finset ℤ := (smooth (N^2) y).map Nat.castEmbedding
  have hZ : Z ⊆ Ioc 0 (0 + ((N^2 : ℕ) : ℤ)) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_smooth.mp hm).1
    rw [mem_Ioc, zero_add, Nat.castEmbedding_apply]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have key := Squares.residues Z 0 (N^2) hZ (Q := N) (by exact_mod_cast hN) E
    (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1, by exact_mod_cast (hE p hp).2.2.1⟩) (by
      intro p hp n hn
      obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
      simpa using smooth_square (hE p hp).2.2.2 m (mem_smooth.mp hm).2)
  rw [card_map] at key
  push_cast at key
  have : (0:ℝ) ≤ (smooth (N^2) y).card := Nat.cast_nonneg _
  linarith

/-- An `n ≤ x` has at most `2 k` prime divisors greater than `x ^ θ`, if `1 ≤ 2 k θ`. -/
lemma fewLarge {x : ℕ} (hx : 2 ≤ x) {k : ℕ} {θ : ℝ} (hθ : 1 ≤ 2 * k * θ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (x:ℝ) ^ θ < p) {n : ℕ} (hn : n ∈ Icc 1 x) :
    (n.primeFactors ∩ P).card ≤ 2 * k := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp hn
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  set T := n.primeFactors ∩ P
  by_contra! hc
  have hT0 : T.Nonempty := card_pos.mp (by omega)
  have a1 : ∏ p ∈ T, p ≤ n := Nat.le_of_dvd h1
    ((prod_dvd_prod_of_subset _ _ _ inter_subset_left).trans (Nat.prod_primeFactors_dvd n))
  have a2 : ((x:ℝ) ^ θ) ^ T.card ≤ ∏ p ∈ T, (p:ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun p hp => (hP p (mem_inter.mp hp).2).2.le
  have a3 : ((x:ℝ) ^ θ) ^ T.card ≤ (x:ℝ) ^ (1:ℝ) := by
    rw [Real.rpow_one]
    refine a2.trans ?_
    rw [← Nat.cast_prod]; exact_mod_cast a1.trans h2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_le_rpow_left_iff hx1] at a3
  have hc' : (2 * k + 1 : ℝ) ≤ T.card := by exact_mod_cast hc
  nlinarith

/-- Count the products `p₁ ⋯ p_k m` of the second step. -/
lemma products {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : 2 ≤ k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (x:ℝ) ^ ((1:ℝ)/k - ((1:ℝ)/k)^2) < p ∧ (p:ℝ) ≤ (x:ℝ) ^ ((1:ℝ)/k)) :
    (x:ℝ) / 2 * (∑ p ∈ P, 1 / (p:ℝ)) ^ k ≤ (2 * k : ℝ) ^ k * (smooth x ((x:ℝ) ^ ((1:ℝ)/k))).card := by
  classical
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  set η := (1:ℝ)/k with hη
  have hη0 : 0 < η := by positivity
  have hη1 : k * η = 1 := by rw [hη]; field_simp
  have hη2 : η ≤ 1/2 := by nlinarith
  set y := (x:ℝ) ^ η
  let F := Fintype.piFinset fun _ : Fin k => P
  let D : Finset ((_ : Fin k → ℕ) × ℕ) := F.sigma fun t => Icc 1 (x / ∏ i, t i)
  have hF : ∀ t ∈ F, ∀ i, t i ∈ P := fun t ht => Fintype.mem_piFinset.mp ht
  have hpos : ∀ t ∈ F, 0 < ∏ i, t i := fun t ht => prod_pos fun i _ => (hP _ (hF t ht i)).1.pos
  -- `p₁ ⋯ p_k ≤ x`
  have hupper : ∀ t ∈ F, ∏ i, t i ≤ x := by
    intro t ht
    have : ∏ i, (t i : ℝ) ≤ y ^ k := by
      calc ∏ i, (t i : ℝ) ≤ ∏ _i : Fin k, y :=
            prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (hP _ (hF t ht i)).2.2
        _ = _ := by simp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm, hη1, Real.rpow_one, ← Nat.cast_prod]
      at this
    exact_mod_cast this
  -- `m ≤ x ^ η`
  have hm : ∀ t ∈ F, ∀ m ∈ Icc 1 (x / ∏ i, t i), (m:ℝ) ≤ y := by
    intro t ht m hm
    have h1 : m * ∏ i, t i ≤ x := (Nat.le_div_iff_mul_le (hpos t ht)).mp (mem_Icc.mp hm).2
    have h2 : (x:ℝ) ^ (1 - η) ≤ ∏ i, (t i : ℝ) := by
      calc (x:ℝ) ^ (1 - η) = ∏ _i : Fin k, (x:ℝ) ^ (η - η^2) := by
            rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul hx0.le]
            congr 1; linear_combination (η - 1) * hη1
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (hP _ (hF t ht i)).2.1.le
    have h3 : (m:ℝ) * ∏ i, (t i : ℝ) ≤ x := by rw [← Nat.cast_prod]; exact_mod_cast h1
    have h4 : (x:ℝ) = y * (x:ℝ) ^ (1 - η) := by
      rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
    have h5 : (0:ℝ) < (x:ℝ) ^ (1 - η) := by positivity
    refine le_of_mul_le_mul_right ?_ h5
    rw [← h4]
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)).trans h3
  -- the product lies in `Z`
  let g : ((_ : Fin k → ℕ) × ℕ) → ℕ := fun z => (∏ i, z.1 i) * z.2
  have hg : ∀ z ∈ D, g z ∈ smooth x y := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sigma.mp hz
    have hz1 := (mem_Icc.mp h2).1
    refine mem_smooth.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (hpos _ h1) hz1, ?_⟩, fun p hp hd => ?_⟩
    · change (∏ i, z.1 i) * z.2 ≤ x
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le (hpos _ h1)).mp (mem_Icc.mp h2).2
    · rcases (hp.dvd_mul).mp hd with h | h
      · obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
        rw [(Nat.prime_dvd_prime_iff_eq hp (hP _ (hF _ h1 i)).1).mp hi]
        exact (hP _ (hF _ h1 i)).2.2
      · exact le_trans (by exact_mod_cast Nat.le_of_dvd hz1 h) (hm _ h1 _ h2)
  -- each number arises at most `(2 k) ^ k` times
  have hfib : ∀ n ∈ smooth x y, (D.filter fun z => g z = n).card ≤ (2 * k) ^ k := by
    intro n hn
    have hn1 := (mem_smooth.mp hn).1
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn1).1
    have h1 : (D.filter fun z => g z = n).card ≤
        (Fintype.piFinset fun _ : Fin k => n.primeFactors ∩ P).card := by
      refine card_le_card_of_injOn (fun z => z.1) ?_ ?_
      · intro z hz
        obtain ⟨a, b⟩ := mem_filter.mp hz
        have a1 := (mem_sigma.mp a).1
        refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => mem_inter.mpr ⟨?_, hF _ a1 i⟩)
        refine Nat.mem_primeFactors.mpr ⟨(hP _ (hF _ a1 i)).1, ?_, hn0⟩
        rw [← b]; exact (dvd_prod_of_mem _ (mem_univ i)).mul_right _
      · rintro ⟨t, m⟩ hz ⟨t', m'⟩ hz' h
        obtain ⟨a, b⟩ := mem_filter.mp hz
        obtain ⟨_, b'⟩ := mem_filter.mp hz'
        obtain rfl : t = t' := h
        have := Nat.eq_of_mul_eq_mul_left (hpos _ (mem_sigma.mp a).1) (b.trans b'.symm)
        simp only at this
        rw [this]
    refine h1.trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine Nat.pow_le_pow_left (fewLarge hx (θ := η - η^2) ?_ P
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hn1) k
    have : 2 * k * (η - η^2) = 2 * (k * η) * (1 - η) := by ring
    rw [this, hη1]; linarith
  have hcount : (D.card : ℝ) ≤ (2 * k : ℝ) ^ k * (smooth x y).card := by
    have := card_le_mul_card_image_of_maps_to hg _ hfib
    exact_mod_cast this
  refine le_trans ?_ hcount
  -- the number of the `m` is at least `x / (2 p₁ ⋯ p_k)`
  rw [sum_pow', mul_sum, card_sigma, Nat.cast_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, prod_div_distrib, prod_const_one, ← Nat.cast_prod]
  have h0 := hpos t ht
  have h0' : (0:ℝ) < (∏ i, t i : ℕ) := by exact_mod_cast h0
  have h1 : 1 ≤ x / ∏ i, t i := (Nat.one_le_div_iff h0).mpr (hupper t ht)
  have h1' : (1:ℝ) ≤ (x / ∏ i, t i : ℕ) := by exact_mod_cast h1
  have h2 : (x:ℝ) / (∏ i, t i : ℕ) < (x / ∏ i, t i : ℕ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.lt_floor_add_one _
  have h3 : (x:ℝ) / 2 * (1 / (∏ i, t i : ℕ)) = x / (∏ i, t i : ℕ) / 2 := by ring
  rw [h3]; linarith

/-- The sum of `1/p` over `x ^ a < p ≤ x ^ b` tends to `ln (b / a)`, by the theorem of Mertens. -/
lemma mertensLimit {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ => ∑ p ∈ primes (x ^ b) \ primes (x ^ a), 1 / (p:ℝ)) atTop
      (𝓝 (Real.log (b / a))) := by
  obtain ⟨M, hM⟩ := AnalyticPrimes.Mertens.certificate.1
  have hb : 0 < b := ha.trans hab
  have h1 : Tendsto (fun x : ℝ => AnalyticPrimes.Mertens.S x - Real.log (Real.log x) - M)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_log_atTop.const_div_atTop 8)
    filter_upwards [eventually_ge_atTop 2] with x hx using hM x hx
  have h2 : ∀ {c : ℝ}, 0 < c → Tendsto (fun x : ℝ => AnalyticPrimes.Mertens.S (x ^ c) -
      Real.log (Real.log (x ^ c)) - M) atTop (𝓝 0) := fun hc =>
    h1.comp (tendsto_rpow_atTop hc)
  have h3 := ((h2 hb).sub (h2 ha)).add_const (Real.log (b / a))
  rw [sub_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsub : primes (x ^ a) ⊆ primes (x ^ b) := by
    refine filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_le_floor ?_))
    exact Real.rpow_le_rpow_of_exponent_le hx.le hab.le
  have h4 := sum_sdiff (f := fun p : ℕ => 1 / (p:ℝ)) hsub
  rw [Real.log_rpow hx0, Real.log_rpow hx0, Real.log_mul hb.ne' hl.ne', Real.log_mul ha.ne' hl.ne',
    Real.log_div hb.ne' ha.ne']
  simp only [AnalyticPrimes.Mertens.S]
  linarith

/-- nt.sieves.linnik.proof, step 2. -/
theorem manySmooth {k : ℕ} (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    c * x ≤ (smooth x ((x:ℝ) ^ ((1:ℝ)/k))).card := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  set η := (1:ℝ)/k with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1/2 := one_div_le_one_div_of_le two_pos hk2
  have ha : 0 < η - η^2 := by nlinarith
  have hab : η - η^2 < η := by nlinarith
  set l := Real.log (η / (η - η^2))
  have hl : 0 < l := Real.log_pos ((one_lt_div ha).mpr hab)
  refine ⟨(l/2)^k / (2 * (2 * k)^k), by positivity, ?_⟩
  have hev := ((mertensLimit ha hab).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_nhds (half_lt_self hl))
  filter_upwards [hev, eventually_ge_atTop 2] with x hx hx2
  simp only [Function.comp_apply] at hx
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have := products hx2 hk (primes ((x:ℝ) ^ η) \ primes ((x:ℝ) ^ (η - η^2))) (by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hp
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    refine ⟨h4, ?_, (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp h3).2⟩
    by_contra! h
    exact h2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor h⟩, h4⟩))
  have h5 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx.le k)
    (by positivity : 0 ≤ (x:ℝ)/2)).trans this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The odd primes `p ≤ N` with `n(p) > N ^ ε`. -/
def exceptionalPrimes (ε N : ℝ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p:ℝ) ≤ N ∧ N ^ ε < leastNonresidue p}

/-- nt.sieves.linnik.proof, step 3. The theorem of Linnik, for all real `N ≥ 2`. -/
theorem linnik (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N →
    (exceptionalPrimes ε N).Finite ∧ ((exceptionalPrimes ε N).ncard : ℝ) ≤ C := by
  classical
  -- a smaller `ε` gives a stronger statement
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (2/ε)
  set k := max k₀ 2 with hkdef
  have hk : 2 ≤ k := le_max_right _ _
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkε : 2 * ((1:ℝ)/k) ≤ ε := by
    have h1 : 2/ε ≤ k := hk₀.trans (by exact_mod_cast le_max_left k₀ 2)
    rw [div_le_iff₀ hε] at h1
    rw [mul_one_div, div_le_iff₀ hk0]; linarith
  obtain ⟨c, hc, hev⟩ := manySmooth hk
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨max (2 * (Real.pi + 1) / c) x₀, fun N hN => ?_⟩
  -- replace `N` by its integral part `n`
  set n := ⌊N⌋₊
  have hN0 : 0 ≤ N := by linarith
  have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hN)
  have hnN : (n:ℝ) ≤ N := Nat.floor_le hN0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (((n^2 : ℕ) : ℝ)) ^ ((1:ℝ)/k) ≤ N ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hkε).trans
      (Real.rpow_le_rpow (by linarith) hnN hε.le)
  have hsub : exceptionalPrimes ε N ⊆ (Icc 1 n : Finset ℕ) := fun p hp =>
    mem_coe.mpr (mem_Icc.mpr ⟨hp.1.pos, Nat.le_floor hp.2.2.1⟩)
  have hfin : (exceptionalPrimes ε N).Finite := (Icc 1 n).finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  set E := hfin.toFinset
  have hE : ∀ p ∈ E, p ∈ exceptionalPrimes ε N := fun p hp => hfin.mem_toFinset.mp hp
  rw [Set.ncard_eq_toFinset_card _ hfin]
  rcases le_or_gt x₀ (n^2) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have h1 := exceptional (N := n) (by omega) (y := ((n^2 : ℕ) : ℝ) ^ ((1:ℝ)/k)) E fun p hp => by
      obtain ⟨a, b, c, d⟩ := hE p hp
      exact ⟨a, b, Nat.le_floor c, hpow.trans_lt d⟩
    have h2 := hx₀ _ h
    push_cast at h2
    have h3 := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg E.card)).trans (by simpa using h1)
    rw [le_div_iff₀ hc]
    have h4 : (0:ℝ) < (n:ℝ)^2 := by positivity
    refine le_of_mul_le_mul_right ?_ h4
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : E.card ≤ n := by
      have := card_le_card (show E ⊆ Icc 1 n from fun p hp => by
        exact_mod_cast hsub (hE p hp))
      simpa using this
    have h2 : n ≤ n^2 := Nat.le_self_pow two_ne_zero n
    exact_mod_cast (h1.trans h2).trans h.le

end Arche.Lessons.SieveMethods.Linnik
