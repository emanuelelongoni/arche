import Arche.Lessons.NumberFieldUnits.KummerLemma
import Arche.Lessons.NumberFieldUnits.SharedB
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.NumberFieldUnits.Kummer
open Finset NumberField CyclotomicIntegers KummerLemma SharedB

/-! ### Step 1. The prime three -/

/-- A cube of a number that is not divisible by `3` is `±1` modulo `9`; a sum of two such numbers
is `0`, `2` or `-2`. -/
lemma three (x y z : ℤ) (hx : ¬ (3:ℤ) ∣ x) (hy : ¬ (3:ℤ) ∣ y) (hz : ¬ (3:ℤ) ∣ z) :
    x^3 + y^3 ≠ z^3 := by
  have cube (t : ℤ) (h : ¬ (3:ℤ) ∣ t) : t^3 % 9 = 1 ∨ t^3 % 9 = 8 := by
    have : t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 4 ∨ t % 9 = 5 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
    rcases this with e | e | e | e | e | e <;> simp [pow_succ, Int.mul_emod, e]
  intro e
  have := cube x hx
  have := cube y hy
  have := cube z hz
  omega

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K}

/-! ### Step 2. The factors are powers -/

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
lemma rt_primitive (hz : IsPrimitiveRoot z p) : IsPrimitiveRoot (rt hz) p :=
  IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hz RingOfIntegers.coe_injective

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
/-- `x^p + y^p = ∏ (x + ζ^i y)`. -/
lemma factorisation (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) (x y : 𝓞 K) :
    x^p + y^p = ∏ i ∈ range p, (x + rt hz^i*y) := by
  have w := rt_primitive hz
  rw [w.pow_add_pow_eq_prod_add_mul _ _ (hp.out.odd_of_ne_two odd)]
  symm
  apply prod_bij (fun i _ => rt hz^i)
  · intro i _
    exact (Polynomial.mem_nthRootsFinset hp.out.pos _).mpr
      (by rw [← pow_mul, mul_comm, pow_mul, w.pow_eq_one, one_pow])
  · intro i hi j hj e
    exact w.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  · intro t ht
    obtain ⟨i, hi, e⟩ := w.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hp.out.pos _).mp ht)
    exact ⟨i, mem_range.mpr hi, e⟩
  · intros; rfl

/-- `ζ^i - ζ^j` is `π` times a unit. -/
lemma difference (hz : IsPrimitiveRoot z p) {i j : ℕ} (h : i < j) (hj : j < p) :
    ∃ e : (𝓞 K)ˣ, rt hz^i - rt hz^j = (1 - rt hz)*e := by
  obtain ⟨e, he⟩ := specialUnit hz (a := j - i) (by omega) (by omega)
  -- a unit of `ℤ[ζ]` is a unit of the ring of integers
  let f : Algebra.adjoin ℤ {z} →+* 𝓞 K :=
    { toFun := fun x => ⟨x, (ringOfIntegers hz _).mpr x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let Z : (𝓞 K)ˣ := ⟨rt hz, conj p K (rt hz), conj_rt hz, by rw [mul_comm, conj_rt hz]⟩
  refine ⟨Z^i * Units.map (f : _ →* 𝓞 K) e, ?_⟩
  apply RingOfIntegers.coe_injective
  change z^i - z^j = (1 - z)*(z^i * ((e : Algebra.adjoin ℤ {z}) : K))
  have n1 : 1 - z ≠ 0 := by simpa using one_sub_ne hz le_rfl hp.out.one_lt
  rw [he]
  field_simp
  rw [mul_sub, ← pow_add, Nat.add_sub_cancel' h.le, mul_one]

/-- The ideals `(x + ζ^i y)` are pairwise coprime. -/
lemma pairwiseCoprime (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) {x y t : ℤ} (co : IsCoprime x y)
    (e : x^p + y^p = t^p) (pt : ¬ (p:ℤ) ∣ t) {i j : ℕ} (h : i < j) (hj : j < p) :
    IsCoprime (Ideal.span {(x : 𝓞 K) + rt hz^i*y}) (Ideal.span {(x : 𝓞 K) + rt hz^j*y}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra ne
  -- a prime ideal `P` that contains both
  obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal _ ne
  have mi : (x : 𝓞 K) + rt hz^i*y ∈ P := le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have mj : (x : 𝓞 K) + rt hz^j*y ∈ P := le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have my : (rt hz^i - rt hz^j)*y ∈ P := by
    convert P.sub_mem mi mj using 1; ring
  have mx : (rt hz^i - rt hz^j)*x ∈ P := by
    convert P.sub_mem (P.mul_mem_left (rt hz^i) mj) (P.mul_mem_left (rt hz^j) mi) using 1; ring
  obtain ⟨a, b, ab⟩ := co
  have md : rt hz^i - rt hz^j ∈ P := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) ab
    push_cast at this
    convert P.add_mem (P.mul_mem_left (a : 𝓞 K) mx) (P.mul_mem_left (b : 𝓞 K) my) using 1
    linear_combination (-(rt hz^i - rt hz^j))*this
  obtain ⟨u, hu⟩ := difference hz h hj
  have mp : 1 - rt hz ∈ P := by
    rw [hu] at md
    exact (Ideal.mul_unit_mem_iff_mem P u.isUnit).mp md
  -- so `P = (π)`
  have ne0 : Ideal.span {1 - rt hz} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro e
    have : (1 : K) - z = 0 := congrArg (algebraMap (𝓞 K) K) e
    exact one_sub_ne hz le_rfl hp.out.one_lt (by simpa using this)
  have PP : Ideal.span {1 - rt hz} = P :=
    ((piPrime hz).isMaximal ne0).eq_of_le max.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr mp)
  -- and `t ∈ (π) ∩ ℤ = pℤ`
  have tp : ((t : 𝓞 K))^p ∈ P := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) e
    push_cast at this
    rw [← this, factorisation hz odd]
    exact Ideal.mem_of_dvd P (dvd_prod_of_mem _ (mem_range.mpr hj)) mj
  exact pt ((int_mem hz t).mp (PP ▸ max.isPrime.mem_of_pow_mem p tp))

/-- `x + ζ y = u α^p` for a regular prime. -/
lemma factorPower (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) (reg : ¬ p ∣ classNumber K)
    {x y t : ℤ} (co : IsCoprime x y) (e : x^p + y^p = t^p) (pt : ¬ (p:ℤ) ∣ t) :
    ∃ (u : (𝓞 K)ˣ) (α : 𝓞 K), (x : 𝓞 K) + rt hz*y = u*α^p := by
  have prod : ∏ i ∈ range p, ((x : 𝓞 K) + rt hz^i*y) = (t : 𝓞 K)^p := by
    rw [← factorisation hz odd]; exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) e
  have pw : ∀ i ∈ range p, ∀ j ∈ range p, i ≠ j →
      IsCoprime (Ideal.span {(x : 𝓞 K) + rt hz^i*y}) (Ideal.span {(x : 𝓞 K) + rt hz^j*y}) := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with l | l
    · exact pairwiseCoprime hz odd co e pt l (mem_range.mp hj)
    · exact (pairwiseCoprime hz odd co e pt l (mem_range.mp hi)).symm
  have one : 1 ∈ range p := mem_range.mpr hp.out.one_lt
  obtain ⟨I, hI⟩ := idealPowers (J := Ideal.span {(t : 𝓞 K)}) pw
    (by rw [Ideal.prod_span_singleton, prod, Ideal.span_singleton_pow]) 1 one
  rw [pow_one] at hI
  have ne : (x : 𝓞 K) + rt hz*y ≠ 0 := by
    intro e0
    have : (t : 𝓞 K)^p = 0 := by
      rw [← prod]; exact prod_eq_zero one (by rw [pow_one, e0])
    have t0 : t = 0 := by exact_mod_cast eq_zero_of_pow_eq_zero this
    exact pt (t0 ▸ dvd_zero _)
  exact powerOfIdeal hp.out.ne_zero ((hp.out.coprime_iff_not_dvd).mpr reg) ne hI

/-! ### Step 3. A congruence -/

lemma conj_factor (hz : IsPrimitiveRoot z p) (x y : ℤ) :
    conj p K ((x : 𝓞 K) + rt hz*y) = x + conj p K (rt hz)*y := by
  rw [map_add, map_mul, map_intCast, map_intCast]

/-- There is `k` with `x + ζ y - ζ^(2k) x - ζ^(2k-1) y ∈ p𝓞`. The factor `ζ^(-1)` is written
as the conjugate of `ζ`. -/
lemma congruence (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) {x y : ℤ} {u : (𝓞 K)ˣ} {α : 𝓞 K}
    (h : (x : 𝓞 K) + rt hz*y = u*α^p) :
    ∃ k : ℕ, (x : 𝓞 K) + rt hz*y - rt hz^(2*k)*x - rt hz^(2*k)*conj p K (rt hz)*y
      ∈ Ideal.span {(p : 𝓞 K)} := by
  obtain ⟨k, v, hv, huv⟩ := realUnit hz odd u
  obtain ⟨a, ha⟩ := pthPower hz α
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
  -- `x + ζ y ≡ ζ^k v a` and `x + ζ⁻¹ y ≡ ζ^(-k) v a`
  have e1 : (x : 𝓞 K) + rt hz*y = rt hz^k*v*(a + p*c) := by
    rw [h, huv]; linear_combination (rt hz^k*(v : 𝓞 K))*hc
  have e2 := congrArg (conj p K) e1
  rw [conj_factor] at e2
  simp only [map_mul, map_pow, map_add, map_intCast, map_natCast, hv] at e2
  have ci : rt hz^k * conj p K (rt hz)^k = 1 := by rw [← mul_pow, conj_rt, one_pow]
  refine ⟨k, Ideal.mem_span_singleton.mpr ⟨rt hz^k*v*(c - conj p K c), ?_⟩⟩
  linear_combination e1 - rt hz^(2*k)*e2 - rt hz^k*v*(a + p*conj p K c)*ci

/-- The same congruence with exponents below `p`: `n ≡ 2k-1` and `m ≡ 2k`. -/
lemma smallExponents (hz : IsPrimitiveRoot z p) (k : ℕ) : ∃ m n : ℕ, m < p ∧ n < p ∧
    (n + 1 = m ∨ m = 0 ∧ n + 1 = p) ∧
    rt hz^(2*k) = rt hz^m ∧ rt hz^(2*k)*conj p K (rt hz) = rt hz^n := by
  have pos := hp.out.pos
  have red : rt hz^(2*k) = rt hz^(2*k % p) := by
    conv_lhs => rw [← Nat.div_add_mod (2*k) p, pow_add, pow_mul, rt_pow, one_pow, one_mul]
  have lt := Nat.mod_lt (2*k) pos
  rcases Nat.eq_zero_or_pos (2*k % p) with e | e
  · refine ⟨0, p - 1, pos, by omega, .inr ⟨rfl, by omega⟩, by rw [red, e], ?_⟩
    have : rt hz^(p-1)*rt hz = 1 := by rw [← pow_succ, Nat.sub_add_cancel pos, rt_pow]
    rw [red, e]
    linear_combination (-conj p K (rt hz))*this + rt hz^(p-1)*conj_rt hz
  · refine ⟨2*k % p, 2*k % p - 1, lt, by omega, .inl (by omega), red, ?_⟩
    have : rt hz^(2*k % p) = rt hz^(2*k % p - 1)*rt hz := by
      rw [← pow_succ, Nat.sub_add_cancel e]
    rw [red, this]
    linear_combination rt hz^(2*k % p - 1)*conj_rt hz

/-! ### Step 4. Comparing coefficients -/

/-- `1, ζ, …, ζ^(p-2)` are independent. -/
lemma independent (hz : IsPrimitiveRoot z p) (r : ℕ → ℤ)
    (h : ∑ i ∈ range (p-1), (r i : 𝓞 K)*rt hz^i = 0) : ∀ i < p-1, r i = 0 := by
  let B := hz.powerBasis ℚ
  have dim : B.dim = p - 1 := by rw [← B.finrank, degree p K]
  have li := Fintype.linearIndependent_iff.mp B.basis.linearIndependent (fun i => (r i : ℚ)) (by
    have e := congrArg (algebraMap (𝓞 K) K) h
    rw [map_sum, map_zero, ← dim, ← Fin.sum_univ_eq_sum_range
      (fun i => algebraMap (𝓞 K) K ((r i : 𝓞 K)*rt hz^i))] at e
    rw [← e]
    refine sum_congr rfl fun i _ => ?_
    rw [B.basis_eq_pow, show B.gen = z from hz.powerBasis_gen ℚ, Rat.smul_def, map_mul, map_pow,
      map_intCast, show algebraMap (𝓞 K) K (rt hz) = z from rfl, Rat.cast_intCast])
  intro i hi
  exact_mod_cast li ⟨i, by omega⟩

/-- If `∑ c_i ζ^i` with `0 ≤ i ≤ p-1` is in `p𝓞`, all `c_i` are congruent modulo `p`: the
sum of the `ζ^i` is `0`, and that is the only relation. -/
lemma coefficientsCongruent (hz : IsPrimitiveRoot z p) (c : ℕ → ℤ)
    (h : ∑ i ∈ range p, (c i : 𝓞 K)*rt hz^i ∈ Ideal.span {(p : 𝓞 K)}) :
    ∀ i < p, (p:ℤ) ∣ c i - c (p-1) := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h
  obtain ⟨a, ha⟩ := expand hz w
  have pos := hp.out.pos
  have zero := (rt_primitive hz).geom_sum_eq_zero hp.out.one_lt
  have split (f : ℕ → 𝓞 K) : ∑ i ∈ range p, f i = ∑ i ∈ range (p-1), f i + f (p-1) := by
    rw [← sum_range_succ, Nat.sub_add_cancel pos]
  have rel : ∑ i ∈ range (p-1), ((c i - c (p-1) - p*a i : ℤ) : 𝓞 K)*rt hz^i = 0 := by
    have e1 : ∑ i ∈ range (p-1), ((c i - c (p-1) - p*a i : ℤ) : 𝓞 K)*rt hz^i
        = ∑ i ∈ range (p-1), (c i : 𝓞 K)*rt hz^i - c (p-1) * ∑ i ∈ range (p-1), rt hz^i
          - p * ∑ i ∈ range (p-1), (a i : 𝓞 K)*rt hz^i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by push_cast; ring
    rw [split] at zero hw
    rw [e1, ← ha]
    linear_combination hw - (c (p-1) : 𝓞 K)*zero
  intro i hi
  rcases Nat.lt_or_ge i (p-1) with l | l
  · exact ⟨a i, by linarith [independent hz _ rel i l]⟩
  · rw [show i = p-1 by omega, sub_self]; exact dvd_zero _

/-- For a regular prime `p ≥ 5` and coprime `x, y` the equation gives `x ≡ y`. -/
lemma equalResidues (hz : IsPrimitiveRoot z p) (p5 : 5 ≤ p) (reg : ¬ p ∣ classNumber K)
    {x y t : ℤ} (co : IsCoprime x y) (e : x^p + y^p = t^p) (px : ¬ (p:ℤ) ∣ x) (py : ¬ (p:ℤ) ∣ y)
    (pt : ¬ (p:ℤ) ∣ t) : (p:ℤ) ∣ x - y := by
  have odd : p ≠ 2 := by omega
  obtain ⟨u, α, h⟩ := factorPower hz odd reg co e pt
  obtain ⟨k, hk⟩ := congruence hz odd h
  obtain ⟨m, n, mp, np, mn, em, en⟩ := smallExponents hz k
  rw [en, em] at hk
  let c : ℕ → ℤ := fun i => (if i = 0 then x else 0) + (if i = 1 then y else 0)
    - (if i = m then x else 0) - (if i = n then y else 0)
  have sum : ∑ i ∈ range p, (c i : 𝓞 K)*rt hz^i
      = (x : 𝓞 K) + rt hz*y - rt hz^m*x - rt hz^n*y := by
    have single (j : ℕ) (hj : j < p) (s : ℤ) :
        ∑ i ∈ range p, ((if i = j then s else 0 : ℤ) : 𝓞 K)*rt hz^i = s*rt hz^j := by
      rw [sum_eq_single j]
      · simp
      · intro i _ ne; simp [ne]
      · intro h; exact absurd (mem_range.mpr hj) h
    simp only [c, Int.cast_sub, Int.cast_add, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    rw [single 0 (by omega), single 1 (by omega), single m mp, single n np]
    ring
  have all := coefficientsCongruent hz c (by rw [sum]; exact hk)
  -- at most four coefficients are not zero, and `p ≥ 5`
  obtain ⟨f, fp, hf⟩ : ∃ f < p, c f = 0 := by
    have : ∃ f < 5, f ≠ 0 ∧ f ≠ 1 ∧ f ≠ m ∧ f ≠ n := by
      by_cases h2 : 2 ≠ m ∧ 2 ≠ n
      · exact ⟨2, by omega, by omega, by omega, h2.1, h2.2⟩
      · by_cases h3 : 3 ≠ m ∧ 3 ≠ n
        · exact ⟨3, by omega, by omega, by omega, h3.1, h3.2⟩
        · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨f, l, h0, h1, h2, h3⟩ := this
    exact ⟨f, by omega, by simp [c, h0, h1, h2, h3]⟩
  have dvd (i : ℕ) (hi : i < p) : (p:ℤ) ∣ c i := by
    have := dvd_sub (all i hi) (all f fp)
    simpa [hf] using this
  have d0 := dvd 0 (by omega)
  have d1 := dvd 1 (by omega)
  rcases mn with mn | ⟨m0, n1⟩
  · by_cases n0 : n = 0
    · -- `ζ^(2k-1) = 1`: the only possible case
      have : m = 1 := by omega
      subst this; subst n0
      simpa [c] using d0
    · -- four different numbers, or `ζ^(2k-1) = ζ`
      have m0 : (0:ℕ) ≠ m := by omega
      have n0' : (0:ℕ) ≠ n := Ne.symm n0
      exact absurd (by simpa [c, m0, n0'] using d0) px
  · -- `ζ^(2k) = 1`
    have h1 : (1:ℕ) ≠ m := by omega
    have h2 : (1:ℕ) ≠ n := by omega
    exact absurd (by simpa [c, h1, h2] using d1) py

/-! ### Step 5. The end -/

/-- The equation has no solution with coprime `x, y`. -/
lemma coprimeCase (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) (reg : ¬ p ∣ classNumber K)
    {x y t : ℤ} (co : IsCoprime x y) (e : x^p + y^p = t^p) (px : ¬ (p:ℤ) ∣ x) (py : ¬ (p:ℤ) ∣ y)
    (pt : ¬ (p:ℤ) ∣ t) : False := by
  have p3 : p ≠ 3 := by
    rintro rfl
    exact three x y t (by exact_mod_cast px) (by exact_mod_cast py) (by exact_mod_cast pt) e
  have p4 : p ≠ 4 := by rintro rfl; exact absurd hp.out (by decide)
  have p5 : 5 ≤ p := by have := hp.out.two_le; omega
  have op := hp.out.odd_of_ne_two odd
  -- a common divisor of `x` and `t` divides `y`
  have cot : IsCoprime x (-t) := by
    apply IsCoprime.neg_right
    have : IsCoprime (x^p) (t^p) := by
      rw [← e, show x^p + y^p = y^p + 1*x^p by ring]
      exact (co.pow (m := p) (n := p)).add_mul_left_right 1 |> fun h => by simpa [mul_comm] using h
    exact (IsCoprime.pow_iff hp.out.pos hp.out.pos).mp this
  have a := equalResidues hz p5 reg co e px py pt
  have b := equalResidues hz p5 reg cot (t := -y)
    (by rw [op.neg_pow, op.neg_pow]; linarith) px (by rwa [dvd_neg]) (by rwa [dvd_neg])
  -- Fermat's little theorem
  have f (s : ℤ) : (p:ℤ) ∣ s^p - s := by
    have : ((s^p - s : ℤ) : ZMod p) = 0 := by push_cast; rw [ZMod.pow_card, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have s : (p:ℤ) ∣ x + y - t := by
    have := dvd_sub (dvd_sub (f t) (f x)) (f y)
    rw [show t^p - t - (x^p - x) - (y^p - y) = x + y - t by linarith] at this
    exact this
  have three : (p:ℤ) ∣ 3*x := by
    have := dvd_add (dvd_add a b) s
    rwa [show x - y + (x - -t) + (x + y - t) = 3*x by ring] at this
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd three with h | h
  · have := Nat.le_of_dvd (by norm_num) (show p ∣ 3 by exact_mod_cast h)
    omega
  · exact px h

/-- A prime `p` is regular if it does not divide the class number of `ℚ(e^(2πi/p))`. -/
def Regular (p : ℕ) [Fact p.Prime] : Prop := ¬ p ∣ classNumber (Cyc p)

/-- nt.units.kummer.proof. The first case of Fermat's last theorem for regular primes: for an odd
regular prime `p` there are no integers `x, y, z` with `x^p + y^p = z^p` of which none is
divisible by `p`. -/
theorem kummer (p : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2) (reg : Regular p) :
    ¬ ∃ x y z : ℤ, x^p + y^p = z^p ∧ ¬ (p:ℤ) ∣ x ∧ ¬ (p:ℤ) ∣ y ∧ ¬ (p:ℤ) ∣ z := by
  rintro ⟨x, y, t, e, px, py, pt⟩
  -- divide by the common divisor
  have x0 : x ≠ 0 := by rintro rfl; exact px (dvd_zero _)
  have g0 : ((x.gcd y : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast fun h => x0 (Int.gcd_eq_zero_iff.mp h).1
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right x y
  have gt : ((x.gcd y : ℕ) : ℤ) ∣ t := by
    rw [← Int.pow_dvd_pow_iff hp.out.ne_zero, ← e]
    exact dvd_add (pow_dvd_pow_of_dvd (Int.gcd_dvd_left x y) p)
      (pow_dvd_pow_of_dvd (Int.gcd_dvd_right x y) p)
  obtain ⟨c, hc⟩ := gt
  have co : IsCoprime a b := by
    obtain ⟨r, s, h⟩ : ∃ r s : ℤ, ((x.gcd y : ℕ) : ℤ) = x*r + y*s := ⟨_, _, Int.gcd_eq_gcd_ab x y⟩
    refine ⟨r, s, mul_left_cancel₀ g0 ?_⟩
    linear_combination (-r)*ha - s*hb - h
  have e' : a^p + b^p = c^p := by
    apply mul_left_cancel₀ (pow_ne_zero p g0)
    rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← ha, ← hb, ← hc, e]
  exact coprimeCase (zk_primitive p) odd reg co e'
    (fun h => px (ha ▸ h.mul_left _)) (fun h => py (hb ▸ h.mul_left _))
    (fun h => pt (hc ▸ h.mul_left _))
end Arche.Lessons.NumberFieldUnits.Kummer
