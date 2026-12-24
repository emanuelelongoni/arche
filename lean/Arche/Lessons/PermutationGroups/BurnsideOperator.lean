import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Steps 2 to 4 of the proof of Burnside's theorem on prime degree: P. Müller's averaging
operator on the functions on the field with `p` elements. -/

namespace Arche.Lessons.PermutationGroups.BurnsideOperator

open Equiv Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The power sum `s_j` of the set `U`. -/
def s (U : Finset (ZMod p)) (j : ℕ) : ZMod p := ∑ u ∈ U, u ^ j

/-- Step 2. There is a least `m ≥ 1` with `s_m ≠ 0`, and `m ≤ |U|`. -/
lemma exists_power_sum {U : Finset (ZMod p)} (hU : U.Nonempty) (h0 : (0 : ZMod p) ∉ U) :
    ∃ m, 1 ≤ m ∧ m ≤ U.card ∧ s U m ≠ 0 ∧ ∀ j, 1 ≤ j → j < m → s U j = 0 := by
  classical
  have ex : ∃ m, 1 ≤ m ∧ m ≤ U.card ∧ s U m ≠ 0 := by
    by_contra hn
    push Not at hn
    -- then `∑ u h(u) = 0` for all polynomials `h` of degree less than `|U|`
    have zero : ∀ h : (ZMod p)[X], h.natDegree < U.card → ∑ u ∈ U, u * h.eval u = 0 := by
      intro h hd
      have : ∀ u ∈ U, u * h.eval u = ∑ i ∈ Finset.range U.card, h.coeff i * u ^ (i + 1) := by
        intro u _
        rw [eval_eq_sum_range' hd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [← Finset.mul_sum]
      have := hn (i + 1) (by omega) (Finset.mem_range.1 hi)
      rw [s] at this
      rw [this, mul_zero]
    obtain ⟨u₀, hu₀⟩ := hU
    have hd : (Lagrange.basis U id u₀).natDegree < U.card := by
      rw [Lagrange.natDegree_basis (Set.injOn_id _) hu₀]
      have := Finset.card_pos.2 ⟨u₀, hu₀⟩
      omega
    have h := zero _ hd
    rw [Finset.sum_eq_single_of_mem u₀ hu₀ fun u hu hne => by
      have := Lagrange.eval_basis_of_ne (v := (id : ZMod p → ZMod p)) hne.symm hu
      rw [id] at this
      rw [this, mul_zero]] at h
    have h1 := Lagrange.eval_basis_self (v := (id : ZMod p → ZMod p)) (Set.injOn_id _) hu₀
    rw [id] at h1
    rw [h1, mul_one] at h
    exact h0 (h ▸ hu₀)
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2.1, (Nat.find_spec ex).2.2,
    fun j h1 h2 => ?_⟩
  by_contra hj
  exact Nat.find_min ex h2 ⟨h1, h2.le.trans (Nat.find_spec ex).2.1, hj⟩

/-- `f ∈ P k` if the function `f` is given by a polynomial of degree less than `k`. -/
def P (k : ℕ) (f : ZMod p → ZMod p) : Prop :=
  ∃ q : (ZMod p)[X], q.degree < k ∧ ∀ x, q.eval x = f x

/-- A function has only one polynomial of degree less than `p`. -/
lemma unique {q r : (ZMod p)[X]} (hq : q.degree < p) (hr : r.degree < p)
    (h : ∀ x, q.eval x = r.eval x) : q = r := by
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq Finset.univ ?_ ?_ fun x _ => h x
  · rwa [Finset.card_univ, ZMod.card]
  · rwa [Finset.card_univ, ZMod.card]

/-- The polynomials of degree less than `p` give all functions, since there are equally many. -/
lemma all_poly (f : ZMod p → ZMod p) : P p f := by
  let ev : (Fin p → ZMod p) → (ZMod p → ZMod p) := fun c x =>
    ((degreeLTEquiv (ZMod p) p).symm c : (ZMod p)[X]).eval x
  have inj : Function.Injective ev := fun c d h => by
    have := unique (mem_degreeLT.1 ((degreeLTEquiv (ZMod p) p).symm c).2)
      (mem_degreeLT.1 ((degreeLTEquiv (ZMod p) p).symm d).2) fun x => congrFun h x
    exact (degreeLTEquiv (ZMod p) p).symm.injective (Subtype.ext this)
  have bij : Function.Bijective ev :=
    (Fintype.bijective_iff_injective_and_card ev).2 ⟨inj, by simp [ZMod.card]⟩
  obtain ⟨c, hc⟩ := bij.2 f
  exact ⟨_, mem_degreeLT.1 ((degreeLTEquiv (ZMod p) p).symm c).2, fun x => congrFun hc x⟩

/-- The operator `T f (x) = ∑ f (x + u)`. -/
def T (U : Finset (ZMod p)) (f : ZMod p → ZMod p) : ZMod p → ZMod p :=
  fun x => ∑ u ∈ U, f (x + u)

/-- The operator `E = T - |U|`. -/
def E (U : Finset (ZMod p)) (f : ZMod p → ZMod p) : ZMod p → ZMod p :=
  fun x => T U f x - U.card * f x

/-- The operator `E` on polynomials. -/
noncomputable def EP (U : Finset (ZMod p)) (q : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ u ∈ U, q.comp (X + C u) - C (U.card : ZMod p) * q

lemma eval_EP (U : Finset (ZMod p)) (q : (ZMod p)[X]) (x : ZMod p) :
    (EP U q).eval x = E U (fun y => q.eval y) x := by
  simp [EP, E, T, eval_finsetSum]

/-- The binomial theorem: `E` sends `x ^ k` to the sum of `binom(k, j) s_j x ^ (k - j)` over
`1 ≤ j ≤ k`. Here `i = k - j`. -/
lemma coeff_EP (U : Finset (ZMod p)) (q : (ZMod p)[X]) (i : ℕ) :
    (EP U q).coeff i = ∑ k ∈ Finset.range (q.natDegree + 1),
      q.coeff k * if i < k then (k.choose i : ZMod p) * s U (k - i) else 0 := by
  have comp : ∀ u : ZMod p, (q.comp (X + C u)).coeff i =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (u ^ (k - i) * (k.choose i : ZMod p)) := by
    intro u
    rw [comp_eq_sum_left, sum_over_range _ (by simp), finsetSum_coeff]
    exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul, coeff_X_add_C_pow]
  have hq : q.coeff i = ∑ k ∈ Finset.range (q.natDegree + 1), if k = i then q.coeff k else 0 := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by simpa using h)
  rw [EP, coeff_sub, finsetSum_coeff, coeff_C_mul, Finset.sum_congr rfl fun u _ => comp u,
    Finset.sum_comm, hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  rcases lt_trichotomy i k with h | h | h
  · rw [ite_eq_right h.ne', ite_eq_left h, s]; ring
  · subst h; simp [mul_comm]
  · rw [ite_eq_right h.ne, ite_eq_right h.not_gt, Nat.choose_eq_zero_of_lt h]; simp

variable {U : Finset (ZMod p)} {m : ℕ}

/-- `E` kills the polynomials of degree less than `m`. -/
lemma EP_small (hs : ∀ j, 1 ≤ j → j < m → s U j = 0) {q : (ZMod p)[X]} (hq : q.degree < m) :
    EP U q = 0 := by
  ext i
  rw [coeff_EP, coeff_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < m
  · split_ifs with h
    · rw [hs (k - i) (by omega) (by omega)]; simp
    · simp
  · rw [coeff_eq_zero_of_degree_lt (hq.trans_le (by exact_mod_cast not_lt.1 hk)), zero_mul]

/-- `E` lowers the degree `r` of a polynomial by exactly `m` if `m ≤ r < p`. -/
lemma EP_large (hm : 1 ≤ m) (hsm : s U m ≠ 0) (hs : ∀ j, 1 ≤ j → j < m → s U j = 0)
    {q : (ZMod p)[X]} (h1 : m ≤ q.natDegree) (h2 : q.natDegree < p) :
    EP U q ≠ 0 ∧ (EP U q).natDegree = q.natDegree - m := by
  set r := q.natDegree with hr
  have q0 : q ≠ 0 := by rintro rfl; simp at hr; omega
  have top : (EP U q).coeff (r - m) = q.leadingCoeff * ((r.choose (r - m) : ZMod p) * s U m) := by
    rw [coeff_EP, ← hr, Finset.sum_eq_single_of_mem r (by simp) fun k hk hne => ?_]
    · rw [ite_eq_left (by omega), Nat.sub_sub_self h1]; rfl
    · rw [Finset.mem_range] at hk
      split_ifs with h
      · rw [hs (k - (r - m)) (by omega) (by omega)]; simp
      · simp
  have top0 : (EP U q).coeff (r - m) ≠ 0 := by
    rw [top]
    refine mul_ne_zero (leadingCoeff_ne_zero.2 q0) (mul_ne_zero ?_ hsm)
    -- `binom(r, m)` is not divisible by `p`, because `r < p`
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have e := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le r m)
    have := hp.out.dvd_factorial.1 (hd.trans ⟨_, by rw [← e, mul_assoc]⟩)
    omega
  refine ⟨fun h => top0 (by rw [h, coeff_zero]), le_antisymm ?_ (le_natDegree_of_ne_zero top0)⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_EP]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range, ← hr] at hk
  split_ifs with h
  · rw [hs (k - i) (by omega) (by omega)]; simp
  · simp

/-- Step 3. `P_m` is the kernel of `E`. -/
lemma kernel (hm : 1 ≤ m) (hsm : s U m ≠ 0) (hs : ∀ j, 1 ≤ j → j < m → s U j = 0)
    (f : ZMod p → ZMod p) : P m f ↔ E U f = 0 := by
  constructor
  · rintro ⟨q, hq, hqf⟩
    obtain rfl : (fun y => q.eval y) = f := funext hqf
    funext x
    rw [← eval_EP, EP_small hs hq, eval_zero]; rfl
  · intro h
    obtain ⟨q, hq, hqf⟩ := all_poly f
    obtain rfl : (fun y => q.eval y) = f := funext hqf
    refine ⟨q, ?_, hqf⟩
    by_contra hd
    have q0 : q ≠ 0 := by rintro rfl; simp at hd
    rw [degree_eq_natDegree q0] at hd hq
    have h2 : q.natDegree < p := by exact_mod_cast hq
    obtain ⟨n0, hdeg⟩ := EP_large hm hsm hs (q := q) (by exact_mod_cast not_lt.1 hd) h2
    refine n0 (unique ?_ (by simp) fun x => ?_)
    · rw [degree_eq_natDegree n0, hdeg]; exact_mod_cast (Nat.sub_le _ _).trans_lt h2
    · rw [eval_EP, h, eval_zero]; rfl

/-- Step 3. If `m = 1`, then `P_2` is the kernel of `E ^ 2`. -/
lemma kernel_sq (hsm : s U 1 ≠ 0) (f : ZMod p → ZMod p) (h2p : 2 < p) :
    P 2 f ↔ E U (E U f) = 0 := by
  have hs : ∀ j, 1 ≤ j → j < 1 → s U j = 0 := fun j _ _ => by omega
  rw [← kernel le_rfl hsm hs]
  obtain ⟨q, hq, hqf⟩ := all_poly f
  obtain rfl : (fun y => q.eval y) = f := funext hqf
  have hE : ∀ x, (EP U q).eval x = E U (fun y => q.eval y) x := eval_EP U q
  by_cases hq1 : q.degree < (1 : ℕ)
  · have e : EP U q = 0 := EP_small hs hq1
    exact ⟨fun _ => ⟨EP U q, by simp [e], hE⟩,
      fun _ => ⟨q, hq1.trans (by norm_num), fun _ => rfl⟩⟩
  have q0 : q ≠ 0 := by rintro rfl; simp at hq1
  rw [degree_eq_natDegree q0] at hq1 hq
  have hd1 : 1 ≤ q.natDegree := by exact_mod_cast not_lt.1 hq1
  have hdp : q.natDegree < p := by exact_mod_cast hq
  obtain ⟨n0, hdeg⟩ := EP_large le_rfl hsm hs hd1 hdp
  have hEdeg : (EP U q).degree = (q.natDegree - 1 : ℕ) := by rw [degree_eq_natDegree n0, hdeg]
  constructor
  · rintro ⟨r, hr, hrq⟩
    obtain rfl : r = q := unique (hr.trans (by exact_mod_cast h2p))
      (by rw [degree_eq_natDegree q0]; exact hq) hrq
    rw [degree_eq_natDegree q0] at hr
    have : r.natDegree < 2 := by exact_mod_cast hr
    exact ⟨EP U r, by rw [hEdeg]; exact_mod_cast (by omega : r.natDegree - 1 < 1), hE⟩
  · rintro ⟨r, hr, hrq⟩
    obtain rfl : r = EP U q := unique (hr.trans (by exact_mod_cast hp.out.one_lt))
      (by rw [hEdeg]; exact_mod_cast (by omega : q.natDegree - 1 < p))
      fun x => (hrq x).trans (hE x).symm
    rw [hEdeg] at hr
    have : q.natDegree - 1 < 1 := by exact_mod_cast hr
    exact ⟨q, by rw [degree_eq_natDegree q0]; exact_mod_cast (by omega : q.natDegree < 2),
      fun _ => rfl⟩

/-- `π` carries the translate `x + U` to the translate `π x + U`. -/
def Keeps (U : Finset (ZMod p)) (π : Perm (ZMod p)) : Prop :=
  ∀ x, U.image (fun u => π (x + u)) = U.image (fun u => π x + u)

/-- Step 3. `T`, and so `E`, commutes with the composition with `π`. -/
lemma E_comp {π : Perm (ZMod p)} (hπ : Keeps U π) (f : ZMod p → ZMod p) :
    E U (f ∘ π) = E U f ∘ π := by
  funext x
  have hT : T U (f ∘ π) x = T U f (π x) := by
    calc ∑ u ∈ U, f (π (x + u)) = ∑ y ∈ U.image (fun u => π (x + u)), f y := by
          rw [Finset.sum_image fun u _ v _ h => add_left_cancel (π.injective h)]
      _ = ∑ y ∈ U.image (fun u => π x + u), f y := by rw [hπ x]
      _ = ∑ u ∈ U, f (π x + u) := by
          rw [Finset.sum_image fun u _ v _ h => add_left_cancel h]
  simp only [E, Function.comp_apply, hT]

/-- Step 4. Every permutation that respects `U` has the form `a x + b` with `a ≠ 0`. -/
lemma affine (hU : U.Nonempty) (h0 : (0 : ZMod p) ∉ U) (hc : 2 * U.card ≤ p - 1)
    {π : Perm (ZMod p)} (hπ : Keeps U π) :
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, π x = a * x + b := by
  obtain ⟨m, hm, hmU, hsm, hs⟩ := exists_power_sum hU h0
  have hpp := hp.out.two_le
  have hcard := Finset.card_pos.2 hU
  have keep : ∀ f, P m f → P m (f ∘ π) := fun f hf => by
    rw [kernel hm hsm hs] at hf ⊢
    rw [E_comp hπ, hf]; rfl
  -- it is enough that `π` is given by a polynomial of degree less than `2`
  suffices h2 : P 2 (π : ZMod p → ZMod p) by
    obtain ⟨q, hq, hqπ⟩ := h2
    have e := eq_X_add_C_of_natDegree_le_one (p := q) (by
      by_cases q0 : q = 0
      · simp [q0]
      · rw [degree_eq_natDegree q0] at hq
        have : q.natDegree < 2 := by exact_mod_cast hq
        omega)
    have form : ∀ x, π x = q.coeff 1 * x + q.coeff 0 := fun x => by
      rw [← hqπ]; nth_rewrite 1 [e]; simp
    refine ⟨q.coeff 1, q.coeff 0, fun ha => ?_, form⟩
    exact zero_ne_one (π.injective (by rw [form 0, form 1, ha, zero_mul, zero_mul]))
  rcases Nat.lt_or_ge m 2 with h | hm2
  · obtain rfl : m = 1 := by omega
    have hX : P 2 (id : ZMod p → ZMod p) := ⟨X, by rw [degree_X]; norm_num, fun x => eval_X⟩
    rw [kernel_sq hsm _ (by omega)] at hX
    have := (kernel_sq hsm (id ∘ π) (by omega)).2 (by
      rw [E_comp hπ, E_comp hπ, hX]; rfl)
    exact this
  · have hX : P m (id : ZMod p → ZMod p) :=
      ⟨X, by rw [degree_X]; exact_mod_cast (by omega : 1 < m), fun x => eval_X⟩
    obtain ⟨q, hq, hqπ⟩ := keep _ hX
    simp only [Function.comp_apply, id] at hqπ
    refine ⟨q, ?_, hqπ⟩
    by_contra hd
    have q0 : q ≠ 0 := by rintro rfl; simp at hd
    rw [degree_eq_natDegree q0] at hd hq
    have hd2 : 2 ≤ q.natDegree := by exact_mod_cast not_lt.1 hd
    have hdm : q.natDegree < m := by exact_mod_cast hq
    -- the least `j` with `j d ≥ m`
    have big : m ≤ (m - 1) * q.natDegree :=
      le_trans (by omega) (Nat.mul_le_mul_left (m - 1) hd2)
    have ex : ∃ j, m ≤ j * q.natDegree := ⟨_, big⟩
    obtain ⟨j, hj, hmin⟩ : ∃ j, m ≤ j * q.natDegree ∧ ∀ i < j, i * q.natDegree < m :=
      ⟨Nat.find ex, Nat.find_spec ex, fun i hi => not_le.1 (Nat.find_min ex hi)⟩
    have hjm : j ≤ m - 1 := by
      by_contra hlt
      exact absurd (hmin (m - 1) (by omega)) (not_lt.2 big)
    have j0 : j ≠ 0 := by rintro rfl; omega
    have hjd : j * q.natDegree < m + q.natDegree := by
      have := hmin (j - 1) (by omega)
      have e : j * q.natDegree = (j - 1) * q.natDegree + q.natDegree := by
        nth_rewrite 1 [show j = j - 1 + 1 by omega]; ring
      omega
    obtain ⟨r, hr, hrπ⟩ := keep (fun x => x ^ j)
      ⟨X ^ j, by rw [degree_X_pow]; exact_mod_cast (by omega : j < m), fun x => by simp⟩
    have hdeg : (q ^ j).degree = (j * q.natDegree : ℕ) := by
      rw [degree_eq_natDegree (pow_ne_zero _ q0), natDegree_pow]
    have : r = q ^ j := unique (hr.trans (by exact_mod_cast (by omega : m < p)))
      (by rw [hdeg]; exact_mod_cast (by omega : j * q.natDegree < p))
      fun x => by rw [hrπ, eval_pow, hqπ]; rfl
    rw [this, hdeg] at hr
    exact absurd hj (not_le.2 (by exact_mod_cast hr))

end Arche.Lessons.PermutationGroups.BurnsideOperator
