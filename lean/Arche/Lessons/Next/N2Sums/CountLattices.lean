import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! Subgroups of index `n` in `ℤ ^ k`, counted by the last coordinate. -/

namespace Arche.Lessons.Next.N2Sums.CountLattices

open Finset

/-- `a_k(n)`: the number of subgroups of index `n` in `ℤ ^ k`. -/
noncomputable def a (k n : ℕ) : ℕ := Nat.card {H : AddSubgroup (Fin k → ℤ) // H.index = n}

/-! ### Step 1: three data. `V` stands for `ℤ ^ (k-1)`, and the last coordinate is written apart. -/

section Data
variable {V : Type*} [AddCommGroup V]

/-- `H₀`: the vectors `v` with `(v, 0) ∈ H`. -/
def base (H : AddSubgroup (V × ℤ)) : AddSubgroup V := H.comap (AddMonoidHom.inl V ℤ)

lemma mem_base {H : AddSubgroup (V × ℤ)} {v : V} : v ∈ base H ↔ (v, (0 : ℤ)) ∈ H := Iff.rfl

/-- The vectors `(h + j v, j d)` with `h ∈ H₀` and `j ∈ ℤ` form a subgroup. -/
def build (d : ℕ) (H₀ : AddSubgroup V) (v : V) : AddSubgroup (V × ℤ) where
  carrier := {x | ∃ h ∈ H₀, ∃ j : ℤ, x = (h + j • v, j * d)}
  zero_mem' := ⟨0, zero_mem _, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨h, hh, i, rfl⟩ ⟨h', hh', j, rfl⟩
    refine ⟨h + h', add_mem hh hh', i + j, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, add_smul]; abel
    · simp only [Prod.snd_add]; ring
  neg_mem' := by
    rintro _ ⟨h, hh, i, rfl⟩
    refine ⟨-h, neg_mem hh, -i, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_neg, neg_smul]; abel
    · simp only [Prod.snd_neg]; ring

lemma mem_build {d : ℕ} {H₀ : AddSubgroup V} {v : V} {x : V × ℤ} :
    x ∈ build d H₀ v ↔ ∃ h ∈ H₀, ∃ j : ℤ, x = (h + j • v, j * d) := Iff.rfl

/-- The last coordinates of a subgroup of finite index form `d ℤ` with `d ≥ 1`. -/
lemma last_coordinates (H : AddSubgroup (V × ℤ)) (hH : H.index ≠ 0) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ m : ℤ, (∃ w, (w, m) ∈ H) ↔ (d : ℤ) ∣ m := by
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
    (AddSubgroup.isAddCyclic (H.map (AddMonoidHom.snd V ℤ)))
  have key (m : ℤ) : (∃ w, (w, m) ∈ H) ↔ (g.natAbs : ℤ) ∣ m := by
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, hg]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨(w, m), hw, rfl⟩
    · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact ⟨w, hw⟩
  refine ⟨g.natAbs, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, key⟩
  -- a multiple of the last unit vector that is not zero lies in `H`
  have mem : H.index • ((0, 1) : V × ℤ) ∈ H := AddSubgroup.nsmul_index_mem H _
  have := (key H.index).mp ⟨0, by simpa using mem⟩
  rw [h0] at this
  exact hH (by simpa using this)

/-- `H` consists of the vectors `(h + j v, j d)`. -/
lemma eq_build {H : AddSubgroup (V × ℤ)} {d : ℕ} (hd : ∀ m : ℤ, (∃ w, (w, m) ∈ H) ↔ (d : ℤ) ∣ m)
    {v : V} (hv : (v, (d : ℤ)) ∈ H) : H = build d (base H) v := by
  ext ⟨w, m⟩
  rw [mem_build]
  constructor
  · intro hw
    obtain ⟨j, rfl⟩ := (hd m).mp ⟨w, hw⟩
    refine ⟨w - j • v, ?_, j, by simp [mul_comm]⟩
    have := sub_mem hw (zsmul_mem hv j)
    rw [mem_base]
    simpa [mul_comm] using this
  · rintro ⟨h, hh, j, e⟩
    rw [e]
    have := add_mem (mem_base.mp hh) (zsmul_mem hv j)
    simpa using this

/-- `build d H₀ v` has the data `d`, `H₀`, `v + H₀`. -/
lemma build_data {d : ℕ} (hd : 1 ≤ d) (H₀ : AddSubgroup V) (v : V) :
    (∀ m : ℤ, (∃ w, (w, m) ∈ build d H₀ v) ↔ (d : ℤ) ∣ m) ∧ base (build d H₀ v) = H₀ ∧
      ∀ w, (w, (d : ℤ)) ∈ build d H₀ v ↔ w - v ∈ H₀ := by
  have d0 : (d : ℤ) ≠ 0 := by positivity
  refine ⟨fun m => ⟨?_, ?_⟩, ?_, fun w => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨w, h, -, j, e⟩
    exact ⟨j, (Prod.ext_iff.mp e).2.trans (mul_comm _ _)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j • v, 0, zero_mem _, j, by simp [mul_comm]⟩
  · ext w
    rw [mem_base]
    constructor
    · rintro ⟨h, hh, j, e⟩
      have j0 : j = 0 := by
        have : (0 : ℤ) = j * d := (Prod.ext_iff.mp e).2
        exact (mul_eq_zero.mp this.symm).resolve_right d0
      have := (Prod.ext_iff.mp e).1
      simp only [j0, zero_smul, add_zero] at this
      exact this ▸ hh
    · intro h; exact ⟨w, h, 0, by simp⟩
  · rintro ⟨h, hh, j, e⟩
    have j1 : j = 1 := by
      have := (Prod.ext_iff.mp e).2
      exact mul_right_cancel₀ d0 (by simpa using this.symm)
    have := (Prod.ext_iff.mp e).1
    simp only [j1, one_smul] at this
    simpa [this] using hh
  · exact ⟨w - v, h, 1, by simp⟩

/-! ### Step 2: the index and the recursion -/

/-- Two vectors with last coordinates in `0, …, d-1` lie in one coset exactly if the last
coordinates agree and the difference `(w, 0)` has `w ∈ H₀`. -/
lemma same_coset {d : ℕ} (hd : 1 ≤ d) (H₀ : AddSubgroup V) (v w w' : V) (r r' : Fin d) :
    -(w, ((r : ℕ) : ℤ)) + (w', ((r' : ℕ) : ℤ)) ∈ build d H₀ v ↔ r = r' ∧ -w + w' ∈ H₀ := by
  obtain ⟨last, first, -⟩ := build_data hd H₀ v
  constructor
  · intro h
    have dv := (last _).mp ⟨-w + w', h⟩
    have eq : r = r' := by
      have h1 := r.2; have h2 := r'.2
      have : -((r : ℕ) : ℤ) + ((r' : ℕ) : ℤ) = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd dv ?_
        rw [abs_lt]; constructor <;> omega
      exact Fin.ext (by omega)
    subst eq
    refine ⟨rfl, ?_⟩
    rw [← first, mem_base]
    simpa using h
  · rintro ⟨rfl, h⟩
    rw [← first, mem_base] at h
    simpa using h

/-- The index of `H` is `d e`: the vectors with last coordinate `0, …, d-1` meet every coset. -/
lemma index_build {d : ℕ} (hd : 1 ≤ d) (H₀ : AddSubgroup V) (v : V) :
    (build d H₀ v).index = d * H₀.index := by
  let f : Fin d × (V ⧸ H₀) → (V × ℤ) ⧸ build d H₀ v := fun p =>
    Quotient.liftOn' p.2 (fun w => QuotientAddGroup.mk (w, ((p.1 : ℕ) : ℤ))) fun w w' h =>
      QuotientAddGroup.eq.mpr ((same_coset hd H₀ v w w' p.1 p.1).mpr
        ⟨rfl, QuotientAddGroup.leftRel_apply.mp h⟩)
  have f_mk (r : Fin d) (w : V) : f (r, (w : V ⧸ H₀)) =
    QuotientAddGroup.mk (w, ((r : ℕ) : ℤ)) := rfl
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨r, q⟩ ⟨r', q'⟩ h
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨w', rfl⟩ := QuotientAddGroup.mk_surjective q'
      rw [f_mk, f_mk, QuotientAddGroup.eq, same_coset hd] at h
      exact Prod.ext h.1 (QuotientAddGroup.eq.mpr h.2)
    · intro q
      obtain ⟨⟨w, m⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      have d0 : (0 : ℤ) < d := by exact_mod_cast hd
      have h1 := Int.emod_nonneg m d0.ne'
      have h2 := Int.emod_lt_of_pos m d0
      refine ⟨(⟨(m % d).toNat, by omega⟩, ((w - (m / d) • v : V) : V ⧸ H₀)), ?_⟩
      rw [f_mk, QuotientAddGroup.eq]
      refine ⟨0, zero_mem _, m / d, Prod.ext ?_ ?_⟩
      · simp
      · have := Int.emod_add_mul_ediv m d
        simp only [Prod.snd_add, Prod.snd_neg, Int.toNat_of_nonneg h1]
        linarith
  rw [AddSubgroup.index, ← Nat.card_eq_of_bijective f bij, Nat.card_prod, Nat.card_fin]
  rfl

/-- The choices: a divisor `e` of `n`, a subgroup `H₀` of index `e`, and a coset `v + H₀`. -/
abbrev Choice (V : Type*) [AddCommGroup V] (n : ℕ) : Type _ :=
  Σ e : {e // e ∈ n.divisors}, Σ H₀ : {H₀ : AddSubgroup V // H₀.index = e.1}, V ⧸ H₀.1

/-- The subgroup of index `n` that belongs to a choice; here `d = n / e`. -/
noncomputable def ofChoice {n : ℕ} (hn : 1 ≤ n) (c : Choice V n) :
    {H : AddSubgroup (V × ℤ) // H.index = n} :=
  ⟨build (n / c.1.1) c.2.1.1 c.2.2.out, by
    have dv := Nat.dvd_of_mem_divisors c.1.2
    rw [index_build (Nat.div_pos (Nat.le_of_dvd hn dv) (Nat.pos_of_dvd_of_pos dv hn)), c.2.1.2,
      Nat.div_mul_cancel dv]⟩

lemma ofChoice_bijective {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (ofChoice (V := V) hn) := by
  constructor
  · rintro ⟨⟨e, he⟩, ⟨H, hH⟩, q⟩ ⟨⟨e', he'⟩, ⟨H', hH'⟩, q'⟩ h
    obtain rfl : H.index = e := hH
    obtain rfl : H'.index = e' := hH'
    have dv := Nat.dvd_of_mem_divisors he
    have dv' := Nat.dvd_of_mem_divisors he'
    have pos := Nat.div_pos (Nat.le_of_dvd hn dv) (Nat.pos_of_dvd_of_pos dv hn)
    have pos' := Nat.div_pos (Nat.le_of_dvd hn dv') (Nat.pos_of_dvd_of_pos dv' hn)
    have h' : build (n / H.index) H q.out = build (n / H'.index) H' q'.out :=
      congrArg Subtype.val h
    have same : H = H' := by
      rw [← (build_data pos H q.out).2.1, h', (build_data pos' H' q'.out).2.1]
    subst same
    have c := ((build_data pos H q.out).2.2 q'.out).mp
      (h' ▸ ((build_data pos H q'.out).2.2 q'.out).mpr (by simp))
    have : q = q' := by
      rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq]
      rwa [neg_add_eq_sub]
    subst this
    rfl
  · rintro ⟨H, hH⟩
    obtain ⟨d, hd, last⟩ := last_coordinates H (by omega)
    obtain ⟨v, hv⟩ := (last d).mpr dvd_rfl
    have hb := eq_build last hv
    have ind : n = d * (base H).index := by rw [← hH, ← index_build hd, ← hb]
    have e0 : 0 < (base H).index := Nat.pos_of_ne_zero fun h => by rw [h] at ind; omega
    refine ⟨⟨⟨(base H).index, Nat.mem_divisors.mpr ⟨⟨d, by rw [ind, mul_comm]⟩, by omega⟩⟩,
      ⟨base H, rfl⟩, (v : V ⧸ base H)⟩, Subtype.ext ?_⟩
    have hd' : n / (base H).index = d := by rw [ind, Nat.mul_div_cancel _ e0]
    change build (n / (base H).index) (base H) (v : V ⧸ base H).out = H
    rw [hd']
    -- `v` matters only up to an element of `H₀`
    have hv' : ((v : V ⧸ base H).out, (d : ℤ)) ∈ H := by
      have : ((v : V ⧸ base H).out, (d : ℤ)) ∈ build d (base H) v := by
        rw [(build_data hd _ v).2.2, ← neg_add_eq_sub, ← QuotientAddGroup.eq]
        exact (QuotientAddGroup.out_eq' _).symm
      rwa [← hb] at this
    exact (eq_build last hv').symm

end Data

/-- `ℤ ^ (k+1)` with the last coordinate written apart. -/
def splitLast (k : ℕ) : (Fin (k + 1) → ℤ) ≃+ (Fin k → ℤ) × ℤ where
  toFun x := (fun i => x i.castSucc, x (Fin.last k))
  invFun p := Fin.snoc (α := fun _ => ℤ) p.1 p.2
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl

/-- The subgroups of index `n` in `ℤ ^ (k+1)` and the choices. -/
noncomputable def choices (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Choice (Fin k → ℤ) n ≃ {H : AddSubgroup (Fin (k + 1) → ℤ) // H.index = n} :=
  (Equiv.ofBijective _ (ofChoice_bijective hn)).trans
    ((splitLast k).mapAddSubgroup.toEquiv.subtypeEquiv fun H => by
      rw [show (splitLast k).mapAddSubgroup.toEquiv H = H.map (splitLast k : _ →+ _) from rfl,
        AddSubgroup.index_map_equiv]).symm

/-- For `n ≥ 1` there are only finitely many subgroups of index `n`. -/
theorem finite (k : ℕ) : ∀ n, 1 ≤ n → Finite {H : AddSubgroup (Fin k → ℤ) // H.index = n} := by
  induction k with
  | zero => intro n _; infer_instance
  | succ k ih =>
    intro n hn
    have (e : {e // e ∈ n.divisors}) : Finite {H : AddSubgroup (Fin k → ℤ) // H.index = e.1} :=
      ih _ (Nat.pos_of_mem_divisors e.2)
    have (e : {e // e ∈ n.divisors}) (H : {H : AddSubgroup (Fin k → ℤ) // H.index = e.1}) :
        Finite ((Fin k → ℤ) ⧸ H.1) :=
      Nat.finite_of_card_ne_zero (by
        have := Nat.pos_of_mem_divisors e.2
        have h : Nat.card ((Fin k → ℤ) ⧸ H.1) = e.1 := H.2
        omega)
    exact Finite.of_equiv _ (choices k hn)

/-- The recursion. -/
theorem recursion (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : a (k + 1) n = ∑ e ∈ n.divisors, e * a k e := by
  have fin₁ (e : {e // e ∈ n.divisors}) :
      Finite {H : AddSubgroup (Fin k → ℤ) // H.index = e.1} :=
    finite k _ (Nat.pos_of_mem_divisors e.2)
  have card (e : {e // e ∈ n.divisors}) (H : {H : AddSubgroup (Fin k → ℤ) // H.index = e.1}) :
      Nat.card ((Fin k → ℤ) ⧸ H.1) = e.1 := H.2
  have fin₂ (e : {e // e ∈ n.divisors}) (H : {H : AddSubgroup (Fin k → ℤ) // H.index = e.1}) :
      Finite ((Fin k → ℤ) ⧸ H.1) :=
    Nat.finite_of_card_ne_zero (by
      rw [card]; exact (Nat.pos_of_mem_divisors e.2).ne')
  have inner (e : {e // e ∈ n.divisors}) :
      Nat.card (Σ H : {H : AddSubgroup (Fin k → ℤ) // H.index = e.1}, (Fin k → ℤ) ⧸ H.1) =
        e.1 * a k e.1 := by
    have := Fintype.ofFinite {H : AddSubgroup (Fin k → ℤ) // H.index = e.1}
    rw [Nat.card_sigma]
    simp only [card, sum_const, card_univ, smul_eq_mul, a, Nat.card_eq_fintype_card, mul_comm]
  rw [a, ← Nat.card_congr (choices k hn), Nat.card_sigma]
  simp only [inner]
  exact Finset.sum_coe_sort n.divisors fun e => e * a k e

lemma index_zero (H : AddSubgroup (Fin 0 → ℤ)) : H.index = 1 := by
  rw [Subsingleton.elim H ⊤, AddSubgroup.index_top]

theorem zero_one : a 0 1 = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨⊤, AddSubgroup.index_top⟩⟩⟩

theorem zero_of_ne {n : ℕ} (hn : n ≠ 1) : a 0 n = 0 := by
  have : IsEmpty {H : AddSubgroup (Fin 0 → ℤ) // H.index = n} :=
    ⟨fun H => hn (H.2.symm.trans (index_zero H.1))⟩
  exact Nat.card_of_isEmpty

/-- For `k = 1` only `e = 1` contributes. -/
theorem one {n : ℕ} (hn : 1 ≤ n) : a 1 n = 1 := by
  rw [recursion 0 hn, sum_eq_single 1 (fun e _ he => by rw [zero_of_ne he, mul_zero])
    (fun h => absurd (Nat.one_mem_divisors.mpr (by omega)) h), zero_one]

theorem two {n : ℕ} (hn : 1 ≤ n) : a 2 n = ∑ e ∈ n.divisors, e := by
  rw [recursion 1 hn]
  exact sum_congr rfl fun e he => by rw [one (Nat.pos_of_mem_divisors he), mul_one]

/-! ### Step 3: powers of a prime -/

open PowerSeries

/-- `A_k(x)`, the series of the numbers `a_k(p^m)`. -/
noncomputable def A (p k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (a k (p ^ m) : ℚ)

theorem prime_power {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    a (k + 1) (p ^ m) = ∑ j ∈ range (m + 1), p ^ j * a k (p ^ j) := by
  rw [recursion k (Nat.pow_pos hp.pos), Nat.sum_divisors_prime_pow hp]

/-- `A_{k+1}(x) = A_k(p x) / (1 - x)`. -/
theorem series_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    A p (k + 1) = (1 - X)⁻¹ * rescale (p : ℚ) (A p k) := by
  have geo : (1 - X : ℚ⟦X⟧)⁻¹ = PowerSeries.mk 1 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    exact mk_one_mul_one_sub_eq_one ℚ
  rw [geo]
  ext m
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, A, coeff_mk,
    prime_power hp]
  push_cast
  exact sum_congr rfl fun j _ => by simp [A, coeff_rescale]

theorem series {p : ℕ} (hp : p.Prime) (k : ℕ) :
    A p k = ∏ i ∈ range k, (1 - C ((p : ℚ) ^ i) * X)⁻¹ := by
  induction k with
  | zero =>
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [A, zero_one]
    · rw [A, coeff_mk, zero_of_ne (Nat.one_lt_pow hm.ne' hp.one_lt).ne']
      simp [coeff_one, hm.ne']
  | succ k ih =>
    have const (r : ℚ) : rescale (p : ℚ) (C r) = C r := by
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp [coeff_C, hm.ne']
    have shift (i : ℕ) : rescale (p : ℚ) (1 - C ((p : ℚ) ^ i) * X)⁻¹ =
        (1 - C ((p : ℚ) ^ (i + 1)) * X)⁻¹ := by
      rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
      have : (1 - C ((p : ℚ) ^ (i + 1)) * X : ℚ⟦X⟧) = rescale (p : ℚ) (1 - C ((p : ℚ) ^ i) * X) := by
        rw [map_sub, map_one, map_mul, rescale_X, const, pow_succ, map_mul, mul_assoc]
      rw [this, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp), map_one]
    rw [series_step hp, ih, map_prod, prod_range_succ', mul_comm]
    simp only [shift, pow_zero, map_one, one_mul]

/-- `grp.sums.count-lattices.proof`. For `n ≥ 1` the number `a k n` of subgroups of index `n` in
`ℤ ^ k` is finite, satisfies the recursion, and has the stated series at the powers of a prime. -/
theorem countLattices :
    (∀ k n, 1 ≤ n → Finite {H : AddSubgroup (Fin k → ℤ) // H.index = n}) ∧
    a 0 1 = 1 ∧ (∀ n, 1 < n → a 0 n = 0) ∧
    (∀ k n, 1 ≤ k → 1 ≤ n → a k n = ∑ e ∈ n.divisors, e * a (k - 1) e) ∧
    (∀ n, 1 ≤ n → a 1 n = 1) ∧ (∀ n, 1 ≤ n → a 2 n = ∑ e ∈ n.divisors, e) ∧
    (a 2 1 = 1 ∧ a 2 2 = 3 ∧ a 2 3 = 4 ∧ a 2 4 = 7 ∧ a 2 5 = 6 ∧ a 2 6 = 12) ∧
    ∀ p k : ℕ, p.Prime → (PowerSeries.mk fun m => (a k (p ^ m) : ℚ)) =
      ∏ i ∈ range k, (1 - C ((p : ℚ) ^ i) * X)⁻¹ := by
  refine ⟨finite, zero_one, fun n hn => zero_of_ne hn.ne', fun k n hk hn => ?_, fun n => one,
    fun n => two, ?_, fun p k hp => series hp k⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact recursion k hn
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [two (by norm_num)] <;> decide

end Arche.Lessons.Next.N2Sums.CountLattices
