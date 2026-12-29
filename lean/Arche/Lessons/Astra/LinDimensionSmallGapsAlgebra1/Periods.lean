import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

open Finset Function Module Polynomial

namespace Arche.Lessons.Astra.LinDimensionSmallGapsAlgebra1.Periods

private lemma gcd_period {A : Type*} {a : ℕ → A} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : Periodic a p) (hb : Periodic a q) :
    Periodic a (p.gcd q) := by
  let u := p.gcdA q
  let v := p.gcdB q
  let L : ℤ := |u| + |v|
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hu : 0 ≤ u + L * q := by
    have hu' := neg_abs_le u
    have hv' := abs_nonneg v
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hq')]
  have hv : 0 ≤ -v + L * p := by
    have hu' := abs_nonneg u
    have hv' := le_abs_self v
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hp')]
  let r := (u + L * q).toNat
  let s := (-v + L * p).toNat
  have he : p.gcd q + s * q = r * p := by
    have hr : (r : ℤ) = u + L * q := Int.toNat_of_nonneg hu
    have hs : (s : ℤ) = -v + L * p := Int.toNat_of_nonneg hv
    have h := Nat.gcd_eq_gcd_ab p q
    exact_mod_cast (show (p.gcd q : ℤ) + (s : ℤ) * q = (r : ℤ) * p by
      rw [hr, hs]
      change (p.gcd q : ℤ) = (p : ℤ) * u + (q : ℤ) * v at h
      rw [h]
      ring)
  intro n
  calc
    a (n + p.gcd q) = a (n + p.gcd q + s * q) := by
      simpa only [Nat.nsmul_eq_mul] using ((hb.nsmul s) (n + p.gcd q)).symm
    _ = a (n + r * p) := by rw [add_assoc, he]
    _ = a n := by simpa only [Nat.nsmul_eq_mul] using (ha.nsmul r) n

private def shift (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun x n := x (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow (K : Type*) [Field K] (k : ℕ) (x : ℕ → K) (n : ℕ) :
    ((shift K ^ k) x) n = x (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift K ^ k) x (n + 1) = _
    rw [ih]
    congr 1
    omega

private lemma kills {K : Type*} [Field K] {p : ℕ} {a : ℕ → K} (ha : Periodic a p)
    {f : K[X]} (hf : X ^ p - 1 ∣ f) : (aeval (shift K) f) a = 0 := by
  obtain ⟨g, rfl⟩ := hf
  have hzero : (aeval (shift K) (X ^ p - 1 : K[X])) a = 0 := by
    funext n
    simp [map_sub, shift_pow, ha n]
  rw [mul_comm, map_mul, mul_apply_eq_comp, hzero, map_zero]

private lemma common_poly (K : Type*) [Field K] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = p + q - p.gcd q ∧
      (X ^ p - 1 ∣ f) ∧ (X ^ q - 1 ∣ f) := by
  let d := p.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
  obtain ⟨A, hA⟩ := dvd_pow_sub_one_of_dvd (r := (X : K[X])) (Nat.gcd_dvd_left p q)
  obtain ⟨B, hB⟩ := dvd_pow_sub_one_of_dvd (r := (X : K[X])) (Nat.gcd_dvd_right p q)
  have hmp : (X ^ p - 1 : K[X]).Monic := monic_X_pow_sub_one hp.ne'
  have hmq : (X ^ q - 1 : K[X]).Monic := monic_X_pow_sub_one hq.ne'
  have hmd : (X ^ d - 1 : K[X]).Monic := monic_X_pow_sub_one hd.ne'
  have hmb : B.Monic := by
    change B.leadingCoeff = 1
    have h := hmq.leadingCoeff
    rw [show (X ^ q - 1 : K[X]) = (X ^ d - 1) * B from hB,
      leadingCoeff_mul, hmd.leadingCoeff, one_mul] at h
    exact h
  have deg (n : ℕ) : (X ^ n - 1 : K[X]).natDegree = n := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (R := K) (n := n) 1)
  have hdeg := congrArg natDegree hB
  rw [deg, natDegree_mul hmd.ne_zero hmb.ne_zero, deg] at hdeg
  refine ⟨(X ^ p - 1) * B, hmp.mul hmb, ?_, dvd_mul_right _ _, ⟨A, ?_⟩⟩
  · rw [natDegree_mul hmp.ne_zero hmb.ne_zero, deg]
    change q = d + B.natDegree at hdeg
    omega
  · rw [hA, hB]
    ring

private lemma eval_sum {K : Type*} [Field K] (f : K[X]) (a : ℕ → K) (n : ℕ) :
    ((aeval (shift K) f) a) n =
      ∑ i ∈ range (f.natDegree + 1), f.coeff i * a (n + i) := by
  nth_rw 1 [f.as_sum_range_C_mul_X_pow]
  simp [map_sum, Algebra.algebraMap_eq_smul_one, shift_pow]

private lemma later_zeros {K : Type*} [Field K] (f : K[X]) (hf : f.Monic)
    (a : ℕ → K) (hkill : (aeval (shift K) f) a = 0) (r : ℕ)
    (hzero : ∀ i < f.natDegree, a (r + i) = 0) :
    ∀ i, a (r + i) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < f.natDegree
    · exact hzero i h
    have he := eval_sum f a (r + (i - f.natDegree))
    rw [hkill, Pi.zero_apply, sum_range_succ, hf.coeff_natDegree, one_mul] at he
    have hz : (∑ j ∈ range f.natDegree, f.coeff j * a (r + (i - f.natDegree) + j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' : i - f.natDegree + j < i := by
        have := mem_range.mp hj
        omega
      rw [add_assoc, ih _ hj', mul_zero]
    rw [hz, zero_add, show r + (i - f.natDegree) + f.natDegree = r + i by omega] at he
    exact he.symm

private lemma scalar {K : Type*} [Field K] {a b : ℕ → K} {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : Periodic a p) (hb : Periodic b q)
    (h : ∀ i < p + q - p.gcd q, a (r + i) = b (r + i)) : a = b := by
  obtain ⟨f, hm, hd, hfa, hfb⟩ := common_poly K hp hq
  have hz : (aeval (shift K) f) (a - b) = 0 := by
    rw [map_sub, kills ha hfa, kills hb hfb, sub_zero]
  have hr := later_zeros f hm (a - b) hz r (fun i hi => by
    change a (r + i) - b (r + i) = 0
    exact sub_eq_zero.mpr (h i (hd ▸ hi)))
  funext n
  let k := r * p * q
  have hk : r ≤ k := by
    exact Nat.le_mul_of_pos_right _ hq |>.trans' (Nat.le_mul_of_pos_right r hp)
  have ea : a (n + k) = a n := by
    simpa only [Nat.nsmul_eq_mul, k, mul_right_comm] using (ha.nsmul (r * q)) n
  have eb : b (n + k) = b n := by
    simpa only [Nat.nsmul_eq_mul, k] using (hb.nsmul (r * p)) n
  have he := hr (n + k - r)
  rw [show r + (n + k - r) = n + k by omega] at he
  change a (n + k) - b (n + k) = 0 at he
  exact ea.symm.trans ((sub_eq_zero.mp he).trans eb)

private lemma range_finite {A : Type*} {a : ℕ → A} {p : ℕ}
    (hp : 0 < p) (ha : Periodic a p) : (Set.range a).Finite := by
  classical
  refine (Set.finite_range (fun i : Fin p => a i)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n % p, Nat.mod_lt _ hp⟩, ha.map_mod_nat n⟩

private lemma sufficient {A : Type*} {a b : ℕ → A} {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : Periodic a p) (hb : Periodic b q)
    (h : ∀ i < p + q - p.gcd q, a (r + i) = b (r + i)) :
    a = b ∧ Periodic a (p.gcd q) := by
  classical
  let S := Set.range a ∪ Set.range b
  have hs : S.Finite := (range_finite hp ha).union (range_finite hq hb)
  let : Fintype S := hs.fintype
  let e := Fintype.equivFin S
  let num (x : A) : ℚ := if hx : x ∈ S then (e ⟨x, hx⟩).val else 0
  have he : num ∘ a = num ∘ b :=
    scalar hp hq (fun n => congrArg num (ha n)) (fun n => congrArg num (hb n))
      (fun i hi => congrArg num (h i hi))
  have eq : a = b := by
    funext n
    have hna : a n ∈ S := Or.inl ⟨n, rfl⟩
    have hnb : b n ∈ S := Or.inr ⟨n, rfl⟩
    have en := congrFun he n
    change num (a n) = num (b n) at en
    simp only [num, dite_eq_left hna, dite_eq_left hnb, Nat.cast_inj] at en
    exact congrArg Subtype.val (e.injective (Fin.ext en))
  exact ⟨eq, gcd_period hp hq ha (eq.symm ▸ hb)⟩

private def U (K : Type*) [Field K] (p : ℕ) : Submodule K (ℕ → K) where
  carrier := {a | Periodic a p}
  zero_mem' := fun _ => rfl
  add_mem' ha hb n := congrArg₂ (· + ·) (ha n) (hb n)
  smul_mem' c _ ha n := congrArg (c * ·) (ha n)

private noncomputable def U_equiv (K : Type*) [Field K] {p : ℕ} (hp : 0 < p) :
    U K p ≃ₗ[K] (Fin p → K) where
  toFun a i := a.val i
  invFun a := ⟨fun n => a ⟨n % p, Nat.mod_lt _ hp⟩, fun n => by simp⟩
  left_inv a := by
    apply Subtype.ext
    funext n
    exact (show Periodic a.val p from a.property).map_mod_nat n
  right_inv a := by
    funext n
    simp [Nat.mod_eq_of_lt n.is_lt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma inf_U (K : Type*) [Field K] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    U K p ⊓ U K q = U K (p.gcd q) := by
  ext a
  change (Periodic a p ∧ Periodic a q) ↔ Periodic a (p.gcd q)
  have multiple {m n : ℕ} (h : Periodic a m) (hm : m ∣ n) : Periodic a n := by
    obtain ⟨l, rfl⟩ := hm
    simpa only [Nat.nsmul_eq_mul, Nat.mul_comm] using h.nsmul l
  exact ⟨fun h => gcd_period hp hq h.1 h.2, fun h =>
    ⟨multiple h (Nat.gcd_dvd_left p q), multiple h (Nat.gcd_dvd_right p q)⟩⟩

private lemma rank_U (K : Type*) [Field K] {p : ℕ} (hp : 0 < p) :
    finrank K (U K p) = p := by
  rw [(U_equiv K hp).finrank_eq]
  simp

private lemma sharp {A : Type*} (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hA : ∃ a b : A, a ≠ b) :
    ∃ a b : ℕ → A, a ≠ b ∧ Periodic a p ∧ Periodic b q ∧
      ∀ i < p + q - p.gcd q - 1, a i = b i := by
  classical
  let K := ZMod 2
  let k := p + q - p.gcd q
  let V := U K p ⊔ U K q
  let : FiniteDimensional K (U K p) := FiniteDimensional.of_injective
    (U_equiv K hp).toLinearMap (U_equiv K hp).injective
  let : FiniteDimensional K (U K q) := FiniteDimensional.of_injective
    (U_equiv K hq).toLinearMap (U_equiv K hq).injective
  have dim : finrank K V = k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U K p) (U K q)
    rw [inf_U K hp hq, rank_U K hp, rank_U K hq, rank_U K (Nat.gcd_pos_of_pos_left q hp)] at h
    change finrank K V + p.gcd q = p + q at h
    omega
  let takeHead : V →ₗ[K] (Fin (k - 1) → K) :=
    { toFun := fun a i => a.val i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hn : ¬ Injective takeHead := by
    intro hi
    have hn' := LinearMap.finrank_le_finrank_of_injective hi
    have targetDim : finrank K (Fin (k - 1) → K) = k - 1 := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [dim, targetDim] at hn'
    have hle := Nat.gcd_le_left q hp
    change k ≤ k - 1 at hn'
    dsimp [k] at hn'
    omega
  have hk : ∃ a : V, a ≠ 0 ∧ takeHead a = 0 := by
    contrapose! hn
    intro x y he
    by_contra hxy
    exact hn (x - y) (sub_ne_zero.mpr hxy) (by rw [map_sub, he, sub_self])
  obtain ⟨z, hzne, hz⟩ := hk
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.property
  obtain ⟨u, v, huv⟩ := hA
  let encode (x : K) : A := if x = 0 then u else v
  have values (x : K) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hinj : Injective encode := by
    intro i j
    rcases values i with rfl | rfl <;> rcases values j with rfl | rfl
    · intro _
      rfl
    · simp [encode, huv]
    · simp [encode, huv.symm]
    · intro _
      rfl
  have one_add_one : (1 : K) + 1 = 0 := rfl
  have add_zero_iff (i j : K) : i + j = 0 ↔ i = j := by
    rcases values i with rfl | rfl <;> rcases values j with rfl | rfl <;> simp [one_add_one]
  refine ⟨encode ∘ a, encode ∘ b, ?_, fun n => congrArg encode (ha n),
    fun n => congrArg encode (hb n), ?_⟩
  · intro eq
    apply hzne
    apply Subtype.ext
    rw [← hab]
    funext n
    exact (add_zero_iff (a n) (b n)).mpr (hinj (congrFun eq n))
  · intro n hn
    have hh := congrFun hz ⟨n, hn⟩
    change z.val n = 0 at hh
    rw [← hab] at hh
    exact congrArg encode ((add_zero_iff (a n) (b n)).mp hh)

/-- The Fine–Wilf bound for two one-sided sequences, and its sharpness. -/
theorem twoPeriods {A : Type*} (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∀ (a b : ℕ → A) (r : ℕ), Periodic a p → Periodic b q →
      (∀ i < p + q - p.gcd q, a (r + i) = b (r + i)) →
      a = b ∧ Periodic a (p.gcd q)) ∧
    ((∃ u v : A, u ≠ v) → ∃ a b : ℕ → A, a ≠ b ∧ Periodic a p ∧ Periodic b q ∧
      ∀ i < p + q - p.gcd q - 1, a i = b i) :=
  ⟨fun _ _ _ => sufficient hp hq, sharp p q hp hq⟩

end Arche.Lessons.Astra.LinDimensionSmallGapsAlgebra1.Periods
