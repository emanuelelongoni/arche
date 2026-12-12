import Mathlib

namespace Arche.Lessons.Linear.FiniteOrderIntegerMatrices

open Matrix

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℤ
local notation "U" => GL (Fin n) ℤ

/-- grp.linear.finite-subgroups-of-integer-matrices. Entrywise reduction on units. -/
def reduce (m : ℕ) : U →* GL (Fin n) (ZMod m) :=
  GeneralLinearGroup.map (Int.castRingHom (ZMod m))

/-- grp.linear.finite-subgroups-of-integer-matrices. The kernel condition in the notation of the statement. -/
theorem kernel_iff (m : ℕ) (g : U) :
    reduce m g = 1 ↔ ∀ i j, (m : ℤ) ∣ (g.val - 1) i j := by
  let f : M →+* Matrix (Fin n) (Fin n) (ZMod m) := (Int.castRingHom (ZMod m)).mapMatrix
  rw [← Units.val_inj]
  change f g.val = 1 ↔ _
  rw [← sub_eq_zero, ← map_one f, ← map_sub, ← Matrix.ext_iff]
  simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Step prime-order. Mathlib's orderOf_pow_orderOf_div is the order-of-power calculation. -/
theorem primeOrder {m : ℕ} {g : U} (hg : reduce m g = 1)
    (hf : IsOfFinOrder g) (hne : g ≠ 1) :
    ∃ (h : U) (r : ℕ), reduce m h = 1 ∧ h ≠ 1 ∧ r.Prime ∧ h ^ r = 1 := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  have ho := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hd
  refine ⟨g ^ (orderOf g / r), r, by rw [map_pow, hg, one_pow], ?_, hr,
    orderOf_dvd_iff_pow_eq_one.mp ho.dvd⟩
  exact fun e => hr.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr e))

/-- grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Division of a matrix by a common divisor of its entries. -/
lemma factorEntries {B : M} {d : ℤ} (hd : ∀ i j, d ∣ B i j) :
    ∃ A : M, B = d • A := by
  choose a ha using hd
  exact ⟨Matrix.of a, Matrix.ext fun i j => by simpa using ha i j⟩

/-- grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Step write. Start with any known exponent b, including b = 2 at modulus four. -/
theorem writeExact {p b : ℕ} (hp : p.Prime) {h : M} (hne : h ≠ 1)
    (hb : ∀ i j, (p : ℤ)^b ∣ (h - 1) i j) :
    ∃ (k : ℕ) (A : M), b ≤ k ∧ h = 1 + (p : ℤ)^k • A ∧ ¬ ∀ i j, (p : ℤ) ∣ A i j := by
  classical
  let P := fun t : ℕ => ∀ i j, (p : ℤ)^t ∣ (h - 1) i j
  have hex : ∃ i j, (h - 1) i j ≠ 0 := by
    by_contra! hz
    exact hne (sub_eq_zero.mp (Matrix.ext hz))
  obtain ⟨i, j, hij⟩ := hex
  let N := ((h - 1) i j).natAbs
  have bound (t : ℕ) (ht : P t) : t ≤ N := by
    have d : p^t ∣ N := by simpa [N] using Int.natAbs_dvd_natAbs.mpr (ht i j)
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp.two_le t).trans
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hij) d))
  let k := Nat.findGreatest P N
  have hk : P k := Nat.findGreatest_spec (P := P) (bound b hb) hb
  obtain ⟨A, ha⟩ := factorEntries hk
  refine ⟨k, A, Nat.le_findGreatest (P := P) (bound b hb) hb, ?_, ?_⟩
  · rw [add_comm, ← ha, sub_add_cancel]
  intro hd
  have hs : P (k+1) := by
    intro x y
    rw [ha, Matrix.smul_apply, smul_eq_mul, pow_succ]
    exact mul_dvd_mul_left _ (hd x y)
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) (bound _ hs) hs

/-- grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Step expand. Compare the linear term against the tail entry by entry. -/
theorem expand {p k r : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k)
    (hr : r.Prime) (A : M) (ha : ¬ ∀ i j, (p : ℤ) ∣ A i j) :
    (1 + (p : ℤ)^k • A)^r ≠ 1 := by
  intro he
  apply ha
  intro x y
  let T (j : ℕ) := (r.choose j : ℤ) * (p : ℤ)^(k*j) * (A^j) x y
  have bin : (∑ j ∈ Finset.range (r+1), T j) = (1 : M) x y := by
    rw [add_comm, (Commute.one_right _).add_pow] at he
    rw [← he, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, ← (Nat.cast_commute _ _).eq, ← nsmul_eq_mul,
      smul_pow, Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul,
      ← pow_mul, ← mul_assoc]
  have hr2 := hr.two_le
  have star : (r : ℤ) * (p : ℤ)^k * A x y =
      -∑ i ∈ Finset.range (r-1), T (i+2) := by
    rw [Finset.sum_range_succ', show Finset.range r = Finset.range (r-1+1) by
      rw [Nat.sub_add_cancel hr.pos], Finset.sum_range_succ'] at bin
    have t0 : T 0 = (1 : M) x y := by simp [T]
    have t1 : T 1 = (r : ℤ) * (p : ℤ)^k * A x y := by simp [T]
    rw [t0, t1] at bin
    linear_combination bin
  have tail (e : ℕ) (hd : ∀ j, 2 ≤ j → j ≤ r →
      (p : ℤ)^e ∣ (r.choose j : ℤ) * (p : ℤ)^(k*j)) :
      (p : ℤ)^e ∣ (r : ℤ) * (p : ℤ)^k * A x y := by
    rw [star, dvd_neg]
    apply Finset.dvd_sum
    intro i hi
    have := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_left (hd (i+2) (by omega) (by omega)) _
  have pn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases eq : r = p
  · -- r = p. The last term needs the stronger assumption at two.
    have last : (p-1)*k ≥ 2 := by
      have := hp.two_le
      by_cases h : p = 2
      · simpa [h] using hk2 h
      exact le_trans (show 2 ≤ p-1 by omega) (Nat.le_mul_of_pos_right _ hk)
    have d := tail (k+2) (by
      intro j hj hle
      rcases hle.eq_or_lt with h | h
      · apply dvd_mul_of_dvd_right
        apply pow_dvd_pow
        rw [h, eq, mul_comm k]
        rw [Nat.sub_mul, one_mul] at last
        omega
      · -- Nat.Prime.dvd_choose_self uses the factorial identity and Euclid's lemma.
        have dc : p ∣ r.choose j := by rw [eq]; exact hp.dvd_choose_self (by omega) (by omega)
        rw [show k+2 = 1+(k+1) by omega, pow_add, pow_one]
        exact mul_dvd_mul (by exact_mod_cast dc) (pow_dvd_pow _ (by nlinarith)))
    rw [eq, ← pow_succ', pow_succ (p : ℤ) (k+1)] at d
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ pn)).mp d
  · -- r ≠ p. Cancel p^k and use Euclid's lemma.
    have d := tail (2*k) (fun j hj _ =>
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _)
    rw [two_mul, pow_add, mul_comm (r : ℤ), mul_assoc] at d
    have dr := (mul_dvd_mul_iff_left (pow_ne_zero _ pn)).mp d
    have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    apply (pp.dvd_or_dvd ((dvd_pow_self _ (by omega : k ≠ 0)).trans dr)).resolve_left
    intro h
    have hpr : p ∣ r := by exact_mod_cast h
    exact eq (((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one).symm

/-- grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Step conclude, common argument for the odd prime and four cases. -/
lemma exclude {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hb2 : p = 2 → 2 ≤ b)
    {g : U} (hg : reduce (p^b) g = 1) (hf : IsOfFinOrder g) : g = 1 := by
  by_contra hne
  obtain ⟨h, r, hh, hn, hr, he⟩ := primeOrder hg hf hne
  have hd := (kernel_iff _ _).mp hh
  simp only [Nat.cast_pow] at hd
  obtain ⟨k, A, hk, ha, hnd⟩ := writeExact hp (mt Units.val_eq_one.mp hn) hd
  apply expand hp (hb.trans hk) (fun e => (hb2 e).trans hk) hr A hnd
  rw [← ha]
  exact congrArg Units.val he

/-- grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Step conclude, parts 1–3. Squaring moves the level-two element to level four. -/
theorem conclude :
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : U, reduce p g = 1 → IsOfFinOrder g → g = 1) ∧
    (∀ g : U, reduce 4 g = 1 → IsOfFinOrder g → g = 1) ∧
    (∀ g : U, reduce 2 g = 1 → IsOfFinOrder g → g^2 = 1) ∧
    (∀ m : ℕ, 3 ≤ m → ∀ g : U, reduce m g = 1 → IsOfFinOrder g → g = 1) := by
  have odd (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) (g : U) (hg : reduce p g = 1) :=
    exclude (b := 1) hp le_rfl (fun e => (ho e).elim) (g := g) (by rwa [pow_one])
  have four (g : U) (hg : reduce 4 g = 1) :=
    exclude (b := 2) Nat.prime_two (by decide) (fun _ => le_rfl) hg
  refine ⟨odd, four, ?_, ?_⟩
  · intro g hg hf
    apply four _ _ hf.pow
    have hd := (kernel_iff _ _).mp hg
    change ∀ i j, (2 : ℤ) ∣ (g.val - 1) i j at hd
    obtain ⟨A, ha⟩ := factorEntries hd
    have eq : g.val = 1 + (2 : ℤ) • A := by rw [add_comm, ← ha, sub_add_cancel]
    have sq : (g^2).val - 1 = (4 : ℤ) • (A + A^2) := by
      change g.val^2 - 1 = _
      rw [eq, show (4 : ℤ) = 2+2 by norm_num, add_smul, two_smul, two_smul]
      noncomm_ring
    apply (kernel_iff _ _).mpr
    intro i j
    rw [sq, Matrix.smul_apply, smul_eq_mul]
    norm_num
  · intro m hm g hg hf
    have smaller (d : ℕ) (hd : d ∣ m) : reduce d g = 1 := by
      apply (kernel_iff _ _).mpr
      intro i j
      exact dvd_trans (by exact_mod_cast hd : (d : ℤ) ∣ m) ((kernel_iff _ _).mp hg i j)
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m
    · obtain ⟨p, hp, ho, hd⟩ := h
      exact odd p hp ho g (smaller p hd) hf
    have he := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (n := m) (by omega)
      (fun {p} hp hd => Classical.byContradiction fun hn => h ⟨p, hp, hn, hd⟩)
    have hl : 2 ≤ m.primeFactorsList.length := by
      by_contra! hlt
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show m.primeFactorsList.length ≤ 1 by omega)
      omega
    exact four g (smaller 4 (by rw [he]; exact pow_dvd_pow 2 hl)) hf

/-- grp.linear.finite-subgroups-of-integer-matrices, parts 1–4, by
grp.linear.finite-subgroups-of-integer-matrices.proof-expand-a-prime-power-of-one-plus-a-multiple.
Any dimension, including zero. The first three parts are conclude, which uses
primeOrder, writeExact and expand through exclude. The last part includes the
image isomorphism, the product formula and the bound at three. -/
theorem finiteOrderIntegerMatrices :
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : U, reduce p g = 1 → IsOfFinOrder g → g = 1) ∧
    (∀ g : U, reduce 4 g = 1 → IsOfFinOrder g → g = 1) ∧
    (∀ g : U, reduce 2 g = 1 → IsOfFinOrder g → g^2 = 1) ∧
    (∀ m : ℕ, 3 ≤ m → ∀ g : U, reduce m g = 1 → IsOfFinOrder g → g = 1) ∧
    (∀ (G : Subgroup U) [Finite G] (p : ℕ), p.Prime → p ≠ 2 →
      Function.Injective ((reduce p).comp G.subtype) ∧
      Nonempty (G ≃* ((reduce p).comp G.subtype).range) ∧
      Nat.card G ∣ Nat.card (GL (Fin n) (ZMod p)) ∧
      Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p^n - p^i.val)) ∧
    (∀ (G : Subgroup U) [Finite G], Nat.card G ≤ Nat.card (GL (Fin n) (ZMod 3))) := by
  obtain ⟨odd, four, two, all⟩ := conclude (n := n)
  -- Step embed. Restrict reduction and use the trivial-kernel test.
  have embed (G : Subgroup U) [Finite G] (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
      Function.Injective ((reduce p).comp G.subtype) ∧
      Nonempty (G ≃* ((reduce p).comp G.subtype).range) ∧
      Nat.card G ∣ Nat.card (GL (Fin n) (ZMod p)) ∧
      Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p^n - p^i.val) := by
    let : Fact p.Prime := ⟨hp⟩
    let f := (reduce p).comp G.subtype
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_one f).mpr
      intro g hg
      apply Subtype.ext
      apply odd p hp ho g.val hg
      obtain ⟨d, hd, he⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, congrArg G.subtype he⟩
    let e : G ≃* f.range := MonoidHom.ofInjective inj
    refine ⟨inj, ⟨e⟩, ?_, ?_⟩
    · -- Lagrange on the image.
      rw [Nat.card_congr e.toEquiv]
      exact f.range.card_subgroup_dvd_card
    · -- grp.linear.order-of-gl
      rw [Matrix.card_GL_field, ZMod.card]
  refine ⟨odd, four, two, all, embed, ?_⟩
  intro G hG
  exact Nat.le_of_dvd Nat.card_pos (embed G 3 Nat.prime_three (by decide)).2.2.1

#print axioms kernel_iff
#print axioms finiteOrderIntegerMatrices

end Arche.Lessons.Linear.FiniteOrderIntegerMatrices
