import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # An abelian group of order `pⁿ` with one subgroup of order `p` is cyclic -/

namespace Arche.Lessons.PGroups.AbelianUniqueSubgroupOfOrderP

open Subgroup

variable {p : ℕ} {A : Type*} [CommGroup A]

/-- If `P` is the only subgroup of order `p`, then it is the kernel of the `p`-th power map. -/
theorem ker_pow_eq (hp : p.Prime) {P : Subgroup A} (hP : Nat.card P = p)
    (hu : ∀ Q : Subgroup A, Nat.card Q = p → Q = P) : (powMonoidHom p : A →* A).ker = P := by
  have := Fact.mk hp
  apply le_antisymm
  · intro a ha
    rcases eq_or_ne a 1 with rfl | h1
    · exact one_mem _
    · rw [← hu (zpowers a) (by rw [Nat.card_zpowers, orderOf_eq_prime ha h1])]
      exact mem_zpowers a
  · intro a ha
    have : (⟨a, ha⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
    rw [hP] at this
    exact congrArg Subtype.val this

/-- The converse, stated in the same atom: a cyclic group of order `pⁿ` with `n ≥ 1` has exactly one
subgroup of order `p`. -/
theorem converse (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (hA : Nat.card A = p ^ n) (hc : IsCyclic A) :
    ∃! P : Subgroup A, Nat.card P = p := by
  have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero _ hp.ne_zero)
  refine ⟨(powMonoidHom p : A →* A).ker, ?_, fun Q hQ => ?_⟩
  · change Nat.card (powMonoidHom p : A →* A).ker = p
    rw [IsCyclic.card_powMonoidHom_ker, hA, Nat.gcd_eq_right (dvd_pow_self p (by omega))]
  · refine eq_of_le_of_card_ge (fun a ha => ?_) ?_
    · have : (⟨a, ha⟩ : Q) ^ Nat.card Q = 1 := pow_card_eq_one'
      rw [hQ] at this
      exact congrArg Subtype.val this
    · rw [IsCyclic.card_powMonoidHom_ker, hA, Nat.gcd_eq_right (dvd_pow_self p (by omega)), hQ]

/-- The induction of Proof A. -/
theorem cyclic_by_induction (hp : p.Prime) (n : ℕ) (hA : Nat.card A = p ^ (n + 1))
    (h : ∃! P : Subgroup A, Nat.card P = p) : IsCyclic A := by
  have := Fact.mk hp
  induction n generalizing A with
  | zero => exact isCyclic_of_prime_card (p := p) (by rw [hA, zero_add, pow_one])
  | succ n ih =>
    have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨P, hP, hu⟩ := h
    let φ : A →* A := powMonoidHom p
    have cI : Nat.card φ.range = p ^ (n + 1) := by
      have := φ.ker.card_mul_index
      rw [index_ker, ker_pow_eq hp hP hu, hP, hA, pow_succ' p (n + 1)] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    -- Every subgroup of order `p` of the image is `P`, seen inside the image.
    have hI : ∃! Q : Subgroup φ.range, Nat.card Q = p := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := φ.range) p
        (cI ▸ dvd_pow_self p n.succ_ne_zero)
      have key (Q : Subgroup φ.range) (hQ : Nat.card Q = p) : Q.map φ.range.subtype = P :=
        hu _ ((card_map_of_injective φ.range.subtype_injective).trans hQ)
      have hx' : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
      exact ⟨zpowers x, hx', fun Q hQ => map_injective φ.range.subtype_injective
        ((key Q hQ).trans (key _ hx').symm)⟩
    obtain ⟨c, hc⟩ := (ih cI hI).exists_generator
    have oc : orderOf (c : A) = p ^ (n + 1) := by
      rw [orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hc, cI]
    -- A `p`-th root of the generator of the image generates the group.
    obtain ⟨b, hb⟩ := c.2
    change b ^ p = c at hb
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (hA ▸ orderOf_dvd_natCard b)
    have h1 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_eq_one_iff] at hj
      rw [← hb, hj, one_pow, orderOf_one] at oc
      exact (Nat.one_lt_pow n.succ_ne_zero hp.one_lt).ne oc
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
    rw [← hb, orderOf_pow, hj, Nat.gcd_eq_right (dvd_pow_self p h1), Nat.succ_eq_add_one, pow_succ,
      Nat.mul_div_cancel _ hp.pos] at oc
    refine isCyclic_of_orderOf_eq_card b ?_
    rw [hj, hA, Nat.succ_eq_add_one, pow_succ, oc, ← pow_succ]

/-- `grp.pgroups.abelian-unique-subgroup-of-order-p.proof-p-th-power-map-has-kernel-of-order-p`. -/
theorem p_th_power_map_has_kernel_of_order_p (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hA : Nat.card A = p ^ n) : (∃! P : Subgroup A, Nat.card P = p) ↔ IsCyclic A := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨cyclic_by_induction hp n hA, converse hp hn hA⟩

/-- The subgroup `K k` of the solutions of `a ^ p ^ k = 1`. -/
def K (p : ℕ) (A : Type*) [CommGroup A] (k : ℕ) : Subgroup A := (powMonoidHom (p ^ k) : A →* A).ker

theorem mem_K {k : ℕ} {a : A} : a ∈ K p A k ↔ a ^ p ^ k = 1 := Iff.rfl

theorem K_mono (k : ℕ) : K p A k ≤ K p A (k + 1) := fun a ha => by
  rw [mem_K] at *
  rw [pow_succ, pow_mul, ha, one_pow]

/-- The claim of Proof B: `a ^ p ^ k = 1` has at most `p ^ k` solutions if `a ^ p = 1` has `p`. -/
theorem card_K_le [Finite A] (h1 : Nat.card (K p A 1) = p) (k : ℕ) :
    Nat.card (K p A k) ≤ p ^ k := by
  induction k with
  | zero =>
    have : K p A 0 = ⊥ := (eq_bot_iff_forall _).2 fun a ha => by
      rwa [mem_K, pow_zero, pow_one] at ha
    rw [this, card_bot, pow_zero]
  | succ k ih =>
    let ψ : K p A (k + 1) →* K p A 1 :=
      ((powMonoidHom (p ^ k) : A →* A).comp (K p A (k + 1)).subtype).codRestrict _ fun a => by
        change (a.1 ^ p ^ k) ^ p ^ 1 = 1
        rw [← pow_mul, ← pow_add]
        exact a.2
    have hk : ψ.ker = (K p A k).subgroupOf (K p A (k + 1)) := by
      ext a
      rw [MonoidHom.mem_ker, mem_subgroupOf, mem_K, Subtype.ext_iff]
      rfl
    have := ψ.ker.card_mul_index
    rw [index_ker, hk, Nat.card_congr (subgroupOfEquivOfLe (K_mono k)).toEquiv] at this
    rw [← this, pow_succ]
    exact Nat.mul_le_mul ih ((card_le_card_group ψ.range).trans h1.le)

/-- `grp.pgroups.abelian-unique-subgroup-of-order-p.proof-count-the-solutions-of-x-to-the-p-to-the-k`. -/
theorem count_the_solutions (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (hA : Nat.card A = p ^ n) :
    (∃! P : Subgroup A, Nat.card P = p) ↔ IsCyclic A := by
  refine ⟨fun ⟨P, hP, hu⟩ => ?_, converse hp hn hA⟩
  have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero _ hp.ne_zero)
  have h1 : Nat.card (K p A 1) = p := by rw [K, pow_one, ker_pow_eq hp hP hu, hP]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a, ha⟩ : ∃ a : A, a ^ p ^ n ≠ 1 := by
    by_contra! h
    have hle := card_K_le h1 n
    rw [show K p A n = ⊤ from eq_top_iff.2 fun a _ => h a, card_top, hA] at hle
    exact absurd hle (Nat.pow_lt_pow_right hp.one_lt n.lt_succ_self).not_ge
  have := Fact.mk hp
  exact isCyclic_of_orderOf_eq_card a
    ((orderOf_eq_prime_pow ha (hA ▸ pow_card_eq_one')).trans hA.symm)

end Arche.Lessons.PGroups.AbelianUniqueSubgroupOfOrderP
