import Arche.Lessons.PGroups.ClassTwoCommutators
import Arche.Lessons.PGroups.CyclicIndexModels
import Mathlib.Tactic

/-!
# The non-abelian groups of order `p^n` with a cyclic subgroup of index `p`

The classification by the action of an outside element, for every prime, and the second proof for odd
`p` by the kernel of the `p`-th power map.
-/

namespace Arche.Lessons.PGroups.CyclicMaximalSubgroup

open Subgroup CyclicIndexNormalForm CyclicIndexModels
open scoped commutatorElement

section Common
variable {G : Type*} [Group G] {p n : ℕ} [hp : Fact p.Prime]

/-- Groups of order `1`, `p` and `p²` are abelian. -/
theorem three_le (card : Nat.card G = p ^ n) (nab : ¬ ∀ a b : G, a * b = b * a) : 3 ≤ n := by
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  by_contra! lt
  apply nab
  interval_cases n
  · have := (Nat.card_eq_one_iff_unique.1 (by simpa using card)).1
    exact fun a b => Subsingleton.elim _ _
  · have := isCyclic_of_prime_card (by simpa using card)
    exact fun a b => (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq card).is_comm.comm

/-- A generator of the cyclic subgroup and an element outside it form a pair. -/
theorem exists_pair (hn : 1 ≤ n) (card : Nat.card G = p ^ n) {A : Subgroup G} (cyc : IsCyclic A)
    (idx : A.index = p) : ∃ (x y : G) (r s : ℤ), IsPair p n x y r s := by
  obtain ⟨x, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq A).1 cyc
  have ord : orderOf x = p ^ (n - 1) := by
    have h := A.card_mul_index
    rw [idx, card, ← hx, Nat.card_zpowers] at h
    have e : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (h.trans e)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ zpowers x := by
    by_contra! all
    rw [← hx, (eq_top_iff' _).2 all, index_top] at idx
    exact hp.out.ne_one idx.symm
  obtain ⟨r, s, h⟩ := exists_data hn card ord hy
  exact ⟨x, y, r, s, h⟩

omit hp in
theorem congr_data {x y : G} {r s r' s' : ℤ} (h : IsPair p n x y r s)
    (hr : r ≡ r' [ZMOD (p : ℤ) ^ (n - 1)]) (hs : s ≡ s' [ZMOD (p : ℤ) ^ (n - 1)]) :
    IsPair p n x y r' s' :=
  ⟨h.order, h.out, h.act.trans ((zpow_eq_iff h.order).2 hr),
    h.pow.trans ((zpow_eq_iff h.order).2 hs)⟩

theorem not_one (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (nab : ¬ ∀ a b : G, a * b = b * a)
    {x y : G} {r s : ℤ} (h : IsPair p n x y r s) : ¬ r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)] :=
  fun hr => nab (comm_of hn card h hr)

/-- Part 3 of the normal form theorem, without the formula. -/
theorem iso_of_data {H : Type*} [Group H] (hn : 1 ≤ n) (card : Nat.card G = p ^ n)
    (card' : Nat.card H = p ^ n) {x y : G} {u v : H} {r s : ℤ} (h : IsPair p n x y r s)
    (h' : IsPair p n u v r s) : Nonempty (G ≃* H) :=
  ⟨(exists_iso hn card card' h h' rfl rfl).choose⟩

/-- For odd `p`: a non-trivial action is `r = 1 + k p^(n-2)` with `p ∤ k`. -/
theorem odd_action (odd : p ≠ 2) (hn : 3 ≤ n) (card : Nat.card G = p ^ n)
    (nab : ¬ ∀ a b : G, a * b = b * a) {x y : G} {r s : ℤ} (h : IsPair p n x y r s) :
    ∃ k : ℤ, r = 1 + k * (p : ℤ) ^ (n - 2) ∧ ¬ (p : ℤ) ∣ k := by
  obtain ⟨k, hk⟩ := odd_unit odd hn (admissible h).1
  refine ⟨k, hk, ?_⟩
  rintro ⟨m, rfl⟩
  refine not_one (by omega) card nab h (Int.modEq_iff_dvd.2 ⟨-m, ?_⟩)
  rw [hk, ← step_eq (p : ℤ) (by omega : 2 ≤ n)]; ring

/-- Step 1 for odd `p`: a power of the outside element acts by `1 + p^(n-2)`. -/
theorem odd_normalise (odd : p ≠ 2) (hn : 3 ≤ n) (card : Nat.card G = p ^ n)
    (nab : ¬ ∀ a b : G, a * b = b * a) {x y : G} {r s : ℤ} (h : IsPair p n x y r s) :
    ∃ j : ℕ, IsPair p n x (y ^ j) (1 + (p : ℤ) ^ (n - 2)) (j * s) := by
  obtain ⟨k, rfl, hk⟩ := odd_action odd hn card nab h
  -- an inverse `j` of `k` modulo `p`
  have hk' : (k : ZMod p) ≠ 0 := fun e => hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 e)
  have hj : (((k : ZMod p)⁻¹.val : ℕ) : ZMod p) * k = 1 := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hk']
  set j := (k : ZMod p)⁻¹.val
  have ndvd : ¬ p ∣ j := fun d => by
    rw [(ZMod.natCast_eq_zero_iff j p).2 d, zero_mul] at hj
    exact zero_ne_one hj
  refine ⟨j, congr_data (power (by omega) card h ndvd) ?_ rfl⟩
  refine (one_add_pow ?_ j).trans ?_
  · rw [show k * (p : ℤ) ^ (n - 2) * (k * p ^ (n - 2)) = p ^ (n - 2) * p ^ (n - 2) * (k * k) by ring]
    exact (step_sq _ hn).mul_right _
  · have : ((j * k : ℤ)) ≡ 1 [ZMOD p] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).1 (by push_cast; exact hj)
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 this
    refine Int.modEq_iff_dvd.2 ⟨m, ?_⟩
    rw [← step_eq (p : ℤ) (by omega : 2 ≤ n)]
    linear_combination (p : ℤ) ^ (n - 2) * hm

end Common

/-! ### Proof A -/

section ProofA
variable {G : Type*} [Group G] {n : ℕ}

/-- `p` odd. Step 2 replaces `y₁` by `x^(-t) y₁`. -/
theorem odd_case {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) (hn : 3 ≤ n)
    (card : Nat.card G = p ^ n) (nab : ¬ ∀ a b : G, a * b = b * a) {x y : G} {r s : ℤ}
    (h : IsPair p n x y r s) : Nonempty (G ≃* Modular p n hn) := by
  obtain ⟨j, h1⟩ := odd_normalise odd hn card nab h
  -- `p` divides the exponent `s₁`
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ j * s := by
    have d := Int.modEq_zero_iff_dvd.1 (admissible h1).2
    rw [add_sub_cancel_left, mul_comm, ← step_eq (p : ℤ) (by omega : 2 ≤ n)] at d
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) d
  have h2 := shift h1 (-t)
  refine iso_of_data (by omega) card (card_model (by omega) _) (congr_data h2 rfl ?_)
    (isPair_model _)
  have := ((geom_odd (hp.out.odd_of_ne_two odd) hn).mul_left (-t)).add_right (j * s)
  refine this.trans ?_
  rw [ht, show -t * (p : ℤ) + p * t = 0 by ring]

/-- `p = 2`, `n = 3`: `r ≡ -1` and `s ≡ 0` or `2` modulo `4`. -/
theorem order_eight (card : Nat.card G = 2 ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) {x y : G}
    {r s : ℤ} (h : IsPair 2 3 x y r s) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have hr := not_one (by omega) card nab h
  obtain ⟨a1, a2⟩ := admissible h
  norm_num at hr a1 a2
  have hr' : r ≡ -1 [ZMOD 4] := by
    have odd : r % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one r with e | e
      · obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero e
        have : (2 * m) ^ 2 % 4 = 1 % 4 := a1
        rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring] at this
        omega
      · exact e
    change ¬ r % 4 = 1 % 4 at hr
    change r % 4 = -1 % 4
    omega
  have hs : s ≡ 0 [ZMOD 4] ∨ s ≡ 2 [ZMOD 4] := by
    have : s * (-1 - 1) ≡ 0 [ZMOD 4] := ((hr'.sub_right 1).mul_left s).symm.trans a2
    change s * (-1 - 1) % 4 = 0 % 4 at this
    change s % 4 = 0 % 4 ∨ s % 4 = 2 % 4
    omega
  rcases hs with hs | hs
  · exact .inl (iso_of_data (by omega) card (card_dihedral (n := 3) (by omega))
      (congr_data h (by norm_num; exact hr') (by norm_num; exact hs)) (isPair_dihedral 3))
  · exact .inr (iso_of_data (by omega) card (card_quaternion (n := 3) (by omega))
      (congr_data h (by norm_num; exact hr') (by norm_num; exact hs)) (isPair_quaternion (n := 3) (by omega)))

/-- From `2 s ≡ 0` modulo `2^(n-1)`: `s ≡ 0` or `s ≡ 2^(n-2)`. -/
theorem half_cases (hn : 2 ≤ n) {s : ℤ} (h : (2 : ℤ) ^ (n - 1) ∣ s * 2) :
    s ≡ 0 [ZMOD (2 : ℤ) ^ (n - 1)] ∨ s ≡ 2 ^ (n - 2) [ZMOD (2 : ℤ) ^ (n - 1)] := by
  rw [← step_eq 2 hn, mul_dvd_mul_iff_right two_ne_zero] at h
  obtain ⟨u, rfl⟩ := h
  rw [← step_eq 2 hn]
  rcases Int.even_or_odd' u with ⟨v, rfl | rfl⟩
  · exact .inl (Int.modEq_iff_dvd.2 ⟨-v, by ring⟩)
  · exact .inr (Int.modEq_iff_dvd.2 ⟨-v, by ring⟩)

/-- `p = 2`, `n ≥ 4`: the three cases for `r`. -/
theorem two_case (hn : 4 ≤ n) (card : Nat.card G = 2 ^ n) (nab : ¬ ∀ a b : G, a * b = b * a)
    {x y : G} {r s : ℤ} (h : IsPair 2 n x y r s) :
    ∃ F : Family, Nonempty (G ≃* F.carrier n hn) := by
  have hr := not_one (by omega) card nab h
  have q : (2 : ℤ) ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
  have q' : (2 : ℤ) ^ (n - 3) = 2 * 2 ^ (n - 4) := by rw [← pow_succ']; congr 1; omega
  have N := step_eq 2 (by omega : 2 ≤ n)
  have two : ((2 : ℕ) : ℤ) = 2 := rfl
  have sum (r : ℤ) : ∑ i ∈ Finset.range 2, r ^ i = 1 + r := by simp [Finset.sum_range_succ]
  rcases two_unit hn (admissible h).1 with e | e | e | e
  · exact absurd e hr
  · -- (i)
    have h1 := congr_data h e rfl
    have a := Int.modEq_zero_iff_dvd.1 (admissible h1).2
    rw [two, show s * (-1 - 1) = -(s * 2) by ring, dvd_neg] at a
    rcases half_cases (by omega) a with hs | hs
    · exact ⟨.dihedral, iso_of_data (by omega) card (card_dihedral (by omega))
        (congr_data h1 rfl hs) (isPair_dihedral n)⟩
    · exact ⟨.quaternion, iso_of_data (by omega) card (card_quaternion (by omega))
        (congr_data h1 rfl hs) (isPair_quaternion (by omega))⟩
  · -- (ii)
    have h1 := congr_data h e rfl
    have a := Int.modEq_zero_iff_dvd.1 (admissible h1).2
    rw [two, add_sub_cancel_left, mul_comm, ← N] at a
    obtain ⟨t, rfl⟩ := Int.dvd_of_mul_dvd_mul_left (by positivity) a
    -- `1 + 2^(n-3)` is invertible modulo `2^(n-2)`
    obtain ⟨u, v, huv⟩ : IsCoprime ((2 : ℤ) ^ (n - 2)) (1 + 2 ^ (n - 3)) :=
      IsCoprime.pow_left ⟨-2 ^ (n - 4), 1, by rw [q']; ring⟩
    have h2 := shift h1 (-t * v)
    refine ⟨.modular, iso_of_data (by omega) card (card_model (by omega) _) (congr_data h2 rfl ?_)
      (isPair_model (modular_admissible (p := 2) (by omega : 3 ≤ n)))⟩
    rw [sum, two]
    refine Int.modEq_iff_dvd.2 ⟨-(t * u), ?_⟩
    rw [← N]
    linear_combination (t * v) * q + 2 * t * huv
  · -- (iii)
    have h1 := congr_data h e rfl
    have a := Int.modEq_zero_iff_dvd.1 (admissible h1).2
    have a' : (2 : ℤ) ^ (n - 1) ∣ s * 2 := by
      have cop : IsCoprime ((2 : ℤ) ^ (n - 1)) (1 - 2 ^ (n - 3)) :=
        IsCoprime.pow_left ⟨2 ^ (n - 4), 1, by rw [q']; ring⟩
      refine cop.dvd_of_dvd_mul_right ?_
      rw [show s * 2 * (1 - 2 ^ (n - 3)) = -(s * (-1 + 2 ^ (n - 2) - 1)) by
        linear_combination s * q, dvd_neg]
      exact a
    have model := isPair_model (semidihedral_admissible (by omega : 3 ≤ n))
    rcases half_cases (by omega) a' with hs | hs
    · exact ⟨.semidihedral, iso_of_data (by omega) card (card_model (by omega) _)
        (congr_data h1 rfl hs) model⟩
    · refine ⟨.semidihedral, iso_of_data (by omega) card (card_model (by omega) _)
        (congr_data (shift h1 1) rfl ?_) model⟩
      rw [sum]
      refine (hs.add_left _).trans (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
      rw [← N]; ring

/-- A line of the table: a non-abelian group of order `p^n` with a cyclic subgroup of index `p`, that
has a pair with data `(r, s)`. -/
def OnList (p n : ℕ) (r s : ℤ) (G : Type*) [Group G] : Prop :=
  Nat.card G = p ^ n ∧ (¬ ∀ a b : G, a * b = b * a) ∧
    (∃ A : Subgroup G, IsCyclic A ∧ A.index = p) ∧ ∃ x y : G, IsPair p n x y r s

theorem onList {p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) {r s : ℤ} (card : Nat.card G = p ^ n) {x y : G}
    (h : IsPair p n x y r s) (hr : ¬ r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)]) : OnList p n r s G := by
  refine ⟨card, fun ab => hr ?_, ⟨zpowers x, inferInstance, index_eq hn card h.order⟩, x, y, h⟩
  rw [← zpow_eq_iff h.order, ← h.act, ab y x, mul_inv_cancel_right, zpow_one]

end ProofA

/-- grp.pgroups.cyclic-maximal-subgroup.proof-action-on-the-cyclic-subgroup. A non-abelian group of
order `p^n` with a cyclic subgroup of index `p` is on the list, once; conversely each group on the
list is such a group, with the data of the table. -/
theorem action_on_the_cyclic_subgroup (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (∀ (G : Type*) [Group G], Nat.card G = p ^ n → (¬ ∀ a b : G, a * b = b * a) →
      (∃ A : Subgroup G, IsCyclic A ∧ A.index = p) →
      ∃ hn : 3 ≤ n, (p ≠ 2 → Nonempty (G ≃* Modular p n hn)) ∧
        (p = 2 → n = 3 →
          Xor (Nonempty (G ≃* DihedralGroup 4)) (Nonempty (G ≃* QuaternionGroup 2))) ∧
        (p = 2 → ∀ h4 : 4 ≤ n, ∃! F : Family, Nonempty (G ≃* F.carrier n h4))) ∧
    (∀ hn : 3 ≤ n, (p = 2 → 4 ≤ n) → OnList p n (1 + (p : ℤ) ^ (n - 2)) 0 (Modular p n hn)) ∧
    (3 ≤ n → OnList 2 n (-1) 0 (DihedralGroup (2 ^ (n - 1)))) ∧
    (3 ≤ n → OnList 2 n (-1) (2 ^ (n - 2)) (QuaternionGroup (2 ^ (n - 2)))) ∧
    (∀ hn : 4 ≤ n, OnList 2 n (-1 + 2 ^ (n - 2)) 0 (Semidihedral n (by omega))) := by
  have minus (hn : 3 ≤ n) : ¬ (-1 : ℤ) ≡ 1 [ZMOD ((2 : ℕ) : ℤ) ^ (n - 1)] := fun h => by
    have := (Int.modEq_iff_dvd.1 h)
    have d : ((2 : ℕ) : ℤ) ^ 2 ∣ 1 - -1 := (pow_dvd_pow _ (by omega)).trans this
    norm_num at d
  refine ⟨fun G _ card nab ⟨A, cyc, idx⟩ => ?_, fun hn _ => ?_, fun hn => ?_, fun hn => ?_,
    fun hn => ?_⟩
  · have hn := three_le card nab
    obtain ⟨x, y, r, s, h⟩ := exists_pair (by omega) card cyc idx
    refine ⟨hn, fun odd => odd_case odd hn card nab h, ?_, ?_⟩
    · rintro rfl rfl
      have apart (a : Nonempty (G ≃* DihedralGroup 4)) (b : Nonempty (G ≃* QuaternionGroup 2)) :
          False := distinct_by_involutions.1 ⟨a.some.symm.trans b.some⟩
      rcases order_eight card nab h with e | e
      · exact .inl ⟨e, fun e' => apart e e'⟩
      · exact .inr ⟨e, fun e' => apart e' e⟩
    · rintro rfl h4
      obtain ⟨F, ⟨e⟩⟩ := two_case h4 card nab h
      exact ⟨F, ⟨e⟩, fun F' ⟨e'⟩ => distinct_by_involutions.2 n h4 F' F ⟨e'.symm.trans e⟩⟩
  · refine onList (by omega) (card_model (by omega) _) (isPair_model _) fun h => ?_
    have d := Int.modEq_iff_dvd.1 h
    have pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have two : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    rw [show (1 : ℤ) - (1 + (p : ℤ) ^ (n - 2)) = -(p : ℤ) ^ (n - 2) by ring, dvd_neg,
      ← step_eq (p : ℤ) (by omega : 2 ≤ n)] at d
    have := Int.le_of_dvd (pow_pos pos _) d
    nlinarith [pow_pos pos (n - 2)]
  · exact onList (by omega) (card_dihedral (by omega)) (isPair_dihedral n) (minus hn)
  · exact onList (by omega) (card_quaternion (by omega)) (isPair_quaternion (by omega)) (minus hn)
  · refine onList (by omega) (card_model (by omega) _) (isPair_model _) fun h => ?_
    have h := h.of_dvd (pow_dvd_pow _ (by omega : 2 ≤ n - 1))
    have d := Int.modEq_iff_dvd.1 h
    have d4 : (4 : ℤ) ∣ 2 ^ (n - 2) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow _ (by omega)
    norm_num at d
    omega

/-! ### Proof B -/

section ProofB
variable {G : Type*} [Group G] {p n : ℕ} [hp : Fact p.Prime]

/-- In a group with central commutators of order dividing `p`, for odd `p`: `g ↦ g^p` is a
homomorphism. -/
def powHom (odd : p ≠ 2) (cen : commutator G ≤ center G) (exp : ∀ c ∈ commutator G, c ^ p = 1) :
    G →* G :=
  MonoidHom.mk' (· ^ p) fun a b => by
    obtain ⟨m, hm⟩ := (hp.out.even_sub_one odd).two_dvd
    rw [ClassTwoCommutators.product_pow cen, hm, show p * (2 * m) / 2 = p * m by
      rw [show p * (2 * m) = p * m * 2 by ring, Nat.mul_div_cancel _ two_pos], pow_mul,
      exp _ (commutator_mem_commutator (mem_top _) (mem_top _)), one_pow, mul_one]

/-- The outside element of order `p`: the kernel of the `p`-th power map has `p²` elements, and only
`p` of them lie in `⟨x⟩`. -/
theorem exists_outside_pow_eq_one (odd : p ≠ 2) (hn : 3 ≤ n) (card : Nat.card G = p ^ n)
    (nab : ¬ ∀ a b : G, a * b = b * a) {x y : G} {r s : ℤ} (h : IsPair p n x y r s) :
    ∃ y₁, y₁ ^ p = 1 ∧ y₁ ∉ zpowers x := by
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  have hr := not_one (by omega) card nab h
  obtain ⟨k, hk, ndvd⟩ := odd_action odd hn card nab h
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have prime := Nat.prime_iff_prime_int.1 hp.out
  -- the centre is `⟨x^p⟩`
  have solve (a : ℤ) : a * (r - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)] ↔ (p : ℤ) ∣ a := by
    rw [Int.modEq_zero_iff_dvd, hk, add_sub_cancel_left, ← step_eq (p : ℤ) (by omega : 2 ≤ n),
      show a * (k * (p : ℤ) ^ (n - 2)) = p ^ (n - 2) * (a * k) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero _ p0)]
    exact ⟨fun d => (prime.dvd_or_dvd d).resolve_right ndvd, fun d => d.mul_right _⟩
  have centre : center G = zpowers (x ^ p) := by
    ext g
    rw [mem_center_iff' (by omega) card h hr]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := (solve a).1 ha
      exact mem_zpowers_iff.2 ⟨c, by rw [zpow_mul, zpow_natCast]⟩
    · intro hg
      obtain ⟨c, rfl⟩ := mem_zpowers_iff.1 hg
      exact ⟨p * c, (solve _).2 (dvd_mul_right _ _), by rw [zpow_mul, zpow_natCast]⟩
  -- the derived subgroup is central, and its elements have `p`-th power `1`
  have derived := commutator_eq_zpowers (by omega) card h
  have cen : commutator G ≤ center G := by
    rw [derived, zpowers_le, mem_center_iff' (by omega) card h hr]
    refine ⟨r - 1, (solve _).2 ?_, rfl⟩
    rw [hk, add_sub_cancel_left]
    exact (dvd_pow_self _ (by omega)).mul_left _
  have exp : ∀ c ∈ commutator G, c ^ p = 1 := by
    intro c hc
    rw [derived] at hc
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hc
    rw [← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_zero x, zpow_eq_iff h.order,
      Int.modEq_zero_iff_dvd, hk, ← step_eq (p : ℤ) (by omega : 2 ≤ n)]
    exact ⟨k * m, by ring⟩
  let φ := powHom odd cen exp
  -- the image is the centre
  have range : φ.range = center G := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      refine mem_center_iff.2 fun u => ?_
      have e : ⁅g ^ p, u⁆ = 1 := by
        have := ClassTwoCommutators.zpow_left cen g u p
        rw [zpow_natCast, zpow_natCast] at this
        rw [this, exp _ (commutator_mem_commutator (mem_top _) (mem_top _))]
      exact (commutatorElement_eq_one_iff_mul_comm.1 e).symm
    · rw [centre, zpowers_le]
      exact ⟨x, rfl⟩
  have cardZ : Nat.card (center G) = p ^ (n - 2) := by
    rw [centre, Nat.card_zpowers, orderOf_pow_of_dvd hp.out.ne_zero
      (by rw [h.order]; exact dvd_pow_self _ (by omega)), h.order]
    exact Nat.div_eq_of_eq_mul_left hp.out.pos
      (by rw [← pow_succ]; congr 1; omega)
  have cardK : Nat.card φ.ker = p ^ 2 := by
    have e := φ.ker.card_mul_index
    rw [index_ker, range, cardZ, card] at e
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (n - 2)) (e.trans ?_)
    rw [← pow_add]; congr 1; omega
  -- `⟨x⟩` has at most `p` solutions of `g^p = 1`
  by_contra! all
  have le : φ.ker ≤ zpowers x := fun g hg => all g hg
  have cyc : IsCyclic φ.ker := by
    have : IsCyclic (φ.ker.subgroupOf (zpowers x)) := inferInstance
    exact isCyclic_of_surjective (subgroupOfEquivOfLe le) (subgroupOfEquivOfLe le).surjective
  obtain ⟨g, hg⟩ := cyc.exists_generator
  have ord : orderOf g = p ^ 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, cardK]
  have d : p ^ 2 ∣ p := by
    rw [← ord]
    exact orderOf_dvd_of_pow_eq_one (Subtype.ext g.2)
  have := Nat.le_of_dvd hp.out.pos d
  nlinarith [hp.out.two_le]

/-- grp.pgroups.cyclic-maximal-subgroup.proof-kernel-of-the-p-th-power-map. For odd `p` a non-abelian
group of order `p^n` with a cyclic subgroup of index `p` has `n ≥ 3` and is the modular group, which
is the group with data `(1 + p^(n-2), 0)`. -/
theorem kernel_of_the_pth_power_map (odd : p ≠ 2) (card : Nat.card G = p ^ n)
    (nab : ¬ ∀ a b : G, a * b = b * a) (cyc : ∃ A : Subgroup G, IsCyclic A ∧ A.index = p) :
    ∃ hn : 3 ≤ n, Nonempty (G ≃* Modular p n hn) ∧
      ∃ x y : G, IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0 := by
  have hn := three_le card nab
  obtain ⟨A, cyc, idx⟩ := cyc
  obtain ⟨x, y₀, r, s, h⟩ := exists_pair (by omega) card cyc idx
  obtain ⟨y₁, h1, out⟩ := exists_outside_pow_eq_one odd hn card nab h
  -- `(x, y₁)` has data `(r', 0)`; a power of `y₁` acts by `1 + p^(n-2)`
  obtain ⟨r', s', h'⟩ := exists_data (by omega) card h.order out
  have h' : IsPair p n x y₁ r' 0 := ⟨h'.order, out, h'.act, by rw [h1, zpow_zero]⟩
  obtain ⟨j, hj⟩ := odd_normalise odd hn card nab h'
  rw [mul_zero] at hj
  exact ⟨hn, iso_of_data (by omega) card (card_model (by omega) _) hj (isPair_model _), _, _, hj⟩

end ProofB

end Arche.Lessons.PGroups.CyclicMaximalSubgroup
