import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TwentyAndTwentyEight

open scoped Pointwise

/-! Certificates for the drills of
`library/drills/dev.grp.classification.order-4p.twenty-and-twenty-eight.yaml`. Residues are elements
of `ZMod n`, and `Multiplicative (ZMod n)` is the cyclic group with `n` elements for `n > 0`. `DihedralGroup n`
is the group of the `2n` symmetries of a regular polygon with `n` corners for `n ≥ 3`.
`QuaternionGroup p` is the dicyclic group with `4p` elements for `p > 0`. -/

/-! ### Recognising a group by its actions -/

/-- `G` is put together from a group `A` and one element `s` of order `k`: `f` embeds `A` in `G`,
conjugation by `s` is the map `α` on `A`, only `e` is both in `A` and a power of `s`, and every
element of `G` is a product `a sⁱ` with `a` in `A`. -/
structure Split {A G : Type*} [Group A] [Group G] (α : A → A) (k : ℕ) (f : A →* G) (s : G) :
    Prop where
  conj : ∀ a, s * f a * s⁻¹ = f (α a)
  inj : Function.Injective f
  ord : orderOf s = k
  disj : ∀ a, f a ∈ Subgroup.zpowers s → a = 1
  surj : ∀ g : G, ∃ a, ∃ i : ℕ, g = f a * s ^ i

section Split

variable {A G G' : Type*} [Group A] [Group G] [Group G'] {α : A → A} {k : ℕ}
  {f : A →* G} {s : G} {f' : A →* G'} {s' : G'}

/-- `sⁱ a = αⁱ(a) sⁱ`. -/
theorem move (h : ∀ a, s * f a * s⁻¹ = f (α a)) (i : ℕ) (a : A) :
    s ^ i * f a = f (α^[i] a) * s ^ i := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    have e : s * f a = f (α a) * s := by rw [← h]; group
    rw [pow_succ, mul_assoc, e, ← mul_assoc, ih, Function.iterate_succ_apply, mul_assoc]

/-- The product of `a sⁱ` and `b sʲ` is `a αⁱ(b) sⁱ⁺ʲ`. -/
theorem move_mul (h : ∀ a, s * f a * s⁻¹ = f (α a)) (a b : A) (i j : ℕ) :
    f a * s ^ i * (f b * s ^ j) = f (a * α^[i] b) * s ^ (i + j) := by
  rw [mul_assoc, ← mul_assoc (s ^ i), move h, map_mul, pow_add]
  simp only [mul_assoc]

/-- `a sⁱ = b sʲ` only if `a = b` and `i = j` modulo the order of `s`. -/
theorem form_eq (ho : orderOf s = k)
    (hd : ∀ a, f a ∈ Subgroup.zpowers s → a = 1) (a b : A) (i j : ℕ) :
    f a * s ^ i = f b * s ^ j ↔ a = b ∧ i ≡ j [MOD k] := by
  subst ho
  constructor
  · intro e
    have e1 : f (b⁻¹ * a) = s ^ j * (s ^ i)⁻¹ := by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, e, inv_mul_cancel_left]
    have e2 := hd _ (e1 ▸ mul_mem (pow_mem (Subgroup.mem_zpowers s) j)
      (inv_mem (pow_mem (Subgroup.mem_zpowers s) i)))
    have e3 : a = b := (inv_mul_eq_one.1 e2).symm
    subst e3
    exact ⟨rfl, pow_eq_pow_iff_modEq.1 (mul_left_cancel e)⟩
  · rintro ⟨rfl, e⟩
    rw [pow_eq_pow_iff_modEq.2 e]

/-- Two groups that are put together from the same `A`, `α` and `k` are isomorphic. -/
theorem Split.iso (h : Split α k f s) (h' : Split α k f' s') : Nonempty (G ≃* G') := by
  choose a i e using h.surj
  have rule (x : A) (n : ℕ) : f' (a (f x * s ^ n)) * s' ^ i (f x * s ^ n) = f' x * s' ^ n :=
    (form_eq h'.ord h'.disj _ _ _ _).2
      ((form_eq h.ord h.disj _ _ _ _).1 (e (f x * s ^ n)).symm)
  let F : G →* G' := MonoidHom.mk' (fun g => f' (a g) * s' ^ i g) fun g g' => by
    have := rule (a g * α^[i g] (a g')) (i g + i g')
    rw [← move_mul h.conj, ← e g, ← e g'] at this
    rw [this, move_mul h'.conj]
  refine ⟨MulEquiv.ofBijective F ⟨fun g g' hg => ?_, fun y => ?_⟩⟩
  · rw [e g, e g']
    exact (form_eq h.ord h.disj _ _ _ _).2 ((form_eq h'.ord h'.disj _ _ _ _).1 hg)
  · obtain ⟨x, n, rfl⟩ := h'.surj y
    exact ⟨f x * s ^ n, rule x n⟩

/-- Every element is a product `a sⁱ` if the embedded `A` and the powers of `s` share only the
identity and a finite `G` has `|A| k` elements. -/
theorem surj_of_card [Finite G] (hi : Function.Injective f) (ho : orderOf s = k)
    (hd : ∀ a, f a ∈ Subgroup.zpowers s → a = 1) (hc : Nat.card G = Nat.card A * k) (g : G) :
    ∃ a, ∃ i : ℕ, g = f a * s ^ i := by
  have : Finite A := Finite.of_injective f hi
  let F : A × Fin k → G := fun p => f p.1 * s ^ (p.2 : ℕ)
  have hF : Function.Injective F := fun p q e => by
    obtain ⟨e1, e2⟩ := (form_eq ho hd _ _ _ _).1 e
    exact Prod.ext e1 (Fin.ext (Nat.ModEq.eq_of_lt_of_lt e2 p.2.2 q.2.2))
  have := (Nat.bijective_iff_injective_and_card F).2 ⟨hF, by simp [Nat.card_prod, hc]⟩
  obtain ⟨p, hp⟩ := this.2 g
  exact ⟨p.1, p.2, hp.symm⟩

/-- Every element is a product `a sⁱ` if `A` and `s` generate the group, `s` has finite order and
conjugation by `s` maps the embedded `A` to itself. -/
theorem surj_of_closure (ho : 0 < orderOf s) (hc : ∀ a, s * f a * s⁻¹ = f (α a))
    (hg : Subgroup.closure (Set.range f ∪ {s}) = ⊤) (g : G) :
    ∃ a, ∃ i : ℕ, g = f a * s ^ i := by
  let S : Submonoid G :=
    { carrier := {g | ∃ a, ∃ i : ℕ, g = f a * s ^ i}
      one_mem' := ⟨1, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, i, rfl⟩ ⟨b, j, rfl⟩
        exact ⟨_, _, move_mul hc a b i j⟩ }
  have h1 : Submonoid.closure ((Set.range f ∪ {s}) ∪ (Set.range f ∪ {s})⁻¹) ≤ S := by
    rw [Submonoid.closure_le]
    rintro x ((⟨a, rfl⟩ | rfl) | h)
    · exact ⟨a, 0, by simp⟩
    · exact ⟨1, 1, by simp⟩
    · rcases h with ⟨a, ha⟩ | h
      · exact ⟨a⁻¹, 0, by simp [ha]⟩
      · refine ⟨1, orderOf s - 1, ?_⟩
        rw [map_one, one_mul, ← inv_inv x, show x⁻¹ = s from h, inv_eq_iff_mul_eq_one,
          mul_pow_sub_one ho.ne', pow_orderOf_eq_one]
  have h2 : g ∈ Subgroup.closure (Set.range f ∪ {s}) := hg ▸ Subgroup.mem_top g
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h2
  exact h1 h2

/-- The number of elements of a group that is put together in this way. -/
theorem Split.card (h : Split α k f s) (hk : 0 < k) : Nat.card G = Nat.card A * k := by
  let F : A × Fin k → G := fun p => f p.1 * s ^ (p.2 : ℕ)
  have hF : Function.Bijective F := ⟨fun p q e => by
    obtain ⟨e1, e2⟩ := (form_eq h.ord h.disj _ _ _ _).1 e
    exact Prod.ext e1 (Fin.ext (Nat.ModEq.eq_of_lt_of_lt e2 p.2.2 q.2.2)), fun g => by
    obtain ⟨a, i, rfl⟩ := h.surj g
    exact ⟨(a, ⟨i % k, Nat.mod_lt _ hk⟩),
      (form_eq h.ord h.disj _ _ _ _).2 ⟨rfl, Nat.mod_modEq _ _⟩⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_fin]

/-- If the number of elements of `A` and the order of `s` have no common divisor except `1`, then
only `e` is both in `A` and a power of `s`. -/
theorem disj_of_coprime (hi : Function.Injective f) (hc : (Nat.card A).Coprime (orderOf s)) (a : A)
    (ha : f a ∈ Subgroup.zpowers s) : a = 1 := by
  rw [← orderOf_eq_one_iff]
  refine Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_natCard a) ?_
  rw [← orderOf_injective f hi]
  exact orderOf_dvd_of_mem_zpowers ha

/-- If `s² = e` and `s` is not in `A`, then only `e` is both in `A` and a power of `s`. -/
theorem disj_of_two (hi : Function.Injective f) (hs : s ^ 2 = 1) (hn : ∀ a, f a ≠ s) (a : A)
    (ha : f a ∈ Subgroup.zpowers s) : a = 1 := by
  obtain ⟨n, hn'⟩ := ha
  have hs' : s ^ (2 : ℤ) = 1 := by exact_mod_cast hs
  simp only at hn'
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [zpow_mul, hs', one_zpow] at hn'
    exact hi (by rw [← hn', map_one])
  · rw [zpow_add, zpow_mul, hs', one_zpow, one_mul, zpow_one] at hn'
    exact absurd hn'.symm (hn a)

end Split

/-! ### The powers of one element -/

section Powers

variable {G : Type*} [Group G] {m : ℕ} [NeZero m]

/-- The homomorphism from the residues modulo `m` that sends `i` to `rⁱ`, for `r` with `rᵐ = e`. -/
def powers (r : G) (h : r ^ m = 1) : Multiplicative (ZMod m) →* G :=
  MonoidHom.mk' (fun x => r ^ x.toAdd.val) fun x y => by
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_mod_natCard_aux h]
where
  pow_mod_natCard_aux {r : G} (h : r ^ m = 1) (n : ℕ) : r ^ n = r ^ (n % m) := by
    conv_lhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, h, one_pow, mul_one]

theorem powers_apply (r : G) (h : r ^ m = 1) (x : Multiplicative (ZMod m)) :
    powers r h x = r ^ x.toAdd.val := rfl

theorem powers_inj {r : G} (h : orderOf r = m) :
    Function.Injective (powers r (h ▸ pow_orderOf_eq_one r)) := fun x y e => by
  have := pow_eq_pow_iff_modEq.1 e
  rw [h] at this
  exact Multiplicative.toAdd.injective (ZMod.val_injective m
    (Nat.ModEq.eq_of_lt_of_lt this (ZMod.val_lt _) (ZMod.val_lt _)))

theorem powers_conj {r s : G} {t : ℕ} (h : r ^ m = 1) (hc : s * r * s⁻¹ = r ^ t)
    (x : Multiplicative (ZMod m)) : s * powers r h x * s⁻¹ = powers r h (x ^ t) := by
  rw [map_pow, powers_apply, ← conj_pow, hc, ← pow_mul, ← pow_mul, mul_comm]

theorem mem_powers {r : G} (h : r ^ m = 1) (i : ℕ) : ∃ x, powers r h x = r ^ i :=
  ⟨Multiplicative.ofAdd (i : ZMod m), by
    rw [powers_apply, toAdd_ofAdd, ZMod.val_natCast, ← powers.pow_mod_natCard_aux h]⟩

end Powers

/-! ### Groups with `4p` elements -/

section FourP

variable {G : Type*} [Group G] {p : ℕ}

/-- A group with `4p` elements, where `p ≥ 5` is a prime, has an element `a` of order `p` whose
powers form a normal subgroup. -/
theorem exists_normal_generator (hp : p.Prime) (h5 : 5 ≤ p) (hG : Nat.card G = 4 * p) :
    ∃ a : G, orderOf a = p ∧ ∀ g : G, ∃ t : ℕ, g * a * g⁻¹ = a ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; omega)
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hc : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (by norm_num) hp.ne_zero]
    have : (4 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_lt (by omega)
    simp [this, hp.factorization_self]
  have hi : (P : Subgroup G).index = 4 := by
    have := (P : Subgroup G).card_mul_index
    rw [hG, show Nat.card (P : Subgroup G) = p from hc, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have h1 : Nat.card (Sylow p G) ∣ 4 := hi ▸ P.card_dvd_index
  have h2 := card_sylow_modEq_one p G
  have h3 : Nat.card (Sylow p G) = 1 := by
    have := Nat.le_of_dvd (by norm_num) h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h3).1
  have hn : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hc
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (P : Subgroup G))
  refine ⟨a, ?_, fun g => ?_⟩
  · rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers ha]
    exact hc
  · have := ha ⟨g * a * g⁻¹, hn.conj_mem a a.2 g⟩
    rw [← mem_powers_iff_mem_zpowers] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by simpa using congrArg Subtype.val ht.symm⟩

/-- If `g a g⁻¹ = aᵗ` for `a` of order `p` and `gⁿ` commutes with `a`, then `tⁿ = 1` modulo `p`. -/
theorem twist_pow {a g : G} {t n : ℕ} (ha : orderOf a = p) (h : g * a * g⁻¹ = a ^ t)
    (hn : g ^ n * a = a * g ^ n) : (t : ZMod p) ^ n = 1 := by
  have e : g ^ n * a * (g ^ n)⁻¹ = a ^ t ^ n := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g, show g * g ^ n * a * (g * g ^ n)⁻¹ = g * (g ^ n * a * (g ^ n)⁻¹) * g⁻¹ by
        group, ih, ← conj_pow, h, ← pow_mul, ← pow_succ']
  rw [hn, mul_inv_cancel_right] at e
  nth_rw 1 [← pow_one a] at e
  have := pow_eq_pow_iff_modEq.1 e
  rw [ha, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this.symm

/-- Let `p` be a prime that leaves the remainder `3` on division by `4`, let a group have `4p`
elements and let `a` have order `p`. If `g` conjugates `a` to a power of `a`, then `g` commutes with `a` or inverts `a`. -/
theorem commute_or_invert (hp : p.Prime) (h3 : p % 4 = 3) (hG : Nat.card G = 4 * p) {a g : G}
    {t : ℕ} (ha : orderOf a = p) (h : g * a * g⁻¹ = a ^ t) :
    g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (t : ZMod p) ^ (4 * p) = 1 := twist_pow ha h (by rw [← hG]; simp)
  rw [mul_comm, pow_mul, ZMod.pow_card] at h1
  have h0 : (t : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have h2 : orderOf (t : ZMod p) ∣ 2 := by
    have : Nat.gcd 4 (p - 1) = 2 := by
      obtain ⟨q, hq⟩ : ∃ q, p - 1 = 2 * (2 * q + 1) := ⟨p / 4, by omega⟩
      rw [hq, show 4 = 2 * 2 from rfl, Nat.gcd_mul_left]
      simp
    exact this ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0))
  have h4 : (t : ZMod p) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 h2
  rw [h]
  rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h4) with h5 | h5
  · left
    have : t ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h5)
    exact (pow_eq_pow_iff_modEq.2 (ha ▸ this)).trans (pow_one a)
  · right
    have : t + 1 ≡ 0 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simp [h5])
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact (pow_eq_pow_iff_modEq.2 (ha ▸ this)).trans (pow_zero a)

theorem generator_sq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide

theorem generator_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide

/-- The data of `Cₙ × C₂` for `n > 0`, used for `n = 2p`: the first factor, and the generator of the
second. -/
theorem split_prod (n : ℕ) [NeZero n] :
    Split (fun x : Multiplicative (ZMod n) => x) 2
      (MonoidHom.inl (Multiplicative (ZMod n)) (Multiplicative (ZMod 2)))
      (1, Multiplicative.ofAdd 1) := by
  have hi : Function.Injective
      (MonoidHom.inl (Multiplicative (ZMod n)) (Multiplicative (ZMod 2))) :=
    fun x y h => congrArg Prod.fst h
  have ho : orderOf ((1, Multiplicative.ofAdd 1) :
      Multiplicative (ZMod n) × Multiplicative (ZMod 2)) = 2 :=
    orderOf_eq_prime (Prod.ext (one_pow 2) generator_sq)
      fun h => generator_ne (congrArg Prod.snd h)
  have hd := disj_of_two hi (ho ▸ pow_orderOf_eq_one _)
    fun a h => generator_ne (congrArg Prod.snd h).symm
  exact ⟨fun a => by simp, hi, ho, hd, surj_of_card hi ho hd (by simp)⟩

/-- The rotations in the dihedral group, for `n ≥ 3` those of a regular polygon. -/
def rotations (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n :=
  MonoidHom.mk' (fun x => .r x.toAdd) fun x y => by simp

theorem rotations_apply (n : ℕ) (x : Multiplicative (ZMod n)) :
    rotations n x = .r x.toAdd := rfl

/-- The data of the dihedral group: the rotations and one reflection. -/
theorem split_dihedral (n : ℕ) [NeZero n] :
    Split (fun x : Multiplicative (ZMod n) => x⁻¹) 2 (rotations n) (.sr 0) := by
  have hi : Function.Injective (rotations n) := fun x y h =>
    Multiplicative.toAdd.injective (DihedralGroup.r.inj h)
  have ho := DihedralGroup.orderOf_sr (n := n) 0
  have hd := disj_of_two hi (ho ▸ pow_orderOf_eq_one _) fun a h => by
    rw [rotations_apply] at h
    cases h
  exact ⟨fun a => by simp [rotations_apply], hi, ho, hd,
    surj_of_card hi ho hd (by rw [DihedralGroup.nat_card]; simp [mul_comm])⟩

/-- The data of the dicyclic group with `4p` elements, where `p` is odd: the subgroup with `p`
elements, and an element of order `4` that inverts it. -/
theorem split_dicyclic (p : ℕ) [NeZero p] (h2 : p % 2 = 1) :
    ∃ f : Multiplicative (ZMod p) →* QuaternionGroup p,
      Split (fun x : Multiplicative (ZMod p) => x⁻¹) 4 f (.xa 0) := by
  have hr : orderOf ((QuaternionGroup.a 1 : QuaternionGroup p) ^ 2) = p := by
    rw [orderOf_pow, QuaternionGroup.orderOf_a_one, Nat.gcd_eq_right (dvd_mul_right 2 p)]
    simp
  have hi := powers_inj hr
  have ho := QuaternionGroup.orderOf_xa (n := p) 0
  have hd := disj_of_coprime hi (s := QuaternionGroup.xa 0) (by
    rw [ho, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 (Nat.odd_iff.2 h2))))
  refine ⟨_, fun a => ?_, hi, ho, hd, surj_of_card hi ho hd ?_⟩
  · have : (QuaternionGroup.xa 0 : QuaternionGroup p) * QuaternionGroup.a 1 ^ 2 *
        (QuaternionGroup.xa 0)⁻¹ = (QuaternionGroup.a 1 ^ 2)⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
      simp [pow_two]
    rw [map_inv, powers_apply, ← conj_pow, this, inv_pow]
  · simp [Nat.card_eq_fintype_card, QuaternionGroup.card, mul_comm]

/-- Let `p ≥ 5` be a prime such that `4` does not divide `p - 1`. Every group with `4p` elements is
the cyclic group, `C₂ₚ × C₂`, the symmetries of a regular polygon with `2p` corners, or the dicyclic
group. -/
theorem four_p (hp : p.Prime) (h5 : 5 ≤ p) (h3 : p % 4 = 3) (hG : Nat.card G = 4 * p) :
    Nonempty (G ≃* Multiplicative (ZMod (4 * p))) ∨
    Nonempty (G ≃* Multiplicative (ZMod (2 * p)) × Multiplicative (ZMod 2)) ∨
    Nonempty (G ≃* DihedralGroup (2 * p)) ∨ Nonempty (G ≃* QuaternionGroup p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; omega)
  have hpo : Odd p := Nat.odd_iff.2 (by omega)
  obtain ⟨a, ha, hN⟩ := exists_normal_generator hp h5 hG
  have hc (g : G) : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹ :=
    let ⟨_, ht⟩ := hN g; commute_or_invert hp h3 hG ha ht
  by_cases h4 : ∃ b : G, orderOf b = 4
  · obtain ⟨b, hb⟩ := h4
    have hco : (orderOf a).Coprime (orderOf b) := by
      rw [ha, hb]
      exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hpo)
    rcases hc b with h | h
    · left
      have hab : Commute a b := (mul_inv_eq_iff_eq_mul.1 h).symm
      have : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (by
        rw [hab.orderOf_mul_eq_mul_orderOf_of_coprime hco, ha, hb, hG, mul_comm])
      exact ⟨mulEquivOfCyclicCardEq (by simp [hG])⟩
    · right; right; right
      have hi := powers_inj ha
      have hd := disj_of_coprime hi (s := b) (by simpa [ha] using hco)
      obtain ⟨f, hf⟩ := split_dicyclic p (Nat.odd_iff.1 hpo)
      refine Split.iso (s := b) ⟨fun x => ?_, hi, hb, hd, surj_of_card hi hb hd ?_⟩ hf
      · rw [map_inv, powers_apply, ← conj_pow, h, inv_pow]
      · simp [hG, mul_comm]
  · obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 2)
      (by rw [hG]; exact dvd_mul_right _ _)
    have hsq (x : G) (hx : x ∈ H) : x * x = 1 := by
      have h : orderOf x ∣ 2 ^ 2 := by
        rw [← hH, ← Subgroup.orderOf_mk x hx]; exact orderOf_dvd_natCard _
      obtain ⟨n, hn, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
      have : orderOf x ∣ 2 := by
        interval_cases n
        · simp [e]
        · simp [e]
        · exact absurd ⟨x, e⟩ h4
      rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 this
    have hcm (x y : G) (hx : x ∈ H) (hy : y ∈ H) : x * y = y * x := by
      have h1 := hsq _ (mul_mem hx hy)
      rw [mul_eq_one_iff_eq_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left (hsq x hx),
        inv_eq_of_mul_eq_one_left (hsq y hy)] at h1
      exact h1
    -- two different elements of order two in `H`, the first of which commutes with `a`
    obtain ⟨z, s, hz, hs, hz1, hs1, hsz, hza⟩ : ∃ z s : G, z ∈ H ∧ s ∈ H ∧ z ≠ 1 ∧ s ≠ 1 ∧
        s ≠ z ∧ z * a * z⁻¹ = a := by
      have big (S : Finset G) (hS : S.card < 4) : ∃ x ∈ H, x ∉ S := by
        by_contra! hcon
        have := Set.ncard_le_ncard (s := (H : Set G)) (t := S) hcon S.finite_toSet
        rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
        have h' : Nat.card (H : Set G) = 4 := hH
        omega
      classical
      obtain ⟨x, hx, hx1⟩ := big {1} (by simp)
      obtain ⟨y, hy, hy1⟩ := big {1, x} (Finset.card_le_two.trans_lt (by norm_num))
      simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hx1 hy1
      rcases hc x with h | h
      · exact ⟨x, y, hx, hy, hx1, hy1.1, hy1.2, h⟩
      rcases hc y with h' | h'
      · exact ⟨y, x, hy, hx, hy1.1, hx1, Ne.symm hy1.2, h'⟩
      refine ⟨x * y, x, mul_mem hx hy, hx, fun e => hy1.2 ?_, hx1, fun e => hy1.1 ?_, ?_⟩
      · exact (mul_left_cancel ((hsq x hx).trans e.symm)).symm
      · exact (mul_eq_left.1 e.symm)
      · rw [show x * y * a * (x * y)⁻¹ = x * (y * a * y⁻¹) * x⁻¹ by group, h', ← conj_inv, h,
          inv_inv]
    have haz : Commute a z := (mul_inv_eq_iff_eq_mul.1 hza).symm
    have hzo : orderOf z = 2 := orderOf_eq_prime (by rw [pow_two, hsq z hz]) hz1
    have hso : orderOf s = 2 := orderOf_eq_prime (by rw [pow_two, hsq s hs]) hs1
    have hr : orderOf (a * z) = 2 * p := by
      rw [haz.orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [ha, hzo]; exact Nat.coprime_two_right.2 hpo), ha, hzo, mul_comm]
    have hi := powers_inj hr
    have hd := disj_of_two hi (hso ▸ pow_orderOf_eq_one s) fun x e => by
      rw [powers_apply, haz.mul_pow] at e
      generalize ZMod.val _ = n at e
      have h1 : a ^ n = s * (z ^ n)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, e]
      have h2 : a ^ n ∈ H := h1 ▸ mul_mem hs (inv_mem (pow_mem hz n))
      have h3 : a ^ n = 1 := by
        rw [← orderOf_eq_one_iff]
        exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.2 hpo)
          (ha ▸ orderOf_pow_dvd n) (orderOf_dvd_of_pow_eq_one (by rw [pow_two, hsq _ h2]))
      rw [h3, one_mul] at e
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [pow_mul, pow_two, hsq z hz, one_pow] at e
        exact hs1 e.symm
      · rw [pow_succ, pow_mul, pow_two, hsq z hz, one_pow, one_mul] at e
        exact hsz e.symm
    have hsu := surj_of_card hi hso hd (by simp [hG]; ring)
    have hszc : s * z * s⁻¹ = z := by rw [hcm s z hs hz, mul_inv_cancel_right]
    rcases hc s with h | h
    · right; left
      refine Split.iso ⟨fun x => ?_, hi, hso, hd, hsu⟩ (split_prod (2 * p))
      rw [powers_apply, ← conj_pow, ← conj_mul, h, hszc]
    · right; right; left
      refine Split.iso ⟨fun x => ?_, hi, hso, hd, hsu⟩ (split_dihedral (2 * p))
      rw [map_inv, powers_apply, ← conj_pow, ← conj_mul, h, hszc, ← inv_pow, mul_inv_rev,
        inv_eq_of_mul_eq_one_left (hsq z hz), haz.inv_left.eq]

end FourP

/-! ### The groups with `28` and with `44` elements -/

section Counting

/-- The number of elements of order `n`, for a finite group. (For infinitely many it gives `0`.) -/
noncomputable def count (G : Type*) [Group G] (n : ℕ) : ℕ := Nat.card {g : G // orderOf g = n}

/-- The largest order of an element of a finite group, where it is attained. -/
noncomputable def largest (G : Type*) [Group G] : ℕ := sSup (Set.range (orderOf : G → ℕ))

/-- The group is commutative. -/
def Comm (G : Type*) [Group G] : Prop := ∀ x y : G, x * y = y * x

variable {G H : Type*} [Group G] [Group H]

theorem count_congr (e : G ≃* H) (n : ℕ) : count G n = count H n :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
    change _ ↔ orderOf (e g) = n
    rw [MulEquiv.orderOf_eq])

theorem largest_congr (e : G ≃* H) : largest G = largest H := by
  unfold largest
  rw [show (orderOf : G → ℕ) = orderOf ∘ e from funext fun g => (MulEquiv.orderOf_eq e g).symm,
    e.surjective.range_comp]

theorem comm_congr (e : G ≃* H) : Comm G ↔ Comm H :=
  ⟨fun h x y => e.symm.injective (by simpa using h (e.symm x) (e.symm y)),
    fun h x y => e.injective (by simpa using h (e x) (e y))⟩

/-- The largest order is attained in a finite group. -/
theorem largest_isGreatest [Finite G] : IsGreatest (Set.range (orderOf : G → ℕ)) (largest G) :=
  ⟨Nat.sSup_mem (Set.range_nonempty _) (Set.finite_range _).bddAbove,
    fun _ h => le_csSup (Set.finite_range _).bddAbove h⟩

/-- Counting with a list `o` of the orders. -/
theorem count_eq [Fintype G] {o : G → ℕ} (h : ∀ g, orderOf g = o g) (n : ℕ) :
    count G n = (Finset.univ.filter fun g => o g = n).card := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [h]

theorem largest_eq {o : G → ℕ} (h : ∀ g, orderOf g = o g) {n : ℕ} (h1 : ∃ g, o g = n)
    (h2 : ∀ g, o g ≤ n) : largest G = n := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := h1
    exact ⟨g, (h g).trans hg⟩
  · rintro _ ⟨g, rfl⟩
    exact (h g).trans_le (h2 g)

/-- The order of the residue `i` modulo `n`. -/
theorem order_cyclic (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) :
    orderOf x = n / n.gcd x.toAdd.val := by
  conv_lhs => rw [← ofAdd_toAdd x, orderOf_ofAdd_eq_addOrderOf, ← ZMod.natCast_zmod_val x.toAdd]
  exact ZMod.addOrderOf_coe _ (NeZero.ne n)

/-- The order of a pair of residues. -/
theorem order_pair (n m : ℕ) [NeZero n] [NeZero m]
    (x : Multiplicative (ZMod n) × Multiplicative (ZMod m)) :
    orderOf x = (n / n.gcd x.1.toAdd.val).lcm (m / m.gcd x.2.toAdd.val) := by
  rw [Prod.orderOf, order_cyclic, order_cyclic]

/-- The orders in the dihedral group, for `n > 0`. -/
def orderDihedral (n : ℕ) : DihedralGroup n → ℕ
  | .r i => n / n.gcd i.val
  | .sr _ => 2

theorem order_dihedral (n : ℕ) [NeZero n] (x : DihedralGroup n) :
    orderOf x = orderDihedral n x := by
  cases x
  · exact DihedralGroup.orderOf_r _
  · exact DihedralGroup.orderOf_sr _

/-- The orders in the dicyclic group. -/
def orderDicyclic (n : ℕ) : QuaternionGroup n → ℕ
  | .a i => 2 * n / (2 * n).gcd i.val
  | .xa _ => 4

theorem order_dicyclic (n : ℕ) [NeZero n] (x : QuaternionGroup n) :
    orderOf x = orderDicyclic n x := by
  cases x
  · exact QuaternionGroup.orderOf_a _
  · exact QuaternionGroup.orderOf_xa _

theorem dihedral_not_comm {n : ℕ} (h : 2 < n) : ¬ Comm (DihedralGroup n) := fun hc => by
  have := hc (.r 1) (.sr 0)
  simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at this
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    push_cast
    linear_combination -this
  exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)) (by omega)

theorem dicyclic_not_comm {n : ℕ} (h : 1 < n) : ¬ Comm (QuaternionGroup n) := fun hc => by
  have := hc (.a 1) (.xa 0)
  simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq] at this
  have h2 : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
    push_cast
    linear_combination -this
  exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)) (by omega)

end Counting

/-- A group with `44` elements that is not commutative is `D₂₂` or the dicyclic group. -/
theorem list44 {G : Type*} [Group G] (hG : Nat.card G = 44) : (∀ x y : G, x * y = y * x) ∨
    Nonempty (G ≃* DihedralGroup 22) ∨ Nonempty (G ≃* QuaternionGroup 11) := by
  rcases four_p (p := 11) (by norm_num) (by norm_num) (by norm_num) hG with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h | h
  · exact Or.inl ((comm_congr e).2 fun x y => mul_comm x y)
  · exact Or.inl ((comm_congr e).2 fun x y => mul_comm x y)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxRecDepth 100000 in
/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/one-involution`: a group with `44`
elements that is not commutative and has exactly one element of order `2` has `22` elements of order
`4`, `10` of order `11`, `10` of order `22` and none of order `44`. It is the dicyclic group: the
symmetries of a regular polygon with `22` corners contain `23` elements of order `2`, and the other
two of the four groups with `44` elements are commutative. Such a group exists. -/
theorem one_involution :
    (∀ (G : Type*) [Group G], Nat.card G = 44 → ¬ (∀ x y : G, x * y = y * x) →
      Nat.card {g : G // orderOf g = 2} = 1 →
      Nat.card {g : G // orderOf g = 4} = 22 ∧ Nat.card {g : G // orderOf g = 11} = 10 ∧
      Nat.card {g : G // orderOf g = 22} = 10 ∧ Nat.card {g : G // orderOf g = 44} = 0 ∧
      Nonempty (G ≃* QuaternionGroup 11)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 44 → (∀ x y : G, x * y = y * x) ∨
      Nonempty (G ≃* DihedralGroup 22) ∨ Nonempty (G ≃* QuaternionGroup 11)) ∧
    Nat.card {g : DihedralGroup 22 // orderOf g = 2} = 23 ∧
    (Nat.card (QuaternionGroup 11) = 44 ∧ ¬ (∀ x y : QuaternionGroup 11, x * y = y * x) ∧
      Nat.card {g : QuaternionGroup 11 // orderOf g = 2} = 1) := by
  have h23 : count (DihedralGroup 22) 2 = 23 := by
    rw [count_eq (order_dihedral 22)]; decide
  refine ⟨fun G _ hG hn h1 => ?_, fun G _ hG => list44 hG, h23,
    by simp [Nat.card_eq_fintype_card, QuaternionGroup.card],
    dicyclic_not_comm (by norm_num), ?_⟩
  · rcases list44 hG with h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact absurd h hn
    · have := (count_congr e 2).symm.trans h1
      rw [h23] at this
      norm_num at this
    · refine ⟨(count_congr e 4).trans ?_, (count_congr e 11).trans ?_, (count_congr e 22).trans ?_,
        (count_congr e 44).trans ?_, ⟨e⟩⟩ <;> rw [count_eq (order_dicyclic 11)] <;> decide
  · change count _ _ = _
    rw [count_eq (order_dicyclic 11)]; decide

set_option maxRecDepth 100000 in
/-- The table of the explanation of `enough-for-twenty-eight`, for `C₂₈`, `C₁₄ × C₂`, the symmetries
of a regular polygon with `14` corners and the dicyclic group: the number of elements of order `2`,
the largest order, the number of elements of order `4`, and whether the group is commutative. -/
theorem table :
    (count (Multiplicative (ZMod 28)) 2 = 1 ∧ largest (Multiplicative (ZMod 28)) = 28 ∧
      count (Multiplicative (ZMod 28)) 4 = 2 ∧ Comm (Multiplicative (ZMod 28))) ∧
    (count (Multiplicative (ZMod 14) × Multiplicative (ZMod 2)) 2 = 3 ∧
      largest (Multiplicative (ZMod 14) × Multiplicative (ZMod 2)) = 14 ∧
      count (Multiplicative (ZMod 14) × Multiplicative (ZMod 2)) 4 = 0 ∧
      Comm (Multiplicative (ZMod 14) × Multiplicative (ZMod 2))) ∧
    (count (DihedralGroup 14) 2 = 15 ∧ largest (DihedralGroup 14) = 14 ∧
      count (DihedralGroup 14) 4 = 0 ∧ ¬ Comm (DihedralGroup 14)) ∧
    (count (QuaternionGroup 7) 2 = 1 ∧ largest (QuaternionGroup 7) = 14 ∧
      count (QuaternionGroup 7) 4 = 14 ∧ ¬ Comm (QuaternionGroup 7)) := by
  refine ⟨⟨?_, ?_, ?_, fun x y => mul_comm x y⟩, ⟨?_, ?_, ?_, fun x y => mul_comm x y⟩,
    ⟨?_, ?_, ?_, dihedral_not_comm (by norm_num)⟩, ⟨?_, ?_, ?_, dicyclic_not_comm (by norm_num)⟩⟩
  · rw [count_eq (order_cyclic 28)]; decide
  · exact largest_eq (order_cyclic 28) (by decide) (by decide)
  · rw [count_eq (order_cyclic 28)]; decide
  · rw [count_eq (order_pair 14 2)]; decide
  · exact largest_eq (order_pair 14 2) (by decide) (by decide)
  · rw [count_eq (order_pair 14 2)]; decide
  · rw [count_eq (order_dihedral 14)]; decide
  · exact largest_eq (order_dihedral 14) (by decide) (by decide)
  · rw [count_eq (order_dihedral 14)]; decide
  · rw [count_eq (order_dicyclic 7)]; decide
  · exact largest_eq (order_dicyclic 7) (by decide) (by decide)
  · rw [count_eq (order_dicyclic 7)]; decide

/-- A group that is generated by `a` of order `7` and `b` of order `4` with `b a b⁻¹ = a⁻¹` is the
dicyclic group with `28` elements. -/
theorem dicyclic_of_generators {G : Type*} [Group G] {a b : G} (ha : orderOf a = 7)
    (hb : orderOf b = 4) (h : b * a * b⁻¹ = a⁻¹) (hg : Subgroup.closure {a, b} = ⊤) :
    Nonempty (G ≃* QuaternionGroup 7) := by
  have hi := powers_inj ha
  have hc (x : Multiplicative (ZMod 7)) : b * powers a (ha ▸ pow_orderOf_eq_one a) x * b⁻¹ =
      powers a (ha ▸ pow_orderOf_eq_one a) x⁻¹ := by
    rw [map_inv, powers_apply, ← conj_pow, h, inv_pow]
  have hd := disj_of_coprime hi (s := b) (by rw [hb]; simp; norm_num)
  obtain ⟨f, hf⟩ := split_dicyclic 7 (by norm_num)
  refine Split.iso (s := b) ⟨hc, hi, hb, hd, surj_of_closure (by omega) hc ?_⟩ hf
  rw [eq_top_iff, ← hg]
  refine Subgroup.closure_mono ?_
  rintro x (rfl | rfl)
  · obtain ⟨y, hy⟩ := mem_powers (ha ▸ pow_orderOf_eq_one x) 1
    exact Or.inl ⟨y, by rw [hy, pow_one]⟩
  · exact Or.inr rfl

/-- The four groups with `28` elements. -/
theorem list28 {G : Type*} [Group G] (hG : Nat.card G = 28) :
    Nonempty (G ≃* Multiplicative (ZMod 28)) ∨
    Nonempty (G ≃* Multiplicative (ZMod 14) × Multiplicative (ZMod 2)) ∨
    Nonempty (G ≃* DihedralGroup 14) ∨ Nonempty (G ≃* QuaternionGroup 7) :=
  four_p (p := 7) (by norm_num) (by norm_num) (by norm_num) hG

/-- Two facts are enough for `28` elements if any two groups with `28` elements that agree in both
are isomorphic. -/
def Enough (same : ∀ (G H : Type) [Group G] [Group H], Prop) : Prop :=
  ∀ (G H : Type) [Group G] [Group H], Nat.card G = 28 → Nat.card H = 28 → same G H →
    Nonempty (G ≃* H)

/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/enough-for-twenty-eight`: every group
with `28` elements is one of the four in the question, and a group with the generators of the last
one is the dicyclic group. The number of elements of order `2` is enough together with
commutativity, and also together with the largest order. The largest order together with
commutativity is not enough, nor together with the number of elements of order `4`. The values are
in `table`. -/
theorem enough_for_twenty_eight :
    (∀ (G : Type*) [Group G], Nat.card G = 28 → Nonempty (G ≃* Multiplicative (ZMod 28)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 14) × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* DihedralGroup 14) ∨ Nonempty (G ≃* QuaternionGroup 7)) ∧
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 7 → orderOf b = 4 → b * a * b⁻¹ = a⁻¹ →
      Subgroup.closure {a, b} = ⊤ → Nonempty (G ≃* QuaternionGroup 7)) ∧
    Enough (fun G H _ _ => count G 2 = count H 2 ∧ (Comm G ↔ Comm H)) ∧
    ¬ Enough (fun G H _ _ => largest G = largest H ∧ (Comm G ↔ Comm H)) ∧
    ¬ Enough (fun G H _ _ => largest G = largest H ∧ count G 4 = count H 4) ∧
    Enough (fun G H _ _ => largest G = largest H ∧ count G 2 = count H 2) := by
  obtain ⟨⟨a2, am, a4, ac⟩, ⟨b2, bm, b4, bc⟩, ⟨c2, cm, c4, cc⟩, ⟨d2, dm, d4, dc⟩⟩ := table
  have hD : Nat.card (DihedralGroup 14) = 28 := DihedralGroup.nat_card
  refine ⟨fun G _ hG => list28 hG, fun G _ a b ha hb h hg => dicyclic_of_generators ha hb h hg,
    ?_, ?_, ?_, ?_⟩
  · rintro G H _ _ hG hH ⟨h1, h2⟩
    rcases list28 hG with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
    rcases list28 hH with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ <;>
    first
    | exact ⟨e.trans e'.symm⟩
    | (exfalso
       rw [count_congr e, count_congr e'] at h1
       rw [comm_congr e, comm_congr e'] at h2
       simp only [a2, b2, c2, d2] at h1
       first | omega | tauto)
  · intro h
    obtain ⟨e⟩ := h (DihedralGroup 14) (QuaternionGroup 7) hD
      (by simp [Nat.card_eq_fintype_card, QuaternionGroup.card]) ⟨cm.trans dm.symm, by tauto⟩
    have := count_congr e 2
    omega
  · intro h
    obtain ⟨e⟩ := h (Multiplicative (ZMod 14) × Multiplicative (ZMod 2)) (DihedralGroup 14)
      (by simp) hD ⟨bm.trans cm.symm, b4.trans c4.symm⟩
    exact cc ((comm_congr e).1 bc)
  · rintro G H _ _ hG hH ⟨h1, h2⟩
    rcases list28 hG with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
    rcases list28 hH with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ <;>
    first
    | exact ⟨e.trans e'.symm⟩
    | (exfalso
       rw [count_congr e, count_congr e'] at h2
       rw [largest_congr e, largest_congr e'] at h1
       omega)

/-! ### The other drills on one congruence -/

/-- For a prime `p` the residues with `t⁴ = 1` are as many as the greatest common divisor of `p - 1`
and `4`. -/
theorem fourth_roots_general (p : ℕ) (hp : p.Prime) :
    Nat.card {t : ZMod p // t ^ 4 = 1} = (p - 1).gcd 4 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card,
    ← IsCyclic.card_powMonoidHom_ker (G := (ZMod p)ˣ) 4]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun u : (powMonoidHom 4 : (ZMod p)ˣ →* (ZMod p)ˣ).ker =>
      (⟨u.1, by
        have := congrArg Units.val (MonoidHom.mem_ker.1 u.2)
        simpa using this⟩ : {t : ZMod p // t ^ 4 = 1})) ⟨?_, ?_⟩)).symm
  · intro u v h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  · rintro ⟨t, ht⟩
    have h0 : t ≠ 0 := by rintro rfl; simp at ht
    exact ⟨⟨Units.mk0 t h0, by simp [Units.ext_iff, ht]⟩, rfl⟩

/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/fourth-roots`: modulo `11`, `17`, `19`
and `29` the equation `t⁴ = 1` has `2`, `4`, `2` and `4` solutions. The residues other than `0`
modulo a prime form a cyclic group with `ℓ - 1` elements. For an odd prime there are four solutions
if `4` divides `ℓ - 1`, and otherwise only `1` and `-1`. Modulo `17` the solutions are
`1, 4, 13, 16`, and modulo `29` they are `1, 12, 17, 28`. -/
theorem fourth_roots :
    (Nat.card {t : ZMod 11 // t ^ 4 = 1} = 2 ∧ Nat.card {t : ZMod 17 // t ^ 4 = 1} = 4 ∧
      Nat.card {t : ZMod 19 // t ^ 4 = 1} = 2 ∧ Nat.card {t : ZMod 29 // t ^ 4 = 1} = 4) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (4 ∣ p - 1 → Nat.card {t : ZMod p // t ^ 4 = 1} = 4) ∧
      (¬ 4 ∣ p - 1 → ∀ t : ZMod p, t ^ 4 = 1 ↔ t = 1 ∨ t = -1)) ∧
    (∀ t : ZMod 17, t ^ 4 = 1 ↔ t = 1 ∨ t = 4 ∨ t = 13 ∨ t = 16) ∧
    (∀ t : ZMod 29, t ^ 4 = 1 ↔ t = 1 ∨ t = 12 ∨ t = 17 ∨ t = 28) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun p _ => ⟨inferInstance, ?_⟩, fun p hp h2 => ⟨fun h => ?_,
    fun h t => ⟨fun ht => ?_, ?_⟩⟩, by decide, by decide⟩
  · rw [fourth_roots_general 11 (by norm_num)]; rfl
  · rw [fourth_roots_general 17 (by norm_num)]; rfl
  · rw [fourth_roots_general 19 (by norm_num)]; rfl
  · rw [fourth_roots_general 29 (by norm_num)]; rfl
  · rw [Nat.card_eq_fintype_card, ZMod.card_units]
  · rw [fourth_roots_general p hp, Nat.gcd_eq_right h]
  · have : Fact p.Prime := ⟨hp⟩
    have h0 : t ≠ 0 := by rintro rfl; simp at ht
    have h1 := orderOf_dvd_of_pow_eq_one ht
    have h3 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
    have h4 : orderOf t ∣ 2 := by
      obtain ⟨n, hn, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 h1
      interval_cases n
      · simp [e]
      · simp [e]
      · rw [e] at h3; exact absurd h3 h
    have h5 := orderOf_dvd_iff_pow_eq_one.1 h4
    exact mul_self_eq_one_iff.1 ((pow_two t).symm.trans h5)
  · rintro (rfl | rfl)
    · exact one_pow 4
    · exact Even.neg_one_pow (by decide)

section SixtyEight

/-- `G` has `68` elements, `a` has order `17`, `b` has order `4`, and `b a b⁻¹ = aᵗ`. -/
structure Kind {G : Type*} [Group G] (a b : G) (t : ℕ) : Prop where
  card : Nat.card G = 68
  ordA : orderOf a = 17
  ordB : orderOf b = 4
  conj : b * a * b⁻¹ = a ^ t

variable {G H : Type*} [Group G] [Group H] {a b : G} {c d : H} {t u : ℕ}

theorem Kind.split (h : Kind a b t) :
    Split (fun x : Multiplicative (ZMod 17) => x ^ t) 4
      (powers a (h.ordA ▸ pow_orderOf_eq_one a)) b := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card]; norm_num)
  have hi := powers_inj h.ordA
  have hd := disj_of_coprime hi (s := b) (by rw [h.ordB]; simp; norm_num)
  exact ⟨powers_conj _ h.conj, hi, h.ordB, hd, surj_of_card hi h.ordB hd (by simp [h.card])⟩

/-- The same exponent gives isomorphic groups. -/
theorem Kind.iso (h : Kind a b t) (h' : Kind c d t) : Nonempty (G ≃* H) := h.split.iso h'.split

/-- The exponent is a solution of `t⁴ = 1`. -/
theorem Kind.pow_four (h : Kind a b t) : (t : ZMod 17) ^ 4 = 1 :=
  twist_pow h.ordA h.conj (by rw [← h.ordB, pow_orderOf_eq_one]; simp)

/-- Only the residue of the exponent matters. -/
theorem Kind.congr (h : Kind a b t) (e : (t : ZMod 17) = u) : Kind a b u :=
  ⟨h.card, h.ordA, h.ordB, h.conj.trans (pow_eq_pow_iff_modEq.2
    (h.ordA.symm ▸ (ZMod.natCast_eq_natCast_iff _ _ _).1 e))⟩

/-- Another generator of the subgroup with four elements: `b⁻¹ a b` is `a` to the power `t³`. -/
theorem Kind.inv (h : Kind a b t) : Kind a b⁻¹ (t ^ 3) := by
  refine ⟨h.card, h.ordA, by rw [orderOf_inv, h.ordB], ?_⟩
  have e : b⁻¹ = b ^ 3 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq h.ordB)
  rw [e, mul_inv_eq_iff_eq_mul]
  have := move (powers_conj (m := 17) (h.ordA ▸ pow_orderOf_eq_one a) h.conj) 3
    (Multiplicative.ofAdd 1)
  have h1 : powers a (h.ordA ▸ pow_orderOf_eq_one a) (Multiplicative.ofAdd (1 : ZMod 17)) = a := by
    rw [powers_apply]; exact pow_one a
  have h2 (x : Multiplicative (ZMod 17)) : (fun x => x ^ t)^[3] x = x ^ t ^ 3 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, ← pow_mul]
    congr 1; ring
  rwa [h2, map_pow, h1] at this

/-- With the exponent `4` only the powers of `a` commute with `a`. -/
theorem Kind.of_commute (h : Kind a b 4) (g : G) (hg : g * a = a * g) :
    ∃ x, g = powers a (h.ordA ▸ pow_orderOf_eq_one a) x := by
  obtain ⟨x, i, rfl⟩ := h.split.surj g
  set f := powers a (h.ordA ▸ pow_orderOf_eq_one a) with hf
  have h1 : f (Multiplicative.ofAdd (1 : ZMod 17)) = a := by
    rw [hf, powers_apply]; exact pow_one a
  have r1 := move_mul h.split.conj x (Multiplicative.ofAdd 1) i 0
  have r2 := move_mul h.split.conj (Multiplicative.ofAdd 1) x 0 i
  rw [← hf, h1, pow_zero, mul_one] at r1 r2
  rw [hg] at r1
  have s1 := ((form_eq h.ordB h.split.disj _ _ _ _).1 (r2.symm.trans r1)).1
  have it (i : ℕ) (y : Multiplicative (ZMod 17)) :
      (fun x => x ^ 4)^[i] y = y ^ 4 ^ i := by
    induction i generalizing y with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply, ih, ← pow_mul, pow_succ']
  have s2 : i % 4 = 0 := by
    rw [it, it, pow_zero, pow_one, mul_comm] at s1
    have s1 := mul_left_cancel s1
    have s3 : (1 : ZMod 17) = 4 ^ i := by
      have := congrArg Multiplicative.toAdd s1
      simpa using this
    rw [← Nat.mod_add_div i 4, pow_add, pow_mul, show (4 : ZMod 17) ^ 4 = 1 by decide, one_pow,
      mul_one] at s3
    have := Nat.mod_lt i (show 0 < 4 by norm_num)
    generalize i % 4 = n at s3 this
    interval_cases n
    · rfl
    all_goals exact absurd s3 (by decide)
  have hb : b ^ i = 1 := orderOf_dvd_iff_pow_eq_one.1 (h.ordB ▸ Nat.dvd_of_mod_eq_zero s2)
  exact ⟨x, by rw [hb, mul_one]⟩

/-- With the exponent `4` only `e` commutes with every element. -/
theorem Kind.center (h : Kind a b 4) (g : G) (hg : ∀ x, g * x = x * g) : g = 1 := by
  obtain ⟨x, rfl⟩ := h.of_commute g (hg a)
  have s4 := h.split.conj x
  rw [← hg b, mul_inv_cancel_right] at s4
  have s5 := h.split.inj s4
  have key : ∀ x : Multiplicative (ZMod 17), x = x ^ 4 → x = 1 := by decide
  rw [key x s5, map_one]

/-- With the exponents `1` and `16` the element `b²` commutes with every element. -/
theorem Kind.sq_central (h : Kind a b t) (ht : (t : ZMod 17) ^ 2 = 1) (g : G) :
    b ^ 2 * g = g * b ^ 2 := by
  obtain ⟨x, i, rfl⟩ := h.split.surj g
  have e := move h.split.conj 2 x
  have : (fun x : Multiplicative (ZMod 17) => x ^ t)^[2] x = x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, ← pow_mul]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_pow, nsmul_eq_mul, Nat.cast_mul, ← pow_two, ht, one_mul]
  rw [this] at e
  rw [← mul_assoc, e, mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_comm]

/-- Multiplication by `t` modulo `17`, done `i` times, for `t⁴ = 1`. -/
def twist (t : (ZMod 17)ˣ) (h : t ^ 4 = 1) :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 17)) :=
  (MulAutMultiplicative (ZMod 17)).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut (ZMod 17)ˣ (ZMod 17)).comp (powers t h))

/-- For every solution of `t⁴ = 1` modulo `17` there is a group of this kind. -/
theorem kind_exists (t : ℕ) (h : (t : ZMod 17) ^ 4 = 1) :
    ∃ (G : Type) (_ : Group G) (a b : G), Kind a b t := by
  let u : (ZMod 17)ˣ := ⟨t, t ^ 3, by rw [← pow_succ', h], by rw [← pow_succ, h]⟩
  have hu : u ^ 4 = 1 := Units.ext h
  refine ⟨Multiplicative (ZMod 17) ⋊[twist u hu] Multiplicative (ZMod 4), inferInstance,
    .inl (Multiplicative.ofAdd 1), .inr (Multiplicative.ofAdd 1), ?_, ?_, ?_, ?_⟩
  · rw [SemidirectProduct.card]; simp
  · rw [orderOf_injective _ SemidirectProduct.inl_injective, order_cyclic]; decide
  · rw [orderOf_injective _ SemidirectProduct.inr_injective, order_cyclic]; decide
  · rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_pow]
    congr 1
    refine Multiplicative.toAdd.injective ?_
    change ((u ^ 1 : (ZMod 17)ˣ) : ZMod 17) * 1 = _
    simp [u]

end SixtyEight

/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/the-same-group-again`: let a first
group be of the kind in the question with the exponent `4`, and a second one with the exponent `t`.
They are isomorphic exactly if `t` is `4` or `13` modulo `17`. The exponent `2` is not possible, and
`1`, `13` and `16` are. In the first group `b⁻¹ a b = a¹³`. For `t = 1` the second group is commutative
and the first is not; for `t = 16` the square of `b` commutes with `a`, and in the first group no
element of order `4` has such a square. -/
theorem the_same_group_again :
    (∀ (G H : Type*) [Group G] [Group H] (a b : G) (c d : H) (t : ℕ), Kind a b 4 → Kind c d t →
      (Nonempty (G ≃* H) ↔ t % 17 = 4 ∨ t % 17 = 13)) ∧
    (∀ (G : Type*) [Group G] (a b : G), ¬ Kind a b 2) ∧
    (∀ t ∈ ({1, 4, 13, 16} : Set ℕ), ∃ (G : Type) (_ : Group G) (a b : G), Kind a b t) ∧
    (∀ (G : Type*) [Group G] (a b : G), Kind a b 4 →
      orderOf b⁻¹ = 4 ∧ b⁻¹ * a * b = a ^ 13 ∧ (¬ ∀ x y : G, x * y = y * x) ∧
      ∀ g : G, orderOf g = 4 → g ^ 2 * a ≠ a * g ^ 2) ∧
    (∀ (G : Type*) [Group G] (a b : G), Kind a b 1 → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G] (a b : G), Kind a b 16 → b ^ 2 * a = a * b ^ 2) := by
  have ne {G : Type _} [Group G] {a b : G} {t : ℕ} (h : Kind a b t) : b ^ 2 ≠ 1 := fun e => by
    have := orderOf_dvd_of_pow_eq_one e
    rw [h.ordB] at this
    norm_num at this
  refine ⟨fun G H _ _ a b c d t h h' => ⟨fun ⟨e⟩ => ?_, ?_⟩, fun G _ a b h => ?_, fun t ht => ?_,
    fun G _ a b h => ⟨by rw [orderOf_inv, h.ordB], ?_, fun hc => ?_, fun g hg hc => ?_⟩,
    fun G _ a b h x y => ?_, fun G _ a b h => h.sq_central (by decide) a⟩
  · have key : ∀ t : ZMod 17, t ^ 4 = 1 → t ^ 2 ≠ 1 → t = 4 ∨ t = 13 := by decide
    have h2 : (t : ZMod 17) ^ 2 ≠ 1 := fun h2 => by
      have hc := h'.sq_central h2
      have : e.symm (d ^ 2) = 1 := h.center _ fun x => e.injective (by simpa using hc (e x))
      have h3 : d ^ 2 = 1 := (MulEquiv.map_eq_one_iff e.symm).1 this
      have := orderOf_dvd_of_pow_eq_one h3
      rw [h'.ordB] at this
      norm_num at this
    rcases key _ h'.pow_four h2 with h3 | h3
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ 4 17).1 h3)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff _ 13 17).1 h3)
  · rintro (e | e)
    · exact h.iso (h'.congr ((ZMod.natCast_eq_natCast_iff _ 4 17).2 e))
    · exact h.iso (h'.inv.congr (u := 4) (by
        rw [Nat.cast_pow, (ZMod.natCast_eq_natCast_iff _ 13 17).2 e]; decide))
  · exact absurd h.pow_four (by decide)
  · refine kind_exists t ?_
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  · have := (h.inv.congr (u := 13) (by decide)).conj
    rwa [inv_inv] at this
  · exact ne h (h.center _ fun x => hc _ _)
  · obtain ⟨x, hx⟩ := h.of_commute _ hc
    have h1 : orderOf (g ^ 2) = 2 := by
      rw [orderOf_pow' _ (by norm_num), hg]; rfl
    have h2 : orderOf (g ^ 2) ∣ 17 := by
      rw [hx, orderOf_injective _ h.split.inj]
      simpa using orderOf_dvd_natCard x
    rw [h1] at h2
    norm_num at h2
  · have hab : Commute a b := (mul_inv_eq_iff_eq_mul.1 (h.conj.trans (pow_one a))).symm
    obtain ⟨x, i, rfl⟩ := h.split.surj x
    obtain ⟨y, j, rfl⟩ := h.split.surj y
    simp only [powers_apply]
    exact (((Commute.refl a).pow_pow _ _).mul_right (hab.pow_pow _ _)).mul_left
      ((hab.symm.pow_pow _ _).mul_right ((Commute.refl b).pow_pow _ _))

/-! ### What is left alone, and what is inverted -/

/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/parts-of-fifteen`: modulo `15` the map
`x ↦ 4x` leaves `3` residues alone and sends `5` to their negative, and for `x ↦ 11x` the numbers
are `5` and `3`. Both maps are automorphisms, and each done twice changes nothing. The four sets are
the multiples of `5`, of `3`, of `3` and of `5`. -/
theorem parts_of_fifteen :
    (Nat.card {x : ZMod 15 // 4 * x = x} = 3 ∧ Nat.card {x : ZMod 15 // 4 * x = -x} = 5 ∧
      Nat.card {x : ZMod 15 // 11 * x = x} = 5 ∧ Nat.card {x : ZMod 15 // 11 * x = -x} = 3) ∧
    ((∃ e : ZMod 15 ≃+ ZMod 15, ∀ x, e x = 4 * x) ∧ (∃ e : ZMod 15 ≃+ ZMod 15, ∀ x, e x = 11 * x) ∧
      ∀ x : ZMod 15, 4 * (4 * x) = x ∧ 11 * (11 * x) = x) ∧
    ∀ x : ZMod 15, (4 * x = x ↔ 3 * x = 0) ∧ (3 * x = 0 ↔ ∃ y, x = 5 * y) ∧
      (4 * x = -x ↔ 5 * x = 0) ∧ (5 * x = 0 ↔ ∃ y, x = 3 * y) ∧
      (11 * x = x ↔ 10 * x = 0) ∧ (10 * x = 0 ↔ ∃ y, x = 3 * y) ∧
      (11 * x = -x ↔ 12 * x = 0) ∧ (12 * x = 0 ↔ ∃ y, x = 5 * y) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨⟨⟨fun x => 4 * x, fun x => 4 * x, by decide, by decide⟩,
    fun x y => mul_add 4 x y⟩, fun _ => rfl⟩, ⟨⟨⟨fun x => 11 * x, fun x => 11 * x, by decide,
    by decide⟩, fun x y => mul_add 11 x y⟩, fun _ => rfl⟩, by decide⟩, by decide⟩ <;>
  rw [Nat.card_eq_fintype_card] <;> decide

/-- The three lines of the argument that are right. -/
theorem lines {P : Type*} [CommGroup P] (β : P ≃* P) (h : ∀ v, β (β v) = v) (v : P) :
    β (v * β v) = v * β v ∧ β (v * (β v)⁻¹) = (v * (β v)⁻¹)⁻¹ ∧
    v * β v * (v * (β v)⁻¹) = v ^ 2 := by
  refine ⟨by rw [map_mul, h, mul_comm], by rw [map_mul, map_inv, h, mul_inv_rev, inv_inv], ?_⟩
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]

/-- In a group with an odd number of elements each element is a square and the claim is right. -/
theorem odd_parts {P : Type*} [CommGroup P] (hP : Odd (Nat.card P)) (β : P ≃* P)
    (h : ∀ v, β (β v) = v) (w : P) :
    (∃ v : P, w = v ^ 2) ∧ ∃ x y : P, β x = x ∧ β y = y⁻¹ ∧ w = x * y := by
  obtain ⟨k, hk⟩ := hP
  have hw : w = (w ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, show (k + 1) * 2 = Nat.card P + 1 by omega, pow_succ, pow_card_eq_one', one_mul]
  obtain ⟨h1, h2, h3⟩ := lines β h (w ^ (k + 1))
  exact ⟨⟨_, hw⟩, _, _, h1, h2, hw.trans h3.symm⟩

/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/two-parts-fault`: in every finite
abelian group the first three lines hold. The fourth fails, and so does the claim: in the pairs of
residues modulo `2`, with the exchange of the coordinates, only `(0, 0)` and `(1, 1)` are left alone
or inverted, each element is its own inverse, and `(1, 0)` is neither a square nor such a product.
In a group with an odd number of elements each element is a square and the claim is right. -/
theorem two_parts_fault :
    (∀ (P : Type*) [CommGroup P] [Finite P] (β : P ≃* P), (∀ v, β (β v) = v) → ∀ v,
      β (v * β v) = v * β v ∧ β (v * (β v)⁻¹) = (v * (β v)⁻¹)⁻¹ ∧
      v * β v * (v * (β v)⁻¹) = v ^ 2) ∧
    (∃ β : Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2),
      (∀ x y : ZMod 2, β (.ofAdd (x, y)) = .ofAdd (y, x)) ∧ (∀ v, β (β v) = v) ∧
      (∀ v : Multiplicative (ZMod 2 × ZMod 2), v⁻¹ = v) ∧
      (∀ v, β v = v ↔ v = .ofAdd (0, 0) ∨ v = .ofAdd (1, 1)) ∧
      (∀ v, β v = v⁻¹ ↔ v = .ofAdd (0, 0) ∨ v = .ofAdd (1, 1)) ∧
      (¬ ∃ v : Multiplicative (ZMod 2 × ZMod 2), .ofAdd (1, 0) = v ^ 2) ∧
      ¬ ∃ x y : Multiplicative (ZMod 2 × ZMod 2),
        β x = x ∧ β y = y⁻¹ ∧ .ofAdd (1, 0) = x * y) ∧
    (∀ (P : Type*) [CommGroup P], Odd (Nat.card P) → ∀ β : P ≃* P, (∀ v, β (β v) = v) → ∀ w,
      (∃ v : P, w = v ^ 2) ∧ ∃ x y : P, β x = x ∧ β y = y⁻¹ ∧ w = x * y) := by
  refine ⟨fun P _ _ β h v => lines β h v,
    ⟨AddEquiv.toMultiplicative (AddEquiv.prodComm (M := ZMod 2) (N := ZMod 2)),
      fun x y => rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    fun P _ hP β h w => odd_parts hP β h w⟩

/-! ### The groups with `50` elements -/

section Fifty

/-- The pairs of residues modulo `5`. -/
abbrev Pairs : Type := Multiplicative (ZMod 5) × Multiplicative (ZMod 5)

/-- The element of order `2` acts on the pairs by inversion. -/
def invert : Multiplicative (ZMod 2) →* MulAut Pairs :=
  powers (m := 2) (MulEquiv.inv Pairs : MulAut Pairs)
    (MulEquiv.ext fun x => by rw [pow_two]; exact inv_inv x)

/-- Five groups: `C₅₀`, `C₅ × C₁₀`, the symmetries of a regular polygon with `25` corners,
`C₅ × D₅`, and the group in which an element of order `2` inverts all elements of `C₅ × C₅`. -/
def Fifty : Fin 5 → Type
  | 0 => Multiplicative (ZMod 50)
  | 1 => Multiplicative (ZMod 5) × Multiplicative (ZMod 10)
  | 2 => DihedralGroup 25
  | 3 => Multiplicative (ZMod 5) × DihedralGroup 5
  | 4 => Pairs ⋊[invert] Multiplicative (ZMod 2)

instance : ∀ i, Group (Fifty i)
  | 0 => inferInstanceAs (Group (Multiplicative (ZMod 50)))
  | 1 => inferInstanceAs (Group (Multiplicative (ZMod 5) × Multiplicative (ZMod 10)))
  | 2 => inferInstanceAs (Group (DihedralGroup 25))
  | 3 => inferInstanceAs (Group (Multiplicative (ZMod 5) × DihedralGroup 5))
  | 4 => inferInstanceAs (Group (Pairs ⋊[invert] Multiplicative (ZMod 2)))

variable {A G : Type*} [Group A] [Group G] {α : A → A} {f : A →* G} {s : G}

theorem Split.sq (h : Split α 2 f s) (a : A) : (f a * s) ^ 2 = f (a * α a) := by
  have e := move_mul h.conj a a 1 1
  rw [pow_one, Function.iterate_one, show 1 + 1 = 2 from rfl,
    orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq h.ord), mul_one] at e
  rw [pow_two, e]

/-- Let `G` be put together from `A` and an element `s` of order `2` that acts by `α`. If `A` has an
odd number of elements, then the elements of order `2` are the `a s` with `α(a) = a⁻¹`. -/
theorem Split.involution_iff (h : Split α 2 f s) (hA : Odd (Nat.card A)) (g : G) :
    orderOf g = 2 ↔ ∃ a, α a = a⁻¹ ∧ g = f a * s := by
  have hs : s ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq h.ord)
  constructor
  · intro hg
    obtain ⟨a, i, rfl⟩ := h.surj g
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [pow_mul, hs, one_pow, mul_one, orderOf_injective f h.inj] at hg
      have := hg ▸ orderOf_dvd_natCard a
      exact absurd (even_iff_two_dvd.2 this) (Nat.not_even_iff_odd.2 hA)
    · rw [pow_succ, pow_mul, hs, one_pow, one_mul] at hg ⊢
      refine ⟨a, ?_, rfl⟩
      have e := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hg)
      exact eq_inv_of_mul_eq_one_right (h.inj (by rw [← h.sq, e, map_one]))
  · rintro ⟨a, ha, rfl⟩
    refine orderOf_eq_prime ?_ fun e => ?_
    · rw [h.sq, ha, mul_inv_cancel, map_one]
    · have h1 : f a⁻¹ = s := by rw [map_inv, inv_eq_iff_mul_eq_one, e]
      have h2 := h.disj a⁻¹ (h1 ▸ Subgroup.mem_zpowers s)
      rw [h2, map_one] at h1
      have := h.ord
      rw [← h1, orderOf_one] at this
      norm_num at this

/-- Their number is the number of the `a` that are inverted. -/
theorem Split.count_two (h : Split α 2 f s) (hA : Odd (Nat.card A)) :
    count G 2 = Nat.card {a // α a = a⁻¹} := by
  refine (Nat.card_congr (Equiv.ofBijective (fun a : {a // α a = a⁻¹} =>
    (⟨f a.1 * s, (h.involution_iff hA _).2 ⟨a.1, a.2, rfl⟩⟩ : {g : G // orderOf g = 2}))
    ⟨fun a b e => ?_, ?_⟩)).symm
  · exact Subtype.ext (h.inj (mul_right_cancel (congrArg Subtype.val e)))
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha, rfl⟩ := (h.involution_iff hA g).1 hg
    exact ⟨⟨a, ha⟩, rfl⟩

/-- If `G` is put together in this way and `a⁵ = e` for all `a` in `A`, there is no element of
order `25`. -/
theorem Split.count_big (h : Split α 2 f s) (h5 : ∀ a : A, a ^ 5 = 1) : count G 25 = 0 := by
  have hs : s ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq h.ord)
  rw [count, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, hg⟩ => ?_⟩
  obtain ⟨a, i, rfl⟩ := h.surj g
  have e := move_mul h.conj a a i i
  rw [← two_mul, pow_mul, hs, one_pow, mul_one, ← pow_two] at e
  have e2 : (f a * s ^ i) ^ 10 = 1 := by
    rw [show 10 = 2 * 5 from rfl, pow_mul, e, ← map_pow, h5, map_one]
  have := orderOf_dvd_of_pow_eq_one e2
  rw [hg] at this
  norm_num at this

/-- The homomorphism `(i, j) ↦ xⁱ yʲ`, for `x` and `y` that commute and have `x⁵ = y⁵ = e`. -/
def twoPowers (x y : G) (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (h : x * y = y * x) : Pairs →* G :=
  (powers x hx).noncommCoprod (powers y hy) fun i j => by
    rw [powers_apply, powers_apply]; exact Commute.pow_pow h _ _

theorem twoPowers_apply (x y : G) (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (h : x * y = y * x)
    (i : Pairs) :
    twoPowers x y hx hy h i = powers x hx i.1 * powers y hy i.2 := rfl

theorem split_1 : Split (fun x : Pairs => x) 2
    (twoPowers (G := Multiplicative (ZMod 5) × Multiplicative (ZMod 10)) (.ofAdd 1, 1)
      (1, .ofAdd 2) (by decide) (by decide) (by decide)) (1, .ofAdd 5) := by
  have hi : Function.Injective (twoPowers (G := Multiplicative (ZMod 5) × Multiplicative (ZMod 10))
      (.ofAdd 1, 1) (1, .ofAdd 2) (by decide) (by decide) (by decide)) :=
    (injective_iff_map_eq_one _).2 (by decide)
  have ho : orderOf ((1, .ofAdd 5) : Multiplicative (ZMod 5) × Multiplicative (ZMod 10)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hd := disj_of_two hi (ho ▸ pow_orderOf_eq_one _) (by decide)
  exact ⟨by decide, hi, ho, hd, surj_of_card hi ho hd (by simp)⟩

theorem split_3 : Split (fun x : Pairs => (x.1, x.2⁻¹)) 2
    (twoPowers (G := Multiplicative (ZMod 5) × DihedralGroup 5) (.ofAdd 1, 1)
      (1, .r 1) (by decide) (by decide) (by decide)) (1, .sr 0) := by
  have hi : Function.Injective (twoPowers (G := Multiplicative (ZMod 5) × DihedralGroup 5)
      (.ofAdd 1, 1) (1, .r 1) (by decide) (by decide) (by decide)) :=
    (injective_iff_map_eq_one _).2 (by decide)
  have ho : orderOf ((1, .sr 0) : Multiplicative (ZMod 5) × DihedralGroup 5) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hd := disj_of_two hi (ho ▸ pow_orderOf_eq_one _) (by decide)
  exact ⟨by decide, hi, ho, hd, surj_of_card hi ho hd (by
    rw [Nat.card_prod, DihedralGroup.nat_card]; simp)⟩

theorem split_4 : Split (fun x : Pairs => x⁻¹) 2
    (SemidirectProduct.inl : Pairs →* Pairs ⋊[invert] Multiplicative (ZMod 2))
    (.inr (.ofAdd 1)) := by
  have hi : Function.Injective
      (SemidirectProduct.inl : Pairs →* Pairs ⋊[invert] Multiplicative (ZMod 2)) :=
    SemidirectProduct.inl_injective
  have ho : orderOf (SemidirectProduct.inr (.ofAdd 1) :
      Pairs ⋊[invert] Multiplicative (ZMod 2)) = 2 := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective, order_cyclic]; decide
  have hd := disj_of_two hi (ho ▸ pow_orderOf_eq_one _) fun a h =>
    generator_ne (congrArg SemidirectProduct.right h).symm
  have : Finite (Pairs ⋊[invert] Multiplicative (ZMod 2)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨fun a => ?_, hi, ho, hd, surj_of_card hi ho hd (by rw [SemidirectProduct.card]; simp)⟩
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  rfl

theorem fifty_card (i : Fin 5) : Nat.card (Fifty i) = 50 := by
  fin_cases i
  · change Nat.card (Multiplicative (ZMod 50)) = 50
    simp
  · change Nat.card (Multiplicative (ZMod 5) × Multiplicative (ZMod 10)) = 50
    simp
  · exact DihedralGroup.nat_card
  · change Nat.card (Multiplicative (ZMod 5) × DihedralGroup 5) = 50
    rw [Nat.card_prod, DihedralGroup.nat_card]; simp
  · change Nat.card (Pairs ⋊[invert] Multiplicative (ZMod 2)) = 50
    rw [SemidirectProduct.card]; simp

/-- In a commutative group with an odd number of elements, and for an automorphism that done twice
changes nothing, the number of elements left alone times the number of inverted ones is the number
of all elements. -/
theorem parts_card {P : Type*} [CommGroup P] (hP : Odd (Nat.card P)) (β : P ≃* P)
    (h : ∀ v, β (β v) = v) :
    Nat.card {v // β v = v} * Nat.card {v // β v = v⁻¹} = Nat.card P := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun p : {v // β v = v} × {v // β v = v⁻¹} =>
    (p.1.1 * p.2.1 : P)) ⟨?_, fun w => ?_⟩)
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ (e : x * y = x' * y')
    have e1 : x'⁻¹ * x = y' * y⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, e]
    have e2 : β (x'⁻¹ * x) = x'⁻¹ * x := by rw [map_mul, map_inv, hx, hx']
    have e3 : β (x'⁻¹ * x) = (x'⁻¹ * x)⁻¹ := by
      rw [e1, map_mul, map_inv, hy, hy', mul_inv]
    have e4 : (x'⁻¹ * x) ^ 2 = 1 := by
      rw [pow_two, mul_eq_one_iff_eq_inv, ← e3, e2]
    have e5 : x'⁻¹ * x = 1 := by
      rw [← orderOf_eq_one_iff]
      exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.2 hP) (orderOf_dvd_natCard _)
        (orderOf_dvd_of_pow_eq_one e4)
    have e6 : x' = x := inv_mul_eq_one.1 e5
    subst e6
    have e7 : y = y' := mul_left_cancel e
    subst e7
    rfl
  · obtain ⟨-, x, y, hx, hy, e⟩ := odd_parts hP β h w
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), e.symm⟩

/-- The situation of the drill holds in every group with `50` elements: there is a subgroup `P` with
`25` elements and an element of order `2`. For any such `P` and `b`, the subgroup `P` is normal and
commutative, `|P₊| · |P₋| = 25`, and the elements of order `2` are the `v b` with `v` in `P₋`. -/
theorem fifty_parts (hG : Nat.card G = 50) :
    (∃ P : Subgroup G, Nat.card P = 25) ∧ (∃ b : G, orderOf b = 2) ∧
    ∀ (P : Subgroup G) (b : G), Nat.card P = 25 → orderOf b = 2 →
      P.Normal ∧ (∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧
      Nat.card {v : P // b * v * b⁻¹ = v} * Nat.card {v : P // b * v * b⁻¹ = (v : G)⁻¹} = 25 ∧
      ∀ g : G, orderOf g = 2 ↔ ∃ v ∈ P, b * v * b⁻¹ = v⁻¹ ∧ g = v * b := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨Sylow.exists_subgroup_card_pow_prime (G := G) 5 (n := 2) (by rw [hG]; norm_num),
    exists_prime_orderOf_dvd_card' 2 (by rw [hG]; norm_num), fun P b hP hb => ?_⟩
  have hidx : P.index = 2 := by
    have := P.card_mul_index
    rw [hG, hP] at this
    omega
  have hn : P.Normal := Subgroup.normal_of_index_eq_two hidx
  have hc : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  let _ : CommGroup P := { (inferInstance : Group P) with mul_comm := hc.is_comm.comm }
  have hodd : Odd (Nat.card P) := by rw [hP]; decide
  have hbb : b * b = 1 := by
    rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hb)
  let β : P ≃* P := MulAut.conjNormal b
  have hβ (v : P) : ((β v : P) : G) = b * v * b⁻¹ := MulAut.conjNormal_apply b v
  have hββ (v : P) : β (β v) = v := Subtype.ext (by
    rw [hβ, hβ, show b * (b * (v : G) * b⁻¹) * b⁻¹ = b * b * v * (b * b)⁻¹ by group, hbb]; simp)
  have hd := disj_of_coprime P.subtype_injective (s := b) (by rw [hb, hP]; norm_num)
  have hS : Split β 2 P.subtype b := ⟨fun v => (hβ v).symm, P.subtype_injective, hb, hd,
    surj_of_card P.subtype_injective hb hd (by rw [hG, hP])⟩
  refine ⟨hn, fun x hx y hy => congrArg Subtype.val (mul_comm (⟨x, hx⟩ : P) ⟨y, hy⟩), ?_,
    fun g => (hS.involution_iff hodd g).trans ⟨?_, ?_⟩⟩
  · rw [← hP, ← parts_card hodd β hββ]
    simp only [Subtype.ext_iff, hβ, Subgroup.coe_inv]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, v.2, by rw [← hβ, hv]; rfl, rfl⟩
  · rintro ⟨v, hv, h1, rfl⟩
    exact ⟨⟨v, hv⟩, Subtype.ext ((hβ _).trans h1), rfl⟩

theorem inverse_mod_five : ∀ j : ZMod 5, j ≠ 0 → ∃ n : Fin 5, j.val * n % 5 = 1 := by decide

/-- Every group with `50` elements is one of the five. -/
theorem fifty_list (hG : Nat.card G = 50) : ∃ i, Nonempty (G ≃* Fifty i) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨⟨P, hP⟩, ⟨b, hb⟩, h⟩ := fifty_parts hG
  obtain ⟨hn, hc, -, -⟩ := h P b hP hb
  have hbb : b * b = 1 := by
    rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hb)
  have hbP (v : G) (hv : v ∈ P) : v ≠ b := by
    rintro rfl
    have := Subgroup.orderOf_mk v hv ▸ orderOf_dvd_natCard (⟨v, hv⟩ : P)
    rw [hb, hP] at this
    norm_num at this
  by_cases hcyc : IsCyclic P
  · obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := P)
    have hao : orderOf (a : G) = 25 := by
      rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers ha, hP]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, b * a * b⁻¹ = (a : G) ^ t := by
      have := ha ⟨b * a * b⁻¹, hn.conj_mem a a.2 b⟩
      rw [← mem_powers_iff_mem_zpowers] at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, by simpa using congrArg Subtype.val ht.symm⟩
    have h2 := twist_pow (n := 2) hao ht (by rw [pow_two, hbb]; simp)
    have key : ∀ t : ZMod 25, t ^ 2 = 1 → t = 1 ∨ t = 24 := by decide
    rcases key _ h2 with h3 | h3
    · have h4 : b * a * b⁻¹ = a := by
        rw [ht, pow_eq_pow_iff_modEq.2 (hao ▸ (ZMod.natCast_eq_natCast_iff t 1 25).1
          (by simpa using h3)), pow_one]
      have hab : Commute (a : G) b := (mul_inv_eq_iff_eq_mul.1 h4).symm
      have : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (by
        rw [hab.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hao, hb]; norm_num), hao, hb, hG])
      exact ⟨0, ⟨(mulEquivOfCyclicCardEq (by simp [hG]) : G ≃* Multiplicative (ZMod 50))⟩⟩
    · have h4 : b * a * b⁻¹ = (a : G)⁻¹ := by
        rw [ht, pow_eq_pow_iff_modEq.2 (hao ▸ (ZMod.natCast_eq_natCast_iff t 24 25).1
          (by simpa using h3)), eq_inv_iff_mul_eq_one, ← pow_succ]
        exact orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hao)
      have hi := powers_inj hao
      have hd := disj_of_coprime hi (s := b) (by rw [hb]; simp; norm_num)
      refine ⟨2, Split.iso (s := b) ⟨fun x => ?_, hi, hb, hd, surj_of_card hi hb hd (by simp [hG])⟩
        (split_dihedral 25)⟩
      rw [map_inv, powers_apply, ← conj_pow, h4, inv_pow]
  · have h5 (v : G) (hv : v ∈ P) : v ^ 5 = 1 := by
      have := (not_isCyclic_iff_exponent_eq_prime (p := 5) (by norm_num) hP).1 hcyc
      have := Monoid.pow_exponent_eq_one (⟨v, hv⟩ : P)
      simp_all [Subtype.ext_iff]
    have hconj (v : G) (hv : v ∈ P) : b * v * b⁻¹ ∈ P := hn.conj_mem v hv b
    have h22 (v : G) : b * (b * v * b⁻¹) * b⁻¹ = v := by
      rw [show b * (b * v * b⁻¹) * b⁻¹ = b * b * v * (b * b)⁻¹ by group, hbb]; simp
    have hbig (x : G) (hx : x ∈ P) : ∃ y ∈ P, y ∉ Subgroup.zpowers x := by
      by_contra! hcon
      have h1 : Nat.card P ≤ Nat.card (Subgroup.zpowers x) := Subgroup.card_le_of_le hcon
      rw [Nat.card_zpowers, hP] at h1
      have := orderOf_le_of_pow_eq_one (by norm_num) (h5 x hx)
      omega
    have hord (x : G) (hx : x ∈ P) (h1 : x ≠ 1) : orderOf x = 5 := orderOf_eq_prime (h5 x hx) h1
    -- two elements that generate `P` give an embedding of the pairs of residues
    have emb (x y : G) (hx : x ∈ P) (hy : y ∈ P) (h1 : x ≠ 1) (h2 : y ∉ Subgroup.zpowers x)
        (α : Pairs → Pairs) (hα : ∀ i,
          b * twoPowers x y (h5 x hx) (h5 y hy) (hc x hx y hy) i * b⁻¹ =
          twoPowers x y (h5 x hx) (h5 y hy) (hc x hx y hy) (α i)) :
        Split α 2 (twoPowers x y (h5 x hx) (h5 y hy) (hc x hx y hy)) b := by
      have hi : Function.Injective (twoPowers x y (h5 x hx) (h5 y hy) (hc x hx y hy)) := by
        rw [injective_iff_map_eq_one]
        rintro ⟨i, j⟩ e
        rw [twoPowers_apply, powers_apply, powers_apply] at e
        simp only at e
        have hj : j = 1 := by
          by_contra hj
          refine h2 ?_
          have hm : y ^ j.toAdd.val ∈ Subgroup.zpowers x := by
            rw [← inv_eq_of_mul_eq_one_right e]
            exact inv_mem (pow_mem (Subgroup.mem_zpowers x) _)
          obtain ⟨n, hn⟩ := inverse_mod_five j.toAdd fun h => hj (Multiplicative.toAdd.injective h)
          have hn' := pow_mem hm (n : ℕ)
          rwa [← pow_mul, ← Nat.mod_add_div (_ * _) 5, hn, pow_add, pow_mul, h5 y hy, one_pow,
            mul_one, pow_one] at hn'
        subst hj
        have : powers x (h5 x hx) i = 1 := by simpa [powers_apply] using e
        have := powers_inj (hord x hx h1) (this.trans (map_one _).symm)
        exact Prod.ext this rfl
      have hd := disj_of_two hi (by rw [pow_two, hbb]) fun i => hbP _
        (mul_mem (pow_mem hx _) (pow_mem hy _))
      exact ⟨hα, hi, hb, hd, surj_of_card hi hb hd (by simp [hG])⟩
    by_cases hf : ∀ v ∈ P, b * v * b⁻¹ = v
    · obtain ⟨x, hx, hx1⟩ := hbig 1 (one_mem P)
      obtain ⟨y, hy, hy1⟩ := hbig x hx
      refine ⟨1, (emb x y hx hy (fun e => hx1 (e.symm ▸ one_mem _)) hy1 _ fun i => ?_).iso split_1⟩
      exact hf _ (mul_mem (pow_mem hx _) (pow_mem hy _))
    by_cases hg : ∀ v ∈ P, b * v * b⁻¹ = v⁻¹
    · obtain ⟨x, hx, hx1⟩ := hbig 1 (one_mem P)
      obtain ⟨y, hy, hy1⟩ := hbig x hx
      refine ⟨4, (emb x y hx hy (fun e => hx1 (e.symm ▸ one_mem _)) hy1 _ fun i => ?_).iso split_4⟩
      rw [map_inv]
      exact hg _ (mul_mem (pow_mem hx _) (pow_mem hy _))
    push Not at hf hg
    obtain ⟨v, hv, hv1⟩ := hf
    obtain ⟨w, hw, hw1⟩ := hg
    -- `x` is left alone and `y` is inverted
    obtain ⟨x, hx, hx1, hxb⟩ : ∃ x ∈ P, x ≠ 1 ∧ b * x * b⁻¹ = x := by
      refine ⟨w * (b * w * b⁻¹), mul_mem hw (hconj w hw), fun e => hw1 ?_, ?_⟩
      · exact eq_inv_of_mul_eq_one_right e
      · rw [← conj_mul, h22, hc _ (hconj w hw) _ hw]
    obtain ⟨y, hy, hy1, hyb⟩ : ∃ y ∈ P, y ≠ 1 ∧ b * y * b⁻¹ = y⁻¹ := by
      refine ⟨v * (b * v * b⁻¹)⁻¹, mul_mem hv (inv_mem (hconj v hv)), fun e => hv1 ?_, ?_⟩
      · exact (mul_inv_eq_one.1 e).symm
      · rw [← conj_mul, ← conj_inv, h22, mul_inv_rev, inv_inv]
    have hyx : y ∉ Subgroup.zpowers x := by
      rintro ⟨n, rfl⟩
      simp only at hyb hy1
      rw [← conj_zpow, hxb, eq_inv_iff_mul_eq_one, ← pow_two] at hyb
      have h1 := orderOf_dvd_of_pow_eq_one hyb
      rw [hord _ hy hy1] at h1
      norm_num at h1
    refine ⟨3, (emb x y hx hy hx1 hyx _ fun i => ?_).iso split_3⟩
    rw [twoPowers_apply, twoPowers_apply, ← conj_mul, map_inv, powers_apply, powers_apply,
      ← conj_pow, ← conj_pow, hxb, hyb, inv_pow]

end Fifty

/-- The number of elements of order `2`, and whether there are elements of order `25`, in the five
groups. -/
theorem fifty_table : (∀ i, count (Fifty i) 2 = ![1, 1, 25, 5, 25] i) ∧
    ∀ i, count (Fifty i) 25 = ![20, 0, 20, 0, 0] i := by
  have h5 : ∀ a : Pairs, a ^ 5 = 1 := by decide
  have ho : Odd (Nat.card Pairs) := by simp; decide
  constructor
  · intro i
    fin_cases i
    · change count (Multiplicative (ZMod 50)) 2 = 1
      rw [count_eq (order_cyclic 50)]; decide
    · refine (split_1.count_two ho).trans ?_
      rw [Nat.card_eq_fintype_card]; decide
    · change count (DihedralGroup 25) 2 = 25
      rw [count_eq (order_dihedral 25)]; decide
    · refine (split_3.count_two ho).trans ?_
      rw [Nat.card_eq_fintype_card]; decide
    · refine (split_4.count_two ho).trans ?_
      simp
  · intro i
    fin_cases i
    · change count (Multiplicative (ZMod 50)) 25 = 20
      rw [count_eq (order_cyclic 50)]; decide
    · exact split_1.count_big h5
    · change count (DihedralGroup 25) 25 = 20
      rw [count_eq (order_dihedral 25)]; decide
    · exact split_3.count_big h5
    · exact split_4.count_big h5

/-- `dev.grp.classification.order-4p.twenty-and-twenty-eight/order-fifty`: every group with `50`
elements is isomorphic to exactly one of the five groups in `Fifty`, and these have `50` elements.
So there are five. Exactly the first two are commutative. A group with `50` elements has at most
`25` elements of order `2`, and the five have `1`, `1`, `25`, `5` and `25`. In every group with `50`
elements there are `P` and `b` as in the question, and for each such `P` and `b` the claims of the
explanation about `P₊` and `P₋` hold. -/
theorem order_fifty :
    (∀ (G : Type*) [Group G], Nat.card G = 50 → ∃! i, Nonempty (G ≃* Fifty i)) ∧
    (∀ i, Nat.card (Fifty i) = 50) ∧
    (∀ i, (∀ x y : Fifty i, x * y = y * x) ↔ i = 0 ∨ i = 1) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 50 → Nat.card {g : G // orderOf g = 2} ≤ 25) ∧
    (∀ i, Nat.card {g : Fifty i // orderOf g = 2} = ![1, 1, 25, 5, 25] i) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 50 →
      (∃ P : Subgroup G, Nat.card P = 25) ∧ (∃ b : G, orderOf b = 2) ∧
      ∀ (P : Subgroup G) (b : G), Nat.card P = 25 → orderOf b = 2 →
        P.Normal ∧ (∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧
        Nat.card {v : P // b * v * b⁻¹ = v} * Nat.card {v : P // b * v * b⁻¹ = (v : G)⁻¹} = 25 ∧
        ∀ g : G, orderOf g = 2 ↔ ∃ v ∈ P, b * v * b⁻¹ = v⁻¹ ∧ g = v * b) := by
  obtain ⟨t2, t25⟩ := fifty_table
  refine ⟨fun G _ hG => ?_, fifty_card, fun i => ?_, fun G _ hG => ?_, t2,
    fun G _ hG => fifty_parts hG⟩
  · obtain ⟨i, ⟨e⟩⟩ := fifty_list hG
    refine ⟨i, ⟨e⟩, fun j ⟨e'⟩ => ?_⟩
    have h1 := count_congr (e.symm.trans e') 2
    have h2 := count_congr (e.symm.trans e') 25
    rw [t2, t2] at h1
    rw [t25, t25] at h2
    have key : ∀ i j : Fin 5, ![1, 1, 25, 5, 25] i = ![1, 1, 25, 5, 25] j →
        ![20, 0, 20, 0, 0] i = ![20, 0, 20, 0, 0] j → j = i := by decide
    exact key i j h1 h2
  · fin_cases i
    · exact iff_of_true (fun x y => mul_comm (G := Multiplicative (ZMod 50)) x y) (by decide)
    · exact iff_of_true (fun x y =>
        mul_comm (G := Multiplicative (ZMod 5) × Multiplicative (ZMod 10)) x y) (by decide)
    · exact iff_of_false (dihedral_not_comm (n := 25) (by norm_num)) (by decide)
    · refine iff_of_false (fun h => dihedral_not_comm (n := 5) (by norm_num) fun x y => ?_)
        (by decide)
      exact congrArg Prod.snd (h (1, x) (1, y))
    · refine iff_of_false (fun h => ?_) (by decide)
      have h1 := split_4.conj (.ofAdd 1, 1)
      have h2 := h (.inr (.ofAdd 1)) (.inl (.ofAdd 1, 1))
      have h3 := split_4.inj (h1.symm.trans (mul_inv_eq_iff_eq_mul.2 h2))
      revert h3; decide
  · obtain ⟨i, ⟨e⟩⟩ := fifty_list hG
    refine (count_congr e 2).trans_le ?_
    rw [t2]
    exact (by decide : ∀ i : Fin 5, ![1, 1, 25, 5, 25] i ≤ 25) i

end Arche.Drills.Items.TwentyAndTwentyEight
