import Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup
import Arche.Lessons.CertFour.LinEuclidean.DihedralMap

namespace Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers
open HeisenbergGroup
open scoped commutatorElement

universe u
variable {R : Type u} [CommRing R]

/-- The power formula, by induction on `k`: one more factor adds `ka · b` in the corner. -/
theorem power (a b c : R) (k : ℕ) :
    el a b c ^ k = el (k * a) (k * b) (k * c + (k.choose 2 : ℕ) * (a * b)) := by
  induction k with
  | zero => rw [pow_zero, el_one, el_inj]; simp
  | succ k ih =>
    have ch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    rw [pow_succ, ih, el_mul, el_inj, ch]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- An element is a triple. -/
noncomputable def triples (R : Type*) [CommRing R] : R × R × R ≃ heis R :=
  Equiv.ofBijective (fun x => el x.1 x.2.1 x.2.2)
    ⟨fun x y h => by
      obtain ⟨h1, h2, h3⟩ := el_inj.1 h
      exact Prod.ext h1 (Prod.ext h2 h3), fun g => by
      obtain ⟨a, b, c, rfl⟩ := exists_el g; exact ⟨(a, b, c), rfl⟩⟩

lemma triples_apply (a b c : R) : triples R (a, b, c) = el a b c := rfl

section prime
variable (p : ℕ) [hp : Fact p.Prime]

lemma card : Nat.card (heis (ZMod p)) = p ^ 3 := by
  rw [← Nat.card_congr (triples (ZMod p)), Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

lemma card_center : Nat.card (Subgroup.center (heis (ZMod p))) = p := by
  have f : ZMod p ≃ corner (ZMod p) := Equiv.ofBijective (fun c => ⟨el 0 0 c, c, rfl⟩)
    ⟨fun c d h => (el_inj.1 (congrArg Subtype.val h)).2.2, by rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩⟩
  rw [center_eq, ← Nat.card_congr f, Nat.card_zmod]

lemma e_comm : ⁅el (1 : R) 0 0, el (0 : R) 1 0⁆ = el (0 : R) 0 1 := by rw [el_comm, el_inj]; simp

lemma not_comm [Nontrivial R] : ¬ ∀ g h : heis R, g * h = h * g := fun h => by
  have e := e_comm (R := R)
  rw [commutatorElement_eq_one_iff_mul_comm.2 (h _ _), el_one, el_inj] at e
  exact one_ne_zero e.2.2.symm

/-- For odd `p` the number `p(p-1)/2` is a multiple of `p`. -/
lemma pow_p (h2 : p ≠ 2) (g : heis (ZMod p)) : g ^ p = 1 := by
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  have hd : p ∣ p.choose 2 := by
    obtain ⟨m, hm⟩ := hp.out.even_sub_one h2
    refine ⟨m, ?_⟩
    rw [Nat.choose_two_right, hm, ← two_mul, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  rw [power, el_one, el_inj, (ZMod.natCast_eq_zero_iff _ _).2 hd]
  simp

end prime

/-! ### `p = 2` -/

lemma sq2 (a b c : ZMod 2) : el a b c ^ 2 = el 0 0 (a * b) := by
  rw [power, el_inj]
  have : (2 : ZMod 2) = 0 := by decide
  simp [this]

lemma order_two (a b c : ZMod 2) :
    orderOf (el a b c) = 2 ↔ a * b = 0 ∧ (a, b, c) ≠ (0, 0, 0) := by
  rw [orderOf_eq_prime_iff, sq2, el_one, el_inj, Ne, el_inj]
  simp

lemma order_four (a b c : ZMod 2) : orderOf (el a b c) = 4 ↔ a * b ≠ 0 := by
  have four : el a b c ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, sq2, sq2, el_one, el_inj]; simp
  constructor
  · intro h h0
    have : el a b c ^ 2 = 1 := by rw [sq2, h0, el_one]
    have := orderOf_dvd_of_pow_eq_one this
    rw [h] at this
    norm_num at this
  · intro h
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ four
    rw [pow_one, sq2, el_one, el_inj]
    exact fun e => h e.2.2

/-- Counting triples. -/
lemma count (n : ℕ) (P : ZMod 2 × ZMod 2 × ZMod 2 → Prop) [DecidablePred P]
    (h : ∀ a b c, orderOf (el a b c) = n ↔ P (a, b, c)) :
    Nat.card {g : heis (ZMod 2) // orderOf g = n} = (Finset.univ.filter P).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr ((triples (ZMod 2)).subtypeEquiv fun x => (h x.1 x.2.1 x.2.2).symm)).symm

/-- `r = (1, 1, 0)` and `s = (1, 0, 0)` satisfy the relations of `D₄`, and generate a subgroup of order
greater than `4` and dividing `8`. -/
lemma isoD4 : Nonempty (heis (ZMod 2) ≃* DihedralGroup 4) := by
  set r : heis (ZMod 2) := el 1 1 0 with hr
  set s : heis (ZMod 2) := el 1 0 0 with hs
  have o : orderOf r = 4 := (order_four 1 1 0).2 (by decide)
  have r4 : r ^ 4 = 1 := by rw [← o, pow_orderOf_eq_one]
  have ss : s * s = 1 := by rw [hs, el_mul, el_one, el_inj]; decide
  have rel : s * r * s = r⁻¹ := by rw [hs, hr, el_mul, el_mul, el_inv, el_inj]; decide
  let φ : DihedralGroup 4 →* heis (ZMod 2) := DihedralMap.hom r4 ss rel
  have rin : r ∈ φ.range := by
    rw [DihedralMap.range_eq]; exact Subgroup.subset_closure (by simp)
  have sin : s ∈ φ.range := by
    rw [DihedralMap.range_eq]; exact Subgroup.subset_closure (by simp)
  have sout : s ∉ Subgroup.zpowers r := by
    -- in a power of `r` the first two coordinates agree
    rintro ⟨k, hk⟩
    have e := congrArg (fun g => (proj (ZMod 2) g).toAdd) hk
    simp only [map_zpow, hr, hs, proj_el, toAdd_zpow, toAdd_ofAdd, Prod.smul_mk, Prod.mk.injEq] at e
    exact absurd (e.1.symm.trans e.2) (by decide)
  have c8 : Nat.card (heis (ZMod 2)) = 8 := by have := card 2; norm_num at this; exact this
  have fin : Finite (heis (ZMod 2)) := Nat.finite_of_card_ne_zero (by rw [c8]; norm_num)
  have lt : 4 < Nat.card φ.range := by
    have c4 : Nat.card (Subgroup.zpowers r) = 4 := by rw [Nat.card_zpowers, o]
    have : Subgroup.zpowers r < φ.range :=
      lt_of_le_of_ne (Subgroup.zpowers_le.2 rin) fun e => sout (e ▸ sin)
    have lt : Nat.card (Subgroup.zpowers r) < Nat.card φ.range :=
      Set.Finite.card_lt_card (Set.toFinite _) (SetLike.coe_ssubset_coe.2 this)
    rwa [c4] at lt
  have dvd : Nat.card φ.range ∣ 8 := c8 ▸ Subgroup.card_subgroup_dvd_card _
  have eight : Nat.card φ.range = 8 := by
    have := Nat.le_of_dvd (by norm_num) dvd
    interval_cases h : Nat.card φ.range <;> omega
  have top : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (eight.trans c8.symm)
  have bij : Function.Bijective φ := by
    rw [Nat.bijective_iff_surjective_and_card]
    exact ⟨MonoidHom.range_eq_top.1 top, by rw [c8, DihedralGroup.nat_card]⟩
  exact ⟨(MulEquiv.ofBijective φ bij).symm⟩

/-- grp.linear.heisenberg-over-prime-fields.proof-power-formula-by-induction -/
theorem heisenbergOverPrimeFields :
    -- 1: the power formula over every commutative ring
    (∀ (R : Type u) [CommRing R] (a b c : R) (k : ℕ),
      el a b c ^ k = el (k * a) (k * b) (k * c + (k.choose 2 : ℕ) * (a * b))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      -- 2
      (Nat.card (heis (ZMod p)) = p ^ 3 ∧ Nat.card (Subgroup.center (heis (ZMod p))) = p ∧
        ¬ ∀ g h : heis (ZMod p), g * h = h * g) ∧
      -- 3
      (Odd p → (∀ g : heis (ZMod p), g ≠ 1 → orderOf g = p) ∧
        Monoid.exponent (heis (ZMod p)) = p)) ∧
    -- 4
      (Nat.card {g : heis (ZMod 2) // orderOf g = 2} = 5 ∧
        Nat.card {g : heis (ZMod 2) // orderOf g = 4} = 2 ∧
        Nonempty (heis (ZMod 2) ≃* DihedralGroup 4)) := by
  refine ⟨fun R _ => power, fun p hp => ⟨⟨card p, card_center p, not_comm⟩, fun ho => ?_⟩, ?_, ?_, isoD4⟩
  · have h2 : p ≠ 2 := by rintro rfl; exact absurd ho (by decide)
    have ord (g : heis (ZMod p)) (hg : g ≠ 1) : orderOf g = p :=
      orderOf_eq_prime (pow_p p h2 g) hg
    refine ⟨ord, Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one (pow_p p h2)) ?_⟩
    have : el (1 : ZMod p) 0 0 ≠ 1 := by rw [el_one, Ne, el_inj]; simp
    have d := Monoid.order_dvd_exponent (el (1 : ZMod p) 0 0)
    rwa [ord _ this] at d
  · rw [count 2 (fun x => x.1 * x.2.1 = 0 ∧ x ≠ (0, 0, 0)) order_two]; decide
  · rw [count 4 (fun x => x.1 * x.2.1 ≠ 0) order_four]; decide

end Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers
