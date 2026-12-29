import Mathlib
import Arche.Lessons.Astra.LinearPslSimple1.Transvection
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Sieve
import Arche.Lessons.Astra.ZooA5AndS51.Subgroups
import Arche.Lessons.Astra.ZooDihedralGroups1.Presentation
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

/-! Witnesses for false claims of the group zoo. -/

namespace Arche.Lessons.Sol.L8.B6

open Subgroup
open scoped commutatorElement MatrixGroups Pointwise

/-! ### Residues under multiplication -/

/-- grp.zoo.false-residues-form-a-group-under-multiplication.witness -/
theorem residues :
    ((2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0) ∧
    ¬ (∀ n : ℕ, 2 ≤ n →
        (∀ a b : ZMod n, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
        (∀ a : ZMod n, a ≠ 0 → ∃ b : ZMod n, b ≠ 0 ∧ a * b = 1)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ k : ZMod n, (0 : ZMod n) * k ≠ 1) ∧
    (∀ n k : ℕ, IsUnit (k : ZMod n) ↔ Nat.gcd k n = 1) ∧
    (∀ n : ℕ, {x : ZMod n | IsUnit x} = {x : ZMod n | x ≠ 0} ↔ n.Prime) := by
  have two : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0 := by decide
  refine ⟨two, ?_, ?_, ?_, ?_⟩
  · intro h
    exact (h 4 (by norm_num)).1 2 2 two.1 two.1 two.2
  · intro n hn k h
    have : Fact (1 < n) := ⟨hn⟩
    rw [zero_mul] at h
    exact zero_ne_one h
  · intro n k
    exact ZMod.isUnit_iff_coprime k n
  · intro n
    constructor
    · intro h
      have key : ∀ x : ZMod n, IsUnit x ↔ x ≠ 0 := fun x => Set.ext_iff.mp h x
      rcases n with _ | _ | n
      · have h2 : IsUnit (2 : ℤ) := (key (2 : ℤ)).mpr (show (2 : ℤ) ≠ 0 by decide)
        rw [Int.isUnit_iff] at h2
        omega
      · have : IsUnit (0 : ZMod 1) := by
          rw [Subsingleton.elim (0 : ZMod 1) 1]; exact isUnit_one
        exact absurd rfl ((key 0).mp this)
      · rw [Nat.prime_def_lt]
        refine ⟨by omega, fun m hm hd => ?_⟩
        have hm0 : m ≠ 0 := by
          rintro rfl
          have := Nat.eq_zero_of_zero_dvd hd
          omega
        have ne : (m : ZMod (n + 2)) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdv
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdv
          omega
        have hu := (ZMod.isUnit_iff_coprime m (n + 2)).mp ((key _).mpr ne)
        exact Nat.Coprime.eq_one_of_dvd hu hd
    · intro hp
      have : Fact n.Prime := ⟨hp⟩
      ext x
      exact isUnit_iff_ne_zero

/-! ### The quotient by the centre -/

open DihedralGroup in
def parity : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) :=
  MonoidHom.mk' (fun g => match g with
    | .r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0)
    | .sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1))
    (by decide)

open DihedralGroup in
lemma d4_center (g : DihedralGroup 4) : g ∈ center (DihedralGroup 4) ↔ g = 1 ∨ g = r 2 := by
  rw [mem_center_iff]
  revert g
  decide

open DihedralGroup in
/-- grp.zoo.false-quotient-by-centre-has-trivial-centre.witness -/
theorem quotient_by_centre :
    (∀ g : DihedralGroup 4, g ∈ center (DihedralGroup 4) ↔ g = 1 ∨ g = r 2) ∧
    Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
    center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = ⊤ ∧
    Nat.card (center (DihedralGroup 4 ⧸ center (DihedralGroup 4))) = 4 ∧
    ¬ (∀ (G : Type) [Group G], center (G ⧸ center G) = ⊥) ∧
    (∀ (G : Type) [Group G] (g : G),
      (g : G ⧸ center G) ∈ center (G ⧸ center G) ↔ ∀ x : G, g * x * g⁻¹ * x⁻¹ ∈ center G) ∧
    (⁅(r 1 : DihedralGroup 4), (sr 0 : DihedralGroup 4)⁆ = r 2 ∧ r 2 ∈ center (DihedralGroup 4) ∧
      (r 1 : DihedralGroup 4) ∉ center (DihedralGroup 4)) ∧
    Group.IsNilpotent (DihedralGroup 4) := by
  have ker : parity.ker = center (DihedralGroup 4) := by
    ext g
    rw [MonoidHom.mem_ker, d4_center]
    revert g
    decide
  have sur : Function.Surjective parity := by
    unfold Function.Surjective; decide
  let e : DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective parity sur)
  have top : center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => mem_center_iff.mpr fun y => ?_
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have card4 : Nat.card (center (DihedralGroup 4 ⧸ center (DihedralGroup 4))) = 4 := by
    rw [top, card_top, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    rfl
  refine ⟨d4_center, ⟨e⟩, top, card4, ?_, ?_, ⟨by decide, ?_, ?_⟩, ?_⟩
  · intro h
    have := card4
    rw [h (DihedralGroup 4), card_bot] at this
    omega
  · intro G _ g
    rw [mem_center_iff]
    constructor
    · intro h x
      have := h (x : G ⧸ center G)
      rw [← QuotientGroup.eq_one_iff]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [← this]
      group
    · intro h y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have := (QuotientGroup.eq_one_iff _).mpr (h x)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  · rw [d4_center]; exact Or.inr rfl
  · rw [d4_center]; decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsPGroup 2 (DihedralGroup 4) :=
      IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
    exact this.isNilpotent

/-! ### Relations and order -/

open DihedralGroup in
/-- grp.zoo.false-relations-force-the-order.witness -/
theorem relations_order :
    -- (a) the trivial group
    (∀ n : ℕ, 1 ≤ n → (1 : PUnit) ^ n = 1 ∧ (1 : PUnit) ^ 2 = 1 ∧
      (1 : PUnit) * 1 * 1 = (1 : PUnit)⁻¹ ∧ Subgroup.closure {(1 : PUnit), 1} = ⊤ ∧
      Nat.card PUnit ≠ 2 * n) ∧
    -- (b) the group of order two
    (∀ n : ℕ, 2 ≤ n →
      let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1;
      (1 : Multiplicative (ZMod 2)) ^ n = 1 ∧ t ^ 2 = 1 ∧ t * 1 * t = (1 : Multiplicative (ZMod 2))⁻¹ ∧
      Subgroup.closure {1, t} = ⊤ ∧ Nat.card (Multiplicative (ZMod 2)) = 2 ∧ 2 ≠ 2 * n) ∧
    Nat.card (Multiplicative (ZMod 2)) = 2 * 1 ∧
    -- (c) n = 6 in D_3
    ((r 1 : DihedralGroup 3) ^ 6 = 1 ∧ (sr 0 : DihedralGroup 3) ^ 2 = 1 ∧
      (sr 0 : DihedralGroup 3) * r 1 * sr 0 = (r 1)⁻¹ ∧
      Subgroup.closure {(r 1 : DihedralGroup 3), sr 0} = ⊤ ∧
      Nat.card (DihedralGroup 3) = 6 ∧ Nat.card (DihedralGroup 3) ≠ 2 * 6) ∧
    -- (d) exact orders, n = 2
    (let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1;
      orderOf t = 2 ∧ t ^ 2 = 1 ∧ t * t * t = t⁻¹ ∧ Subgroup.closure {t, t} = ⊤ ∧
      Nat.card (Multiplicative (ZMod 2)) ≠ 2 * 2) ∧
    -- n = 1: the trivial group has r of exact order 1
    (orderOf (1 : PUnit) = 1 ∧ (1 : PUnit) ∈ zpowers (1 : PUnit)) ∧
    -- the groups satisfying the relations are images of D_n
    (∀ n : ℕ, 1 ≤ n → ∀ (G : Type) [Group G] (u v : G), u ^ n = 1 → v ^ 2 = 1 → v * u * v = u⁻¹ →
      Subgroup.closure {u, v} = ⊤ →
      (∀ g : G, ∃ k : ℕ, k < n ∧ (g = u ^ k ∨ g = v * u ^ k)) ∧
      (∃ f : DihedralGroup n →* G, f (r 1) = u ∧ f (sr 0) = v ∧ Function.Surjective f) ∧
      Nat.card G ∣ 2 * n ∧ orderOf u ∣ n ∧ (3 ≤ n → orderOf u = n → Nat.card G = 2 * n)) ∧
    (∀ (n : ℕ) (G : Type) [Group G] (f : DihedralGroup n →* G), Function.Surjective f →
      f (r 1) ^ n = 1 ∧ f (sr 0) ^ 2 = 1 ∧ f (sr 0) * f (r 1) * f (sr 0) = (f (r 1))⁻¹ ∧
      Subgroup.closure {f (r 1), f (sr 0)} = ⊤) := by
  have gen2 : ∀ a b : Multiplicative (ZMod 2), b = Multiplicative.ofAdd 1 → Subgroup.closure {a, b} = ⊤ := by
    intro a b hb
    refine eq_top_iff.mpr fun x _ => ?_
    have : x = 1 ∨ x = Multiplicative.ofAdd 1 :=
      (by decide : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1) x
    rcases this with rfl | rfl
    · exact one_mem _
    · exact subset_closure (by simp [hb])
  have c2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have ot : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, ?_, c2, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · exact eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 1]; exact one_mem _
    · rw [Nat.card_unique]; omega
  · intro n hn t
    exact ⟨one_pow n, by decide, by decide, gen2 _ _ rfl, c2, by omega⟩
  · have c6 : Nat.card (DihedralGroup 3) = 6 := by rw [DihedralGroup.nat_card]
    exact ⟨by decide, by decide, by decide,
      (Arche.Lessons.Astra.ZooDihedralGroups1.Presentation.polygon 3).1, c6, by omega⟩
  · intro t
    exact ⟨ot, by decide, by decide, gen2 _ _ rfl, by rw [c2]; omega⟩
  · exact ⟨orderOf_one, mem_zpowers _⟩
  · intro n hn G _ u v hu hv hr hg
    have : NeZero n := ⟨by omega⟩
    have h := Arche.Lessons.Astra.ZooDihedralGroups1.Presentation.direct_result
      (n := n) (u := u) (v := v) hg ⟨hu, hv, hr⟩
    obtain ⟨rep, -, -, -, dvd, ⟨f, hf, -, sur, -, -, size, bij⟩, last⟩ := h
    exact ⟨rep, ⟨f, hf.1, hf.2, sur⟩, dvd, orderOf_dvd_of_pow_eq_one hu,
      fun h3 ho => size.mpr (bij.mpr ⟨ho, (last h3 ho).1⟩)⟩
  · intro n G _ f hf
    obtain ⟨gen, laws⟩ := Arche.Lessons.Astra.ZooDihedralGroups1.Presentation.polygon n
    refine ⟨by rw [← map_pow, laws.1, map_one], by rw [← map_pow, laws.2.1, map_one],
      by rw [← map_mul, ← map_mul, laws.2.2, map_inv], ?_⟩
    have := congrArg (Subgroup.map f) gen
    rw [MonoidHom.map_closure, Set.image_pair, map_top_of_surjective f hf] at this
    exact this

/-! ### Class sizes -/

/-- `m` lists the sizes of the conjugacy classes of `G`, each class once. -/
def HasClasses (G : Type) [Group G] {k : ℕ} (m : Fin k → ℕ) : Prop :=
  ∃ rep : Fin k → G, (∀ x : G, ∃! i, IsConj (rep i) x) ∧
    ∀ i, Nat.card (ConjClasses.mk (rep i)).carrier = m i

lemma hasClasses_of {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : ℕ} (m : Fin k → ℕ)
    (rep : Fin k → G)
    (uniq : ∀ x : G, ∃ i, (∃ g, g * rep i * g⁻¹ = x) ∧ ∀ j, (∃ g, g * rep j * g⁻¹ = x) → j = i)
    (size : ∀ i, (Finset.univ.image (fun g => g * rep i * g⁻¹)).card = m i) :
    HasClasses G m := by
  refine ⟨rep, fun x => ?_, fun i => ?_⟩
  · simp only [ExistsUnique, isConj_iff]
    exact uniq x
  · have : (ConjClasses.mk (rep i)).carrier =
        ↑(Finset.univ.image (fun g => g * rep i * g⁻¹)) := by
      ext x
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
        isConj_iff]
      simp
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, size]

lemma sameSizes {G H : Type} [Group G] [Group H] {k : ℕ} {m : Fin k → ℕ}
    (a : HasClasses G m) (b : HasClasses H m) :
    ∃ e : ConjClasses G ≃ ConjClasses H, ∀ c, Nat.card c.carrier = Nat.card (e c).carrier := by
  have build : ∀ (K : Type) [Group K] (rep : Fin k → K), (∀ x : K, ∃! i, IsConj (rep i) x) →
      Function.Bijective (fun i => ConjClasses.mk (rep i)) := by
    intro K _ rep u
    constructor
    · intro i j h
      exact (u (rep j)).unique (ConjClasses.mk_eq_mk_iff_isConj.mp h) (IsConj.refl _)
    · intro c
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
      obtain ⟨i, hi, -⟩ := u x
      exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr hi⟩
  obtain ⟨r, ur, sr⟩ := a
  obtain ⟨s, us, ss⟩ := b
  let f := Equiv.ofBijective _ (build G r ur)
  let g := Equiv.ofBijective _ (build H s us)
  refine ⟨f.symm.trans g, fun c => ?_⟩
  obtain ⟨i, rfl⟩ := f.surjective c
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (sr i).trans (ss i).symm

open QuaternionGroup in
lemma cl_dic3 : HasClasses (QuaternionGroup 3) ![1, 1, 2, 2, 3, 3] :=
  hasClasses_of _ ![a 0, a 3, a 1, a 2, xa 0, xa 1] (by decide) (by decide)

open DihedralGroup in
lemma cl_d6 : HasClasses (DihedralGroup 6) ![1, 1, 2, 2, 3, 3] :=
  hasClasses_of _ ![r 0, r 3, r 1, r 2, sr 0, sr 1] (by decide) (by decide)

open QuaternionGroup in
lemma cl_q8 : HasClasses (QuaternionGroup 2) ![1, 1, 2, 2, 2] :=
  hasClasses_of _ ![a 0, a 2, a 1, xa 0, xa 1] (by decide) (by decide)

open DihedralGroup in
lemma cl_d4 : HasClasses (DihedralGroup 4) ![1, 1, 2, 2, 2] :=
  hasClasses_of _ ![r 0, r 2, r 1, sr 0, sr 1] (by decide) (by decide)

lemma invol (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (h : (Finset.univ.filter (fun g : G => g ^ 2 = 1 ∧ g ≠ 1)).card = n) :
    {g : G | orderOf g = 2}.ncard = n := by
  have : {g : G | orderOf g = 2} = ↑(Finset.univ.filter (fun g : G => g ^ 2 = 1 ∧ g ≠ 1)) := by
    ext g
    simp [orderOf_eq_prime_iff]
  rw [this, Set.ncard_coe_finset, h]

lemma no_iso {G H : Type} [Group G] [Group H]
    (h : {g : G | orderOf g = 2}.ncard ≠ {g : H | orderOf g = 2}.ncard) : IsEmpty (G ≃* H) := by
  refine ⟨fun e => h ?_⟩
  have : e '' {g : G | orderOf g = 2} = {g : H | orderOf g = 2} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (e.orderOf_eq y).trans hy
    · intro hx
      exact ⟨e.symm x, (e.symm.orderOf_eq x).trans hx, e.apply_symm_apply x⟩
  rw [← this, Set.ncard_image_of_injective _ e.injective]

def swap (n : ℕ) : QuaternionGroup n → DihedralGroup (2 * n)
  | .a i => .r i
  | .xa i => .sr i

/-- grp.zoo.false-same-class-sizes-means-isomorphic.witness -/
theorem class_sizes :
    (HasClasses (QuaternionGroup 3) ![1, 1, 2, 2, 3, 3] ∧
      HasClasses (DihedralGroup 6) ![1, 1, 2, 2, 3, 3] ∧
      Nat.card (QuaternionGroup 3) = 12 ∧ Nat.card (DihedralGroup 6) = 12 ∧
      {g : QuaternionGroup 3 | orderOf g = 2}.ncard = 1 ∧
      {g : DihedralGroup 6 | orderOf g = 2}.ncard = 7 ∧
      IsEmpty (QuaternionGroup 3 ≃* DihedralGroup 6)) ∧
    (HasClasses (QuaternionGroup 2) ![1, 1, 2, 2, 2] ∧
      HasClasses (DihedralGroup 4) ![1, 1, 2, 2, 2] ∧
      Nat.card (QuaternionGroup 2) = 8 ∧ Nat.card (DihedralGroup 4) = 8 ∧
      {g : QuaternionGroup 2 | orderOf g = 2}.ncard = 1 ∧
      {g : DihedralGroup 4 | orderOf g = 2}.ncard = 5 ∧
      IsEmpty (QuaternionGroup 2 ≃* DihedralGroup 4)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      (∃ e : ConjClasses G ≃ ConjClasses H, ∀ c, Nat.card c.carrier = Nat.card (e c).carrier) →
      Nonempty (G ≃* H)) ∧
    (∀ (n : ℕ) (g : QuaternionGroup n) (i : ZMod (2 * n)),
      swap n (g * .xa i * g⁻¹) = swap n g * swap n (.xa i) * (swap n g)⁻¹) ∧
    Function.Bijective (swap 2) ∧ Function.Bijective (swap 3) ∧
    (∀ (n : ℕ) (i : ZMod (2 * n)),
      (.xa i : QuaternionGroup n) ^ 2 = .a n ∧ (.sr i : DihedralGroup (2 * n)) ^ 2 = 1) := by
  have q3 := invol (QuaternionGroup 3) 1 (by decide)
  have d6 := invol (DihedralGroup 6) 7 (by decide)
  have q2 := invol (QuaternionGroup 2) 1 (by decide)
  have d4 := invol (DihedralGroup 4) 5 (by decide)
  have i3 : IsEmpty (QuaternionGroup 3 ≃* DihedralGroup 6) := no_iso (by rw [q3, d6]; decide)
  have i2 : IsEmpty (QuaternionGroup 2 ≃* DihedralGroup 4) := no_iso (by rw [q2, d4]; decide)
  have c1 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have c2 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨⟨cl_dic3, cl_d6, c1, DihedralGroup.nat_card, q3, d6, i3⟩,
    ⟨cl_q8, cl_d4, c2, DihedralGroup.nat_card, q2, d4, i2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e⟩ := h (QuaternionGroup 2) (DihedralGroup 4) (by rw [c2, DihedralGroup.nat_card])
      (sameSizes cl_q8 cl_d4)
    exact i2.false e
  · intro n g i
    rcases g with k | j
    · show swap n (QuaternionGroup.a k * QuaternionGroup.xa i * (QuaternionGroup.a k)⁻¹) =
        DihedralGroup.r k * DihedralGroup.sr i * (DihedralGroup.r k)⁻¹
      have h1 : (QuaternionGroup.a k : QuaternionGroup n)⁻¹ = .a (-k) := rfl
      rw [h1, DihedralGroup.inv_r]
      simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, swap]
    · show swap n (QuaternionGroup.xa j * QuaternionGroup.xa i * (QuaternionGroup.xa j)⁻¹) =
        DihedralGroup.sr j * DihedralGroup.sr i * (DihedralGroup.sr j)⁻¹
      have h1 : (QuaternionGroup.xa j : QuaternionGroup n)⁻¹ = .xa (n + j) := rfl
      rw [h1, DihedralGroup.inv_sr]
      simp only [QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_xa, DihedralGroup.sr_mul_sr,
        DihedralGroup.r_mul_sr, swap]
      congr 1
      ring
  · unfold Function.Bijective Function.Injective Function.Surjective; decide
  · unfold Function.Bijective Function.Injective Function.Surjective; decide
  · intro n i
    refine ⟨?_, by rw [sq, DihedralGroup.sr_mul_self]⟩
    rw [sq, QuaternionGroup.xa_mul_xa]
    congr 1
    ring

/-! ### A subgroup of every divisor order -/

abbrev A4 := alternatingGroup (Fin 4)

lemma cardA4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

lemma noSix (H : Subgroup A4) : Nat.card H ≠ 6 := by
  intro h
  have size := H.card_mul_index
  rw [h, cardA4] at size
  have idx : H.index = 2 := by omega
  have sq : ∀ x : A4, x * x ∈ H := fun x => mul_self_mem_of_index_two idx x
  have nine : (Finset.univ.image (fun x : A4 => x * x)).card = 9 := by decide
  have le : ((Finset.univ.image (fun x : A4 => x * x) : Finset A4) : Set A4).ncard ≤
      (H : Set A4).ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact sq y
  rw [Set.ncard_coe_finset, nine] at le
  change 9 ≤ Nat.card H at le
  omega

/-- grp.zoo.false-subgroup-of-every-divisor-order.witness -/
theorem divisor_order :
    Nat.card A4 = 12 ∧ (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d) ∧
    (∀ t s : A4, orderOf t = 3 → orderOf s = 2 →
      Subgroup.closure {t, s} = ⊤ ∧
      zpowers t ⊓ zpowers s = ⊥ ∧
      ((zpowers t : Set A4) * (zpowers s : Set A4)).ncard = 6 ∧
      normalizer (zpowers t : Set A4) = zpowers t ∧
      (∃ x ∈ (zpowers t : Set A4) * (zpowers s : Set A4),
        ∃ y ∈ (zpowers t : Set A4) * (zpowers s : Set A4),
          x * y ∉ (zpowers t : Set A4) * (zpowers s : Set A4))) ∧
    (∀ x ∈ {x : A4 | orderOf x = 2}, ∀ t : A4, orderOf t = 3 →
      x ∉ normalizer (zpowers t : Set A4)) := by
  have norm : ∀ t : A4, orderOf t = 3 → normalizer (zpowers t : Set A4) = zpowers t := by
    intro t ht
    have t3 : t ^ 3 = 1 := ht ▸ pow_orderOf_eq_one t
    have t1 : t ≠ 1 := by
      intro h; rw [h, orderOf_one] at ht; omega
    have mem : ∀ y : A4, y ∈ zpowers t ↔ y = 1 ∨ y = t ∨ y = t * t := by
      intro y
      rw [← (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers,
        (isOfFinOrder_of_finite t).mem_powers_iff_mem_range_orderOf, ht]
      simp [Finset.range_add_one, pow_two, eq_comm]
      tauto
    have key : ∀ t g : A4, t ^ 3 = 1 → t ≠ 1 →
        (g * t * g⁻¹ = 1 ∨ g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t * t) → g = 1 ∨ g = t ∨ g = t * t := by
      decide
    refine le_antisymm (fun g hg => ?_) le_normalizer
    have h := (mem_normalizer_iff.mp hg t).mp (mem_zpowers t)
    exact (mem g).mpr (key t g t3 t1 ((mem _).mp h))
  refine ⟨cardA4, noSix, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨H, hH⟩ := h A4 6 (by rw [cardA4]; norm_num)
    exact noSix H hH
  · intro t s ht hs
    have disj : zpowers t ⊓ zpowers s = ⊥ := by
      refine (disjoint_of_coprime_natCard ?_).eq_bot
      rw [Nat.card_zpowers, Nat.card_zpowers, ht, hs]; decide
    have six : ((zpowers t : Set A4) * (zpowers s : Set A4)).ncard = 6 := by
      have inj := mul_injective_of_disjoint (disjoint_iff.mpr disj)
      have : (zpowers t : Set A4) * (zpowers s : Set A4) =
          Set.range (fun g : zpowers t × zpowers s => (g.1 : A4) * g.2) := by
        ext x
        rw [Set.mem_mul]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        · rintro ⟨⟨a, b⟩, rfl⟩
          exact ⟨a, a.2, b, b.2, rfl⟩
      rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_prod,
        Nat.card_zpowers, Nat.card_zpowers, ht, hs]
    refine ⟨?_, disj, six, norm t ht, ?_⟩
    · set K := Subgroup.closure {t, s}
      have d3 : 3 ∣ Nat.card K := by
        rw [← ht]; exact orderOf_dvd_natCard _ (subset_closure (by simp))
      have d2 : 2 ∣ Nat.card K := by
        rw [← hs]; exact orderOf_dvd_natCard _ (subset_closure (by simp))
      have d12 : Nat.card K ∣ 12 := cardA4 ▸ card_subgroup_dvd_card K
      have pos : 0 < Nat.card K := Nat.card_pos
      have le := Nat.le_of_dvd (by norm_num) d12
      have n6 := noSix K
      apply eq_top_of_card_eq
      rw [cardA4]
      omega
    · by_contra h
      push Not at h
      let M : Submonoid A4 :=
        { carrier := (zpowers t : Set A4) * (zpowers s : Set A4)
          one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one _⟩
          mul_mem' := fun hx hy => h _ hx _ hy }
      let H : Subgroup A4 :=
        { M with
          inv_mem' := fun {x} hx => by
            have e : x⁻¹ = x ^ (orderOf x - 1) := by
              refine inv_eq_of_mul_eq_one_right ?_
              rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
            show x⁻¹ ∈ M
            rw [e]
            exact pow_mem (show x ∈ M from hx) _ }
      exact noSix H (by
        change Nat.card ((zpowers t : Set A4) * (zpowers s : Set A4) : Set A4) = 6
        rw [Nat.card_coe_set_eq, six])
  · intro x hx t ht hn
    rw [norm t ht] at hn
    have := orderOf_dvd_natCard _ hn
    rw [Nat.card_zpowers, ht, show orderOf x = 2 from hx] at this
    omega

/-! ### Simple groups of prime order -/

/-- grp.zoo.false-simple-groups-have-prime-order.witness -/
theorem simple_not_prime :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧ Nat.card (alternatingGroup (Fin 5)) = 60 ∧
    ¬ (Nat.card (alternatingGroup (Fin 5))).Prime ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], (Nat.card G).Prime) ∧
    (∀ (G : Type) [CommGroup G] [Finite G], (∀ H : Subgroup G, H.Normal) ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p) ∧
    (∀ (G : Type) [CommGroup G] [Finite G] [IsSimpleGroup G], (Nat.card G).Prime) ∧
    (∀ d ∈ ([2, 3, 4, 5, 6, 10, 12] : List ℕ),
      (∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = d) ∧
      ∀ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = d → ¬ H.Normal) ∧
    (∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a) ∧
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], (∃ a b : G, a * b ≠ b * a) →
      60 ≤ Nat.card G) := by
  have simple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have c60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have np : ¬ (Nat.card (alternatingGroup (Fin 5))).Prime := by rw [c60]; norm_num
  refine ⟨simple, c60, np, fun h => np (h _), ?_, fun G _ _ _ => IsSimpleGroup.prime_card, ?_, ?_, ?_⟩
  · intro G _ _
    refine ⟨fun H => inferInstance, fun p hp hd => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
    exact ⟨zpowers x, inferInstance, by rw [Nat.card_zpowers, hx]⟩
  · intro d hd
    constructor
    · have tab : ∀ i : Fin 9, ∃ H : Subgroup (alternatingGroup (Fin 5)),
          Nat.card H = (![1,2,3,4,5,6,10,12,60] : Fin 9 → ℕ) i := by
        intro i
        have ne : (![1,15,10,5,6,10,6,5,1] : Fin 9 → ℕ) i ≠ 0 := by revert i; decide
        have h := Arche.Lessons.Astra.ZooA5AndS51.Subgroups.table i
        obtain ⟨H, hH⟩ := Set.nonempty_of_ncard_ne_zero (h.trans_ne ne)
        exact ⟨H, hH⟩
      fin_cases hd
      · exact tab 1
      · exact tab 2
      · exact tab 3
      · exact tab 4
      · exact tab 5
      · exact tab 6
      · exact tab 7
    · intro H hH hn
      rcases hn.eq_bot_or_eq_top with rfl | rfl
      · rw [card_bot] at hH
        subst hH
        simp at hd
      · rw [card_top, c60] at hH
        subst hH
        simp at hd
  · let a : alternatingGroup (Fin 5) := ⟨c[0,1,2], by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let b : alternatingGroup (Fin 5) := ⟨c[2,3,4], by
      rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    exact ⟨a, b, by decide +kernel⟩
  · intro G _ _ _ ⟨a, b, hab⟩
    by_contra! h
    exact hab ((Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty.by_families h).2.2 a b)

/-! ### Simple groups neither cyclic nor alternating -/

abbrev L7 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)

/-- grp.zoo.false-simple-groups-are-cyclic-or-alternating.witness -/
theorem psl27 :
    IsSimpleGroup L7 ∧ Nat.card L7 = 168 ∧ 168 = 2 ^ 3 * 3 * 7 ∧ ¬ (168 : ℕ).Prime ∧
    (∀ n : ℕ, n.factorial / 2 ≠ 168) ∧
    (Nat.factorial 5 / 2 = 60 ∧ Nat.factorial 6 / 2 = 360) ∧
    StrictMonoOn (fun n : ℕ => n.factorial / 2) (Set.Ici 1) ∧
    (∀ (p : ℕ), p.Prime → IsEmpty (L7 ≃* Multiplicative (ZMod p))) ∧
    (∀ n : ℕ, IsEmpty (L7 ≃* alternatingGroup (Fin n))) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      (IsCyclic G ∧ (Nat.card G).Prime) ∨ ∃ n, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))) ∧
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], (∃ a b : G, a * b ≠ b * a) →
      60 < Nat.card G → 168 ≤ Nat.card G) ∧
    (∃ a b : L7, a * b ≠ b * a) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have simple : IsSimpleGroup L7 :=
    (Arche.Lessons.Astra.LinearPslSimple1.Transvection.psl2_simple (F := ZMod 7)
      (by rw [ENat.card_eq_coe_fintype_card, ZMod.card]; decide)).2
  have c : Nat.card L7 = 168 := Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven.seven.1
  have np : ¬ (168 : ℕ).Prime := by norm_num
  have fac : ∀ n : ℕ, n.factorial / 2 ≠ 168 := by
    intro n
    rcases lt_or_ge n 6 with h | h
    · interval_cases n <;> decide
    · have : Nat.factorial 6 ≤ n.factorial := Nat.factorial_le h
      have e : Nat.factorial 6 = 720 := rfl
      omega
  have notcyc : ∀ (p : ℕ), p.Prime → IsEmpty (L7 ≃* Multiplicative (ZMod p)) := by
    intro p hp
    refine ⟨fun e => np ?_⟩
    have h := Nat.card_congr e.toEquiv
    rw [c, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
    exact h ▸ hp
  have notalt : ∀ n : ℕ, IsEmpty (L7 ≃* alternatingGroup (Fin n)) := by
    intro n
    refine ⟨fun e => ?_⟩
    have h := Nat.card_congr e.toEquiv
    rw [c] at h
    rcases lt_or_ge n 2 with hn | hn
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      rw [Nat.card_unique] at h
      omega
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      rw [nat_card_alternatingGroup, Nat.card_fin] at h
      exact fac n h.symm
  have nab : ∃ a b : L7, a * b ≠ b * a := by
    by_contra! h
    let : CommGroup L7 := { (inferInstance : Group L7) with mul_comm := h }
    have := IsSimpleGroup.prime_card (α := L7)
    rw [c] at this
    exact np this
  refine ⟨simple, c, by norm_num, np, fac, ⟨rfl, rfl⟩, ?_, notcyc, notalt, ?_, ?_, nab⟩
  · refine strictMonoOn_of_lt_add_one Set.ordConnected_Ici fun n _ hn _ => ?_
    have h1 : 1 ≤ n := hn
    have hf : n.factorial * 2 ≤ (n + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.factorial_pos n
    show n.factorial / 2 < (n + 1).factorial / 2
    omega
  · intro h
    rcases h L7 with ⟨-, hp⟩ | ⟨n, -, ⟨e⟩⟩
    · rw [c] at hp; exact np hp
    · exact (notalt n).false e
  · intro G _ _ _ na h
    by_contra! hlt
    rcases (Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Sieve.certificate.{0}).1
      G na (by omega) with h' | h' <;> omega

/-! ### PSL₂ over the fields of two and three elements -/

abbrev S2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)
abbrev P2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)
abbrev S3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev P3 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)

def pr : S3 →* P3 := QuotientGroup.mk' (center S3)

def point (w : Fin 2 → ZMod 3) : Fin 4 :=
  if w 1 = 0 then 0 else if w 0 = 0 then 1 else if w 0 = w 1 then 2 else 3

def act (g : S3) (i : Fin 4) : Fin 4 :=
  point (g.1.mulVec ((![![1, 0], ![0, 1], ![1, 1], ![1, 2]] : Fin 4 → Fin 2 → ZMod 3) i))

lemma act_inv : ∀ (g : S3) (i : Fin 4), act g⁻¹ (act g i) = i := by decide +kernel

lemma act_mul : ∀ (g h : S3) (i : Fin 4), act (g * h) i = act g (act h i) := by decide +kernel

def perm : S3 →* Equiv.Perm (Fin 4) :=
  MonoidHom.mk' (fun g => ⟨act g, act g⁻¹, act_inv g, fun i => by simpa using act_inv g⁻¹ i⟩)
    (fun g h => Equiv.ext fun i => act_mul g h i)

lemma perm_even : ∀ g : S3, Equiv.Perm.sign (perm g) = 1 := by decide +kernel

def rho : S3 →* alternatingGroup (Fin 4) :=
  perm.codRestrict _ (fun g => Equiv.Perm.mem_alternatingGroup.mpr (perm_even g))

lemma rho_sur : ∀ σ : alternatingGroup (Fin 4), ∃ g : S3, rho g = σ := by decide +kernel

lemma rho_ker_iff : ∀ g : S3, rho g = 1 ↔ g = 1 ∨ g = -1 := by decide +kernel

lemma center3 : ∀ g : S3, g ∈ center S3 ↔ g = 1 ∨ g = -1 := by
  have h : ∀ g : S3, (∀ h : S3, h * g = g * h) ↔ g = 1 ∨ g = -1 := by decide +kernel
  intro g
  rw [mem_center_iff]
  exact h g

lemma rho_ker : rho.ker = center S3 := by
  ext g
  rw [MonoidHom.mem_ker, rho_ker_iff, center3]

noncomputable def iso3 : P3 ≃* alternatingGroup (Fin 4) :=
  (QuotientGroup.quotientMulEquivOfEq rho_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective rho rho_sur)

lemma iso3_pr (g : S3) : iso3 (pr g) = rho g := rfl

lemma conj_pr (g h : S3) : IsConj (pr g) (pr h) ↔ ∃ c : S3, rho c * rho g * (rho c)⁻¹ = rho h := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
    have := congrArg iso3 hc
    rw [map_mul, map_mul, map_inv] at this
    exact ⟨c, this⟩
  · rintro ⟨c, hc⟩
    refine ⟨pr c, iso3.injective ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc

lemma hasClasses_map {G H : Type} [Group G] [Group H] (e : G ≃* H) {k : ℕ} {m : Fin k → ℕ}
    (h : HasClasses G m) : HasClasses H m := by
  obtain ⟨r, u, s⟩ := h
  have conj : ∀ a b : G, IsConj (e a) (e b) ↔ IsConj a b := by
    intro a b
    constructor
    · intro h
      simpa using e.symm.toMonoidHom.map_isConj h
    · intro h
      exact e.toMonoidHom.map_isConj h
  refine ⟨fun i => e (r i), fun x => ?_, fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    simpa only [conj] using u y
  · rw [← s i]
    have : (ConjClasses.mk (e (r i))).carrier = e '' (ConjClasses.mk (r i)).carrier := by
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.injective.mem_set_image, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        ConjClasses.mk_eq_mk_iff_isConj, conj]
    rw [this, Nat.card_image_of_injective e.injective]

lemma a4_classes : HasClasses (alternatingGroup (Fin 4)) ![1, 3, 4, 4] :=
  hasClasses_of _ ![1, rho ⟨!![0, 2; 1, 0], by decide⟩, rho ⟨!![1, 1; 0, 1], by decide⟩,
    rho ⟨!![1, 2; 0, 1], by decide⟩] (by decide +kernel) (by decide +kernel)

def quat : Subgroup S3 where
  carrier := {g | g = 1 ∨ g = -1 ∨ Matrix.trace g.1 = 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : S3, (a = 1 ∨ a = -1 ∨ Matrix.trace a.1 = 0) →
        (b = 1 ∨ b = -1 ∨ Matrix.trace b.1 = 0) →
        (a * b = 1 ∨ a * b = -1 ∨ Matrix.trace (a * b).1 = 0) := by decide +kernel
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ a : S3, (a = 1 ∨ a = -1 ∨ Matrix.trace a.1 = 0) →
        (a⁻¹ = 1 ∨ a⁻¹ = -1 ∨ Matrix.trace a⁻¹.1 = 0) := by decide +kernel
    exact fun {a} ha => h a ha

instance : DecidablePred (· ∈ quat) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = -1 ∨ Matrix.trace g.1 = 0))

lemma quat_normal : quat.Normal := by
  have h : ∀ a c : S3, a ∈ quat → c * a * c⁻¹ ∈ quat := by decide +kernel
  exact ⟨fun a ha c => h a c ha⟩

def qx : S3 := ⟨!![0, 2; 1, 0], by decide⟩
def qy : S3 := ⟨!![1, 1; 1, 2], by decide⟩

def qhom : QuaternionGroup 2 →* S3 :=
  MonoidHom.mk' (fun g => match g with
    | .a i => qx ^ (show Fin 4 from i).val
    | .xa i => qy * qx ^ (show Fin 4 from i).val) (by decide +kernel)

lemma qhom_inj : Function.Injective qhom := by
  unfold Function.Injective; decide +kernel

lemma qhom_range : qhom.range = quat := by
  have h : ∀ g : S3, (∃ x, qhom x = g) ↔ g ∈ quat := by decide +kernel
  ext g
  exact h g

noncomputable def nat2 : Subgroup S2 where
  carrier := {g | g ^ 3 = 1}
  one_mem' := one_pow _
  mul_mem' := by
    have h : ∀ a b : S2, a ^ 3 = 1 → b ^ 3 = 1 → (a * b) ^ 3 = 1 := by decide +kernel
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    intro a ha
    show a⁻¹ ^ 3 = 1
    rw [inv_pow, show a ^ 3 = 1 from ha, inv_one]

set_option maxHeartbeats 1000000 in
/-- grp.zoo.false-psl2-always-simple.witness -/
theorem psl2 :
    ¬ (∀ p : ℕ, p.Prime → IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) ∧
    -- p = 3
    ((∀ g : S3, g ∈ center S3 ↔ g = 1 ∨ g = -1) ∧
      Nonempty (P3 ≃* alternatingGroup (Fin 4)) ∧ Nat.card P3 = 12 ∧
      (∃ V : Subgroup P3, V.Normal ∧ Nat.card V = 4) ∧ ¬ IsSimpleGroup P3) ∧
    -- p = 2
    (center S2 = ⊥ ∧ Nonempty (P2 ≃* S2) ∧
      Nonempty (S2 ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ∧ Nat.card P2 = 6 ∧
      (∃ N : Subgroup P2, N.Normal ∧ Nat.card N = 3) ∧ ¬ IsSimpleGroup P2) ∧
    -- the classes of PSL₂(F₃)
    (HasClasses P3 ![1, 3, 4, 4] ∧
      {g : S3 | Matrix.trace g.1 = 0}.ncard = 6 ∧
      (pr '' {g : S3 | Matrix.trace g.1 = 0}).ncard = 3 ∧
      (∀ g : S3, Matrix.trace g.1 = 0 →
        (ConjClasses.mk (pr g)).carrier = pr '' {g : S3 | Matrix.trace g.1 = 0}) ∧
      {g : S3 | (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) ∧ g ≠ 1 ∧ g ≠ -1}.ncard = 16 ∧
      (∃ a b : P3, ¬ IsConj a b ∧ (ConjClasses.mk a).carrier.ncard = 4 ∧
        (ConjClasses.mk b).carrier.ncard = 4 ∧
        pr '' {g : S3 | (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) ∧ g ≠ 1 ∧ g ≠ -1} =
          (ConjClasses.mk a).carrier ∪ (ConjClasses.mk b).carrier) ∧
      1 + 3 = 4 ∧ 4 ∣ 12 ∧
      (∃ Q : Subgroup S3, (∀ g, g ∈ Q ↔ g = 1 ∨ g = -1 ∨ Matrix.trace g.1 = 0) ∧
        Nonempty (QuaternionGroup 2 ≃* Q) ∧ (Q.map pr).Normal ∧ Nat.card (Q.map pr) = 4 ∧
        (Q.map pr : Set P3) = insert 1 (pr '' {g : S3 | Matrix.trace g.1 = 0}))) ∧
    -- four elements or more
    (∀ (F : Type) [Field F], 4 ≤ ENat.card F →
      IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) := by
  have c12 : Nat.card P3 = 12 := by
    rw [Nat.card_congr iso3.toEquiv]; exact cardA4
  have prsur : Function.Surjective pr := QuotientGroup.mk'_surjective _
  have prq : (quat.map pr : Set P3) = insert 1 (pr '' {g : S3 | Matrix.trace g.1 = 0}) := by
    have one : pr (-1) = 1 := (QuotientGroup.eq_one_iff _).mpr ((center3 _).mpr (Or.inr rfl))
    rw [coe_map]
    ext x
    constructor
    · rintro ⟨g, hg | hg | hg, rfl⟩
      · exact Or.inl (by rw [hg, map_one])
      · exact Or.inl (by rw [hg, one])
      · exact Or.inr ⟨g, hg, rfl⟩
    · rintro (rfl | ⟨g, hg, rfl⟩)
      · exact ⟨1, Or.inl rfl, map_one _⟩
      · exact ⟨g, Or.inr (Or.inr hg), rfl⟩
  have img : ∀ T : Set S3, (pr '' T).ncard = (rho '' T).ncard := by
    intro T
    have : rho '' T = iso3 '' (pr '' T) := by
      rw [Set.image_image]; rfl
    rw [this, Set.ncard_image_of_injective _ iso3.injective]
  have c4 : Nat.card (quat.map pr) = 4 := by
    have e : (quat.map pr).map iso3.toMonoidHom = quat.map rho := by
      rw [map_map]; rfl
    have h1 : Nat.card (quat.map rho) = Nat.card (quat.map pr) := by
      rw [← e]; exact card_map_of_injective iso3.injective
    have h2 : ((quat.map rho : Subgroup _) : Set (alternatingGroup (Fin 4))) =
        ↑((Finset.univ.filter (· ∈ quat)).image rho) := by
      rw [coe_map, Finset.coe_image, Finset.coe_filter]
      simp
    have h3 : ((Finset.univ.filter (· ∈ quat)).image rho).card = 4 := by decide +kernel
    rw [← h1]
    change Nat.card ((quat.map rho : Subgroup _) : Set (alternatingGroup (Fin 4))) = 4
    rw [h2, Nat.card_coe_set_eq, Set.ncard_coe_finset, h3]
  have qn : (quat.map pr).Normal := quat_normal.map pr prsur
  have ns3 : ¬ IsSimpleGroup P3 := by
    intro h
    rcases qn.eq_bot_or_eq_top with h' | h'
    · rw [h', card_bot] at c4; omega
    · rw [h', card_top, c12] at c4; omega
  have z2 : center S2 = ⊥ := by
    have h : ∀ g : S2, (∀ h : S2, h * g = g * h) → g = 1 := by decide +kernel
    exact eq_bot_iff.mpr fun g hg => mem_bot.mpr (h g (mem_center_iff.mp hg))
  let e2 : P2 ≃* S2 := (QuotientGroup.quotientMulEquivOfEq z2).trans QuotientGroup.quotientBot
  have c6 : Nat.card P2 = 6 := by
    rw [Nat.card_congr e2.toEquiv, Nat.card_eq_fintype_card]
    decide +kernel
  have gl : Function.Bijective (Matrix.SpecialLinearGroup.toGL : S2 →* _) := by
    refine ⟨Matrix.SpecialLinearGroup.toGL_injective, fun g => ?_⟩
    have hd : g.1.det = 1 := by
      have u : IsUnit g.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
      have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h _ u.ne_zero
    exact ⟨⟨g.1, hd⟩, Units.ext rfl⟩
  have three : Nat.card (nat2.map e2.symm.toMonoidHom) = 3 := by
    rw [card_map_of_injective e2.symm.injective]
    have h : (nat2 : Set S2) = ↑(Finset.univ.filter (fun g : S2 => g ^ 3 = 1)) := by
      rw [Finset.coe_filter]
      ext g
      simp [nat2]
    have h3 : (Finset.univ.filter (fun g : S2 => g ^ 3 = 1)).card = 3 := by decide +kernel
    change Nat.card (nat2 : Set S2) = 3
    rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset, h3]
  have nn : nat2.Normal := by
    refine ⟨fun a ha c => ?_⟩
    show (c * a * c⁻¹) ^ 3 = 1
    rw [conj_pow, show a ^ 3 = 1 from ha, mul_one, mul_inv_cancel]
  have nn' : (nat2.map e2.symm.toMonoidHom).Normal := nn.map _ e2.symm.surjective
  have ns2 : ¬ IsSimpleGroup P2 := by
    intro h
    rcases nn'.eq_bot_or_eq_top with h' | h'
    · rw [h', card_bot] at three; omega
    · rw [h', card_top, c6] at three; omega
  have t0 : {g : S3 | Matrix.trace g.1 = 0}.ncard = 6 := by
    have h : (Finset.univ.filter (fun g : S3 => Matrix.trace g.1 = 0)).card = 6 := by decide +kernel
    rw [← h, ← Set.ncard_coe_finset, Finset.coe_filter]
    simp
  have t1 : {g : S3 | (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) ∧ g ≠ 1 ∧ g ≠ -1}.ncard = 16 := by
    have h : (Finset.univ.filter (fun g : S3 =>
        (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) ∧ g ≠ 1 ∧ g ≠ -1)).card = 16 := by
      decide +kernel
    rw [← h, ← Set.ncard_coe_finset, Finset.coe_filter]
    simp
  have i0 : (pr '' {g : S3 | Matrix.trace g.1 = 0}).ncard = 3 := by
    have h : ((Finset.univ.filter (fun g : S3 => Matrix.trace g.1 = 0)).image rho).card = 3 := by
      decide +kernel
    rw [img]
    refine Eq.trans ?_ h
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_filter]
    simp
  have mem : ∀ (g : S3) (x : P3), x ∈ (ConjClasses.mk (pr g)).carrier ↔ IsConj (pr g) x := by
    intro g x
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
  have k0 : ∀ g : S3, Matrix.trace g.1 = 0 →
      (ConjClasses.mk (pr g)).carrier = pr '' {g : S3 | Matrix.trace g.1 = 0} := by
    have a : ∀ g h : S3, Matrix.trace g.1 = 0 → Matrix.trace h.1 = 0 →
        ∃ c : S3, rho c * rho g * (rho c)⁻¹ = rho h := by decide +kernel
    have b : ∀ g c : S3, Matrix.trace g.1 = 0 → Matrix.trace (c * g * c⁻¹).1 = 0 := by
      decide +kernel
    intro g hg
    ext x
    rw [mem]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      obtain ⟨c, rfl⟩ := prsur c
      exact ⟨c * g * c⁻¹, b g c hg, by rw [← hc, map_mul, map_mul, map_inv]⟩
    · rintro ⟨h, hh, rfl⟩
      exact (conj_pr _ _).mpr (a g h hg hh)
  let u : S3 := ⟨!![1, 1; 0, 1], by decide⟩
  let w : S3 := ⟨!![1, 2; 0, 1], by decide⟩
  have size4 : ∀ g : S3, g = u ∨ g = w → (ConjClasses.mk (pr g)).carrier.ncard = 4 := by
    have h : (Finset.univ.image (fun c : S3 => rho c * rho u * (rho c)⁻¹)).card = 4 ∧
        (Finset.univ.image (fun c : S3 => rho c * rho w * (rho c)⁻¹)).card = 4 := by decide +kernel
    intro g hg
    have h' : (Finset.univ.image (fun c : S3 => rho c * rho g * (rho c)⁻¹)).card = 4 := by
      rcases hg with rfl | rfl
      exacts [h.1, h.2]
    have e : (ConjClasses.mk (pr g)).carrier =
        pr '' Set.range (fun c : S3 => c * g * c⁻¹) := by
      ext x
      rw [mem, isConj_iff]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨c, rfl⟩ := prsur c
        exact ⟨_, ⟨c, rfl⟩, by rw [← hc, map_mul, map_mul, map_inv]⟩
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨pr c, by rw [map_mul, map_mul, map_inv]⟩
    rw [e, img]
    have set_eq : rho '' Set.range (fun c : S3 => c * g * c⁻¹) =
        ((Finset.univ.image (fun c : S3 => rho c * rho g * (rho c)⁻¹) :
          Finset (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4))) := by
      ext x
      simp only [Set.mem_image, Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, by simp only [map_mul, map_inv]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨_, ⟨c, rfl⟩, by simp only [map_mul, map_inv]⟩
    rw [set_eq]
    exact (Set.ncard_coe_finset _).trans h'
  have two : ∃ a b : P3, ¬ IsConj a b ∧ (ConjClasses.mk a).carrier.ncard = 4 ∧
      (ConjClasses.mk b).carrier.ncard = 4 ∧
      pr '' {g : S3 | (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) ∧ g ≠ 1 ∧ g ≠ -1} =
        (ConjClasses.mk a).carrier ∪ (ConjClasses.mk b).carrier := by
    refine ⟨pr u, pr w, ?_, size4 u (Or.inl rfl), size4 w (Or.inr rfl), ?_⟩
    · have h : ¬ ∃ c : S3, rho c * rho u * (rho c)⁻¹ = rho w := by decide +kernel
      exact fun hc => h ((conj_pr _ _).mp hc)
    · have a : ∀ g : S3, (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) → g ≠ 1 → g ≠ -1 →
          (∃ c : S3, rho c * rho u * (rho c)⁻¹ = rho g) ∨
          (∃ c : S3, rho c * rho w * (rho c)⁻¹ = rho g) := by decide +kernel
      have b : ∀ g : S3, g = u ∨ g = w → ∀ c : S3, ∃ h : S3,
          ((Matrix.trace h.1 = 1 ∨ Matrix.trace h.1 = -1) ∧ h ≠ 1 ∧ h ≠ -1) ∧
          h = c * g * c⁻¹ := by
        have good : ∀ g : S3, (∀ c : S3,
              (Matrix.trace (c * g * c⁻¹).1 = 1 ∨ Matrix.trace (c * g * c⁻¹).1 = -1) ∧
              c * g * c⁻¹ ≠ 1 ∧ c * g * c⁻¹ ≠ -1) → ∀ c : S3, ∃ h : S3,
            ((Matrix.trace h.1 = 1 ∨ Matrix.trace h.1 = -1) ∧ h ≠ 1 ∧ h ≠ -1) ∧
            h = c * g * c⁻¹ := fun g hg c => ⟨_, hg c, rfl⟩
        have bu : ∀ c : S3, (Matrix.trace (c * u * c⁻¹).1 = 1 ∨ Matrix.trace (c * u * c⁻¹).1 = -1) ∧
            c * u * c⁻¹ ≠ 1 ∧ c * u * c⁻¹ ≠ -1 := by decide +kernel
        have bw : ∀ c : S3, (Matrix.trace (c * w * c⁻¹).1 = 1 ∨ Matrix.trace (c * w * c⁻¹).1 = -1) ∧
            c * w * c⁻¹ ≠ 1 ∧ c * w * c⁻¹ ≠ -1 := by decide +kernel
        rintro g (rfl | rfl)
        exacts [good _ bu, good _ bw]
      have back : ∀ g : S3, g = u ∨ g = w → ∀ x, x ∈ (ConjClasses.mk (pr g)).carrier →
          x ∈ pr '' {g : S3 | (Matrix.trace g.1 = 1 ∨ Matrix.trace g.1 = -1) ∧ g ≠ 1 ∧ g ≠ -1} := by
        intro g hg x hx
        obtain ⟨c, hc⟩ := isConj_iff.mp ((mem _ _).mp hx)
        obtain ⟨c, rfl⟩ := prsur c
        obtain ⟨h, hh, e⟩ := b g hg c
        exact ⟨h, hh, by rw [e, ← hc, map_mul, map_mul, map_inv]⟩
      ext x
      constructor
      · rintro ⟨g, ⟨ht, h1, h2⟩, rfl⟩
        rcases a g ht h1 h2 with h | h
        · exact Or.inl ((mem _ _).mpr ((conj_pr _ _).mpr h))
        · exact Or.inr ((mem _ _).mpr ((conj_pr _ _).mpr h))
      · rintro (hx | hx)
        · exact back u (Or.inl rfl) x hx
        · exact back w (Or.inr rfl) x hx
  refine ⟨fun h => ns3 (h 3 (by norm_num)),
    ⟨center3, ⟨iso3⟩, c12, ⟨_, qn, c4⟩, ns3⟩,
    ⟨z2, ⟨e2⟩, ⟨MulEquiv.ofBijective _ gl⟩, c6, ⟨_, nn', three⟩, ns2⟩,
    ⟨hasClasses_map iso3.symm a4_classes, t0, i0, k0, t1, two, rfl, by norm_num,
      quat, fun g => Iff.rfl, ⟨(MonoidHom.ofInjective qhom_inj).trans
        (MulEquiv.subgroupCongr qhom_range)⟩, qn, c4, prq⟩, ?_⟩
  intro F _ hF
  exact (Arche.Lessons.Astra.LinearPslSimple1.Transvection.psl2_simple (F := F) hF).2

end Arche.Lessons.Sol.L8.B6
