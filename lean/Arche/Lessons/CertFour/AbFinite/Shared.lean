import Mathlib

/-! Definitions and auxiliary steps shared by the certificates of this folder. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.Shared

open Subgroup
open scoped Pointwise

universe u v

/-- `G` is the internal direct product of `H` and `K`: both are normal, `HK = G` and
`H ∩ K = 1` (grp.products.internal-direct-product). -/
def InternalProduct {G : Type u} [Group G] (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ (H : Set G) * (K : Set G) = Set.univ ∧ H ⊓ K = ⊥

/-- `A[m] = {a : a ^ m = 1}`. -/
def killed (A : Type u) [CommGroup A] (m : ℕ) : Subgroup A := (powMonoidHom m : A →* A).ker

/-- `A^m = {a ^ m : a ∈ A}`. -/
def powers (A : Type u) [CommGroup A] (m : ℕ) : Subgroup A := (powMonoidHom m : A →* A).range

/-- `m` is the largest element order of `G`: every element has finite order, and `m` is the
largest member of the set of element orders. -/
def IsLargestOrder (G : Type u) [Group G] (m : ℕ) : Prop :=
  (∀ g : G, IsOfFinOrder g) ∧ IsGreatest (Set.range (orderOf : G → ℕ)) m

/-- If `p` divides `|x|`, the power `x ^ (|x| / p)` has order `p` (grp.foundations.order-of-power). -/
theorem order_power_eq {G : Type u} [Group G] {p : ℕ} (x : G)
    (h0 : orderOf x ≠ 0) (h : p ∣ orderOf x) : orderOf (x ^ (orderOf x / p)) = p :=
  orderOf_pow_orderOf_div h0 h

theorem card_zpowers_eq {G : Type u} [Group G] {p : ℕ} {x : G} (h : orderOf x = p) :
    Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, h]

section
variable {A : Type u} [CommGroup A]

theorem mem_killed {m : ℕ} {a : A} : a ∈ killed A m ↔ a ^ m = 1 := by
  simp [killed, MonoidHom.mem_ker]

theorem mem_powers {m : ℕ} {a : A} : a ∈ powers A m ↔ ∃ b : A, b ^ m = a := by
  simp [powers]

/-- In an abelian group two subgroups with trivial intersection and full product. -/
theorem internal_of {H K : Subgroup A} (full : ∀ a : A, ∃ h ∈ H, ∃ k ∈ K, h * k = a)
    (meet : ∀ a ∈ H, a ∈ K → a = 1) : InternalProduct H K := by
  refine ⟨inferInstance, inferInstance, Set.eq_univ_of_forall fun a => ?_, ?_⟩
  · obtain ⟨h, hh, k, hk, e⟩ := full a
    exact ⟨h, hh, k, hk, e⟩
  · exact eq_bot_iff.mpr fun a ha => mem_bot.mpr (meet a ha.1 ha.2)

/-- With trivial intersection the products `hk` are distinct. -/
theorem mul_injective {H K : Subgroup A} (meet : H ⊓ K = ⊥) :
    Function.Injective (fun x : H × K => (x.1 : A) * (x.2 : A)) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ e
  simp only at e
  have e' : c⁻¹ * a = d * b⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, e]
  have m : c⁻¹ * a ∈ H ⊓ K := ⟨H.mul_mem (H.inv_mem hc) ha, e' ▸ K.mul_mem hd (K.inv_mem hb)⟩
  rw [meet, mem_bot] at m
  have ac : a = c := (inv_mul_eq_one.mp m).symm
  subst ac
  have bd : b = d := mul_left_cancel e
  subst bd
  rfl

/-- The multiplication map of an internal direct product is a bijection. -/
theorem InternalProduct.bijective {H K : Subgroup A} (h : InternalProduct H K) :
    Function.Bijective (fun x : H × K => (x.1 : A) * (x.2 : A)) := by
  refine ⟨mul_injective h.2.2.2, fun a => ?_⟩
  have : a ∈ (H : Set A) * (K : Set A) := h.2.2.1 ▸ Set.mem_univ a
  obtain ⟨x, hx, y, hy, e⟩ := this
  exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), e⟩

/-- The multiplication map is an isomorphism `H × K ≃* A`. -/
theorem InternalProduct.mulEquiv {H K : Subgroup A} (h : InternalProduct H K) :
    ∃ μ : H × K ≃* A, ∀ x, μ x = (x.1 : A) * (x.2 : A) := by
  let f : H × K →* A :=
    { toFun := fun x => (x.1 : A) * (x.2 : A)
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_mul_mul_comm] }
  exact ⟨MulEquiv.ofBijective f h.bijective, fun _ => rfl⟩

theorem InternalProduct.card {H K : Subgroup A} (h : InternalProduct H K) :
    Nat.card H * Nat.card K = Nat.card A := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ h.bijective)

/-- First isomorphism theorem and Lagrange for the power map: `|A[m]| |A^m| = |A|`
(grp.abelian.power-and-torsion-subgroups, part 3). -/
theorem card_killed_mul_card_powers (m : ℕ) :
    Nat.card (killed A m) * Nat.card (powers A m) = Nat.card A :=
  Subgroup.card_ker_mul_card_range _
end

section
variable {G : Type u} [CommGroup G] {ι : Type v} [Fintype ι]

/-- The homomorphism `C_m → G`, `c ↦ g`, for an element `g` of order `m`. -/
noncomputable def fromCyclic (g : G) : Multiplicative (ZMod (orderOf g)) →* G :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift (orderOf g) ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
      change Additive.ofMul (g ^ ((orderOf g : ℕ) : ℤ)) = 0
      rw [zpow_natCast, pow_orderOf_eq_one]; rfl⟩)

theorem fromCyclic_generator (g : G) : fromCyclic g (Multiplicative.ofAdd 1) = g := by
  have h := ZMod.lift_coe (orderOf g) (⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
      change Additive.ofMul (g ^ ((orderOf g : ℕ) : ℤ)) = 0
      rw [zpow_natCast, pow_orderOf_eq_one]; rfl⟩ : {f : ℤ →+ Additive G // f (orderOf g) = 0}) 1
  have h' := congrArg Additive.toMul h
  simpa [fromCyclic] using h'

/-- For elements `g i`: the homomorphism from the product of cyclic groups of orders `|g i|` that
sends the `i`-th generator to `g i`. It is a homomorphism because `G` is abelian. -/
noncomputable def fromCyclics (g : ι → G) : (∀ i, Multiplicative (ZMod (orderOf (g i)))) →* G where
  toFun x := ∏ i, fromCyclic (g i) (x i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

theorem fromCyclics_generator [DecidableEq ι] (g : ι → G) (i : ι) :
    fromCyclics g (Pi.mulSingle i (Multiplicative.ofAdd 1)) = g i := by
  change ∏ j, fromCyclic (g j) (Pi.mulSingle (M := fun j => Multiplicative (ZMod (orderOf (g j))))
    i (Multiplicative.ofAdd 1) j) = g i
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same, fromCyclic_generator]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, map_one]
  · simp

theorem fromCyclics_surjective (g : ι → G) (h : closure (Set.range g) = ⊤) :
    Function.Surjective (fromCyclics g) := by
  classical
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← h, closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨_, fromCyclics_generator g i⟩

/-- First isomorphism theorem and Lagrange: a group generated by elements `g i` of finite order is
finite, and its order divides the product of theirs (grp.abelian.torsion-generators-finite). -/
theorem card_dvd_prod_orderOf (g : ι → G) (fin : ∀ i, orderOf (g i) ≠ 0)
    (h : closure (Set.range g) = ⊤) : Finite G ∧ Nat.card G ∣ ∏ i, orderOf (g i) := by
  have : ∀ i, NeZero (orderOf (g i)) := fun i => ⟨fin i⟩
  have sur := fromCyclics_surjective g h
  have : ∀ i, Finite (Multiplicative (ZMod (orderOf (g i)))) := fun i =>
    inferInstanceAs (Finite (ZMod (orderOf (g i))))
  have F : Finite G := Finite.of_surjective _ sur
  refine ⟨F, ?_⟩
  have e : Nat.card (∀ i, Multiplicative (ZMod (orderOf (g i)))) = ∏ i, orderOf (g i) := by
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => Nat.card_zmod _
  rw [← e, ← Subgroup.card_ker_mul_card_of_surjective sur]
  exact Dvd.intro_left _ rfl

end

end Arche.Lessons.CertFour.AbFinite.Shared
