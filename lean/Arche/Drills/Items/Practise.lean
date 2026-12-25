import Mathlib

/-! Certificates for the drills of `practise`. Each question asks which of five listed facts opens
a problem. That choice is a judgement; what is proved here is the statement the problem asks for,
by the route its explanation names. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.Practise

/-- The criterion for equal cosets, in every group. -/
theorem coset_eq_iff {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    a • (H : Set G) = b • (H : Set G) ↔ a⁻¹ * b ∈ H := by
  constructor
  · intro e
    have hb : b ∈ a • (H : Set G) := by rw [e]; exact ⟨1, H.one_mem, by simp⟩
    simpa [Set.mem_smul_set_iff_inv_smul_mem] using hb
  · intro m
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    rw [← H.mul_mem_cancel_left m (y := b⁻¹ * x)]
    simp [mul_assoc]

/-- `practise/eight-and-fifteen`: subgroups with 8 and 15 elements meet only in `e`. The order of
`H ⊓ K` divides both orders. `G` may be infinite. -/
theorem eight_and_fifteen {G : Type*} [Group G] (H K : Subgroup G)
    (hH : Nat.card H = 8) (hK : Nat.card K = 15) :
    Nat.card (H ⊓ K : Subgroup G) ∣ 8 ∧ Nat.card (H ⊓ K : Subgroup G) ∣ 15 ∧
    ∀ x : G, x ∈ H ∧ x ∈ K ↔ x = 1 := by
  have h8 : Nat.card (H ⊓ K : Subgroup G) ∣ 8 := hH ▸ Subgroup.card_dvd_of_le inf_le_left
  have h15 : Nat.card (H ⊓ K : Subgroup G) ∣ 15 := hK ▸ Subgroup.card_dvd_of_le inf_le_right
  have h1 : Nat.card (H ⊓ K : Subgroup G) = 1 := Nat.dvd_one.mp (Nat.dvd_gcd h8 h15)
  have hb := Subgroup.card_eq_one.mp h1
  refine ⟨h8, h15, fun x => ?_⟩
  rw [← Subgroup.mem_inf, hb, Subgroup.mem_bot]

/-- `practise/name-does-not-matter`: if `aH = bH`, then `b = ah` with `h ∈ H`, and
`aHa⁻¹ = bHb⁻¹`. -/
theorem name_does_not_matter {G : Type*} [Group G] (H : Subgroup G) (a b : G)
    (e : a • (H : Set G) = b • (H : Set G)) :
    (∃ h ∈ H, b = a * h) ∧
    (fun x => a * x * a⁻¹) '' (H : Set G) = (fun x => b * x * b⁻¹) '' (H : Set G) := by
  have hm := (coset_eq_iff H a b).mp e
  refine ⟨⟨a⁻¹ * b, hm, by simp⟩, ?_⟩
  obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, b = a * h := ⟨a⁻¹ * b, hm, by simp⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h⁻¹ * x * h, H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh, by group⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h * x * h⁻¹, H.mul_mem (H.mul_mem hh hx) (H.inv_mem hh), by group⟩

/-- The word LEVEL, with `0, 1, 2` for the letters L, E, V. -/
def level : Fin 5 → Fin 3 := ![0, 1, 2, 1, 0]

/-- `practise/level`: the five marked letters have `120` orderings, each word that arises is read
from exactly `4` of them, and there are `30` words. -/
theorem level_words :
    Nat.card (Equiv.Perm (Fin 5)) = 120 ∧
    (∀ w ∈ Set.range (fun σ : Equiv.Perm (Fin 5) => level ∘ σ),
      Nat.card {σ : Equiv.Perm (Fin 5) // level ∘ σ = w} = 4) ∧
    Nat.card (Set.range (fun σ : Equiv.Perm (Fin 5) => level ∘ σ)) = 30 := by
  have c : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have base : Nat.card {σ : Equiv.Perm (Fin 5) // level ∘ σ = level} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have fib : ∀ w ∈ Set.range (fun σ : Equiv.Perm (Fin 5) => level ∘ σ),
      Nat.card {σ : Equiv.Perm (Fin 5) // level ∘ σ = w} = 4 := by
    rintro _ ⟨τ, rfl⟩
    rw [← base]
    refine Nat.card_congr ((Equiv.mulRight τ⁻¹).subtypeEquiv fun σ => ?_)
    constructor
    · intro h
      funext i
      simpa using congrFun h (τ⁻¹ i)
    · intro h
      funext i
      simpa using congrFun h (τ i)
  refine ⟨c, fib, ?_⟩
  have total := Nat.card_congr
    (Equiv.sigmaFiberEquiv (Set.rangeFactorization fun σ : Equiv.Perm (Fin 5) => level ∘ σ))
  rw [c, Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => 4)] at total
  · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at total
    rw [Nat.card_eq_fintype_card]; omega
  · intro w _
    rw [← fib w.1 w.2]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => Subtype.ext_iff)

/-- `practise/two-infinite-cosets`: for all `a`, `b` the map `x ↦ ba⁻¹x` is a bijection from `aH`
to `bH`, with inverse `y ↦ ab⁻¹y`. Neither infinity of `H` nor `aH ≠ bH` is used. -/
theorem two_infinite_cosets {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    Set.BijOn (fun x => b * a⁻¹ * x) (a • (H : Set G)) (b • (H : Set G)) ∧
    Set.InvOn (fun y => a * b⁻¹ * y) (fun x => b * a⁻¹ * x)
      (a • (H : Set G)) (b • (H : Set G)) := by
  have inv : Set.InvOn (fun y => a * b⁻¹ * y) (fun x => b * a⁻¹ * x)
      (a • (H : Set G)) (b • (H : Set G)) :=
    ⟨fun x _ => by simp [mul_assoc], fun x _ => by simp [mul_assoc]⟩
  refine ⟨inv.bijOn ?_ ?_, inv⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hh, by simp [mul_assoc]⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hh, by simp [mul_assoc]⟩

/-- `practise/index-two-both-sides`: if `H` has index 2 then `gH = Hg` for every `g`. If `g ∈ H`
both are `H`; if not, both are the complement of `H`. The proof uses only that there are two left
cosets and, by inversion, two right cosets. `G` may be infinite. -/
theorem index_two_both_sides {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) :
    (∀ g ∈ H, g • (H : Set G) = H ∧ MulOpposite.op g • (H : Set G) = H) ∧
    (∀ g ∉ H, g • (H : Set G) = (H : Set G)ᶜ ∧ MulOpposite.op g • (H : Set G) = (H : Set G)ᶜ) ∧
    ∀ g : G, g • (H : Set G) = MulOpposite.op g • (H : Set G) := by
  have key : ∀ g ∉ H, ∀ x, g⁻¹ * x ∈ H ↔ x ∉ H := by
    intro g hg x
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' ((1 : G) : G ⧸ H)).mp hi
    have ne : ∀ z : G, ((z : G ⧸ H) ≠ ((1 : G) : G ⧸ H)) ↔ z ∉ H := by
      intro z
      rw [Ne, eq_comm, QuotientGroup.eq]; simp
    constructor
    · intro h hx
      exact hg (by simpa using H.mul_mem hx (H.inv_mem h))
    · intro hx
      rw [← QuotientGroup.eq, hy _ ((ne g).mpr hg), hy _ ((ne x).mpr hx)]
  have A : ∀ g ∈ H, g • (H : Set G) = H ∧ MulOpposite.op g • (H : Set G) = H := by
    intro g hg
    constructor <;> ext x
    · simp [Set.mem_smul_set_iff_inv_smul_mem, H.mul_mem_cancel_left (H.inv_mem hg)]
    · simp [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv,
        H.mul_mem_cancel_right (H.inv_mem hg)]
  have B : ∀ g ∉ H,
      g • (H : Set G) = (H : Set G)ᶜ ∧ MulOpposite.op g • (H : Set G) = (H : Set G)ᶜ := by
    intro g hg
    constructor <;> ext x
    · simpa [Set.mem_smul_set_iff_inv_smul_mem] using key g hg x
    · have := key g⁻¹ (by simpa using hg) x⁻¹
      have e : x * g⁻¹ ∈ H ↔ g⁻¹⁻¹ * x⁻¹ ∈ H := by rw [← H.inv_mem_iff]; simp
      simp only [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv,
        op_smul_eq_mul, SetLike.mem_coe, Set.mem_compl_iff]
      rw [e, this, H.inv_mem_iff]
  refine ⟨A, B, fun g => ?_⟩
  by_cases hg : g ∈ H
  · rw [(A g hg).1, (A g hg).2]
  · rw [(B g hg).1, (B g hg).2]

/-- `practise/thirty-five-and-twelve`: in a group with 35 elements `g ^ 12 = e` forces the order of
`g` to divide 35 and 12, so it is 1. So `g ^ 12 = e` only when `g = e`. -/
theorem thirty_five_and_twelve {G : Type*} [Group G] (hG : Nat.card G = 35) :
    (∀ g : G, g ^ 12 = 1 → orderOf g ∣ 35 ∧ orderOf g ∣ 12 ∧ orderOf g = 1) ∧
    ∀ g : G, g ^ 12 = 1 ↔ g = 1 := by
  have key : ∀ g : G, g ^ 12 = 1 → orderOf g ∣ 35 ∧ orderOf g ∣ 12 ∧ orderOf g = 1 := by
    intro g hg
    have a : orderOf g ∣ 35 := hG ▸ orderOf_dvd_natCard g
    have b := orderOf_dvd_of_pow_eq_one hg
    exact ⟨a, b, Nat.dvd_one.mp (Nat.dvd_gcd a b)⟩
  exact ⟨key, fun g => ⟨fun hg => orderOf_eq_one_iff.mp (key g hg).2.2, fun h => by simp [h]⟩⟩

/-- `practise/values-and-cosets`: if `f a = f b ↔ a⁻¹b ∈ H`, then `f a = f b ↔ aH = bH`, and
`gH ↦ f g` is a well-defined bijection from the set of left cosets to the set of values of `f`.
`G` may be infinite. -/
theorem values_and_cosets {G X : Type*} [Group G] (H : Subgroup G) (f : G → X)
    (hf : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ H) :
    (∀ a b, f a = f b ↔ a • (H : Set G) = b • (H : Set G)) ∧
    ∃ e : Set.range (fun g : G => g • (H : Set G)) ≃ Set.range f,
      ∀ g : G, e ⟨g • (H : Set G), g, rfl⟩ = ⟨f g, g, rfl⟩ := by
  have crit : ∀ a b, f a = f b ↔ a • (H : Set G) = b • (H : Set G) :=
    fun a b => (hf a b).trans (coset_eq_iff H a b).symm
  refine ⟨crit, ?_⟩
  let F : Set.range (fun g : G => g • (H : Set G)) → Set.range f :=
    fun S => ⟨f S.2.choose, _, rfl⟩
  have hF : ∀ g : G, F ⟨g • (H : Set G), g, rfl⟩ = ⟨f g, g, rfl⟩ := by
    intro g
    apply Subtype.ext
    exact (crit _ _).mpr (Set.mem_range_self (f := fun g : G => g • (H : Set G)) g).choose_spec
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, hF⟩
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    have h' : F ⟨a • (H : Set G), a, rfl⟩ = F ⟨b • (H : Set G), b, rfl⟩ := h
    rw [hF, hF] at h'
    exact Subtype.ext ((crit a b).mp (Subtype.ext_iff.mp h'))
  · rintro ⟨_, g, rfl⟩
    exact ⟨_, hF g⟩

#print axioms eight_and_fifteen
#print axioms name_does_not_matter
#print axioms level_words
#print axioms two_infinite_cosets
#print axioms index_two_both_sides
#print axioms thirty_five_and_twelve
#print axioms values_and_cosets

end Arche.Drills.Items.Practise
