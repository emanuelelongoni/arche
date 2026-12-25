import Arche.Drills.Claims.ProductFormula

/-! Certificates for the fixed drills of `dev.grp.cosets.product-formula.ambiguity`. Points `1, …, 5`
are `0, …, 4`, and permutations are composed from right to left. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.ProductAmbiguity

open Arche.Drills.Claims.ProductFormula

/-! ### Shared -/

/-- The conjugate `gKg⁻¹`. -/
abbrev conj {G : Type*} [Group G] (g : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj g).toMonoidHom

theorem mem_conj {G : Type*} [Group G] (g : G) (K : Subgroup G) (x : G) :
    x ∈ conj g K ↔ ∃ k ∈ K, g * k * g⁻¹ = x := Iff.rfl

/-- The set `HgK` of all products `hgk`. -/
def double {G : Type*} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  {x | ∃ h ∈ H, ∃ k ∈ K, h * g * k = x}

/-- Each element of `HgK` is written as `hgk` in as many ways as `H ∩ gKg⁻¹` has elements. -/
theorem double_ways {G : Type*} [Group G] (H K : Subgroup G) (g x : G) (hx : x ∈ double H K g) :
    Nat.card {p : H × K // (p.1 : G) * g * p.2 = x} = Nat.card (H ⊓ conj g K : Subgroup G) := by
  let c : K ≃ conj g K := (K.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv
  have hc : ∀ k : K, ((c k : conj g K) : G) = g * k * g⁻¹ := fun _ => rfl
  have mem : x * g⁻¹ ∈ (H : Set G) * (conj g K : Set G) := by
    obtain ⟨h, hh, k, hk, rfl⟩ := hx
    exact ⟨h, hh, g * k * g⁻¹, ⟨k, hk, rfl⟩, by group⟩
  rw [Nat.card_congr (fibre H (conj g K) _ mem).some]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl H) c) fun p => ?_)
  change _ ↔ (p.1 : G) * ((c p.2 : conj g K) : G) = x * g⁻¹
  rw [hc, eq_mul_inv_iff_mul_eq]
  constructor <;> rintro rfl <;> group

/-- `|H| · |K| = |HgK| · |H ∩ gKg⁻¹|`. -/
theorem double_count {G : Type*} [Group G] (H K : Subgroup G) (g : G) :
    Nat.card H * Nat.card K =
      Nat.card (double H K g) * Nat.card (H ⊓ conj g K : Subgroup G) := by
  let f : H × K → double H K g := fun p => ⟨(p.1 : G) * g * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩
  have shift : double H K g = (fun y => y * g) '' ((H : Set G) * (conj g K : Set G)) := by
    ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨h * (g * k * g⁻¹), ⟨h, hh, _, ⟨k, hk, rfl⟩, rfl⟩, by group⟩
    · rintro ⟨_, ⟨h, hh, _, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      exact ⟨h, hh, k, hk, by simp [mul_assoc]⟩
  have cK : Nat.card (conj g K) = Nat.card K :=
    (Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm
  rw [← cK, product H (conj g K), shift, Nat.card_image_of_injective (mul_left_injective g)]

/-! ### Pairs and products -/

/-- `dev.grp.cosets.product-formula.ambiguity/uneven-sums`: for `S = {0, 1, 3}` in the integers, `2`,
`4` and `5` are sums of two elements of `S` in `1`, `2` and `0` ways, and the ways are those of the
explanation. A partner for `0`, `1` or `3` in the sum `5` would be `5`, `4` or `2`, and none of these is
in `S`. No subgroup of the integers has the elements of `S`. -/
theorem uneven_sums :
    let S : Finset ℤ := {0, 1, 3}
    (((S ×ˢ S).filter fun p => p.1 + p.2 = 2).card = 1 ∧
      ((S ×ˢ S).filter fun p => p.1 + p.2 = 4).card = 2 ∧
      ((S ×ˢ S).filter fun p => p.1 + p.2 = 5).card = 0) ∧
    ((S ×ˢ S).filter (fun p => p.1 + p.2 = 2) = {(1, 1)} ∧
      (S ×ˢ S).filter (fun p => p.1 + p.2 = 4) = {(1, 3), (3, 1)}) ∧
    ((∀ s ∈ S, ∀ t : ℤ, s + t = 5 → t = 2 ∨ t = 4 ∨ t = 5) ∧ 2 ∉ S ∧ 4 ∉ S ∧ 5 ∉ S) ∧
    ¬ ∃ L : AddSubgroup ℤ, (L : Set ℤ) = S := by
  intro S
  refine ⟨by decide, by decide, ⟨fun s hs t h => ?_, by decide⟩, ?_⟩
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · rintro ⟨L, hL⟩
    have m : ∀ x : ℤ, x ∈ L ↔ x ∈ S := fun x => by
      rw [← SetLike.mem_coe, hL, Finset.mem_coe]
    have two : (1 + 1 : ℤ) ∈ L := L.add_mem ((m 1).mpr (by decide)) ((m 1).mpr (by decide))
    exact absurd ((m _).mp two) (by decide)

/-! ### One way gives all -/

/-- `dev.grp.cosets.product-formula.ambiguity/four-ways`, in any group. If `H ∩ K` has `4` elements, then
`g = hk` is a product of an element of `H` and one of `K` in `4` ways; in `1` of them the first factor
is `h`; and `g⁻¹` is a product of an element of `K` and one of `H` in `4` ways. The ways are
`(hx)(x⁻¹k)` with `x ∈ H ∩ K`, `hx` is `h` only for `x = e`, and the first factor decides the second.
Inverting the factors and their order takes the ways to write `g` to those to write `g⁻¹`. Such
subgroups exist. -/
theorem four_ways :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card (H ⊓ K : Subgroup G) = 4 →
      ∀ h ∈ H, ∀ k ∈ K,
        Nat.card {p : H × K // (p.1 : G) * p.2 = h * k} = 4 ∧
        Nat.card {p : H × K // (p.1 : G) * p.2 = h * k ∧ (p.1 : G) = h} = 1 ∧
        Nat.card {p : K × H // (p.1 : G) * p.2 = (h * k)⁻¹} = 4) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), ∀ h ∈ H, ∀ k ∈ K,
      (∀ h' ∈ H, ∀ k' ∈ K, h' * k' = h * k ↔ ∃ x ∈ H ⊓ K, h' = h * x ∧ k' = x⁻¹ * k) ∧
      (∀ x : G, h * x = h ↔ x = 1) ∧
      (∀ h' k' k'' : G, h' * k' = h * k → h' * k'' = h * k → k' = k'') ∧
      (∀ h' k' : G, h' * k' = h * k ↔ k'⁻¹ * h'⁻¹ = (h * k)⁻¹)) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 4)),
      Nat.card (H ⊓ K : Subgroup (Multiplicative (ZMod 4))) = 4) := by
  refine ⟨fun G _ H K c h hh k hk => ⟨?_, ?_, ?_⟩, fun G _ H K h hh k hk => ⟨?_, ?_, ?_, ?_⟩,
    ⊤, ⊤, by simp⟩
  · rw [← c]
    exact (Nat.card_congr (fibre H K _ ⟨h, hh, k, hk, rfl⟩).some).symm
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl, rfl⟩⟩⟩
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, e, e'⟩ ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, f, f'⟩
    simp only at e e' f f'
    subst e' f'
    have := mul_left_cancel (e.trans f.symm)
    subst this
    rfl
  · rw [← c, inf_comm]
    exact (Nat.card_congr (fibre K H _ ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, by simp⟩).some).symm
  · intro h' hh' k' hk'
    constructor
    · intro e
      have e' : h⁻¹ * h' = k * k'⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
      refine ⟨h⁻¹ * h', ⟨H.mul_mem (H.inv_mem hh) hh', ?_⟩, by simp, by rw [e']; simp⟩
      rw [SetLike.mem_coe, e']
      exact K.mul_mem hk (K.inv_mem hk')
    · rintro ⟨x, -, rfl, rfl⟩
      group
  · intro x; simp
  · intro h' k' k'' e f
    exact mul_left_cancel (e.trans f.symm)
  · intro h' k'
    rw [← mul_inv_rev, inv_inj]

/-! ### Past the middle -/

/-- The subgroup with the elements of a finite set that is closed. -/
def ofFinset {G : Type*} [Group G] (S : Finset G) (one : 1 ∈ S)
    (mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (inv : ∀ x ∈ S, x⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' := fun {x y} hx hy => mul x hx y hy
  inv_mem' := fun {x} hx => inv x hx

theorem card_ofFinset {G : Type*} [Group G] (S : Finset G) (one : 1 ∈ S)
    (mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (inv : ∀ x ∈ S, x⁻¹ ∈ S) :
    Nat.card (ofFinset S one mul inv) = S.card :=
  Nat.card_eq_card_toFinset (S : Set G) |>.trans (by simp)

/-- `e, (1 2), (4 5), (1 2)(4 5)` in `S₅`. -/
def fourS : Finset (Equiv.Perm (Fin 5)) :=
  {1, Equiv.swap 0 1, Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 3 4}

/-- The six products of a power of `(1 2 3)` and a power of `(4 5)` in `S₅`. -/
def sixS : Finset (Equiv.Perm (Fin 5)) :=
  {1, c[0, 1, 2], c[0, 2, 1], Equiv.swap 3 4, c[0, 1, 2] * Equiv.swap 3 4,
    c[0, 2, 1] * Equiv.swap 3 4}

def four : Subgroup (Equiv.Perm (Fin 5)) :=
  ofFinset fourS (by decide +kernel) (by decide +kernel) (by decide +kernel)

def six : Subgroup (Equiv.Perm (Fin 5)) :=
  ofFinset sixS (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `H ∩ gKg⁻¹` for the two subgroups of `S₅`, counted. -/
theorem card_meet (g : Equiv.Perm (Fin 5)) :
    Nat.card (four ⊓ conj g six : Subgroup (Equiv.Perm (Fin 5))) =
      (fourS.filter fun x => g⁻¹ * x * g ∈ sixS).card := by
  have e : ((four ⊓ conj g six : Subgroup (Equiv.Perm (Fin 5))) : Set (Equiv.Perm (Fin 5))) =
      (fourS.filter fun x => g⁻¹ * x * g ∈ sixS : Finset (Equiv.Perm (Fin 5))) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter]
    refine and_congr Iff.rfl ⟨?_, fun h => ⟨_, h, ?_⟩⟩
    · rintro ⟨k, hk, rfl⟩
      have : g⁻¹ * (g * k * g⁻¹) * g = k := by group
      change g⁻¹ * (g * k * g⁻¹) * g ∈ sixS
      rw [this]; exact hk
    · change g * (g⁻¹ * x * g) * g⁻¹ = x
      group
  change Set.ncard ((four ⊓ conj g six : Subgroup _) : Set (Equiv.Perm (Fin 5))) = _
  rw [e, Set.ncard_coe_finset]

/-- `dev.grp.cosets.product-formula.ambiguity/two-middles`. For subgroups with `4` and `6` elements there
are `24` pairs. If `H ∩ gKg⁻¹` has `2` elements, then `HgK` has `12`, each written as `hgk` in `2` ways.
If `H ∩ fKf⁻¹` has one, then `HfK` has `24`, each written in one way. The group need not even be finite.
The hypotheses are met in `S₅`, for one pair of subgroups and two elements `g` and `f`. -/
theorem two_middles :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (g f : G), Nat.card H = 4 → Nat.card K = 6 →
      Nat.card (H ⊓ conj g K : Subgroup G) = 2 → Nat.card (H ⊓ conj f K : Subgroup G) = 1 →
      (Nat.card (double H K g) = 12 ∧
        (∀ x ∈ double H K g, Nat.card {p : H × K // (p.1 : G) * g * p.2 = x} = 2) ∧
        Nat.card (double H K f) = 24) ∧
      Nat.card (H × K) = 24 ∧
      ∀ x ∈ double H K f, Nat.card {p : H × K // (p.1 : G) * f * p.2 = x} = 1) ∧
    (∃ (H K : Subgroup (Equiv.Perm (Fin 5))) (g f : Equiv.Perm (Fin 5)),
      Nat.card H = 4 ∧ Nat.card K = 6 ∧
      Nat.card (H ⊓ conj g K : Subgroup (Equiv.Perm (Fin 5))) = 2 ∧
      Nat.card (H ⊓ conj f K : Subgroup (Equiv.Perm (Fin 5))) = 1) := by
  refine ⟨fun G _ H K g f hH hK hg hf => ?_, four, six, 1, Equiv.swap 1 4,
    (card_ofFinset ..).trans (by decide +kernel), (card_ofFinset ..).trans (by decide +kernel),
    (card_meet _).trans (by decide +kernel), (card_meet _).trans (by decide +kernel)⟩
  have a := double_count H K g
  have b := double_count H K f
  rw [hH, hK, hg] at a
  rw [hH, hK, hf] at b
  exact ⟨⟨by omega, fun x hx => (double_ways H K g x hx).trans hg, by omega⟩,
    by rw [Nat.card_prod, hH, hK], fun x hx => (double_ways H K f x hx).trans hf⟩

/-- In a commutative group `HgK = g(HK)`. -/
theorem double_translate {G : Type*} [CommGroup G] (H K : Subgroup G) (g : G) :
    double H K g = g • ((H : Set G) * (K : Set G)) := by
  ext x
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h * k, ⟨h, hh, k, hk, rfl⟩, by simp [mul_left_comm, mul_assoc]⟩
  · rintro ⟨_, ⟨h, hh, k, hk, rfl⟩, rfl⟩
    exact ⟨h, hh, k, hk, by simp [mul_left_comm, mul_assoc]⟩

/-- In a commutative group `gKg⁻¹ = K`. -/
theorem conj_same {G : Type*} [CommGroup G] (K : Subgroup G) (g : G) : conj g K = K := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · intro hx
    exact ⟨x, hx, by simp⟩

/-- `dev.grp.cosets.product-formula.ambiguity/commutative-middles`: in a finite commutative group no two
sets `HgK` and `HfK` have different sizes. In every commutative group `gKg⁻¹ = K`, each element of `HgK`
is written in `|H ∩ K|` ways, and `HgK` is the translate `g(HK)`. -/
theorem commutative_middles :
    (∀ (G : Type*) [CommGroup G] [Finite G] (H K : Subgroup G),
      ¬ ∃ g f : G, Nat.card (double H K g) ≠ Nat.card (double H K f)) ∧
    (∀ (G : Type*) [CommGroup G] (H K : Subgroup G) (g : G),
      conj g K = K ∧
      (∀ x ∈ double H K g,
        Nat.card {p : H × K // (p.1 : G) * g * p.2 = x} = Nat.card (H ⊓ K : Subgroup G)) ∧
      double H K g = g • ((H : Set G) * (K : Set G))) := by
  constructor
  · rintro G _ _ H K ⟨g, f, ne⟩
    refine ne ?_
    rw [double_translate, double_translate]
    exact (Set.ncard_smul_set g _).trans (Set.ncard_smul_set f _).symm
  · intro G _ H K g
    refine ⟨conj_same K g, fun x hx => ?_, double_translate H K g⟩
    rw [double_ways H K g x hx, conj_same]

end Arche.Drills.Items.ProductAmbiguity
