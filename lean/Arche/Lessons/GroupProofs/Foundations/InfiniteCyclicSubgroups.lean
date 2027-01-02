import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic
import Arche.Lessons.GroupProofs.Foundations.IntegerLattice

/-!
# The subgroups of an infinite cyclic group

The classification of the subgroups with their containments, intersections and joins, proved twice:
by division and comparison of exponents inside the group, and by carrying the lattice of subgroups of
`ℤ` across the exponent map.
-/

namespace Arche.Lessons.GroupProofs.Foundations.InfiniteCyclicSubgroups

open Subgroup IntegerLattice

/-- The theorem for `G = ⟨g⟩` with `g` of infinite order. `DivNat` is the set of the non-negative
integers ordered by divisibility, and the order dual of `Subgroup G` is reverse inclusion. -/
def SubgroupTheorem {G : Type*} [Group G] (g : G) : Prop :=
  -- part 1
  ((∀ H : Subgroup G, ∃ m : ℕ, H = zpowers (g ^ m)) ∧
    (∀ j k : ℕ, zpowers (g ^ j) = zpowers (g ^ k) → j = k) ∧
    zpowers (g ^ 0) = ⊥ ∧
    ∀ m : ℕ, 1 ≤ m → IsCyclic (zpowers (g ^ m)) ∧ Infinite (zpowers (g ^ m)) ∧
      Nonempty (zpowers (g ^ m) ≃* G)) ∧
  -- part 2
  (∀ j k : ℤ, zpowers (g ^ j) ≤ zpowers (g ^ k) ↔ k ∣ j) ∧
  -- part 3
  (∀ j k : ℕ, zpowers (g ^ j) ⊓ zpowers (g ^ k) = zpowers (g ^ Nat.lcm j k) ∧
    zpowers (g ^ j) ⊔ zpowers (g ^ k) = zpowers (g ^ Nat.gcd j k)) ∧
  -- part 4
  (∃ φ : DivNat ≃o (Subgroup G)ᵒᵈ,
    (∀ m : ℕ, φ ⟨m⟩ = OrderDual.toDual (zpowers (g ^ m))) ∧
    (∃ ψ : {m : DivNat // 1 ≤ m.val} ≃o {H : (Subgroup G)ᵒᵈ // OrderDual.ofDual H ≠ ⊥},
      ∀ m, (ψ m : (Subgroup G)ᵒᵈ) = φ m) ∧
    φ ⟨0⟩ = OrderDual.toDual ⊥ ∧ IsTop (⟨0⟩ : DivNat) ∧ IsBot (⊥ : Subgroup G))

/-- An order isomorphism as in part 4 restricts to the positive integers and nontrivial subgroups. -/
theorem partFour {G : Type*} [Group G] {g : G} (φ : DivNat ≃o (Subgroup G)ᵒᵈ)
    (hφ : ∀ m : ℕ, φ ⟨m⟩ = OrderDual.toDual (zpowers (g ^ m))) :
    ∃ φ : DivNat ≃o (Subgroup G)ᵒᵈ,
      (∀ m : ℕ, φ ⟨m⟩ = OrderDual.toDual (zpowers (g ^ m))) ∧
      (∃ ψ : {m : DivNat // 1 ≤ m.val} ≃o {H : (Subgroup G)ᵒᵈ // OrderDual.ofDual H ≠ ⊥},
        ∀ m, (ψ m : (Subgroup G)ᵒᵈ) = φ m) ∧
      φ ⟨0⟩ = OrderDual.toDual ⊥ ∧ IsTop (⟨0⟩ : DivNat) ∧ IsBot (⊥ : Subgroup G) := by
  have h0 : φ ⟨0⟩ = OrderDual.toDual ⊥ := by rw [hφ, pow_zero, zpowers_one_eq_bot]
  have iff : ∀ m : DivNat, 1 ≤ m.val ↔ OrderDual.ofDual (φ m) ≠ ⊥ := by
    rintro ⟨m⟩
    rw [Nat.one_le_iff_ne_zero, not_iff_not]
    constructor
    · rintro rfl
      exact congrArg OrderDual.ofDual h0
    · intro h
      exact congrArg DivNat.val (φ.injective ((congrArg OrderDual.toDual h).trans h0.symm))
  exact ⟨φ, hφ, ⟨⟨φ.toEquiv.subtypeEquiv iff, φ.map_rel_iff⟩, fun _ => rfl⟩, h0,
    fun m => dvd_zero m.val, fun _ => bot_le⟩

/-! ### Division and comparison of exponents -/

/-- An element of infinite order generates a copy of `ℤ`. -/
theorem zpowers_iso_int {G : Type*} [Group G] {x : G} (hx : ¬ IsOfFinOrder x) :
    Nonempty (Multiplicative ℤ ≃* zpowers x) := by
  refine ⟨MulEquiv.ofBijective ((zpowersHom G x).codRestrict (zpowers x)
    fun k => ⟨k.toAdd, rfl⟩) ⟨fun a b h => ?_, ?_⟩⟩
  · exact injective_zpow_iff_not_isOfFinOrder.mpr hx (congrArg Subtype.val h)
  · rintro ⟨_, k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩

/-- Every subgroup is `⟨g ^ m⟩`: divide by the least positive exponent. -/
theorem exists_generator {G : Type*} [Group G] {g : G} (hg : zpowers g = ⊤) (H : Subgroup G) :
    ∃ m : ℕ, H = zpowers (g ^ m) := by
  have pow : ∀ x : G, ∃ k : ℤ, g ^ k = x := fun x => mem_zpowers_iff.mp (hg ▸ mem_top x)
  by_cases ex : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ H
  · classical
    obtain ⟨mpos, mmem⟩ := Nat.find_spec ex
    have least : ∀ r : ℕ, 0 < r → g ^ r ∈ H → Nat.find ex ≤ r :=
      fun r h h' => Nat.find_min' ex ⟨h, h'⟩
    generalize Nat.find ex = m at mpos mmem least
    refine ⟨m, le_antisymm (fun x hx => ?_) (zpowers_le.mpr mmem)⟩
    obtain ⟨k, rfl⟩ := pow x
    have r0 := Int.emod_nonneg k (by omega : (m : ℤ) ≠ 0)
    have r1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < m)
    have split : g ^ k = (g ^ m) ^ (k / m) * g ^ (k % m) := by
      rw [← zpow_natCast g m, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
    have rmem : g ^ (k % m).toNat ∈ H := by
      rw [← zpow_natCast, Int.toNat_of_nonneg r0]
      exact (H.mul_mem_cancel_left (H.zpow_mem mmem (k / m))).mp (split ▸ hx)
    have hr : k % m = 0 := by
      by_contra hr
      have := least _ (by omega) rmem
      omega
    rw [split, hr, zpow_zero, mul_one]
    exact zpow_mem_zpowers _ _
  · refine ⟨0, ?_⟩
    rw [pow_zero, zpowers_one_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨k, rfl⟩ := pow x
    have : k.natAbs = 0 := by
      by_contra hk
      refine ex ⟨k.natAbs, by omega, ?_⟩
      rcases Int.natAbs_eq k with h | h
      · rwa [← zpow_natCast, ← h]
      · rw [← zpow_natCast, show ((k.natAbs : ℕ) : ℤ) = -k by omega, zpow_neg]
        exact H.inv_mem hx
    rw [Int.natAbs_eq_zero.mp this, zpow_zero]
    exact one_mem _

/-- Atom `grp.foundations.subgroups-of-infinite-cyclic.proof-least-positive-exponent`.
Division gives the generators; since the powers of `g` are distinct, containment is divisibility of
exponents, which is the order isomorphism, and that carries `gcd` and `lcm` to join and intersection. -/
theorem subgroups_by_exponents {G : Type*} [Group G] (g : G) (hg : zpowers g = ⊤)
    (inf : ¬ IsOfFinOrder g) : SubgroupTheorem g := by
  have distinct : Function.Injective fun k : ℤ => g ^ k :=
    injective_zpow_iff_not_isOfFinOrder.mpr inf
  have le_iff : ∀ j k : ℤ, zpowers (g ^ j) ≤ zpowers (g ^ k) ↔ k ∣ j := by
    intro j k
    rw [zpowers_le, mem_zpowers_iff]
    refine exists_congr fun t => ?_
    rw [← zpow_mul]
    exact ⟨fun h => (distinct h).symm, fun h => by rw [h]⟩
  have le_iff_nat : ∀ j k : ℕ, zpowers (g ^ j) ≤ zpowers (g ^ k) ↔ k ∣ j := by
    intro j k
    rw [← zpow_natCast, ← zpow_natCast, le_iff, Int.natCast_dvd_natCast]
  have inj : ∀ j k : ℕ, zpowers (g ^ j) = zpowers (g ^ k) → j = k := fun j k h =>
    Nat.dvd_antisymm ((le_iff_nat k j).mp h.ge) ((le_iff_nat j k).mp h.le)
  have infinite_pow : ∀ m : ℕ, 1 ≤ m → ¬ IsOfFinOrder (g ^ m) := fun m hm h =>
    inf (h.of_pow (by omega))
  let φ : DivNat ≃o (Subgroup G)ᵒᵈ :=
    { toEquiv := Equiv.ofBijective (fun m => OrderDual.toDual (zpowers (g ^ m.val))) (by
        constructor
        · rintro ⟨j⟩ ⟨k⟩ h
          exact congrArg DivNat.mk (inj j k h)
        · intro H
          obtain ⟨m, hm⟩ := exists_generator hg (OrderDual.ofDual H)
          exact ⟨⟨m⟩, hm.symm⟩)
      map_rel_iff' := fun {a b} => le_iff_nat b.val a.val }
  have meet : ∀ j k : ℕ, IsGLB {DivNat.mk j, DivNat.mk k} (DivNat.mk (Nat.gcd j k)) := by
    refine fun j k => ⟨?_, fun c hc => ?_⟩
    · rintro _ (rfl | rfl)
      exacts [Nat.gcd_dvd_left j k, Nat.gcd_dvd_right j k]
    · exact Nat.dvd_gcd (hc (Set.mem_insert _ _)) (hc (Set.mem_insert_of_mem _ rfl))
  have join : ∀ j k : ℕ, IsLUB {DivNat.mk j, DivNat.mk k} (DivNat.mk (Nat.lcm j k)) := by
    refine fun j k => ⟨?_, fun c hc => ?_⟩
    · rintro _ (rfl | rfl)
      exacts [Nat.dvd_lcm_left j k, Nat.dvd_lcm_right j k]
    · exact Nat.lcm_dvd (hc (Set.mem_insert _ _)) (hc (Set.mem_insert_of_mem _ rfl))
  refine ⟨⟨exists_generator hg, inj, by rw [pow_zero, zpowers_one_eq_bot], fun m hm => ?_⟩, le_iff,
    fun j k => ⟨?_, ?_⟩, partFour φ fun _ => rfl⟩
  · obtain ⟨e⟩ := zpowers_iso_int (infinite_pow m hm)
    obtain ⟨e'⟩ := zpowers_iso_int inf
    exact ⟨inferInstance, Infinite.of_injective e e.injective,
      ⟨e.symm.trans (e'.trans ((MulEquiv.subgroupCongr hg).trans topEquiv))⟩⟩
  · have h : IsGLB {zpowers (g ^ j), zpowers (g ^ k)} (zpowers (g ^ Nat.lcm j k)) :=
      isGLB_transport φ.dual (a := OrderDual.toDual (DivNat.mk j))
        (b := OrderDual.toDual (DivNat.mk k)) (c := OrderDual.toDual (DivNat.mk (Nat.lcm j k)))
        (join j k)
    exact isGLB_pair.unique h
  · have h : IsLUB {zpowers (g ^ j), zpowers (g ^ k)} (zpowers (g ^ Nat.gcd j k)) :=
      isGLB_transport φ (meet j k)
    exact isLUB_pair.unique h

/-! ### Transport from the integers -/

section Transport

variable {G : Type*} [Group G]

/-- The image `ε(K)` of a subgroup of `ℤ` under `ε(k) = g ^ k`. -/
def image (g : G) (K : AddSubgroup ℤ) : Subgroup G :=
  Subgroup.ofDiv {x | ∃ k ∈ K, g ^ k = x} ⟨1, 0, K.zero_mem, zpow_zero g⟩ (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a - b, K.sub_mem ha hb, zpow_sub g a b⟩)

theorem mem_image {g : G} {K : AddSubgroup ℤ} {x : G} : x ∈ image g K ↔ ∃ k ∈ K, g ^ k = x :=
  Iff.rfl

/-- The preimage of a subgroup of `G` under `ε`. -/
def preimage (g : G) (H : Subgroup G) : AddSubgroup ℤ :=
  AddSubgroup.ofSub {k | g ^ k ∈ H} ⟨0, by simp [H.one_mem]⟩ (by
    intro a ha b hb
    change g ^ (a + -b) ∈ H
    rw [zpow_add, zpow_neg]
    exact H.mul_mem ha (H.inv_mem hb))

theorem mem_preimage {g : G} {H : Subgroup G} {k : ℤ} : k ∈ preimage g H ↔ g ^ k ∈ H := Iff.rfl

/-- `K ↦ ε(K)` is an order isomorphism, because `ε` is a bijection. -/
def imageIso (g : G) (inj : Function.Injective fun k : ℤ => g ^ k)
    (surj : Function.Surjective fun k : ℤ => g ^ k) : AddSubgroup ℤ ≃o Subgroup G where
  toFun := image g
  invFun := preimage g
  left_inv K := by
    ext k
    rw [mem_preimage, mem_image]
    exact ⟨fun ⟨l, hl, e⟩ => inj e ▸ hl, fun hk => ⟨k, hk, rfl⟩⟩
  right_inv H := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hx
      obtain ⟨k, rfl⟩ := surj x
      exact ⟨k, hx, rfl⟩
  map_rel_iff' := by
    intro K L
    constructor
    · intro h k hk
      obtain ⟨l, hl, e⟩ := h (⟨k, hk, rfl⟩ : g ^ k ∈ image g K)
      exact inj e ▸ hl
    · rintro h _ ⟨k, hk, rfl⟩
      exact ⟨k, h hk, rfl⟩

/-- The image of `mℤ` is `⟨g ^ m⟩`. -/
theorem image_multiples (g : G) (m : ℕ) : image g (multiples m) = zpowers (g ^ m) := by
  ext x
  rw [mem_image, mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨t, rfl⟩ := mem_multiples.mp hk
    exact ⟨t, by rw [zpow_mul, zpow_natCast]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨m * t, mem_multiples.mpr (dvd_mul_right _ _), by rw [zpow_mul, zpow_natCast]⟩

/-- A negative exponent may be replaced by its absolute value. -/
theorem zpowers_natAbs (g : G) (j : ℤ) : zpowers (g ^ j) = zpowers (g ^ j.natAbs) := by
  rw [← zpow_natCast]
  rcases Int.natAbs_eq j with h | h
  · rw [← h]
  · rw [show ((j.natAbs : ℕ) : ℤ) = -j by omega, zpow_neg, zpowers_inv]

/-- Atom `grp.foundations.subgroups-of-infinite-cyclic.proof-transport-from-z`.
The exponent map matches subgroups of `ℤ` with subgroups of `G`, keeps inclusion and sends `mℤ` to
`⟨g ^ m⟩`, so that every part is the corresponding part of the theorem on the lattice of `ℤ`. -/
theorem subgroups_by_transport (g : G) (hg : zpowers g = ⊤) (inf : ¬ IsOfFinOrder g) :
    SubgroupTheorem g := by
  have inj : Function.Injective fun k : ℤ => g ^ k := injective_zpow_iff_not_isOfFinOrder.mpr inf
  have surj : Function.Surjective fun k : ℤ => g ^ k :=
    fun x => mem_zpowers_iff.mp (hg ▸ mem_top x)
  obtain ⟨-, contain, meet, join, -, ⟨bij, -⟩⟩ := latticeOfZ
  let ε := imageIso g inj surj
  have hε : ∀ m : ℕ, ε (multiples m) = zpowers (g ^ m) := image_multiples g
  have le_iff_nat : ∀ j k : ℕ, zpowers (g ^ j) ≤ zpowers (g ^ k) ↔ k ∣ j := by
    intro j k
    rw [← hε, ← hε, ε.le_iff_le, contain]
  -- the exponent map itself, as an isomorphism
  let e : Multiplicative ℤ ≃* G := MulEquiv.ofBijective (zpowersHom G g) ⟨inj, surj⟩
  refine ⟨⟨fun H => ?_, fun j k h => ?_, by rw [pow_zero, zpowers_one_eq_bot], fun m hm => ?_⟩,
    fun j k => ?_, fun j k => ⟨?_, ?_⟩, partFour (multiplesIso.trans ε.dual) fun m => ?_⟩
  · obtain ⟨m, hm⟩ := bij.2 (ε.symm H)
    exact ⟨m, by rw [← hε, hm, ε.apply_symm_apply]⟩
  · rw [← hε, ← hε] at h
    exact bij.1 (ε.injective h)
  · -- `t ↦ m * t` and the restriction of the exponent map
    let e₁ : ℤ ≃+ multiples m := AddEquiv.ofBijective
      ((AddMonoidHom.mulLeft (m : ℤ)).codRestrict (multiples m)
        fun t => mem_multiples.mpr (dvd_mul_right _ _))
      ⟨fun a b h => mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) (congrArg Subtype.val h), by
        rintro ⟨x, hx⟩
        obtain ⟨t, rfl⟩ := mem_multiples.mp hx
        exact ⟨t, rfl⟩⟩
    have hmem : ∀ k ∈ multiples m, g ^ k ∈ zpowers (g ^ m) := fun k hk => by
      rw [← image_multiples]; exact ⟨k, hk, rfl⟩
    let r : Multiplicative (multiples m) →* zpowers (g ^ m) := MonoidHom.mk'
      (fun k => ⟨g ^ (k.toAdd : ℤ), hmem _ k.toAdd.2⟩) fun a b => Subtype.ext (zpow_add g _ _)
    let e₂ : Multiplicative (multiples m) ≃* zpowers (g ^ m) := MulEquiv.ofBijective r
      ⟨fun a b h => Subtype.ext (inj (congrArg Subtype.val h)), by
        rintro ⟨x, hx⟩
        obtain ⟨k, hk, rfl⟩ : x ∈ image g (multiples m) := by rwa [image_multiples]
        exact ⟨Multiplicative.ofAdd ⟨k, hk⟩, rfl⟩⟩
    let e₃ : Multiplicative ℤ ≃* zpowers (g ^ m) := (AddEquiv.toMultiplicative e₁).trans e₂
    exact ⟨inferInstance, Infinite.of_injective e₃ e₃.injective, ⟨e₃.symm.trans e⟩⟩
  · rw [zpowers_natAbs g j, zpowers_natAbs g k, le_iff_nat, Int.natAbs_dvd_natAbs]
  · rw [← hε, ← hε, ← hε, ← ε.map_inf, meet]
  · rw [← hε, ← hε, ← hε, ← ε.map_sup, (join j k).1]
  · exact congrArg OrderDual.toDual (hε m)

end Transport

end Arche.Lessons.GroupProofs.Foundations.InfiniteCyclicSubgroups
