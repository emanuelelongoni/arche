import Mathlib

/-! Certificates for the fixed drills of `grp.cosets.lagrange`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.Lagrange

/-! ### Twelve and six -/

/-- `A₄` has 12 elements and no subgroup with 6: such a subgroup would contain all squares, and
there are 9 of them. -/
theorem a4_no_six : Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6 := by
  have c : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨c, ?_⟩
  rintro ⟨H, hH⟩
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, c] at this; omega
  have sq : ((Finset.univ.image fun x : alternatingGroup (Fin 4) => x ^ 2 :
      Finset (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4))) ⊆ H := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact Subgroup.sq_mem_of_index_two hi x
  have le := Set.ncard_le_ncard sq (Set.toFinite _)
  have nine : (Finset.univ.image fun x : alternatingGroup (Fin 4) => x ^ 2).card = 9 := by
    decide +kernel
  rw [Set.ncard_coe_finset, nine] at le
  have : (H : Set (alternatingGroup (Fin 4))).ncard = 6 := hH
  omega

/-- Membership in the subgroup of `DihedralGroup 6` named by two bits: whether it contains the
rotation `r 1` and whether it contains the reflection `sr 0`. -/
def mem (p : Bool × Bool) : DihedralGroup 6 → Bool
  | .r i => p.1 || i.val % 2 == 0
  | .sr i => p.2 == (p.1 || i.val % 2 == 0)

/-- The four subgroups of `DihedralGroup 6` that contain all squares; `(true, true)` is the
whole group. -/
def S (p : Bool × Bool) : Subgroup (DihedralGroup 6) where
  carrier := {x | mem p x = true}
  one_mem' := by revert p; decide +kernel
  mul_mem' := by
    have : ∀ p x y, mem p x = true → mem p y = true → mem p (x * y) = true := by decide +kernel
    exact fun {x y} => this p x y
  inv_mem' := by
    have : ∀ p x, mem p x = true → mem p x⁻¹ = true := by decide +kernel
    exact fun {x} => this p x

theorem mem_S (p : Bool × Bool) (x : DihedralGroup 6) : x ∈ S p ↔ mem p x = true := Iff.rfl

theorem card_d6 : Nat.card (DihedralGroup 6) = 12 := by
  rw [DihedralGroup.nat_card]

theorem card_S (p : Bool × Bool) (hp : p ≠ (true, true)) : Nat.card (S p) = 6 := by
  have e : (S p : Set (DihedralGroup 6)) = ↑(Finset.univ.filter fun x => mem p x = true) := by
    ext x; simp [mem_S]
  have h1 : Nat.card (S p) = (Finset.univ.filter fun x => mem p x = true).card := by
    rw [← Set.ncard_coe_finset, ← e]; rfl
  have h2 : ∀ p, p ≠ (true, true) →
      (Finset.univ.filter fun x : DihedralGroup 6 => mem p x = true).card = 6 := by
    decide +kernel
  rw [h1, h2 p hp]

/-- Which rotations lie in a subgroup of index 2. -/
theorem rotation_mem (H : Subgroup (DihedralGroup 6)) (hi : H.index = 2) (i : ZMod 6) :
    DihedralGroup.r i ∈ H ↔ (DihedralGroup.r (1 : ZMod 6) ∈ H ∨ i.val % 2 = 0) := by
  have step : ∀ i j : ZMod 6, i + 1 = j → (DihedralGroup.r j ∈ H ↔
      (DihedralGroup.r i ∈ H ↔ DihedralGroup.r (1 : ZMod 6) ∈ H)) := by
    rintro i _ rfl
    rw [← DihedralGroup.r_mul_r]; exact Subgroup.mul_mem_iff_of_index_two hi
  have t0 : DihedralGroup.r (0 : ZMod 6) ∈ H := H.one_mem
  have t2 := (step 1 2 (by decide)).mpr Iff.rfl
  have t3 := (step 2 3 (by decide)).trans (iff_true_left t2)
  have t4 := (step 3 4 (by decide)).mpr t3
  have t5 := (step 4 5 (by decide)).trans (iff_true_left t4)
  have all : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true t0 (Or.inr (by decide))
  · exact (or_iff_left (by decide)).symm
  · exact iff_of_true t2 (Or.inr (by decide))
  · exact t3.trans (or_iff_left (by decide)).symm
  · exact iff_of_true t4 (Or.inr (by decide))
  · exact t5.trans (or_iff_left (by decide)).symm

theorem onto_S (H : Subgroup (DihedralGroup 6)) (hH : Nat.card H = 6) :
    ∃ p, p ≠ (true, true) ∧ S p = H := by
  classical
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, card_d6] at this; omega
  have e : S (decide (DihedralGroup.r (1 : ZMod 6) ∈ H),
      decide (DihedralGroup.sr (0 : ZMod 6) ∈ H)) = H := by
    ext x
    rw [mem_S]
    cases x with
    | r i => exact Iff.trans (by simp [mem]) (rotation_mem H hi i).symm
    | sr i =>
      have hs : DihedralGroup.sr i ∈ H ↔
          (DihedralGroup.sr (0 : ZMod 6) ∈ H ↔ DihedralGroup.r i ∈ H) := by
        have : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by simp
        rw [this]; exact Subgroup.mul_mem_iff_of_index_two hi
      refine Iff.trans ?_ (hs.trans (iff_congr Iff.rfl (rotation_mem H hi i))).symm
      by_cases a : DihedralGroup.r (1 : ZMod 6) ∈ H <;>
        by_cases b : DihedralGroup.sr (0 : ZMod 6) ∈ H <;> simp [mem, a, b]
  refine ⟨_, ?_, e⟩
  intro hp
  rw [hp] at e
  have top : H = ⊤ := by
    have : ∀ x, mem (true, true) x = true := by decide +kernel
    rw [← e]; ext x; simp [mem_S, this x]
  rw [top, Subgroup.index_top] at hi
  omega

theorem S_injective : Function.Injective S := by
  intro p q h
  have : ∀ p q, (∀ x, mem p x = mem q x) → p = q := by decide +kernel
  exact this p q fun x => Bool.eq_iff_iff.mpr (SetLike.ext_iff.mp h x)

/-- The hexagon's symmetry group has exactly three subgroups with 6 elements. -/
theorem d6_three : Nat.card (DihedralGroup 6) = 12 ∧
    Nat.card {H : Subgroup (DihedralGroup 6) // Nat.card H = 6} = 3 := by
  refine ⟨card_d6, ?_⟩
  have E : {p : Bool × Bool // p ≠ (true, true)} ≃
      {H : Subgroup (DihedralGroup 6) // Nat.card H = 6} :=
    Equiv.ofBijective (fun p => ⟨S p.1, card_S p.1 p.2⟩)
      ⟨fun _ _ h => Subtype.ext (S_injective (Subtype.ext_iff.mp h)),
       fun ⟨H, hH⟩ => by
        obtain ⟨p, hp, rfl⟩ := onto_S H hH
        exact ⟨⟨p, hp⟩, rfl⟩⟩
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card]
  decide

/-- The cyclic group with 12 elements has a subgroup with 6. -/
theorem z12_has_six : Nat.card (Multiplicative (ZMod 12)) = 12 ∧
    ∃ H : Subgroup (Multiplicative (ZMod 12)), Nat.card H = 6 := by
  refine ⟨by simp, Subgroup.zpowers (Multiplicative.ofAdd 2), ?_⟩
  rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
  have h : (2 : ZMod 12) = ((2 : ℕ) : ZMod 12) := rfl
  rw [h, ZMod.addOrderOf_coe _ (by norm_num)]
  decide

/-- `grp.cosets.lagrange/twelve-and-six`: in every group with 12 elements a subgroup with 6 has
two cosets. That there always is one fails in `A₄`; that there is at most one fails in the
symmetry group of the hexagon, which has exactly three; that there is none fails in `ℤ/12`. -/
theorem twelve_and_six :
    (∀ (G : Type*) [Group G], Nat.card G = 12 → ∀ H : Subgroup G, Nat.card H = 6 →
      Nat.card (G ⧸ H) = 2) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ H : Subgroup G, Nat.card H = 6) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∀ H K : Subgroup G,
      Nat.card H = 6 → Nat.card K = 6 → H = K) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ¬ ∃ H : Subgroup G, Nat.card H = 6) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧
      Nat.card {H : Subgroup (DihedralGroup 6) // Nat.card H = 6} = 3) ∧
    (Nat.card (Multiplicative (ZMod 12)) = 12 ∧
      ∃ H : Subgroup (Multiplicative (ZMod 12)), Nat.card H = 6) := by
  refine ⟨?_, ?_, ?_, ?_, a4_no_six, d6_three, z12_has_six⟩
  · intro G _ hG H hH
    have h := H.card_mul_index
    rw [hH, hG] at h
    change H.index = 2
    omega
  · exact fun h => a4_no_six.2 (h _ a4_no_six.1)
  · intro h
    have : Subsingleton {H : Subgroup (DihedralGroup 6) // Nat.card H = 6} :=
      ⟨fun H K => Subtype.ext (h _ d6_three.1 H K H.2 K.2)⟩
    have h1 := Finite.card_le_one_iff_subsingleton.mpr this
    rw [d6_three.2] at h1
    omega
  · exact fun h => h _ z12_has_six.1 z12_has_six.2

/-! ### The size of `HK` -/

/-- The subgroup `{e, s}` for an element with `s * s = e`. -/
def pair {G : Type*} [Group G] (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {1, s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [hs]
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left hs)

/-- `|K|` divides `|HK|`, because `HK` is a union of left cosets of `K`. -/
theorem card_right_dvd {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card K ∣ Nat.card ((H : Set G) * (K : Set G) : Set G) := by
  have e : ((H : Set G) * (K : Set G) : Set G) =
      QuotientGroup.mk (s := K) ⁻¹' (QuotientGroup.mk (s := K) '' (H : Set G)) := by
    ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨h, hh, QuotientGroup.eq.mpr (by simpa using hk)⟩
    · rintro ⟨h, hh, hx⟩
      exact ⟨h, hh, h⁻¹ * x, QuotientGroup.eq.mp hx, by simp⟩
  rw [e, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K _), Nat.card_prod]
  exact dvd_mul_right _ _

/-- `|H|` divides `|HK|`, by inversion. -/
theorem card_left_dvd {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card H ∣ Nat.card ((H : Set G) * (K : Set G) : Set G) := by
  have e : ((K : Set G) * (H : Set G) : Set G) = ((H : Set G) * (K : Set G))⁻¹ := by
    simp [mul_inv_rev]
  have := card_right_dvd K H
  rwa [e, Set.natCard_inv] at this

/-- `grp.cosets.lagrange/size-of-hk`: `|HK|` need not divide `|G|`. In `S₃`, with
`H = {e, (1 2)}` and `K = {e, (1 3)}`, the set `HK` has 4 elements, `4 ∤ 6`, and `HK` is no
subgroup. In every group `|HK|` is a multiple of `|H|` and of `|K|`. -/
theorem size_of_hk :
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card ((H : Set G) * (K : Set G) : Set G) ∣ Nat.card G) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 2} ∧
      Nat.card ((H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3))) = 4 ∧
      Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ ¬ 4 ∣ 6 ∧
      ¬ ∃ L : Subgroup (Equiv.Perm (Fin 3)), (L : Set (Equiv.Perm (Fin 3))) =
        (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      Nat.card H ∣ Nat.card ((H : Set G) * (K : Set G) : Set G) ∧
      Nat.card K ∣ Nat.card ((H : Set G) * (K : Set G) : Set G)) := by
  have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  let H := pair (Equiv.swap (0 : Fin 3) 1) (by decide)
  let K := pair (Equiv.swap (0 : Fin 3) 2) (by decide)
  have hH : (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} := rfl
  have hK : (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 2} := rfl
  have four : Nat.card ((H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))) = 4 := by
    have e : ((H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))) =
        ((({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) * {1, Equiv.swap 0 2} :
          Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
      rw [hH, hK]; push_cast; rfl
    rw [e]
    change Set.ncard _ = 4
    rw [Set.ncard_coe_finset]; decide
  refine ⟨?_, ⟨H, K, hH, hK, four, six, by decide, ?_⟩, fun G _ H K =>
    ⟨card_left_dvd H K, card_right_dvd H K⟩⟩
  · intro h
    have := h (Equiv.Perm (Fin 3)) H K
    rw [four, six] at this
    revert this; decide
  · rintro ⟨L, hL⟩
    have := L.card_subgroup_dvd_card
    have c : Nat.card L = 4 := by rw [← four, ← hL]; rfl
    rw [c, six] at this
    revert this; decide

/-! ### Subsets and powers -/

/-- `grp.cosets.lagrange/size-of-a-subset`: a subset that contains `e` and whose size divides
`|G|` need not be a subgroup: `{0, 1}` in `ℤ/4`. -/
theorem size_of_a_subset :
    (¬ ∀ (G : Type) [Group G] [Finite G] (S : Set G), 1 ∈ S → Nat.card S ∣ Nat.card G →
      ∃ H : Subgroup G, (H : Set G) = S) ∧
    ((0 : ZMod 4) ∈ ({0, 1} : Set (ZMod 4)) ∧ Nat.card ({0, 1} : Set (ZMod 4)) = 2 ∧
      Nat.card (ZMod 4) = 4 ∧ ¬ ∃ H : AddSubgroup (ZMod 4), (H : Set (ZMod 4)) = {0, 1}) := by
  have two : Nat.card ({0, 1} : Set (ZMod 4)) = 2 := Set.ncard_pair (by decide)
  have four : Nat.card (ZMod 4) = 4 := by simp
  have no : ¬ ∃ H : AddSubgroup (ZMod 4), (H : Set (ZMod 4)) = {0, 1} := by
    rintro ⟨H, hH⟩
    have h1 : (1 : ZMod 4) ∈ (H : Set (ZMod 4)) := by rw [hH]; simp
    have h2 : (1 + 1 : ZMod 4) ∈ (H : Set (ZMod 4)) := H.add_mem h1 h1
    rw [hH] at h2
    revert h2; simp; decide
  refine ⟨fun h => ?_, by simp, two, four, no⟩
  obtain ⟨H, hH⟩ := h (Multiplicative (ZMod 4)) (Multiplicative.toAdd ⁻¹' {0, 1}) (by simp) (by
    change Nat.card ({0, 1} : Set (ZMod 4)) ∣ Nat.card (ZMod 4)
    rw [two, four]; decide)
  exact no ⟨Subgroup.toAddSubgroup' H, hH⟩

/-- `grp.cosets.lagrange/sixth-power`: the elements of `S₄` with `g ^ 6 ≠ e` are exactly the
cycles of length 4. They have order 4, which does not divide 6, although 6 divides `24 = |S₄|`.
Every `g` in `S₄` has `g ^ 24 = e` and even `g ^ 12 = e`. -/
theorem sixth_power :
    (∀ g : Equiv.Perm (Fin 4), g ^ 6 ≠ 1 ↔ g.IsCycle ∧ g.supportFinset.card = 4) ∧
    (∃ g : Equiv.Perm (Fin 4), g ^ 6 ≠ 1) ∧
    (∀ g : Equiv.Perm (Fin 4), g.IsCycle ∧ g.supportFinset.card = 4 → orderOf g = 4) ∧ ¬ 4 ∣ 6 ∧
    Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ 6 ∣ 24 ∧
    (∀ g : Equiv.Perm (Fin 4), g ^ 24 = 1) ∧ (∀ g : Equiv.Perm (Fin 4), g ^ 12 = 1) := by
  have c : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  refine ⟨?_, ⟨finRotate 4, by decide +kernel⟩, fun g h => h.1.orderOf.trans h.2, by decide, c,
    by decide, fun g => c ▸ pow_card_eq_one', by decide +kernel⟩
  unfold Equiv.Perm.IsCycle
  decide +kernel

/-! ### Which proof would you take along? -/

/-- `grp.cosets.lagrange/seven-elements-move`: if a group with 7 elements acts on a finite set and
only `e` fixes a point, every orbit has 7 points, and the number of points is 7 times the number
of orbits. -/
theorem seven_elements_move {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (hG : Nat.card G = 7) (free : ∀ (g : G) (x : X), g • x = x → g = 1) :
    (∀ x : X, Nat.card (MulAction.orbit G x) = 7) ∧
    Nat.card X = 7 * Nat.card (MulAction.orbitRel.Quotient G X) ∧ 7 ∣ Nat.card X := by
  have orb : ∀ x : X, Nat.card (MulAction.orbit G x) = 7 := by
    intro x
    rw [← hG]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun g : G => (⟨g • x, g, rfl⟩ : MulAction.orbit G x)) ⟨?_, ?_⟩)).symm
    · intro a b h
      have h' : a • x = b • x := Subtype.ext_iff.mp h
      have := free (b⁻¹ * a) x (by rw [mul_smul, h', inv_smul_smul])
      exact (inv_mul_eq_one.mp this).symm
    · rintro ⟨_, g, rfl⟩
      exact ⟨g, rfl⟩
  have count : Nat.card X = 7 * Nat.card (MulAction.orbitRel.Quotient G X) := by
    classical
    have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma,
      Finset.sum_congr rfl fun q _ => orb q.out]
    simp [mul_comm]
  exact ⟨orb, count, Dvd.intro _ count.symm⟩

/-- `grp.cosets.lagrange/conjugates-of-h`: `G` moves its subgroups by `K ↦ gKg⁻¹`; the conjugates
of `H` are the orbit of `H`, orbit size times stabiliser size is `|G|`, and so the number of
conjugates divides `|G|`. `G` is finite, as in the question. -/
theorem conjugates_of_h {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {K : Subgroup G | ∃ g : G, (K : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G)} *
      Nat.card {g : G | (fun x => g * x * g⁻¹) '' (H : Set G) = H} = Nat.card G ∧
    Nat.card {K : Subgroup G | ∃ g : G, (K : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G)} ∣
      Nat.card G := by
  let _ : MulAction G (Subgroup G) := MulAction.compHom _ (MulAut.conj : G →* MulAut G)
  have coe : ∀ g : G, ((g • H : Subgroup G) : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G) :=
    fun g => rfl
  have o : {K : Subgroup G | ∃ g : G, (K : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G)} =
      MulAction.orbit G H := by
    ext K
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, SetLike.coe_injective ((coe g).trans hg.symm)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, coe g⟩
  have s : {g : G | (fun x => g * x * g⁻¹) '' (H : Set G) = H} =
      (MulAction.stabilizer G H : Set G) := by
    ext g
    rw [Set.mem_ofPred_eq, ← coe, SetLike.coe_set_eq]
    rfl
  have key := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G H)
  rw [Nat.card_prod] at key
  rw [o, s]
  exact ⟨key, Dvd.intro _ key⟩

/-- `grp.cosets.lagrange/infinite-coordinates`: for every subgroup of every group, finite or not,
a set `T` with one element `t` in each left coset makes every `g` a product `th` in exactly one way.
With one element in each right coset every `g` is `ht` in exactly one way. Besides, these give
bijections of `G` with `T × H` and with `H × T`, which the question does not ask for. -/
theorem infinite_coordinates {G : Type*} [Group G] (H : Subgroup G) :
    (∃ T : Set G, (∀ g : G, ∃! t : G, t ∈ T ∧ t ∈ g • (H : Set G)) ∧
      (∀ g : G, ∃! p : T × H, (p.1 : G) * p.2 = g) ∧ Nonempty (G ≃ T × H)) ∧
    (∃ T : Set G, (∀ g : G, ∃! t : G, t ∈ T ∧ t ∈ MulOpposite.op g • (H : Set G)) ∧
      (∀ g : G, ∃! p : H × T, (p.1 : G) * p.2 = g) ∧ Nonempty (G ≃ H × T)) := by
  have hl : ∀ g x : G, x ∈ g • (H : Set G) ↔ g⁻¹ * x ∈ H := by
    intro g x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hr : ∀ g x : G, x ∈ MulOpposite.op g • (H : Set G) ↔ x * g⁻¹ ∈ H := by
    intro g x; simp [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv]
  let T : Set G := Set.range (Quotient.out : G ⧸ H → G)
  have tl : ∀ g : G, ∃! t : G, t ∈ T ∧ t ∈ g • (H : Set G) := by
    intro g
    refine ⟨((g : G ⧸ H)).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · rw [hl, ← QuotientGroup.eq]; simp
    · rintro _ ⟨⟨q, rfl⟩, hq⟩
      rw [hl, ← QuotientGroup.eq] at hq
      simp only [QuotientGroup.out_eq'] at hq
      rw [hq]
  have ul : ∀ g : G, ∃! p : T × H, (p.1 : G) * p.2 = g := by
    intro g
    obtain ⟨t, ⟨ht, hg⟩, hu⟩ := tl g
    rw [hl] at hg
    refine ⟨(⟨t, ht⟩, ⟨t⁻¹ * g, by simpa using H.inv_mem hg⟩), by simp, ?_⟩
    rintro ⟨⟨t', ht'⟩, ⟨h, hh⟩⟩ e
    simp only at e
    have : t' = t := hu t' ⟨ht', by rw [hl, ← e]; simpa using hh⟩
    subst this
    simp [← e]
  have tr : ∀ g : G, ∃! t : G, t ∈ T⁻¹ ∧ t ∈ MulOpposite.op g • (H : Set G) := by
    intro g
    obtain ⟨t, ⟨ht, hg⟩, hu⟩ := tl g⁻¹
    rw [hl] at hg
    refine ⟨t⁻¹, ⟨by simpa using ht, by rw [hr]; simpa using H.inv_mem hg⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    rw [hr] at hs'
    rw [← hu s⁻¹ ⟨hs, by rw [hl]; simpa using H.inv_mem hs'⟩, inv_inv]
  have ur : ∀ g : G, ∃! p : H × (T⁻¹ : Set G), (p.1 : G) * p.2 = g := by
    intro g
    obtain ⟨t, ⟨ht, hg⟩, hu⟩ := tr g
    rw [hr] at hg
    refine ⟨(⟨g * t⁻¹, by simpa using H.inv_mem hg⟩, ⟨t, ht⟩), by simp, ?_⟩
    rintro ⟨⟨h, hh⟩, ⟨t', ht'⟩⟩ e
    simp only at e
    have : t' = t := hu t' ⟨ht', by rw [hr, ← e]; simpa using hh⟩
    subst this
    simp [← e]
  exact ⟨⟨T, tl, ul, ⟨(Equiv.ofBijective _
      ((Function.bijective_iff_existsUnique fun p : T × H => (p.1 : G) * p.2).mpr ul)).symm⟩⟩,
    ⟨T⁻¹, tr, ur, ⟨(Equiv.ofBijective _
      ((Function.bijective_iff_existsUnique fun p : H × (T⁻¹ : Set G) =>
        (p.1 : G) * p.2).mpr ur)).symm⟩⟩⟩

#print axioms twelve_and_six
#print axioms size_of_hk
#print axioms size_of_a_subset
#print axioms sixth_power
#print axioms seven_elements_move
#print axioms conjugates_of_h
#print axioms infinite_coordinates

end Arche.Drills.Items.Lagrange
