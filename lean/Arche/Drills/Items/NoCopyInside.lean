import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.products.complements.no-copy-inside`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.NoCopyInside

open scoped Pointwise

/-- Two subgroups of a finite cyclic group with equally many elements are equal. -/
@[to_additive /-- Two subgroups of a finite cyclic additive group with equally many elements are
equal. -/]
theorem cyclic_eq_of_card {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G, Nat.card L = Nat.card K →
      (L : Set G) = {x : G | x ^ Nat.card K = 1} := by
    intro L hL
    refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_ (Set.toFinite _)
    · have : (⟨x, hx⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
      rw [hL] at this
      exact congrArg Subtype.val this
    · have h1 := IsCyclic.card_pow_eq_one_le (α := G) (n := Nat.card K) Nat.card_pos
      have h2 : (L : Set G).ncard = Nat.card K := hL
      rw [h2, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      exact h1
  exact SetLike.coe_injective ((key H h).trans (key K rfl).symm)

/-- A finite cyclic group has a subgroup of each order that divides the number of its elements. -/
@[to_additive /-- A finite cyclic additive group has a subgroup of each order that divides the
number of its elements. -/]
theorem cyclic_exists_card {G : Type*} [Group G] [Finite G] [IsCyclic G] (d : ℕ)
    (hd : d ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨e, he⟩ := hd
  have hpos : 0 < Nat.card G := Nat.card_pos
  have he0 : e ≠ 0 := by rintro rfl; omega
  refine ⟨Subgroup.zpowers (g ^ e), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd he0 (hg ▸ he ▸ Dvd.intro_left d rfl), hg, he]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)

/-- In a finite group `H` is a complement of `N` if and only if the orders multiply to the order of
the group and the two subgroups meet only in the identity. -/
@[to_additive add_complement_iff /-- In a finite additive group `H` is a complement of `N` if and
only if the orders multiply to the order of the group and the two subgroups meet only in zero. -/]
theorem complement_iff {G : Type*} [Group G] [Finite G] (N H : Subgroup G) :
    N.IsComplement' H ↔ Nat.card N * Nat.card H = Nat.card G ∧ ∀ x ∈ N, x ∈ H → x = 1 := by
  constructor
  · intro h
    refine ⟨(Nat.card_prod N H).symm.trans (Nat.card_congr (Equiv.ofBijective _ h)),
      fun x hx hx' => ?_⟩
    have := @h.1 (⟨x, hx⟩, 1) (1, ⟨x, hx'⟩) (by simp)
    exact congrArg Subtype.val (Prod.ext_iff.1 this).1
  · rintro ⟨h1, h2⟩
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, (Nat.card_prod N H).trans h1⟩
    rintro ⟨n, h⟩ ⟨n', h'⟩ e
    change (n : G) * h = n' * h' at e
    have e' : (n' : G)⁻¹ * n = h' * (h : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have e1 := h2 _ (N.mul_mem (N.inv_mem n'.2) n.2)
      (e' ▸ H.mul_mem h'.2 (H.inv_mem h.2))
    have a1 : n = n' := Subtype.ext (inv_mul_eq_one.1 e1).symm
    have a2 : h = h' := Subtype.ext (mul_inv_eq_one.1 (e'.symm.trans e1)).symm
    rw [a1, a2]

/-- In a finite cyclic group `H` is a complement of `N` if and only if the orders multiply to the
order of the group and are coprime. -/
@[to_additive /-- In a finite cyclic additive group `H` is a complement of `N` if and only if the
orders multiply to the order of the group and are coprime. -/]
theorem cyclic_complement_iff {G : Type*} [Group G] [Finite G] [IsCyclic G] (N H : Subgroup G) :
    N.IsComplement' H ↔
      Nat.card N * Nat.card H = Nat.card G ∧ (Nat.card N).Coprime (Nat.card H) := by
  rw [complement_iff]
  refine and_congr_right fun hm => ⟨fun h => ?_, fun h x hx hx' => ?_⟩
  swap
  · have h1 : orderOf x ∣ Nat.card N := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : N); rwa [Subgroup.orderOf_mk] at this
    have h2 : orderOf x ∣ Nat.card H := by
      have := orderOf_dvd_natCard (⟨x, hx'⟩ : H); rwa [Subgroup.orderOf_mk] at this
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h h1 h2)
  obtain ⟨A, hA⟩ := cyclic_exists_card (G := N) _ (Nat.gcd_dvd_left (Nat.card N) (Nat.card H))
  obtain ⟨B, hB⟩ := cyclic_exists_card (G := H) _ (Nat.gcd_dvd_right (Nat.card N) (Nat.card H))
  have cA : Nat.card (A.map N.subtype) = (Nat.card N).gcd (Nat.card H) := by
    rw [Subgroup.card_map_of_injective N.subtype_injective, hA]
  have cB : Nat.card (B.map H.subtype) = (Nat.card N).gcd (Nat.card H) := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, hB]
  have e := cyclic_eq_of_card _ _ (cA.trans cB.symm)
  have hb : A.map N.subtype = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    exact h x (Subgroup.map_subtype_le A hx) (Subgroup.map_subtype_le B (e ▸ hx))
  rw [hb, Subgroup.card_bot] at cA
  exact cA.symm

/-- The orders of the subgroups with a complement in a finite cyclic group with `n` elements are the
divisors `d` of `n` for which `d` and `n / d` are coprime. -/
@[to_additive /-- The orders of the subgroups with a complement in a finite cyclic additive group
with `n` elements are the divisors `d` of `n` for which `d` and `n / d` are coprime. -/]
theorem cyclic_orders {G : Type*} [Group G] [Finite G] [IsCyclic G] (n : ℕ) (hn : Nat.card G = n) :
    (fun N : Subgroup G => Nat.card N) '' {N | N.Normal ∧ ∃ H, N.IsComplement' H} =
      (n.divisors.filter fun d => d.Coprime (n / d) : Finset ℕ) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨N, ⟨-, H, h⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (cyclic_complement_iff N H).1 h
    have : n / Nat.card N = Nat.card H := by
      rw [← hn, ← h1]; exact Nat.mul_div_cancel_left _ Nat.card_pos
    exact ⟨⟨hn ▸ Subgroup.card_subgroup_dvd_card N, by omega⟩, this ▸ h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨N, hN⟩ := cyclic_exists_card (G := G) d (hn ▸ h1)
    obtain ⟨H, hH⟩ := cyclic_exists_card (G := G) (n / d) 
      (hn.symm ▸ Nat.div_dvd_of_dvd h1)
    have := IsCyclic.isMulCommutative (α := G)
    refine ⟨N, ⟨inferInstance, H, (cyclic_complement_iff N H).2 ?_⟩, hN⟩
    rw [hN, hH, hn]
    exact ⟨Nat.mul_div_cancel' h1, h3⟩

/-- The number of subgroups with a complement in a finite cyclic group with `n` elements is the
number of divisors `d` of `n` for which `d` and `n / d` are coprime. -/
@[to_additive /-- The number of subgroups with a complement in a finite cyclic additive group with
`n` elements is the number of divisors `d` of `n` for which `d` and `n / d` are coprime. -/]
theorem cyclic_count {G : Type*} [Group G] [Finite G] [IsCyclic G] (n : ℕ) (hn : Nat.card G = n) :
    {N : Subgroup G | N.Normal ∧ ∃ H, N.IsComplement' H}.ncard =
      (n.divisors.filter fun d => d.Coprime (n / d)).card := by
  rw [← Set.ncard_coe_finset, ← cyclic_orders (G := G) n hn]
  exact (Set.ncard_image_of_injective _ fun H K h => cyclic_eq_of_card H K h).symm

/-- The quaternion group. The eight elements `1, -1, i, -i` and `j, -j, k, -k` are
`a 0, a 2, a 1, a 3` and `xa 0, xa 2, xa 3, xa 1`. -/
abbrev Q8 := QuaternionGroup 2

open QuaternionGroup in
/-- Every subgroup of the quaternion group other than `{1}` contains `-1`. -/
theorem neg_one_mem (H : Subgroup Q8) (h : H ≠ ⊥) : (a 2 : Q8) ∈ H := by
  obtain ⟨⟨x, hx⟩, h0⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
  have h1 : x ≠ 1 := fun e => h0 (Subtype.ext e)
  have : ∀ y : Q8, y ≠ 1 → y = a 2 ∨ y * y = a 2 := by decide
  rcases this x h1 with e | e
  · exact e ▸ hx
  · exact e ▸ H.mul_mem hx hx

open QuaternionGroup in
/-- The only subgroups of the quaternion group with a complement are `{1}` and the whole group. -/
theorem q8_complement (N H : Subgroup Q8) (h : N.IsComplement' H) : N = ⊥ ∨ N = ⊤ := by
  by_contra! hc
  have hH : H ≠ ⊥ := by
    rintro rfl
    exact hc.2 (Subgroup.isComplement'_bot_right.1 h)
  have := Subgroup.disjoint_def.1 h.disjoint (neg_one_mem N hc.1) (neg_one_mem H hH)
  exact absurd this (by decide)

open QuaternionGroup in
/-- `how-many-split-off`: the numbers of normal subgroups with a complement are `2`, `4`, `8`, `2`.
In every finite cyclic group with `n` elements there is one subgroup of each order `d` that divides
`n`, a complement of it has order `n / d`, and it has one if and only if `d` and `n / d` are coprime;
for `12` this leaves `1, 3, 4, 12`, and for `30` all eight divisors. Modulo `8` every subgroup other
than `{0}` contains `4`, in `Q₈` every one other than `{1}` contains `-1`. The trivial subgroup and
the whole group are complements of each other in every group. The names of the elements of `Q₈` obey
the usual rules `i² = j² = k² = -1`, `ij = k`, `ji = -k`. -/
theorem how_many_split_off :
    {N : AddSubgroup (ZMod 8) | N.Normal ∧ ∃ H, N.IsComplement' H}.ncard = 2 ∧
    {N : AddSubgroup (ZMod 12) | N.Normal ∧ ∃ H, N.IsComplement' H}.ncard = 4 ∧
    {N : AddSubgroup (ZMod 30) | N.Normal ∧ ∃ H, N.IsComplement' H}.ncard = 8 ∧
    {N : Subgroup Q8 | N.Normal ∧ ∃ H, N.IsComplement' H}.ncard = 2 ∧
    (∀ N : AddSubgroup (ZMod 8), N ≠ ⊥ → (4 : ZMod 8) ∈ N) ∧
    (∀ N : Subgroup Q8, N ≠ ⊥ → (a 2 : Q8) ∈ N) ∧
    (∀ (n : ℕ) [NeZero n], (∀ d, d ∣ n → ∃! N : AddSubgroup (ZMod n), Nat.card N = d) ∧
      (∀ N H : AddSubgroup (ZMod n), N.IsComplement' H ↔
        Nat.card H = n / Nat.card N ∧ (Nat.card N).Coprime (n / Nat.card N)) ∧
      (∀ N H : AddSubgroup (ZMod n), Nat.card H = n / Nat.card N →
        (N ⊓ H = ⊥ ↔ (Nat.card N).Coprime (n / Nat.card N)))) ∧
    ((fun N : AddSubgroup (ZMod 12) => Nat.card N) '' {N | N.Normal ∧ ∃ H, N.IsComplement' H} =
        {1, 3, 4, 12} ∧
      (fun N : AddSubgroup (ZMod 30) => Nat.card N) '' {N | N.Normal ∧ ∃ H, N.IsComplement' H} =
        (Nat.divisors 30 : Set ℕ) ∧ (Nat.divisors 30).card = 8) ∧
    (∀ (G : Type*) [Group G], (⊥ : Subgroup G).IsComplement' ⊤ ∧
      (⊤ : Subgroup G).IsComplement' ⊥) ∧
    ((a 0 : Q8) = 1 ∧ (a 1 : Q8) * a 1 = a 2 ∧ (xa 0 : Q8) * xa 0 = a 2 ∧
      (xa 3 : Q8) * xa 3 = a 2 ∧ (a 1 : Q8) * xa 0 = xa 3 ∧ (xa 0 : Q8) * a 1 = xa 1 ∧
      (a 2 : Q8) * a 1 = a 3 ∧ (a 2 : Q8) * xa 0 = xa 2 ∧ (a 2 : Q8) * xa 3 = xa 1) := by
  refine ⟨?_, ?_, ?_, ?_, fun N hN => ?_, neg_one_mem, fun n _ => ⟨fun d hd => ?_, ?_, ?_⟩,
    ⟨?_, ?_, by decide⟩, fun G _ => ⟨Subgroup.isComplement'_bot_top, Subgroup.isComplement'_top_bot⟩,
    by decide⟩
  · rw [addCyclic_count 8 (Nat.card_zmod 8)]; decide
  · rw [addCyclic_count 12 (Nat.card_zmod 12)]; decide
  · rw [addCyclic_count 30 (Nat.card_zmod 30)]; decide
  · have : {N : Subgroup Q8 | N.Normal ∧ ∃ H, N.IsComplement' H} = {⊥, ⊤} := by
      ext N
      constructor
      · rintro ⟨-, H, h⟩; exact q8_complement N H h
      · rintro (rfl | rfl)
        · exact ⟨inferInstance, ⊤, Subgroup.isComplement'_bot_top⟩
        · exact ⟨inferInstance, ⊥, Subgroup.isComplement'_top_bot⟩
    rw [this, Set.ncard_pair bot_ne_top]
  · obtain ⟨⟨x, hx⟩, h0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hN
    have h1 : x ≠ 0 := fun e => h0 (Subtype.ext e)
    have : ∀ y : ZMod 8, y ≠ 0 → 1 • y = 4 ∨ 2 • y = 4 ∨ 4 • y = 4 := by decide
    rcases this x h1 with e | e | e <;> exact e ▸ N.nsmul_mem hx _
  · obtain ⟨N, hN⟩ := addCyclic_exists_card (G := ZMod n) d (by rwa [Nat.card_zmod])
    exact ⟨N, hN, fun K hK => addCyclic_eq_of_card K N (hK.trans hN.symm)⟩
  · intro N H
    have hd := AddSubgroup.card_addSubgroup_dvd_card N
    rw [addCyclic_complement_iff, Nat.card_zmod] at *
    constructor
    · rintro ⟨h1, h2⟩
      have : n / Nat.card N = Nat.card H := Nat.div_eq_of_eq_mul_right Nat.card_pos h1.symm
      exact ⟨this.symm, this ▸ h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1]
      exact ⟨Nat.mul_div_cancel' hd, h2⟩
  · intro N H hH
    have hd := AddSubgroup.card_addSubgroup_dvd_card N
    have hm : Nat.card N * Nat.card H = Nat.card (ZMod n) := by
      rw [hH, Nat.card_zmod] at *
      exact Nat.mul_div_cancel' hd
    rw [← hH, ← and_iff_right (a := _ = _) hm (b := Nat.Coprime _ _), ← addCyclic_complement_iff,
      add_complement_iff, and_iff_right hm, AddSubgroup.eq_bot_iff_forall]
    exact ⟨fun h x hx hx' => h x ⟨hx, hx'⟩, fun h x hx => h x hx.1 hx.2⟩
  · rw [addCyclic_orders 12 (Nat.card_zmod 12)]
    rw [show ((12 : ℕ).divisors.filter fun d => d.Coprime (12 / d)) = {1, 3, 4, 12} by decide]
    simp
  · rw [addCyclic_orders 30 (Nat.card_zmod 30)]
    rw [show ((30 : ℕ).divisors.filter fun d => d.Coprime (30 / d)) = Nat.divisors 30 by decide]

/-- The group `ℤ/2 × ℤ/4`. -/
abbrev T := ZMod 2 × ZMod 4

/-- A finite list of elements of `ℤ/2 × ℤ/4` that contains zero and is closed under addition and
negatives, as a subgroup. -/
def sub (S : Finset T) (h0 : 0 ∈ S) (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hn : ∀ x ∈ S, -x ∈ S) :
    AddSubgroup T where
  carrier := S
  zero_mem' := h0
  add_mem' := fun hx hy => ha _ hx _ hy
  neg_mem' := fun hx => hn _ hx

/-- Membership in `sub S` is membership in the list `S`. -/
theorem mem_sub (S : Finset T) (h0 ha hn) (x : T) : x ∈ sub S h0 ha hn ↔ x ∈ S := Iff.rfl

/-- The subgroup of all `(0, k)`. -/
def A : AddSubgroup T :=
  sub {(0, 0), (0, 1), (0, 2), (0, 3)} (by decide) (by decide) (by decide)

/-- The subgroup `{(0,0), (1,1), (0,2), (1,3)}`. -/
def B : AddSubgroup T :=
  sub {(0, 0), (1, 1), (0, 2), (1, 3)} (by decide) (by decide) (by decide)

/-- The subgroup `{(0,0), (1,0), (0,2), (1,2)}`. -/
def C : AddSubgroup T :=
  sub {(0, 0), (1, 0), (0, 2), (1, 2)} (by decide) (by decide) (by decide)

/-- The subgroups of `ℤ/2 × ℤ/4` with four elements are exactly `A`, `B` and `C`. -/
theorem four_elements (H : AddSubgroup T) : Nat.card H = 4 ↔ H = A ∨ H = B ∨ H = C := by
  classical
  have card_sub : ∀ (S : Finset T) (h0 ha hn), Nat.card (sub S h0 ha hn) = S.card := by
    intro S h0 ha hn
    change (S : Set T).ncard = _
    exact Set.ncard_coe_finset S
  constructor
  · intro h
    have hT : Nat.card T = 8 := by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [h, hT] at this; omega
    have h2 : ((0, 2) : T) ∈ H := by
      have := AddSubgroup.add_self_mem_of_index_two hi ((0, 1) : T)
      exact this
    have hy : ∃ y ∈ H, y ≠ 0 ∧ y ≠ (0, 2) := by
      by_contra! hc
      have hs : (H : Set T) ⊆ (({0, (0, 2)} : Finset T) : Set T) := fun x hx => by
        by_cases e : x = 0
        · simp [e]
        · simp [hc x hx e]
      have h1 := Set.ncard_le_ncard hs (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h1
      have h3 : (H : Set T).ncard = 4 := h
      have h4 : ({0, (0, 2)} : Finset T).card = 2 := by decide
      omega
    obtain ⟨y, hy, y0, y2⟩ := hy
    have full : ∀ (S : Finset T) (h0 ha hn), S.card = 4 → S ⊆ {0, (0, 2), y, y + (0, 2)} →
        H = sub S h0 ha hn := by
      intro S h0 ha hn hS hsub
      refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_
        (Set.toFinite _)).symm
      · have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        · exact H.zero_mem
        · exact h2
        · exact hy
        · exact H.add_mem hy h2
      · have h3 : (H : Set T).ncard = 4 := h
        have h4 : ((sub S h0 ha hn : AddSubgroup T) : Set T).ncard = S.card := card_sub S h0 ha hn
        omega
    have cases : ∀ y : T, y ≠ 0 → y ≠ (0, 2) →
        ({(0, 0), (0, 1), (0, 2), (0, 3)} : Finset T) ⊆ {0, (0, 2), y, y + (0, 2)} ∨
        ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset T) ⊆ {0, (0, 2), y, y + (0, 2)} ∨
        ({(0, 0), (1, 0), (0, 2), (1, 2)} : Finset T) ⊆ {0, (0, 2), y, y + (0, 2)} := by decide
    rcases cases y y0 y2 with e | e | e
    · exact Or.inl (full _ _ _ _ (by decide) e)
    · exact Or.inr (Or.inl (full _ _ _ _ (by decide) e))
    · exact Or.inr (Or.inr (full _ _ _ _ (by decide) e))
  · rintro (rfl | rfl | rfl) <;> exact card_sub _ _ _ _

/-- A subgroup of `ℤ/2 × ℤ/4` is a complement of `{0, x}`, with `x ≠ 0`, if and only if it has four
elements and does not contain `x`. -/
theorem complement_pair (x : T) (hx : x ≠ 0) (N : AddSubgroup T) (hN : (N : Set T) = {0, x})
    (H : AddSubgroup T) : N.IsComplement' H ↔ Nat.card H = 4 ∧ x ∉ H := by
  have hT : Nat.card T = 8 := by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have c : Nat.card N = 2 := by
    change (N : Set T).ncard = 2
    rw [hN, Set.ncard_pair hx.symm]
  have hxN : x ∈ N := by rw [← SetLike.mem_coe, hN]; simp
  rw [add_complement_iff, c, hT]
  refine and_congr (by omega) ⟨fun h hxH => hx (h x hxN hxH), fun h => ?_⟩
  intro y hy hyH
  rw [← SetLike.mem_coe, hN] at hy
  rcases hy with rfl | rfl
  · rfl
  · exact absurd hyH h

/-- `three-of-order-two`: in `ℤ/2 × ℤ/4` the subgroup `{(0,0), x}` has `2`, `0`, `2` complements for
`x = (1,0), (0,2), (1,2)`, and there is such a subgroup in each case. The subgroups with four
elements are exactly the three listed ones, `A`, `B` and `C`; one of these is a complement if and only
if it does not contain `x`. All three contain `(0,2)`, only `C` contains `(1,0)`, and only `C`
contains `(1,2)`. -/
theorem three_of_order_two :
    (∀ N : AddSubgroup T, (N : Set T) = {(0, 0), (1, 0)} →
      {H | N.IsComplement' H}.ncard = 2 ∧ {H | N.IsComplement' H} = {A, B}) ∧
    (∀ N : AddSubgroup T, (N : Set T) = {(0, 0), (0, 2)} →
      {H | N.IsComplement' H}.ncard = 0 ∧ {H | N.IsComplement' H} = ∅) ∧
    (∀ N : AddSubgroup T, (N : Set T) = {(0, 0), (1, 2)} →
      {H | N.IsComplement' H}.ncard = 2 ∧ {H | N.IsComplement' H} = {A, B}) ∧
    (∀ x ∈ ({(1, 0), (0, 2), (1, 2)} : Set T), ∃ N : AddSubgroup T, (N : Set T) = {(0, 0), x}) ∧
    (∀ H : AddSubgroup T, Nat.card H = 4 ↔ H = A ∨ H = B ∨ H = C) ∧
    ((A : Set T) = {(0, 0), (0, 1), (0, 2), (0, 3)} ∧
      (B : Set T) = {(0, 0), (1, 1), (0, 2), (1, 3)} ∧
      (C : Set T) = {(0, 0), (1, 0), (0, 2), (1, 2)}) ∧
    (∀ x : T, x ≠ 0 → ∀ N : AddSubgroup T, (N : Set T) = {0, x} → ∀ H : AddSubgroup T,
      N.IsComplement' H ↔ Nat.card H = 4 ∧ x ∉ H) ∧
    (((0, 2) : T) ∈ A ∧ ((0, 2) : T) ∈ B ∧ ((0, 2) : T) ∈ C) ∧
    (((1, 0) : T) ∉ A ∧ ((1, 0) : T) ∉ B ∧ ((1, 0) : T) ∈ C) ∧
    (((1, 2) : T) ∉ A ∧ ((1, 2) : T) ∉ B ∧ ((1, 2) : T) ∈ C) := by
  have m2 : ((0, 2) : T) ∈ A ∧ ((0, 2) : T) ∈ B ∧ ((0, 2) : T) ∈ C := by
    simp only [A, B, C, mem_sub]; decide
  have m0 : ((1, 0) : T) ∉ A ∧ ((1, 0) : T) ∉ B ∧ ((1, 0) : T) ∈ C := by
    simp only [A, B, C, mem_sub]; decide
  have m1 : ((1, 2) : T) ∉ A ∧ ((1, 2) : T) ∉ B ∧ ((1, 2) : T) ∈ C := by
    simp only [A, B, C, mem_sub]; decide
  have hAB : A ≠ B := by
    intro h
    have h1 : ((0, 1) : T) ∈ A := by simp only [A, mem_sub]; decide
    have h2 : ((0, 1) : T) ∉ B := by simp only [B, mem_sub]; decide
    exact h2 (h ▸ h1)
  have pair : ∀ x : T, x ≠ 0 → x ∉ A → x ∉ B → x ∈ C → ∀ N : AddSubgroup T,
      (N : Set T) = {0, x} → {H | N.IsComplement' H} = {A, B} := by
    intro x hx hA hB hC N hN
    ext H
    rw [Set.mem_ofPred_eq, complement_pair x hx N hN, four_elements]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · simp
      · simp
      · exact absurd hC h
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hA⟩
      · exact ⟨Or.inr (Or.inl rfl), hB⟩
  refine ⟨fun N hN => ?_, fun N hN => ?_, fun N hN => ?_, ?_, four_elements, ⟨?_, ?_, ?_⟩,
    complement_pair, m2, m0, m1⟩
  · have := pair (1, 0) (by decide) m0.1 m0.2.1 m0.2.2 N hN
    exact ⟨by rw [this, Set.ncard_pair hAB], this⟩
  · have : {H | N.IsComplement' H} = ∅ := by
      ext H
      rw [Set.mem_ofPred_eq, complement_pair (0, 2) (by decide) N hN, four_elements]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl | rfl, h⟩
      · exact h m2.1
      · exact h m2.2.1
      · exact h m2.2.2
    exact ⟨by rw [this, Set.ncard_empty], this⟩
  · have := pair (1, 2) (by decide) m1.1 m1.2.1 m1.2.2 N hN
    exact ⟨by rw [this, Set.ncard_pair hAB], this⟩
  · rintro x (rfl | rfl | rfl)
    · exact ⟨sub {(0, 0), (1, 0)} (by decide) (by decide) (by decide), by simp [sub]⟩
    · exact ⟨sub {(0, 0), (0, 2)} (by decide) (by decide) (by decide), by simp [sub]⟩
    · exact ⟨sub {(0, 0), (1, 2)} (by decide) (by decide) (by decide), by simp [sub]⟩
  · simp [A, sub]
  · simp [B, sub]
  · simp [C, sub]

/-- The symmetries of a square. `r 1` is a quarter turn and `sr 0` a reflection. -/
abbrev D4 := DihedralGroup 4

open DihedralGroup in
/-- The subgroup `{e, r²}` of the symmetries of a square. -/
def M : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = r 2}
  one_mem' := Or.inl rfl
  mul_mem' := by simp only [Set.mem_ofPred_eq]; decide
  inv_mem' := by simp only [Set.mem_ofPred_eq]; decide

open DihedralGroup in
/-- The subgroup `{e, r², s, r²s}` of the symmetries of a square. -/
def K4 : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = r 2 * sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by simp only [Set.mem_ofPred_eq]; decide
  inv_mem' := by simp only [Set.mem_ofPred_eq]; decide

/-- Membership in `M` can be decided. -/
instance : DecidablePred (· ∈ M) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = DihedralGroup.r 2))

/-- Membership in `K4` can be decided. -/
instance : DecidablePred (· ∈ K4) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
    x = DihedralGroup.r 2 * DihedralGroup.sr 0))

/-- `{e, r²}` is normal. -/
instance : M.Normal := ⟨by decide⟩

/-- A group with four elements in which every square is trivial is a Klein four-group. -/
theorem klein {G : Type*} [Group G] (h4 : Nat.card G = 4) (h2 : ∀ x : G, x ^ 2 = 1) :
    IsKleinFour G := by
  refine ⟨h4, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one h2) with h | h
  · have := Monoid.exp_eq_one_iff.1 h
    have := Nat.card_of_subsingleton (1 : G)
    omega
  · exact h

/-- `K4` is isomorphic to the quotient by `M`: both have four elements and all squares trivial. -/
theorem k4_iso : Nonempty (K4 ≃* D4 ⧸ M) := by
  have cM : Nat.card M = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have cK : Nat.card K4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have cG : Nat.card D4 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have cQ : Nat.card (D4 ⧸ M) = 4 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [cM, cG] at this; omega
  have := klein cK (by decide)
  have := klein cQ (by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    revert g; decide)
  exact IsKleinFour.nonempty_mulEquiv

/-- `copy-or-complement`: let `K` be a subgroup of a finite group `G`, isomorphic to `G/N`. Then
`|N| · |K| = |G|`, and `K` is a complement of `N` if `N ∩ K` is trivial, or if the orders are
coprime, or if `NK = G`; the first and the last condition are equivalent. It is not enough that `K`
does not lie in `N`, nor that `K` is normal, nor both: in the symmetries of a square take
`N = {e, r²}` and `K = {e, r², s, r²s}`, which contains `N`. -/
theorem copy_or_complement :
    (∀ (G : Type*) [Group G] [Finite G] (N K : Subgroup G) [N.Normal], Nonempty (K ≃* G ⧸ N) →
      Nat.card N * Nat.card K = Nat.card G ∧
      (N ⊓ K = ⊥ → N.IsComplement' K) ∧
      ((Nat.card N).Coprime (Nat.card K) → N.IsComplement' K) ∧
      ((N : Set G) * (K : Set G) = Set.univ → N.IsComplement' K) ∧
      (N ⊓ K = ⊥ ↔ (N : Set G) * (K : Set G) = Set.univ)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (N K : Subgroup G) [N.Normal], Nonempty (K ≃* G ⧸ N) →
      ¬ K ≤ N → N.IsComplement' K) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (N K : Subgroup G) [N.Normal], Nonempty (K ≃* G ⧸ N) →
      K.Normal → N.IsComplement' K) ∧
    ((∀ x : D4 ⧸ M, x ^ 2 = 1) ∧ Nonempty (K4 ≃* D4 ⧸ M) ∧ K4.Normal ∧ ¬ K4 ≤ M ∧ M ≤ K4 ∧
      ¬ M.IsComplement' K4) := by
  have hn : K4.Normal := ⟨by decide⟩
  have hle : ¬ K4 ≤ M := fun h => absurd (h (show DihedralGroup.sr 0 ∈ K4 by decide)) (by decide)
  have hge : M ≤ K4 := fun x hx => by
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hc : ¬ M.IsComplement' K4 := fun h => absurd
    (Subgroup.disjoint_def.1 h.disjoint (show DihedralGroup.r 2 ∈ M by decide) (by decide))
    (by decide)
  refine ⟨fun G _ _ N K _ ⟨e⟩ => ?_, fun h => hc (h D4 M K4 k4_iso hle),
    fun h => hc (h D4 M K4 k4_iso hn), fun x => ?_, k4_iso, hn, hle, hge, hc⟩
  · have hm : Nat.card N * Nat.card K = Nat.card G := by
      rw [Nat.card_congr e.toEquiv, mul_comm]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm
    have h1 : N ⊓ K = ⊥ → N.IsComplement' K := fun h =>
      Subgroup.isComplement'_of_card_mul_and_disjoint hm (disjoint_iff.2 h)
    have h2 : (N : Set G) * (K : Set G) = Set.univ → N.IsComplement' K := fun h =>
      (Nat.bijective_iff_surjective_and_card _).2 ⟨fun g => by
        obtain ⟨n, hn, k, hk, e⟩ := Set.mem_mul.1 (h ▸ Set.mem_univ g)
        exact ⟨(⟨n, hn⟩, ⟨k, hk⟩), e⟩, (Nat.card_prod _ _).trans hm⟩
    exact ⟨hm, h1, Subgroup.isComplement'_of_coprime hm, h2,
      fun h => (h1 h).mul_eq, fun h => disjoint_iff.1 (h2 h).disjoint⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    revert g; decide

/-- If `G/N` is infinite and generated by the coset of `x`, then `x ^ k` lies in `N` only for
`k = 0`, and the subgroup generated by `x` is a complement of `N`. -/
theorem infinite_cyclic {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Infinite (G ⧸ N)] (x : G)
    (hx : ∀ q : G ⧸ N, q ∈ Subgroup.zpowers (x : G ⧸ N)) :
    (∀ k : ℤ, x ^ k ∈ N → k = 0) ∧ N.IsComplement' (Subgroup.zpowers x) := by
  have h0 : ∀ k : ℤ, x ^ k ∈ N → k = 0 := by
    intro k hk
    have ho : orderOf (x : G ⧸ N) = 0 := Infinite.orderOf_eq_zero_of_forall_mem_zpowers hx
    have : (x : G ⧸ N) ^ k = 1 := by
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]; exact hk
    have := orderOf_dvd_iff_zpow_eq_one.2 this
    rw [ho] at this
    simpa using this
  refine ⟨h0, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [Subgroup.disjoint_def]
    rintro y hy ⟨k, rfl⟩
    have := h0 k hy
    simp [this]
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hx (g : G ⧸ N))
    rw [← QuotientGroup.mk_zpow] at hk
    refine Set.mem_mul.2 ⟨g * (x ^ k)⁻¹, ?_, x ^ k, ⟨k, rfl⟩, by group⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hk,
      mul_inv_cancel]

/-- In a cyclic group with `30` elements there is one subgroup for each divisor `d` of `30`, the
numbers `d` and `30 / d` are coprime, and subgroups of these orders are complements. -/
theorem thirty {G : Type*} [Group G] (hG : IsCyclic G) (h30 : Nat.card G = 30) :
    (∀ d, d ∣ 30 → d.Coprime (30 / d) ∧ ∃! H : Subgroup G, Nat.card H = d) ∧
      ∀ N H : Subgroup G, Nat.card H = 30 / Nat.card N → N.IsComplement' H := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have cop : ∀ d, d ∣ 30 → d.Coprime (30 / d) := by
    intro d hd
    have : ∀ d ∈ Nat.divisors 30, d.Coprime (30 / d) := by decide
    exact this d (Nat.mem_divisors.2 ⟨hd, by norm_num⟩)
  refine ⟨fun d hd => ⟨cop d hd, ?_⟩, fun N H h => ?_⟩
  · obtain ⟨H, hH⟩ := cyclic_exists_card (G := G) d (h30 ▸ hd)
    exact ⟨H, hH, fun K hK => cyclic_eq_of_card K H (hK.trans hH.symm)⟩
  · have hd : Nat.card N ∣ 30 := h30 ▸ Subgroup.card_subgroup_dvd_card N
    rw [cyclic_complement_iff, h, h30]
    exact ⟨Nat.mul_div_cancel' hd, cop _ hd⟩

/-- The cyclic group with four elements, written multiplicatively. -/
abbrev C4 := Multiplicative (ZMod 4)

open QuaternionGroup in
/-- `what-promises-one`: a normal subgroup `N` of `G`, finite or not, has a complement if `G/N` is
infinite cyclic, namely the subgroup generated by any `x` whose coset generates `G/N`; and if `G` is
cyclic with `30` elements, namely every subgroup of order `30 / |N|`, which is coprime to `|N|`. It
is not enough that `G/N` is cyclic, or that `G` is abelian, because of the subgroup of order two in
the cyclic group of order four; nor that `N` is the centre, because of `{1, -1}` in the quaternion
group, which lies in every subgroup other than `{1}`. -/
theorem what_promises_one :
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], IsCyclic (G ⧸ N) →
      ∃ H, N.IsComplement' H) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], (∀ x y : G, x * y = y * x) →
      ∃ H, N.IsComplement' H) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], Infinite (G ⧸ N) → IsCyclic (G ⧸ N) →
      ∃ H, N.IsComplement' H) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], N = Subgroup.center G →
      ∃ H, N.IsComplement' H) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], IsCyclic G → Nat.card G = 30 →
      ∃ H, N.IsComplement' H) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], Infinite (G ⧸ N) → ∀ x : G,
      (∀ q : G ⧸ N, q ∈ Subgroup.zpowers (x : G ⧸ N)) →
      (∀ k : ℤ, x ^ k ∈ N → k = 0) ∧ N.IsComplement' (Subgroup.zpowers x)) ∧
    (∀ (G : Type*) [Group G], IsCyclic G → Nat.card G = 30 →
      (∀ d, d ∣ 30 → d.Coprime (30 / d) ∧ ∃! H : Subgroup G, Nat.card H = d) ∧
      ∀ N H : Subgroup G, Nat.card H = 30 / Nat.card N → N.IsComplement' H) ∧
    (∀ N : Subgroup C4, Nat.card N = 2 → IsCyclic (C4 ⧸ N) ∧ ¬ ∃ H, N.IsComplement' H) ∧
    ((Subgroup.center Q8 : Set Q8) = {1, a 2} ∧
      (∀ H : Subgroup Q8, H ≠ ⊥ → Subgroup.center Q8 ≤ H) ∧
      ¬ ∃ H, (Subgroup.center Q8).IsComplement' H) := by
  have four : ∀ N : Subgroup C4, Nat.card N = 2 → IsCyclic (C4 ⧸ N) ∧ ¬ ∃ H, N.IsComplement' H := by
    intro N hN
    refine ⟨isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N), ?_⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2⟩ := (cyclic_complement_iff N H).1 h
    have h4 : Nat.card C4 = 4 := Nat.card_zmod 4
    rw [hN, h4] at h1
    rw [hN, show Nat.card H = 2 by omega] at h2
    exact absurd h2 (by decide)
  obtain ⟨N, hN⟩ := cyclic_exists_card (G := C4) 2
    (by rw [show Nat.card C4 = 4 from Nat.card_zmod 4]; decide)
  have hz : (Subgroup.center Q8 : Set Q8) = {1, a 2} := by
    ext x
    rw [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  have hq : ¬ ∃ H, (Subgroup.center Q8).IsComplement' H := by
    rintro ⟨H, h⟩
    rcases q8_complement _ H h with e | e
    · have : (a 2 : Q8) ∈ (Subgroup.center Q8 : Set Q8) := by rw [hz]; simp
      rw [e] at this
      exact absurd (Subgroup.mem_bot.1 this) (by decide)
    · have : (a 1 : Q8) ∈ (Subgroup.center Q8 : Set Q8) := by rw [e]; trivial
      rw [hz] at this
      exact absurd this (by decide)
  refine ⟨fun h => (four N hN).2 (h C4 N (four N hN).1), fun h => (four N hN).2 (h C4 N mul_comm),
    fun G _ N _ _ hc => ?_, fun h => hq (h Q8 _ rfl), fun G _ N _ hc h30 => ?_,
    fun G _ N _ _ x hx => infinite_cyclic N x hx, fun G _ => thirty, four, hz, fun H hH => ?_, hq⟩
  · obtain ⟨q, hq⟩ := hc.exists_generator
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨_, (infinite_cyclic N x hq).2⟩
  · have hd : Nat.card N ∣ 30 := h30 ▸ Subgroup.card_subgroup_dvd_card N
    obtain ⟨H, hH, -⟩ := ((thirty hc h30).1 _ (Nat.div_dvd_of_dvd hd)).2
    exact ⟨H, (thirty hc h30).2 N H hH⟩
  · intro x hx
    rw [← SetLike.mem_coe, hz] at hx
    rcases hx with rfl | rfl
    · exact H.one_mem
    · exact neg_one_mem H hH

end Arche.Drills.Items.NoCopyInside
