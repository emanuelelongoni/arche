import Arche.Drills.Items.Transversal

/-!
Certificates for the fixed drills of
`library/drills/dev.grp.cosets.transversals.coordinates.yaml`.

`IsLeft H T` says that `T` contains exactly one element of each left coset of `H` in the whole group,
and `IsLeftIn K H T` below that `T` is a left transversal of `K` in the subgroup `H`. The points
`1, 2, 3, 4` of a drill are `0, 1, 2, 3` here, and in a product of permutations the right factor acts
first, as in the drills. `Nat.card` of an infinite set is `0`, so an equation with a positive number
also says that the set is finite.
-/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.TransversalCoordinates

open Arche.Drills.Items.Transversal (IsLeft IsRight IsAdd mem_left mem_right mem_add mem_int
  S3 H₀ T₀ T₀_left c132 mem_pair infinite_of_ne_zero)

/-- `T` is a left transversal of `K` in `H`: a subset of `H` that contains exactly one element of
each left coset `hK` with `h ∈ H`. -/
def IsLeftIn {G : Type*} [Group G] (K H : Subgroup G) (T : Set G) : Prop :=
  T ⊆ H ∧ ∀ h ∈ H, ∃! t : G, t ∈ T ∧ t ∈ h • (K : Set G)

/-- The same for additive groups. -/
def IsAddIn {A : Type*} [AddGroup A] (K H : AddSubgroup A) (T : Set A) : Prop :=
  T ⊆ H ∧ ∀ h ∈ H, ∃! t : A, t ∈ T ∧ t ∈ h +ᵥ (K : Set A)

section General

variable {G : Type*} [Group G]

/-- Two points of a transversal in the same coset are equal. -/
theorem IsLeftIn.eq {K H : Subgroup G} {T : Set G} (hT : IsLeftIn K H T) {t t' : G} (ht : t ∈ T)
    (ht' : t' ∈ T) (h : t⁻¹ * t' ∈ K) : t = t' :=
  (hT.2 t (hT.1 ht)).unique ⟨ht, (mem_left K _ _).2 (by simp [K.one_mem])⟩
    ⟨ht', (mem_left K _ _).2 h⟩

/-- Every element of `H` is a point times an element of `K`. -/
theorem IsLeftIn.exists {K H : Subgroup G} {T : Set G} (hT : IsLeftIn K H T) {h : G}
    (hh : h ∈ H) : ∃ t ∈ T, ∃ k ∈ K, h = t * k := by
  obtain ⟨t, ⟨ht, hm⟩, -⟩ := hT.2 h hh
  rw [mem_left] at hm
  exact ⟨t, ht, t⁻¹ * h, by simpa using K.inv_mem hm, by simp⟩

/-- A left transversal in `G` is one in the largest subgroup. -/
theorem isLeftIn_top {H : Subgroup G} {T : Set G} : IsLeftIn H ⊤ T ↔ IsLeft H T :=
  ⟨fun h g => h.2 g trivial, fun h => ⟨fun _ _ => trivial, fun g _ => h g⟩⟩

/-- There is always a left transversal, by the axiom of choice. -/
theorem exists_isLeftIn (K H : Subgroup G) (hK : K ≤ H) : ∃ T, IsLeftIn K H T := by
  have key : ∀ g : G, g⁻¹ * (g : G ⧸ K).out ∈ K := fun g => by rw [← QuotientGroup.eq]; simp
  refine ⟨{t | t ∈ H ∧ (t : G ⧸ K).out = t}, fun t h => h.1, fun h hh => ?_⟩
  refine ⟨(h : G ⧸ K).out, ⟨⟨?_, by simp⟩, (mem_left K _ _).2 (key h)⟩, ?_⟩
  · simpa using H.mul_mem hh (hK (key h))
  · rintro t ⟨⟨-, ht⟩, hm⟩
    rw [mem_left, ← QuotientGroup.eq] at hm
    rw [hm, ht]

/-- `(t, k) ↦ tk` counts `H`: as many points as `|H| / |K|`. -/
theorem IsLeftIn.card {K H : Subgroup G} {T : Set G} (hK : K ≤ H) (hT : IsLeftIn K H T) :
    Nat.card T * Nat.card K = Nat.card H := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : T × K => (⟨p.1 * p.2, H.mul_mem (hT.1 p.1.2) (hK p.2.2)⟩ : H)) ⟨?_, ?_⟩)
  · rintro ⟨⟨t, ht⟩, ⟨k, hk⟩⟩ ⟨⟨t', ht'⟩, ⟨k', hk'⟩⟩ e
    have e : t * k = t' * k' := Subtype.ext_iff.mp e
    obtain rfl : t = t' := hT.eq ht ht' (by
      rw [show t⁻¹ * t' = k * k'⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e]; simp]
      exact K.mul_mem hk (K.inv_mem hk'))
    obtain rfl := mul_left_cancel e
    rfl
  · rintro ⟨h, hh⟩
    obtain ⟨t, ht, k, hk, rfl⟩ := hT.exists hh
    exact ⟨(⟨t, ht⟩, ⟨k, hk⟩), rfl⟩

/-- Along `K ≤ H ≤ G` every element has exactly one name `stk`. -/
theorem names {K H : Subgroup G} (hK : K ≤ H) {S T : Set G} (hS : IsLeft H S)
    (hT : IsLeftIn K H T) (g : G) :
    ∃! p : G × G × G, p.1 ∈ S ∧ p.2.1 ∈ T ∧ p.2.2 ∈ K ∧ g = p.1 * p.2.1 * p.2.2 := by
  have hS := isLeftIn_top.2 hS
  obtain ⟨s, hs, h, hh, rfl⟩ := hS.exists (h := g) trivial
  obtain ⟨t, ht, k, hk, rfl⟩ := hT.exists hh
  refine ⟨(s, t, k), ⟨hs, ht, hk, (mul_assoc _ _ _).symm⟩, ?_⟩
  rintro ⟨s', t', k'⟩ ⟨hs' : s' ∈ S, ht' : t' ∈ T, hk' : k' ∈ K, e : _ = s' * t' * k'⟩
  obtain rfl : s = s' := hS.eq hs hs' (by
    rw [show s⁻¹ * s' = (t * k) * (t' * k')⁻¹ by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← mul_assoc s', ← e]; simp]
    exact H.mul_mem hh (H.inv_mem (H.mul_mem (hT.1 ht') (hK hk'))))
  rw [mul_assoc] at e
  have e := mul_left_cancel e
  obtain rfl : t = t' := hT.eq ht ht' (by
    rw [show t⁻¹ * t' = k * k'⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e]; simp]
    exact K.mul_mem hk (K.inv_mem hk'))
  obtain rfl := mul_left_cancel e
  rfl

/-- Transversals multiply, the point for the large subgroup in front. -/
theorem product {K H : Subgroup G} (hK : K ≤ H) {S T : Set G} (hS : IsLeft H S)
    (hT : IsLeftIn K H T) : IsLeft K {g | ∃ s ∈ S, ∃ t ∈ T, g = s * t} := by
  intro g
  obtain ⟨⟨s, t, k⟩, ⟨hs, ht, hk, e⟩, hu⟩ := names hK hS hT g
  change k ∈ K at hk
  change g = s * t * k at e
  subst e
  refine ⟨s * t, ⟨⟨s, hs, t, ht, rfl⟩, ?_⟩, ?_⟩
  · rw [mem_left, show (s * t * k)⁻¹ * (s * t) = k⁻¹ by group]
    exact K.inv_mem hk
  · rintro _ ⟨⟨s', hs', t', ht', rfl⟩, hm⟩
    rw [mem_left] at hm
    have := hu (s', t', (s' * t')⁻¹ * (s * t * k))
      ⟨hs', ht', by simpa [mul_assoc] using K.inv_mem hm, by simp only; group⟩
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2.1]

end General

/-! ### Along a chain -/

/-- `dev.grp.cosets.transversals.coordinates/calendar`: `4000` minutes are `2` days, `18` hours and
`40` minutes, and with hours from `0` to `23` and minutes from `0` to `59` in no other way.
The steps of the explanation: `4000 = 2 · 1440 + 1120` and `1120 = 18 · 60 + 40`.
In the terms of the reading: the numbers `0, …, 59` are a transversal of the whole hours `60ℤ` in `ℤ`,
and the numbers `60h` with `0 ≤ h < 24` one of the whole days `1440ℤ` in `60ℤ`. The minute `4000` lies
in the coset `40 + 60ℤ` and in the coset `1120 + 1440ℤ`, and the second is a proper part of the first.
So the coset of the whole days lies inside the coset of the whole hours. -/
theorem calendar :
    (∀ d h m : ℤ, 0 ≤ h → h < 24 → 0 ≤ m → m < 60 →
      (4000 = d * 1440 + h * 60 + m ↔ d = 2 ∧ h = 18 ∧ m = 40)) ∧
    ((24 * 60 : ℤ) = 1440 ∧ (4000 : ℤ) = 2 * 1440 + 1120 ∧ (1120 : ℤ) = 18 * 60 + 40) ∧
    IsAdd (AddSubgroup.zmultiples (60 : ℤ)) {m | 0 ≤ m ∧ m < 60} ∧
    IsAddIn (AddSubgroup.zmultiples (1440 : ℤ)) (AddSubgroup.zmultiples (60 : ℤ))
      {x | ∃ h : ℤ, 0 ≤ h ∧ h < 24 ∧ x = 60 * h} ∧
    (4000 : ℤ) ∈ (1120 : ℤ) +ᵥ (AddSubgroup.zmultiples (1440 : ℤ) : Set ℤ) ∧
    (4000 : ℤ) ∈ (40 : ℤ) +ᵥ (AddSubgroup.zmultiples (60 : ℤ) : Set ℤ) ∧
    (1120 : ℤ) +ᵥ (AddSubgroup.zmultiples (1440 : ℤ) : Set ℤ) ⊂
      (40 : ℤ) +ᵥ (AddSubgroup.zmultiples (60 : ℤ) : Set ℤ) := by
  refine ⟨fun d h m _ _ _ _ => by omega, by norm_num, fun a => ?_, ⟨?_, fun a ha => ?_⟩, ?_, ?_,
    ?_, ?_⟩
  · simp only [mem_int, Set.mem_ofPred_eq]
    exact ⟨a % 60, by omega, fun y hy => by omega⟩
  · rintro _ ⟨h, -, -, rfl⟩
    exact Int.mem_zmultiples_iff.2 (dvd_mul_right _ _)
  · rw [Int.mem_zmultiples_iff] at ha
    simp only [mem_int, Set.mem_ofPred_eq]
    exact ⟨a % 1440, ⟨⟨a % 1440 / 60, by omega, by omega, by omega⟩, by omega⟩, by
      rintro y ⟨⟨h, h0, h1, rfl⟩, hy⟩; omega⟩
  · rw [mem_int]; norm_num
  · rw [mem_int]; norm_num
  · intro x hx
    rw [mem_int] at hx ⊢; omega
  · intro h
    have := h (show (40 : ℤ) ∈ (40 : ℤ) +ᵥ (AddSubgroup.zmultiples (60 : ℤ) : Set ℤ) by
      rw [mem_int]; norm_num)
    rw [mem_int] at this; omega

/-- A transversal of the trivial subgroup is the whole group. -/
theorem left_bot {G : Type*} [Group G] {U : Set G} (h : IsLeft ⊥ U) : U = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨t, ⟨ht, hm⟩, -⟩ := h g
  rw [mem_left, Subgroup.mem_bot, inv_mul_eq_one] at hm
  exact hm ▸ ht

/-- The sets of the three wrong options, in the example of the explanation, have four elements. -/
theorem four_each :
    {g : S3 | ∃ s ∈ T₀, ∃ t ∈ (H₀ : Set S3), g = t * s}.ncard = 4 ∧
    {g : S3 | ∃ s ∈ T₀, ∃ t ∈ (H₀ : Set S3), g = s⁻¹ * t}.ncard = 4 ∧
    (T₀ ∪ (H₀ : Set S3)).ncard = 4 := by
  have mT : ∀ x : S3, x ∈ T₀ ↔ x = 1 ∨ x = Equiv.swap 0 2 ∨ x = c132 := fun x => Iff.rfl
  have mH : ∀ x : S3, x ∈ (H₀ : Set S3) ↔ x = 1 ∨ x = Equiv.swap 0 1 := fun x => Iff.rfl
  simp only [Set.union_def, mT, mH]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

/-- `dev.grp.cosets.transversals.coordinates/which-order`: for `K ≤ H ≤ G`, a left transversal `S` of
`H` in `G` and a left transversal `T` of `K` in `H`, the products `st` always form a left transversal
of `K` in `G`, and every `g` is `stk` in exactly one way. Groups may be infinite. The sets of all
`ts`, of all `s⁻¹t`, and the union of `S` and `T` are not always left transversals of `K`: all three
fail in `S₃` for `K = {e}`, `H = T = {e, (1 2)}` and `S = {e, (1 3), (1 3 2)}`. There each left
transversal of `K` has six elements and each of the three sets four. The points `s⁻¹` form a right
transversal of `H`. -/
theorem which_order :
    (∀ (G : Type*) [Group G] (K H : Subgroup G) (S T : Set G), K ≤ H → IsLeft H S →
      IsLeftIn K H T →
      IsLeft K {g | ∃ s ∈ S, ∃ t ∈ T, g = s * t} ∧
      (∀ g : G, ∃! p : G × G × G,
        p.1 ∈ S ∧ p.2.1 ∈ T ∧ p.2.2 ∈ K ∧ g = p.1 * p.2.1 * p.2.2) ∧
      IsRight H {x | ∃ s ∈ S, x = s⁻¹}) ∧
    (¬ ∀ (G : Type) [Group G] (K H : Subgroup G) (S T : Set G), K ≤ H → IsLeft H S →
      IsLeftIn K H T → IsLeft K {g | ∃ s ∈ S, ∃ t ∈ T, g = t * s}) ∧
    (¬ ∀ (G : Type) [Group G] (K H : Subgroup G) (S T : Set G), K ≤ H → IsLeft H S →
      IsLeftIn K H T → IsLeft K {g | ∃ s ∈ S, ∃ t ∈ T, g = s⁻¹ * t}) ∧
    (¬ ∀ (G : Type) [Group G] (K H : Subgroup G) (S T : Set G), K ≤ H → IsLeft H S →
      IsLeftIn K H T → IsLeft K (S ∪ T)) ∧
    ((H₀ : Set S3) = {1, Equiv.swap 0 1} ∧ T₀ = {1, Equiv.swap 0 2, c132} ∧
      (c132 0 = 2 ∧ c132 2 = 1 ∧ c132 1 = 0) ∧
      IsLeft H₀ T₀ ∧ IsLeftIn ⊥ H₀ (H₀ : Set S3) ∧
      (∀ U : Set S3, IsLeft ⊥ U → U.ncard = 6) ∧
      {g : S3 | ∃ s ∈ T₀, ∃ t ∈ (H₀ : Set S3), g = t * s}.ncard = 4 ∧
      {g : S3 | ∃ s ∈ T₀, ∃ t ∈ (H₀ : Set S3), g = s⁻¹ * t}.ncard = 4 ∧
      (T₀ ∪ (H₀ : Set S3)).ncard = 4) := by
  have six : ∀ U : Set S3, IsLeft ⊥ U → U.ncard = 6 := by
    intro U hU
    rw [left_bot hU, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have hT : IsLeftIn ⊥ H₀ (H₀ : Set S3) := by
    refine ⟨subset_rfl, fun h hh => ⟨h, ⟨hh, ?_⟩, ?_⟩⟩
    · rw [mem_left, inv_mul_cancel]; exact Subgroup.one_mem _
    · rintro t ⟨-, hm⟩
      rw [mem_left, Subgroup.mem_bot, inv_mul_eq_one] at hm
      exact hm.symm
  obtain ⟨c1, c2, c3⟩ := four_each
  refine ⟨fun G _ K H S T hK hS hT => ⟨product hK hS hT, names hK hS hT,
    (Transversal.inverses H).1 S hS⟩, fun h => ?_, fun h => ?_, fun h => ?_,
    rfl, rfl, by decide, T₀_left, hT, six, c1, c2, c3⟩
  · have := six _ (h S3 ⊥ H₀ T₀ H₀ bot_le T₀_left hT); omega
  · have := six _ (h S3 ⊥ H₀ T₀ H₀ bot_le T₀_left hT); omega
  · have := six _ (h S3 ⊥ H₀ T₀ H₀ bot_le T₀_left hT); omega

/-! ### Three factors -/

/-- The symmetric group on `1, 2, 3, 4`, written `0, 1, 2, 3`. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- `(1 3 2 4)`: it sends 1 to 3, 3 to 2, 2 to 4 and 4 to 1. -/
def c1324 : S4 := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩

/-- `(1 3 2)` as a permutation of four points: it sends 1 to 3, 3 to 2, 2 to 1, and leaves 4. -/
def d132 : S4 := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

/-- `dev.grp.cosets.transversals.coordinates/sort-1324`: `(1 3 2 4) = (1 4)(2 3)(1 2)`, read from
right to left. If `i ≤ 4`, `j ≤ 3` and `k ≤ 2`, where `(4 4)`, `(3 3)` and `(2 2)` stand for `e`, then
`i = 1`, `j = 2`, `k = 1` is the only choice for `(i 4)(j 3)(k 2)`; so it is for `i < 4`, `j < 3`,
`k < 2`. Among all numbers from `1` to `4` there is exactly one other choice, `(1 4)(1 3)(3 2)`.
The last lines are the steps of the explanation. -/
theorem sort_1324 :
    (∀ i j k : Fin 4, i ≤ 3 → j ≤ 2 → k ≤ 1 →
      (c1324 = Equiv.swap i 3 * Equiv.swap j 2 * Equiv.swap k 1 ↔ i = 0 ∧ j = 1 ∧ k = 0)) ∧
    (∀ i j k : Fin 4, c1324 = Equiv.swap i 3 * Equiv.swap j 2 * Equiv.swap k 1 ↔
      (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 2)) ∧
    (c1324 0 = 2 ∧ c1324 2 = 1 ∧ c1324 1 = 3 ∧ c1324 3 = 0) ∧
    (d132 0 = 2 ∧ d132 2 = 1 ∧ d132 1 = 0 ∧ d132 3 = 3) ∧
    Equiv.swap 0 3 * c1324 = d132 ∧ Equiv.swap 1 2 * d132 = Equiv.swap 0 1 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩ <;> decide +kernel

/-- The elements `x` of a commutative group with `xⁿ = e`. -/
def torsion (A : Type*) [CommGroup A] (n : ℕ) : Subgroup A := (powMonoidHom n : A →* A).ker

theorem mem_torsion {A : Type*} [CommGroup A] (n : ℕ) (x : A) : x ∈ torsion A n ↔ x ^ n = 1 :=
  Iff.rfl

/-- `dev.grp.cosets.transversals.coordinates/how-many-factors`: let `H₁ < H₂ < G` with `|H₁| = 2`,
`[H₂ : H₁] = 3`, `[G : H₂] = 4`, a left transversal `A` of `H₂` in `G` and `B` of `H₁` in `H₂`. Every
`g` is `abc` in exactly one way, `G` has 24 elements, the elements with a given `a` are the coset
`aH₂` and number 6, and those with given `a` and `b` are the coset `abH₁` and number 2. Such a chain
exists, with transversals. -/
theorem how_many_factors :
    (∀ (G : Type*) [Group G] (H₁ H₂ : Subgroup G) (A B : Set G), H₁ ≤ H₂ → Nat.card H₁ = 2 →
      H₁.relIndex H₂ = 3 → H₂.index = 4 → IsLeft H₂ A → IsLeftIn H₁ H₂ B →
      (∀ g : G, ∃! p : G × G × G,
        p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ H₁ ∧ g = p.1 * p.2.1 * p.2.2) ∧
      Nat.card G = 24 ∧
      (∀ a ∈ A, {g | ∃ b ∈ B, ∃ c ∈ H₁, g = a * b * c} = a • (H₂ : Set G) ∧
        Nat.card {g | ∃ b ∈ B, ∃ c ∈ H₁, g = a * b * c} = 6) ∧
      (∀ a ∈ A, ∀ b ∈ B, {g | ∃ c ∈ H₁, g = a * b * c} = (a * b) • (H₁ : Set G) ∧
        Nat.card {g | ∃ c ∈ H₁, g = a * b * c} = 2)) ∧
    (∃ (G : Type) (_ : Group G) (H₁ H₂ : Subgroup G) (A B : Set G),
      ⊥ < H₁ ∧ H₁ < H₂ ∧ H₂ < ⊤ ∧ Nat.card H₁ = 2 ∧
      H₁.relIndex H₂ = 3 ∧ H₂.index = 4 ∧ IsLeft H₂ A ∧ IsLeftIn H₁ H₂ B) := by
  constructor
  · intro G _ H₁ H₂ A B h12 c1 r i hA hB
    have c2 : Nat.card H₂ = 6 := by
      rw [← Subgroup.relIndex_mul_card H₁ H₂, inf_eq_left.2 h12, c1, r]
    refine ⟨names h12 hA hB, by rw [← H₂.card_mul_index, c2, i], fun a _ => ?_, fun a _ b _ => ?_⟩
    · have e : {g | ∃ b ∈ B, ∃ c ∈ H₁, g = a * b * c} = a • (H₂ : Set G) := by
        ext g
        rw [mem_left]
        constructor
        · rintro ⟨b, hb, c, hc, rfl⟩
          simpa [mul_assoc] using H₂.mul_mem (hB.1 hb) (h12 hc)
        · intro hg
          obtain ⟨b, hb, c, hc, e⟩ := hB.exists hg
          exact ⟨b, hb, c, hc, by rw [mul_assoc, ← e]; simp⟩
      exact ⟨e, by rw [e]; exact (Set.natCard_smul_set a (H₂ : Set G)).trans c2⟩
    · have e : {g | ∃ c ∈ H₁, g = a * b * c} = (a * b) • (H₁ : Set G) := by
        ext g
        rw [mem_left]
        constructor
        · rintro ⟨c, hc, rfl⟩
          rwa [show (a * b)⁻¹ * (a * b * c) = c by group]
        · intro hg
          exact ⟨_, hg, by group⟩
      exact ⟨e, by rw [e]; exact (Set.natCard_smul_set _ (H₁ : Set G)).trans c1⟩
  · let G := Multiplicative (ZMod 24)
    have c : Nat.card G = 24 := by simp [G]
    have c1 : Nat.card (torsion G 2) = 2 := by
      change Nat.card {x : G // x ^ 2 = 1} = 2
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have c2 : Nat.card (torsion G 6) = 6 := by
      change Nat.card {x : G // x ^ 6 = 1} = 6
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have h12 : torsion G 2 ≤ torsion G 6 := fun x hx => by
      rw [mem_torsion] at hx ⊢; rw [show 6 = 2 * 3 from rfl, pow_mul, hx, one_pow]
    have i : (torsion G 6).index = 4 := by
      have := (torsion G 6).card_mul_index; rw [c2, c] at this; omega
    have r : (torsion G 2).relIndex (torsion G 6) = 3 := by
      have := Subgroup.relIndex_mul_card (torsion G 2) (torsion G 6)
      rw [inf_eq_left.2 h12, c1, c2] at this; omega
    obtain ⟨A, hA⟩ := exists_isLeftIn (torsion G 6) ⊤ le_top
    obtain ⟨B, hB⟩ := exists_isLeftIn _ _ h12
    refine ⟨G, inferInstance, torsion G 2, torsion G 6, A, B, bot_lt_iff_ne_bot.2 fun h => ?_,
      lt_of_le_of_ne h12 fun h => ?_, lt_top_iff_ne_top.2 fun h => ?_, c1, r, i,
      isLeftIn_top.1 hA, hB⟩
    · rw [h, Subgroup.card_bot] at c1; omega
    · rw [h] at c1; omega
    · rw [h, Subgroup.index_top] at i; omega

/-! ### Each product once -/

/-- `dev.grp.cosets.transversals.coordinates/no-repetition`: let `|H| = 12`, `|K| = 10`,
`|H ∩ K| = 2`, and let `T` be a left transversal of `H ∩ K` in `H`. Every element of `HK` is `hk` for
exactly 2 pairs, `T` has 6 elements, the products `tk` for different pairs are different, there are
60 of them, and they are all of `HK`. The large group may be infinite. Such `H`, `K` and `T` exist. -/
theorem no_repetition :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (T : Set G), Nat.card H = 12 → Nat.card K = 10 →
      Nat.card (H ⊓ K : Subgroup G) = 2 → IsLeftIn (H ⊓ K) H T →
      (∀ x ∈ {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k},
        Nat.card {p : G × G | p.1 ∈ H ∧ p.2 ∈ K ∧ x = p.1 * p.2} = 2) ∧
      Nat.card T = 6 ∧
      (∀ t ∈ T, ∀ k ∈ K, ∀ t' ∈ T, ∀ k' ∈ K, t * k = t' * k' → t = t' ∧ k = k') ∧
      Nat.card {x | ∃ t ∈ T, ∃ k ∈ K, x = t * k} = 60 ∧
      {x | ∃ t ∈ T, ∃ k ∈ K, x = t * k} = {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}) ∧
    (∃ (G : Type) (_ : Group G) (H K : Subgroup G) (T : Set G), Nat.card H = 12 ∧
      Nat.card K = 10 ∧ Nat.card (H ⊓ K : Subgroup G) = 2 ∧ IsLeftIn (H ⊓ K) H T) := by
  constructor
  · intro G _ H K T cH cK cI hT
    have six : Nat.card T = 6 := by
      have := hT.card inf_le_left; rw [cI, cH] at this; omega
    have inj : ∀ t ∈ T, ∀ k ∈ K, ∀ t' ∈ T, ∀ k' ∈ K, t * k = t' * k' → t = t' ∧ k = k' := by
      intro t ht k hk t' ht' k' hk' e
      obtain rfl : t = t' := hT.eq ht ht' ⟨H.mul_mem (H.inv_mem (hT.1 ht)) (hT.1 ht'), by
        rw [show t⁻¹ * t' = k * k'⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e]; simp]
        exact K.mul_mem hk (K.inv_mem hk')⟩
      exact ⟨rfl, mul_left_cancel e⟩
    refine ⟨?_, six, inj, ?_, ?_⟩
    · rintro x ⟨h, hh, k, hk, rfl⟩
      rw [← cI]
      refine (Nat.card_congr (Equiv.ofBijective (fun y : (H ⊓ K : Subgroup G) =>
        (⟨(h * y, (y : G)⁻¹ * k), H.mul_mem hh y.2.1, K.mul_mem (K.inv_mem y.2.2) hk,
          by simp [mul_assoc]⟩ : {p : G × G | p.1 ∈ H ∧ p.2 ∈ K ∧ h * k = p.1 * p.2}))
        ⟨?_, ?_⟩)).symm
      · intro y z e
        have e : h * (y : G) = h * z := congrArg (fun p => p.1.1) e
        exact Subtype.ext (mul_left_cancel e)
      · rintro ⟨⟨h', k'⟩, hh' : h' ∈ H, hk' : k' ∈ K, e : h * k = h' * k'⟩
        have e' : h⁻¹ * h' = k * k'⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e]; simp
        refine ⟨⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', ?_⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
        · change h⁻¹ * h' ∈ K
          rw [e']; exact K.mul_mem hk (K.inv_mem hk')
        · simp
        · change (h⁻¹ * h')⁻¹ * k = k'
          rw [e']; simp
    · have : Nat.card (T × K) = 60 := by rw [Nat.card_prod, six, cK]
      rw [← this]
      refine (Nat.card_congr (Equiv.ofBijective (fun p : T × K =>
        (⟨p.1 * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩ : {x | ∃ t ∈ T, ∃ k ∈ K, x = t * k}))
        ⟨?_, ?_⟩)).symm
      · rintro ⟨⟨t, ht⟩, ⟨k, hk⟩⟩ ⟨⟨t', ht'⟩, ⟨k', hk'⟩⟩ e
        obtain ⟨rfl, rfl⟩ := inj t ht k hk t' ht' k' hk' (Subtype.ext_iff.mp e)
        rfl
      · rintro ⟨_, t, ht, k, hk, rfl⟩
        exact ⟨(⟨t, ht⟩, ⟨k, hk⟩), rfl⟩
    · ext x
      constructor
      · rintro ⟨t, ht, k, hk, rfl⟩
        exact ⟨t, hT.1 ht, k, hk, rfl⟩
      · rintro ⟨h, hh, k, hk, rfl⟩
        obtain ⟨t, ht, y, hy, rfl⟩ := hT.exists hh
        exact ⟨t, ht, y * k, K.mul_mem hy.2 hk, mul_assoc _ _ _⟩
  · let G := Multiplicative (ZMod 60)
    obtain ⟨T, hT⟩ := exists_isLeftIn (torsion G 12 ⊓ torsion G 10) (torsion G 12) inf_le_left
    refine ⟨G, inferInstance, torsion G 12, torsion G 10, T, ?_, ?_, ?_, hT⟩
    · change Nat.card {x : G // x ^ 12 = 1} = 12
      rw [Nat.card_eq_fintype_card]; decide +kernel
    · change Nat.card {x : G // x ^ 10 = 1} = 10
      rw [Nat.card_eq_fintype_card]; decide +kernel
    · change Nat.card {x : G // x ^ 12 = 1 ∧ x ^ 10 = 1} = 2
      rw [Nat.card_eq_fintype_card]; decide +kernel

/-! ### Without carrying -/

/-- The left transversals of `N` that are subgroups. -/
abbrev SubgroupTransversals {G : Type*} [Group G] (N : Subgroup G) : Type _ :=
  {T : Set G // IsLeft N T ∧ ∃ S : Subgroup G, (S : Set G) = T}

/-- For a subgroup `N` of index 2 the left transversals that are subgroups are the sets `{e, x}` with
`x` outside `N` and `x² = e`. -/
theorem index_two {G : Type*} [Group G] (N : Subgroup G) (hN : N.index = 2) (T : Set G) :
    (IsLeft N T ∧ ∃ S : Subgroup G, (S : Set G) = T) ↔ ∃ x, x ∉ N ∧ x * x = 1 ∧ T = {1, x} := by
  constructor
  · rintro ⟨hT, S, rfl⟩
    have one : ∀ s ∈ S, s ∈ N → s = 1 := fun s hs hn =>
      (hT 1).unique ⟨hs, (mem_left N _ _).2 (by simpa using hn)⟩
        ⟨S.one_mem, (mem_left N _ _).2 (by simp [N.one_mem])⟩
    obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
      by_contra! h
      rw [(eq_top_iff.2 fun x _ => h x : N = ⊤), Subgroup.index_top] at hN
      omega
    obtain ⟨x, ⟨hx, hm⟩, hu⟩ := hT g
    rw [mem_left, Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff] at hm
    have hxN : x ∉ N := fun h => hg (hm.2 h)
    refine ⟨x, hxN, one _ (S.mul_mem hx hx) ((Subgroup.mul_mem_iff_of_index_two hN).2 Iff.rfl), ?_⟩
    ext s
    constructor
    · intro hs
      by_cases h : s ∈ N
      · exact Or.inl (one s hs h)
      · refine Or.inr (hu s ⟨hs, ?_⟩)
        rw [mem_left, Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff]
        exact ⟨fun h' => absurd h' hg, fun h' => absurd h' h⟩
    · rintro (rfl | rfl)
      · exact S.one_mem
      · exact hx
  · rintro ⟨x, hx, hxx, rfl⟩
    refine ⟨fun g => ?_, Transversal.pair x hxx, rfl⟩
    simp only [mem_left, Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff]
    by_cases hg : g ∈ N
    · refine ⟨1, ⟨Or.inl rfl, by simp [hg, N.one_mem]⟩, ?_⟩
      rintro y ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd (h.1 hg) hx
    · refine ⟨x, ⟨Or.inr rfl, by simp [hg, hx]⟩, ?_⟩
      rintro y ⟨rfl | rfl, h⟩
      · exact absurd (h.2 N.one_mem) hg
      · rfl

/-- So there are as many of them as elements outside `N` that are their own inverses. -/
theorem index_two_card {G : Type*} [Group G] (N : Subgroup G) (hN : N.index = 2) :
    Nat.card (SubgroupTransversals N) = Nat.card {x : G // x ∉ N ∧ x * x = 1} := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : {x : G // x ∉ N ∧ x * x = 1} =>
    (⟨{1, x.1}, (index_two N hN _).2 ⟨x, x.2.1, x.2.2, rfl⟩⟩ : SubgroupTransversals N))
    ⟨?_, ?_⟩)).symm
  · rintro ⟨x, hx, _⟩ ⟨y, hy, _⟩ e
    have e : ({1, x} : Set G) = {1, y} := Subtype.ext_iff.mp e
    rcases (e.subset (Or.inr rfl) : x ∈ ({1, y} : Set G)) with h | h
    · exact absurd (h ▸ N.one_mem) hx
    · exact Subtype.ext h
  · rintro ⟨T, hT⟩
    obtain ⟨x, hx, hxx, rfl⟩ := (index_two N hN T).1 hT
    exact ⟨⟨x, hx, hxx⟩, rfl⟩

/-- The four turns among the eight symmetries of a square. -/
def turns : Subgroup (DihedralGroup 4) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

theorem not_mem_turns (x : DihedralGroup 4) : x ∉ turns ↔ ∃ i, x = DihedralGroup.sr i := by
  constructor
  · intro h
    cases x with
    | r i => exact absurd ⟨i, rfl⟩ h
    | sr i => exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩ ⟨j, h⟩
    cases h

/-- `dev.grp.cosets.transversals.coordinates/count-involutions`: how many left transversals of `N` are
subgroups. Four for the turns among the symmetries of a square (`DihedralGroup 4`, with the turns
`r i` and the reflections `sr i`), one for the positive among the non-zero real numbers, none for the
even among all integers. In each case `N` has index 2. In every group with a subgroup `N` of index 2
they are the sets `{e, x}` with `x` outside `N` and `x² = e`. In the square the `x` are the four
reflections, among the real numbers `-1` alone, and an odd integer has `x + x ≠ 0`. -/
theorem count_involutions :
    (∀ (G : Type*) [Group G] (N : Subgroup G), N.index = 2 → ∀ T : Set G,
      (IsLeft N T ∧ ∃ S : Subgroup G, (S : Set G) = T) ↔
        ∃ x, x ∉ N ∧ x * x = 1 ∧ T = {1, x}) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧ Nat.card turns = 4 ∧ turns.index = 2 ∧
      Nat.card (SubgroupTransversals turns) = 4 ∧
      (∀ x : DihedralGroup 4, x ∉ turns ↔ ∃ i, x = DihedralGroup.sr i) ∧
      (∀ x : DihedralGroup 4, x ∉ turns → x * x = 1)) ∧
    ((Units.posSubgroup ℝ).index = 2 ∧
      (∀ x : ℝˣ, x ∈ Units.posSubgroup ℝ ↔ 0 < (x : ℝ)) ∧
      Nat.card (SubgroupTransversals (Units.posSubgroup ℝ)) = 1 ∧
      (∀ x : ℝˣ, (x ∉ Units.posSubgroup ℝ ∧ x * x = 1) ↔ x = -1)) ∧
    ((AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧
      (∀ n : ℤ, n ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even n) ∧
      Nat.card {T : Set ℤ // IsAdd (AddSubgroup.zmultiples (2 : ℤ)) T ∧
        ∃ S : AddSubgroup ℤ, (S : Set ℤ) = T} = 0 ∧
      (¬ ∃ T : Set ℤ, IsAdd (AddSubgroup.zmultiples (2 : ℤ)) T ∧
        ∃ S : AddSubgroup ℤ, (S : Set ℤ) = T) ∧
      (∀ x : ℤ, Odd x → x + x ≠ 0)) := by
  have c8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have c4 : Nat.card turns = 4 := by
    have : Nat.card (Set.range (DihedralGroup.r : ZMod 4 → DihedralGroup 4)) = 4 := by
      rw [Nat.card_range_of_injective fun i j h => by cases h; rfl, Nat.card_zmod]
    exact this
  have i4 : turns.index = 2 := by
    have := turns.card_mul_index; rw [c4, c8] at this; omega
  have refl : ∀ x : DihedralGroup 4, x ∉ turns → x * x = 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (not_mem_turns x).1 hx
    simp
  have iR : (Units.posSubgroup ℝ).index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨-1, fun b => ?_⟩
    rw [Units.mem_posSubgroup, Units.mem_posSubgroup]
    rcases lt_or_gt_of_ne b.ne_zero with h | h
    · exact Or.inl ⟨by simpa using h, not_lt.2 h.le⟩
    · exact Or.inr ⟨h, by simpa using h.le⟩
  have neg : ∀ x : ℝˣ, (x ∉ Units.posSubgroup ℝ ∧ x * x = 1) ↔ x = -1 := by
    intro x
    rw [Units.mem_posSubgroup]
    constructor
    · rintro ⟨h, hx⟩
      have hx : (x : ℝ) * x = 1 := by
        rw [← Units.val_mul, hx, Units.val_one]
      rcases mul_self_eq_one_iff.1 hx with h' | h'
      · rw [h'] at h; norm_num at h
      · exact Units.ext (by simpa using h')
    · rintro rfl; norm_num
  have none : ¬ ∃ T : Set ℤ, IsAdd (AddSubgroup.zmultiples (2 : ℤ)) T ∧
      ∃ S : AddSubgroup ℤ, (S : Set ℤ) = T := by
    rintro ⟨_, h, S, rfl⟩
    exact Transversal.even_numbers.1 ⟨S, h⟩
  refine ⟨fun G _ N hN T => index_two N hN T, ⟨c8, c4, i4, ?_, not_mem_turns, refl⟩,
    ⟨iR, Units.mem_posSubgroup, ?_, neg⟩, by rw [Int.index_zmultiples]; rfl, fun n => ?_, ?_, none,
    fun x ⟨k, hk⟩ => by omega⟩
  · rw [index_two_card turns i4]
    have e : {x : DihedralGroup 4 // x ∉ turns ∧ x * x = 1} ≃
        Set.range (DihedralGroup.sr : ZMod 4 → DihedralGroup 4) :=
      Equiv.subtypeEquivRight fun x => ⟨fun h => ((not_mem_turns x).1 h.1).imp fun _ h => h.symm,
        fun h => have h' := (not_mem_turns x).2 (h.imp fun _ h => h.symm); ⟨h', refl x h'⟩⟩
    rw [Nat.card_congr e, Nat.card_range_of_injective fun i j h => by cases h; rfl, Nat.card_zmod]
  · rw [index_two_card _ iR, Nat.card_congr (Equiv.subtypeEquivRight neg)]
    simp
  · rw [Int.mem_zmultiples_iff, even_iff_two_dvd]
  · have : IsEmpty {T : Set ℤ // IsAdd (AddSubgroup.zmultiples (2 : ℤ)) T ∧
        ∃ S : AddSubgroup ℤ, (S : Set ℤ) = T} := ⟨fun T => none ⟨T.1, T.2⟩⟩
    exact Nat.card_of_isEmpty

end Arche.Drills.Items.TransversalCoordinates
