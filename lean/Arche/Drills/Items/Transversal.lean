import Mathlib

/-! Certificates for the fixed drills of `grp.cosets.transversal`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.Transversal

/-- `T` contains exactly one element of each left coset `gH`. -/
def IsLeft {G : Type*} [Group G] (H : Subgroup G) (T : Set G) : Prop :=
  ∀ g : G, ∃! t : G, t ∈ T ∧ t ∈ g • (H : Set G)

/-- `T` contains exactly one element of each right coset `Hg`. -/
def IsRight {G : Type*} [Group G] (H : Subgroup G) (T : Set G) : Prop :=
  ∀ g : G, ∃! t : G, t ∈ T ∧ t ∈ MulOpposite.op g • (H : Set G)

/-- `T` contains exactly one element of each coset `a + H`, in an additive group. -/
def IsAdd {A : Type*} [AddGroup A] (H : AddSubgroup A) (T : Set A) : Prop :=
  ∀ a : A, ∃! t : A, t ∈ T ∧ t ∈ a +ᵥ (H : Set A)

theorem mem_left {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    x ∈ g • (H : Set G) ↔ g⁻¹ * x ∈ H := by
  simp [Set.mem_smul_set_iff_inv_smul_mem]

theorem mem_right {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    x ∈ MulOpposite.op g • (H : Set G) ↔ x * g⁻¹ ∈ H := by
  simp [Set.mem_smul_set_iff_inv_smul_mem, ← MulOpposite.op_inv]

theorem mem_add {A : Type*} [AddGroup A] (H : AddSubgroup A) (a x : A) :
    x ∈ a +ᵥ (H : Set A) ↔ -a + x ∈ H := by
  simp [Set.mem_vadd_set_iff_neg_vadd_mem]

theorem mem_int (n a x : ℤ) :
    x ∈ a +ᵥ (AddSubgroup.zmultiples n : Set ℤ) ↔ n ∣ x - a := by
  rw [mem_add, Int.mem_zmultiples_iff, neg_add_eq_sub]

/-! ### One from each -/

/-- `grp.cosets.transversal/three-residues`: of the four sets exactly the first two contain exactly
one element of each coset of `3ℤ`; with the remainders that the explanation lists. -/
theorem three_residues :
    IsAdd (AddSubgroup.zmultiples (3 : ℤ)) {-1, 0, 1} ∧
    IsAdd (AddSubgroup.zmultiples (3 : ℤ)) {0, 4, 8} ∧
    ¬ IsAdd (AddSubgroup.zmultiples (3 : ℤ)) {1, 2, 4} ∧
    ¬ IsAdd (AddSubgroup.zmultiples (3 : ℤ)) {3, 5, 6} ∧
    ([-1, 0, 1].map (· % (3 : ℤ)) = [2, 0, 1] ∧ [0, 4, 8].map (· % (3 : ℤ)) = [0, 1, 2] ∧
      [1, 2, 4].map (· % (3 : ℤ)) = [1, 2, 1] ∧ [3, 5, 6].map (· % (3 : ℤ)) = [0, 2, 0]) := by
  simp only [IsAdd, mem_int]
  refine ⟨fun a => ?_, fun a => ?_, fun h => ?_, fun h => ?_, by decide⟩
  · rcases (by omega : (3 : ℤ) ∣ -1 - a ∨ (3 : ℤ) ∣ 0 - a ∨ (3 : ℤ) ∣ 1 - a) with h | h | h <;>
      refine ⟨_, ⟨by simp, h⟩, ?_⟩ <;> rintro y ⟨rfl | rfl | rfl, h'⟩ <;> omega
  · rcases (by omega : (3 : ℤ) ∣ 0 - a ∨ (3 : ℤ) ∣ 4 - a ∨ (3 : ℤ) ∣ 8 - a) with h | h | h <;>
      refine ⟨_, ⟨by simp, h⟩, ?_⟩ <;> rintro y ⟨rfl | rfl | rfl, h'⟩ <;> omega
  · have := (h 1).unique (y₁ := 1) (y₂ := 4) (by simp) (by simp)
    omega
  · have := (h 3).unique (y₁ := 3) (y₂ := 6) (by simp) (by simp)
    omega

/-- The left cosets of `H`, as subsets of `G`. -/
abbrev Coset {G : Type*} [Group G] (H : Subgroup G) : Type _ :=
  {C : Set G // ∃ g : G, C = g • (H : Set G)}

/-- A left coset is the coset of each of its elements. -/
theorem coset_eq {G : Type*} [Group G] (H : Subgroup G) {g x : G} (h : x ∈ g • (H : Set G)) :
    x • (H : Set G) = g • (H : Set G) := by
  rw [mem_left] at h
  exact ((leftCoset_eq_iff H).mpr h).symm

theorem self_mem {G : Type*} [Group G] (H : Subgroup G) (g : G) : g ∈ g • (H : Set G) := by
  rw [mem_left, inv_mul_cancel]; exact H.one_mem

/-- An element in two left cosets makes them equal. -/
theorem coset_unique {G : Type*} [Group G] (H : Subgroup G) (C D : Coset H) (x : G)
    (hC : x ∈ C.1) (hD : x ∈ D.1) : C = D := by
  obtain ⟨_, a, rfl⟩ := C
  obtain ⟨_, b, rfl⟩ := D
  exact Subtype.ext ((coset_eq H hC).symm.trans (coset_eq H hD))

/-- Choice functions on the left cosets and left transversals are the same thing. -/
theorem sections {G : Type*} [Group G] (H : Subgroup G) :
    (∀ σ : Coset H → G, (∀ C, σ C ∈ C.1) → IsLeft H (Set.range σ)) ∧
    (∀ T : Set G, IsLeft H T → ∃! σ : Coset H → G, (∀ C, σ C ∈ C.1) ∧ Set.range σ = T) := by
  constructor
  · intro σ hσ g
    refine ⟨σ ⟨_, g, rfl⟩, ⟨⟨_, rfl⟩, hσ ⟨_, g, rfl⟩⟩, ?_⟩
    rintro _ ⟨⟨C, rfl⟩, h⟩
    rw [coset_unique H C ⟨_, g, rfl⟩ _ (hσ C) h]
  · intro T hT
    have ex : ∀ C : Coset H, ∃! t, t ∈ T ∧ t ∈ C.1 := by
      rintro ⟨_, g, rfl⟩; exact hT g
    choose σ h1 h2 using ex
    refine ⟨σ, ⟨fun C => (h1 C).2, ?_⟩, ?_⟩
    · ext t
      constructor
      · rintro ⟨C, rfl⟩; exact (h1 C).1
      · intro ht
        exact ⟨⟨_, t, rfl⟩, (h2 ⟨_, t, rfl⟩ t ⟨ht, self_mem H t⟩).symm⟩
    · rintro τ ⟨a, rfl⟩
      funext C
      exact h2 C _ ⟨⟨C, rfl⟩, a C⟩

theorem card_coset {G : Type*} [Group G] (H : Subgroup G) : Nat.card (Coset H) = H.index := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun q : G ⧸ H => (⟨_, q.out, rfl⟩ : Coset H)) ⟨?_, ?_⟩)).symm
  · intro p q h
    have h' := (leftCoset_eq_iff H).mp (Subtype.ext_iff.mp h)
    rw [← QuotientGroup.eq] at h'
    simpa using h'
  · rintro ⟨_, g, rfl⟩
    refine ⟨(g : G ⧸ H), Subtype.ext ((leftCoset_eq_iff H).mpr ?_)⟩
    rw [← QuotientGroup.eq]; simp

/-- `grp.cosets.transversal/how-many`: if `G` has 6 elements and `H` has 2, there are three left
cosets with two elements each, every left transversal has 3 elements, and there are 8 of them.
Such a pair exists. -/
theorem how_many :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card G = 6 → Nat.card H = 2 →
      Nat.card (Coset H) = 3 ∧ (∀ C : Coset H, Nat.card C.1 = 2) ∧
      (∀ T : Set G, IsLeft H T → Nat.card T = 3) ∧
      Nat.card {T : Set G // IsLeft H T} = 8) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ Nat.card H = 2) := by
  constructor
  · intro G _ H hG hH
    have three : Nat.card (Coset H) = 3 := by
      have h := H.card_mul_index
      rw [hG, hH] at h
      rw [card_coset]; omega
    have two : ∀ C : Coset H, Nat.card C.1 = 2 := by
      rintro ⟨_, g, rfl⟩
      exact (Set.natCard_smul_set g (H : Set G)).trans hH
    have : Finite (Coset H) := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (Coset H) := Fintype.ofFinite _
    refine ⟨three, two, fun T hT => ?_, ?_⟩
    · obtain ⟨σ, ⟨h1, rfl⟩, -⟩ := (sections H).2 T hT
      have inj : Function.Injective σ := fun C D h =>
        coset_unique H C D (σ C) (h1 C) (by rw [h]; exact h1 D)
      rw [← three]
      exact Nat.card_range_of_injective inj
    · have e : (∀ C : Coset H, C.1) ≃ {T : Set G // IsLeft H T} :=
        Equiv.ofBijective (fun s => ⟨Set.range fun C => (s C : G),
            (sections H).1 _ fun C => (s C).2⟩) ⟨by
          intro s s' h
          have h' : Set.range (fun C => (s C : G)) = Set.range (fun C => (s' C : G)) :=
            Subtype.ext_iff.mp h
          have := ((sections H).2 _ ((sections H).1 _ fun C => (s' C).2)).unique
            ⟨fun C => (s C).2, h'⟩ ⟨fun C => (s' C).2, rfl⟩
          funext C
          exact Subtype.ext (congrFun this C), by
          rintro ⟨T, hT⟩
          obtain ⟨σ, ⟨h1, h2⟩, -⟩ := (sections H).2 T hT
          exact ⟨fun C => ⟨σ C, h1 C⟩, Subtype.ext h2⟩⟩
      rw [← Nat.card_congr e, Nat.card_pi, Finset.prod_congr rfl fun C _ => two C,
        Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, three]
      rfl
  · refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    · rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)

/-! ### Left, right, and moved -/

/-- `T` is a left transversal exactly when the inverses of its elements form a right one. -/
theorem mirror {G : Type*} [Group G] (H : Subgroup G) (T : Set G) :
    IsLeft H T ↔ IsRight H ((fun t => t⁻¹) '' T) := by
  have key : ∀ g t : G, (t⁻¹ ∈ (fun t => t⁻¹) '' T ∧ t⁻¹ ∈ MulOpposite.op g⁻¹ • (H : Set G)) ↔
      (t ∈ T ∧ t ∈ g • (H : Set G)) := by
    intro g t
    rw [mem_left, mem_right, ← H.inv_mem_iff (x := g⁻¹ * t)]
    simp
  constructor
  · intro h g
    obtain ⟨t, ht, hu⟩ := h g⁻¹
    refine ⟨t⁻¹, by simpa using (key g⁻¹ t).mpr ht, fun s hs => ?_⟩
    rw [← hu s⁻¹ ((key g⁻¹ s⁻¹).mp (by simpa using hs)), inv_inv]
  · intro h g
    obtain ⟨t, ht, hu⟩ := h g⁻¹
    refine ⟨t⁻¹, (key g t⁻¹).mp (by simpa using ht), fun s hs => ?_⟩
    rw [← hu s⁻¹ ((key g s).mpr hs), inv_inv]

/-- `grp.cosets.transversal/inverses`: the inverses of a left transversal form a right transversal,
and inversion carries `gH` onto `Hg⁻¹`. -/
theorem inverses {G : Type*} [Group G] (H : Subgroup G) :
    (∀ T : Set G, IsLeft H T → IsRight H {x | ∃ t ∈ T, x = t⁻¹}) ∧
    (∀ g : G, (fun x => x⁻¹) '' (g • (H : Set G)) = MulOpposite.op g⁻¹ • (H : Set G)) := by
  constructor
  · intro T hT
    have : {x | ∃ t ∈ T, x = t⁻¹} = (fun t => t⁻¹) '' T := by
      ext x; exact exists_congr fun t => and_congr_right fun _ => eq_comm
    rw [this]; exact (mirror H T).mp hT
  · intro g
    ext x
    rw [mem_right, inv_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_left] at hy
      simpa using H.inv_mem hy
    · intro hx
      exact ⟨x⁻¹, by rw [mem_left]; simpa using H.inv_mem hx, inv_inv x⟩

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

theorem mem_pair {G : Type*} [Group G] (s : G) (hs : s * s = 1) (x : G) :
    x ∈ pair s hs ↔ x = 1 ∨ x = s := Iff.rfl

/-- The symmetric group on `1, 2, 3`, written `0, 1, 2`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- `{e, (1 2)}`. -/
def H₀ : Subgroup S3 := pair (Equiv.swap 0 1) (by decide)

/-- `(1 3 2)`: it sends 1 to 3, 3 to 2 and 2 to 1. -/
def c132 : S3 := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- `{e, (1 3), (1 3 2)}`. -/
def T₀ : Set S3 := {1, Equiv.swap 0 2, c132}

theorem T₀_left : IsLeft H₀ T₀ := by
  simp only [IsLeft, mem_left, H₀, mem_pair, T₀, Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold ExistsUnique
  decide +kernel

/-- `grp.cosets.transversal/also-right`: a left transversal need not be a right transversal. In
`S₃` the set `{e, (1 3), (1 3 2)}` is a left transversal of `{e, (1 2)}`; but
`(1 2)(1 3) = (1 3 2)`, so that two of its elements lie in one right coset. -/
theorem also_right :
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G) (T : Set G), IsLeft H T → IsRight H T) ∧
    (H₀ : Set S3) = {1, Equiv.swap 0 1} ∧ T₀ = {1, Equiv.swap 0 2, c132} ∧
    (c132 0 = 2 ∧ c132 2 = 1 ∧ c132 1 = 0) ∧
    IsLeft H₀ T₀ ∧ ¬ IsRight H₀ T₀ ∧
    Equiv.swap 0 1 * Equiv.swap 0 2 = c132 ∧ (Equiv.swap 0 2 : S3) ≠ c132 ∧
    (∃ g : S3, Equiv.swap 0 2 ∈ MulOpposite.op g • (H₀ : Set S3) ∧
      c132 ∈ MulOpposite.op g • (H₀ : Set S3)) := by
  have ne : (Equiv.swap 0 2 : S3) ≠ c132 := by decide
  have m : Equiv.swap 0 2 ∈ MulOpposite.op (Equiv.swap 0 2 : S3) • (H₀ : Set S3) := by
    rw [mem_right]; simp [H₀.one_mem]
  have m' : c132 ∈ MulOpposite.op (Equiv.swap 0 2 : S3) • (H₀ : Set S3) := by
    rw [mem_right, H₀, mem_pair]; decide
  have no : ¬ IsRight H₀ T₀ := fun h =>
    ne ((h (Equiv.swap 0 2)).unique ⟨by simp [T₀], m⟩ ⟨by simp [T₀], m'⟩)
  exact ⟨fun h => no (h _ _ _ T₀_left), rfl, rfl, by decide, T₀_left, no, by decide, ne,
    _, m, m'⟩

/-- `grp.cosets.transversal/moving-it`: `gT` and, for `h ∈ H`, `Th` are left transversals again;
`Tg` need not be one. Left multiplication carries the coset `aH` onto `(ga)H`, right multiplication
by `h ∈ H` leaves every element in its left coset. For the `g` of the counterexample right
multiplication carries some left coset onto a set that is no left coset, and takes some element out
of its left coset. -/
theorem moving_it :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (T : Set G), IsLeft H T →
      (∀ g : G, IsLeft H ((fun t => g * t) '' T)) ∧
      (∀ h ∈ H, IsLeft H ((fun t => t * h) '' T))) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ g a : G, (fun x => g * x) '' (a • (H : Set G)) = (g * a) • (H : Set G)) ∧
      (∀ h ∈ H, ∀ x : G, x * h ∈ x • (H : Set G))) ∧
    (∃ g : S3, IsLeft H₀ T₀ ∧ ¬ IsLeft H₀ ((fun t => t * g) '' T₀) ∧
      (∃ a : S3, ∀ b : S3, (fun x => x * g) '' (a • (H₀ : Set S3)) ≠ b • (H₀ : Set S3)) ∧
      (∃ x : S3, x * g ∉ x • (H₀ : Set S3))) := by
  refine ⟨fun G _ H T hT => ⟨fun g a => ?_, fun h hh a => ?_⟩, fun G _ H => ⟨fun g a => ?_,
    fun h hh x => ?_⟩, Equiv.swap 0 2, T₀_left, ?_, ⟨1, ?_⟩, 1, ?_⟩
  · obtain ⟨t, ⟨ht, hm⟩, hu⟩ := hT (g⁻¹ * a)
    rw [mem_left] at hm
    refine ⟨g * t, ⟨⟨t, ht, rfl⟩, by rw [mem_left]; simpa [mul_assoc] using hm⟩, ?_⟩
    rintro _ ⟨⟨s, hs, rfl⟩, hm'⟩
    rw [mem_left] at hm'
    change g * s = g * t
    rw [hu s ⟨hs, by rw [mem_left]; simpa [mul_assoc] using hm'⟩]
  · obtain ⟨t, ⟨ht, hm⟩, hu⟩ := hT a
    rw [mem_left] at hm
    refine ⟨t * h, ⟨⟨t, ht, rfl⟩, by
      rw [mem_left, ← mul_assoc]; exact H.mul_mem hm hh⟩, ?_⟩
    rintro _ ⟨⟨s, hs, rfl⟩, hm'⟩
    rw [mem_left, ← mul_assoc, H.mul_mem_cancel_right hh] at hm'
    change s * h = t * h
    rw [hu s ⟨hs, by rw [mem_left]; exact hm'⟩]
  · rw [mul_smul]; rfl
  · rw [mem_left]; simpa using hh
  · intro h
    have ne : (Equiv.swap 0 2 : S3) ≠ c132 := by decide
    refine ne (mul_right_cancel ((h 1).unique (y₁ := Equiv.swap 0 2 * Equiv.swap 0 2)
      (y₂ := c132 * Equiv.swap 0 2) ⟨⟨_, by simp [T₀], rfl⟩, ?_⟩ ⟨⟨_, by simp [T₀], rfl⟩, ?_⟩))
    · rw [mem_left, H₀, mem_pair]; decide
    · rw [mem_left, H₀, mem_pair]; decide
  · intro b h
    have : ∀ b : S3, ¬ ((b⁻¹ * (1 * Equiv.swap 0 2) = 1 ∨
        b⁻¹ * (1 * Equiv.swap 0 2) = Equiv.swap 0 1) ∧
        (b⁻¹ * (Equiv.swap 0 1 * Equiv.swap 0 2) = 1 ∨
        b⁻¹ * (Equiv.swap 0 1 * Equiv.swap 0 2) = Equiv.swap 0 1)) := by decide +kernel
    refine this b ⟨?_, ?_⟩
    · exact (mem_left H₀ b _).mp (h ▸ ⟨1, self_mem H₀ 1, rfl⟩)
    · exact (mem_left H₀ b _).mp (h ▸ ⟨Equiv.swap 0 1, by
        rw [mem_left, H₀, mem_pair]; decide, rfl⟩)
  · rw [mem_left, H₀, mem_pair]; decide

/-! ### Can it be a subgroup? -/

/-- A subgroup of `ℤ` with a non-zero element is infinite. -/
theorem infinite_of_ne_zero (S : AddSubgroup ℤ) (n : ℤ) (hn : n ∈ S) (h0 : n ≠ 0) :
    Infinite S := by
  refine Infinite.of_injective (fun k : ℕ => (⟨k • n, S.nsmul_mem hn k⟩ : S)) ?_
  intro a b h
  have h' : (a : ℤ) * n = b * n := by simpa using Subtype.ext_iff.mp h
  exact_mod_cast mul_right_cancel₀ h0 h'

/-- `grp.cosets.transversal/even-numbers`: no transversal of `2ℤ` in `ℤ` is a subgroup. Every
transversal has two elements, and a subgroup of `ℤ` with an `n ≠ 0` contains the multiples `kn`,
which are infinitely many. -/
theorem even_numbers :
    (¬ ∃ S : AddSubgroup ℤ, IsAdd (AddSubgroup.zmultiples (2 : ℤ)) (S : Set ℤ)) ∧
    (∀ T : Set ℤ, IsAdd (AddSubgroup.zmultiples (2 : ℤ)) T → Nat.card T = 2) ∧
    (∀ (S : AddSubgroup ℤ) (n : ℤ), n ∈ S → n ≠ 0 → (∀ k : ℕ, k * n ∈ S) ∧ Infinite S) := by
  have two : ∀ T : Set ℤ, IsAdd (AddSubgroup.zmultiples (2 : ℤ)) T → Nat.card T = 2 := by
    intro T hT
    simp only [IsAdd, mem_int] at hT
    obtain ⟨a, ⟨ha, ha'⟩, ua⟩ := hT 0
    obtain ⟨b, ⟨hb, hb'⟩, ub⟩ := hT 1
    have : T = {a, b} := by
      ext t
      constructor
      · intro ht
        rcases (by omega : (2 : ℤ) ∣ t - 0 ∨ (2 : ℤ) ∣ t - 1) with h | h
        · exact Or.inl (ua t ⟨ht, h⟩)
        · exact Or.inr (ub t ⟨ht, h⟩)
      · rintro (rfl | rfl) <;> assumption
    rw [this]
    exact Set.ncard_pair (by omega)
  refine ⟨?_, two, fun S n hn h0 => ⟨fun k => by simpa using S.nsmul_mem hn k,
    infinite_of_ne_zero S n hn h0⟩⟩
  rintro ⟨S, hS⟩
  have c : Nat.card S = 2 := two _ hS
  simp only [IsAdd, mem_int] at hS
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := hS 1
  have := infinite_of_ne_zero S b hb (by omega)
  rw [Nat.card_eq_zero_of_infinite] at c
  omega

/-- `grp.cosets.transversal/subgroup-both-sides`: a left transversal that is a subgroup is also a
right transversal; the inverses of its elements are its elements. -/
theorem subgroup_both_sides {G : Type*} [Group G] (H S : Subgroup G) (hS : IsLeft H (S : Set G)) :
    IsRight H (S : Set G) ∧ (fun t => t⁻¹) '' (S : Set G) = S := by
  have e : (fun t => t⁻¹) '' (S : Set G) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact S.inv_mem hy
    · intro hx; exact ⟨x⁻¹, S.inv_mem hx, inv_inv x⟩
  exact ⟨by rw [← e]; exact (mirror H S).mp hS, e⟩

end Arche.Drills.Items.Transversal
