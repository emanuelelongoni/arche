import Mathlib

/-! Certificates for the claims of `library/pages/grp.permutations.a4-no-subgroup-of-order-6`.

The points `1, 2, 3, 4` are `0, 1, 2, 3` here, and products are read from right to left. The list
`[a, b, c].formPerm` is the cycle that sends `a` to `b`, `b` to `c` and `c` to `a`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.AlternatingFour

/-- The even permutations of four points. -/
abbrev A4 := alternatingGroup (Fin 4)

/-- `(1 2 3)`. -/
def c : A4 := ⟨[0, 1, 2].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- `(1 2)(3 4)`. -/
def d : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
  Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

theorem card_a4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem order_c : orderOf c = 3 :=
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)

theorem order_d : orderOf d = 2 :=
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- Order 2, in a form that can be decided. -/
theorem order_two_iff {G : Type*} [Group G] (g : G) : orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 :=
  ⟨fun h => ⟨h ▸ pow_orderOf_eq_one g, fun e => by simp [e] at h⟩,
    fun h => orderOf_eq_prime h.1 h.2⟩

theorem three_cycle_iff (g : Equiv.Perm (Fin 4)) : g.IsThreeCycle ↔ g ^ 3 = 1 ∧ g ≠ 1 := by
  constructor
  · intro h
    exact ⟨h.orderOf ▸ pow_orderOf_eq_one g, fun e => by have := h.orderOf; simp [e] at this⟩
  · rintro ⟨h, ne⟩
    have key : ∀ g : Equiv.Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 → g.supportFinset.card = 3 := by
      decide +kernel
    exact card_supportFinset_eq_three_iff.mp (key g h ne)

/-- The claim `five-sizes`. -/
theorem five_sizes :
    Nat.card A4 = 12 ∧ Nat.card (⊥ : Subgroup A4) = 1 ∧
    Nat.card (Subgroup.zpowers d) = 2 ∧ Nat.card (Subgroup.zpowers c) = 3 ∧
    (∃ V : Subgroup A4, Nat.card V = 4 ∧ ∀ g : A4, g ∈ V ↔ (g : Equiv.Perm (Fin 4)) = 1 ∨
      (g : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      (g : Equiv.Perm (Fin 4)) = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      (g : Equiv.Perm (Fin 4)) = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
    Nat.card (⊤ : Subgroup A4) = 12 := by
  refine ⟨card_a4, by simp, by rw [Nat.card_zpowers, order_d], by rw [Nat.card_zpowers, order_c],
    ⟨{ carrier := {g | g ^ 2 = 1}
       one_mem' := by simp
       mul_mem' := by
        have : ∀ a b : A4, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide +kernel
        exact fun {a b} => this a b
       inv_mem' := by
        have : ∀ a : A4, a ^ 2 = 1 → a⁻¹ ^ 2 = 1 := by decide +kernel
        exact fun {a} => this a }, ?_, ?_⟩, by rw [Subgroup.card_top, card_a4]⟩
  · change Nat.card {g : A4 // g ^ 2 = 1} = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · intro g
    change g ^ 2 = 1 ↔ _
    revert g
    decide +kernel

/-- The claim `build`. -/
theorem build :
    ((c * d : A4) : Equiv.Perm (Fin 4)) = [0, 2, 3].formPerm ∧
    ((c ^ 2 * d : A4) : Equiv.Perm (Fin 4)) = [1, 2, 3].formPerm ∧
    Subgroup.closure {c, d} = ⊤ := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have all : ∀ g : A4, ∃ i j k : Fin 3, g = c ^ (i : ℕ) * d ^ (j : ℕ) * c ^ (k : ℕ) := by
    decide +kernel
  have hc : c ∈ Subgroup.closure {c, d} := Subgroup.subset_closure (by simp)
  have hd : d ∈ Subgroup.closure {c, d} := Subgroup.subset_closure (by simp)
  rw [eq_top_iff]
  intro g _
  obtain ⟨i, j, k, rfl⟩ := all g
  exact mul_mem (mul_mem (pow_mem hc _) (pow_mem hd _)) (pow_mem hc _)

/-- The claim `index-two-squares`. The group may be infinite. The proof is the one of the page. -/
theorem index_two_squares {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) (g : G) :
    g ^ 2 ∈ H := by
  by_contra h2
  have hg : g ∉ H := fun h => h2 (pow_mem h 2)
  -- the cosets `H`, `gH`, `g²H` would be three different ones
  have card : Nat.card (G ⧸ H) = 2 := hi
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have lt : 2 < Nat.card (G ⧸ H) := by
    rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
    refine ⟨((1 : G) : G ⧸ H), (g : G ⧸ H), ((g ^ 2 : G) : G ⧸ H), ?_, ?_, ?_⟩ <;>
      rw [Ne, QuotientGroup.eq]
    · simpa using hg
    · simpa using h2
    · simpa [pow_two] using hg
  omega

/-- The claim `three-cycles`. The first part says also that the 3-cycles are the `(a b c)`. -/
theorem three_cycles :
    Nat.card {g : A4 // (g : Equiv.Perm (Fin 4)).IsThreeCycle} = 8 ∧
    (∀ g : Equiv.Perm (Fin 4), g.IsThreeCycle ↔
      ∃ x y z : Fin 4, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ g = [x, y, z].formPerm) ∧
    (∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      [x, y, z].formPerm = [x, z, y].formPerm ^ 2) ∧
    (∀ g : A4, (g : Equiv.Perm (Fin 4)).IsThreeCycle → ∃ x : A4, x ^ 2 = g) ∧
    (∀ x y z w : Fin 4, [x, y, z, w].Nodup →
      Equiv.swap x y * Equiv.swap z w = [x, z, y, w].formPerm ^ 2) := by
  refine ⟨?_, ?_, by decide +kernel, ?_, by decide +kernel⟩
  · simp only [three_cycle_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · simp only [three_cycle_iff]
    decide +kernel
  · simp only [three_cycle_iff]
    decide +kernel

/-- The claim `more-than-half`. -/
theorem more_than_half (G : Type*) [Group G] [Finite G]
    (half : Nat.card G < 2 * Nat.card {g : G // ∃ x : G, x ^ 2 = g}) :
    ¬ ∃ H : Subgroup G, H.index = 2 := by
  rintro ⟨H, hi⟩
  have le : Nat.card {g : G // ∃ x : G, x ^ 2 = g} ≤ Nat.card H :=
    Nat.card_le_card_of_injective
      (fun g => (⟨g.1, by obtain ⟨x, hx⟩ := g.2; exact hx ▸ index_two_squares H hi x⟩ : H))
      fun a b h => Subtype.ext (congrArg (fun x : H => (x : G)) h)
  have := H.card_mul_index
  rw [hi] at this
  omega

/-- `A₄` has no subgroup with 6 elements, by the squares. -/
theorem no_six (H : Subgroup A4) : Nat.card H ≠ 6 := by
  intro h
  refine more_than_half A4 ?_ ⟨H, ?_⟩
  · rw [card_a4, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · have := H.card_mul_index
    rw [h, card_a4] at this; omega

/-- If the `r i` represent the conjugacy classes and have classes of size `s i`, then a normal
subgroup is a union of classes, and its size is the sum of the sizes of those it contains. -/
theorem card_normal {G : Type*} [Group G] [Finite G] {n : ℕ} (r : Fin n → G) (s : Fin n → ℕ)
    (one : ∀ g : G, ∃! i, IsConj (r i) g) (size : ∀ i, Nat.card {g : G // IsConj (r i) g} = s i)
    (N : Subgroup G) (hN : N.Normal) :
    ∃ S : Finset (Fin n), (∀ i, i ∈ S ↔ r i ∈ N) ∧ Nat.card N = ∑ i ∈ S, s i := by
  classical
  have conj : ∀ {x y : G}, IsConj x y → x ∈ N → y ∈ N := by
    intro x y h hx
    obtain ⟨u, rfl⟩ := isConj_iff.mp h
    exact hN.conj_mem x hx u
  let S : Finset (Fin n) := Finset.univ.filter fun i => r i ∈ N
  have hS : ∀ i, i ∈ S ↔ r i ∈ N := by simp [S]
  refine ⟨S, hS, ?_⟩
  let f : (Σ i : S, {g : G // IsConj (r i) g}) → N :=
    fun p => ⟨p.2.1, conj p.2.2 ((hS _).mp p.1.2)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨g, hg⟩⟩ ⟨⟨j, hj⟩, ⟨g', hg'⟩⟩ e
      obtain rfl : g = g' := Subtype.ext_iff.mp e
      obtain rfl : i = j := (one g).unique hg hg'
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi, -⟩ := one g
      exact ⟨⟨⟨i, (hS i).mpr (conj hi.symm hg)⟩, ⟨g, hi⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma,
    ← Finset.sum_coe_sort S s]
  exact Finset.sum_congr rfl fun i _ => size i

/-- The claim `class-sizes`: four elements such that each element is conjugate to exactly one of
them, and the sizes of their classes; then the sums; then, as the page uses it, that the size of a
normal subgroup is one of these sums. -/
theorem class_sizes :
    (∃ r : Fin 4 → A4, (∀ g : A4, ∃! i, IsConj (r i) g) ∧
      ∀ i, Nat.card {g : A4 // IsConj (r i) g} = ![1, 3, 4, 4] i) ∧
    (({3, 4, 4} : Multiset ℕ).powerset.map fun s => 1 + s.sum).toFinset = {1, 4, 5, 8, 9, 12} ∧
    (∀ N : Subgroup A4, N.Normal → Nat.card N ∈ ({1, 4, 5, 8, 9, 12} : Finset ℕ)) := by
  have one : ∀ g : A4, ∃! i, IsConj (![1, d, c, c⁻¹] i) g := by
    simp only [isConj_iff, ExistsUnique]
    decide +kernel
  have size : ∀ i, Nat.card {g : A4 // IsConj (![1, d, c, c⁻¹] i) g} = ![1, 3, 4, 4] i := by
    intro i
    simp only [isConj_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel
  refine ⟨⟨_, one, size⟩, by decide +kernel, fun N hN => ?_⟩
  obtain ⟨S, hS, e⟩ := card_normal _ _ one size N hN
  have h0 : (0 : Fin 4) ∈ S := (hS 0).mpr N.one_mem
  rw [e]
  revert S
  have : ∀ S : Finset (Fin 4), 0 ∈ S →
      ∑ i ∈ S, (![1, 3, 4, 4] : Fin 4 → ℕ) i ∈ ({1, 4, 5, 8, 9, 12} : Finset ℕ) := by
    decide +kernel
  exact fun S _ _ h => this S h

/-- The claim `meeting-v`. -/
theorem meeting_v :
    Nat.card {g : A4 // orderOf g = 2} = 3 ∧
    ∀ g : A4, orderOf g = 2 →
      c * g ≠ g * c ∧ orderOf (c * g * c⁻¹) = 2 ∧ c * g * c⁻¹ ≠ g := by
  simp only [order_two_iff]
  refine ⟨?_, by decide +kernel⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- The claim `which-group`. -/
theorem which_group :
    (∀ g : A4, orderOf g ≠ 6) ∧
    (∀ g h : A4, orderOf g = 2 → orderOf h = 2 → g * h = h * g) ∧
    ∃ g h : Equiv.Perm (Fin 3), orderOf g = 2 ∧ orderOf h = 2 ∧ g * h ≠ h * g := by
  simp only [order_two_iff]
  refine ⟨fun g h => ?_, by decide +kernel, by decide +kernel⟩
  have key : ∀ g : A4, g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide +kernel
  rcases key g with e | e <;>
  · have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one e)
    omega

/-- The claim `two-elements`. In the second part `G` may be infinite. -/
theorem two_elements :
    (∀ (C : Type*) [Group C], Nat.card C = 2 → ∀ (f : A4 →* C) (g : A4), f g = 1) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 →
      ∃ f : G →* Multiplicative (ZMod 2), Nat.card (Multiplicative (ZMod 2)) = 2 ∧
        Function.Surjective f ∧ f.ker = H ∧
        ∀ g, g ∉ H → f g = Multiplicative.ofAdd 1) := by
  constructor
  · intro C _ hC f g
    have : Finite C := Nat.finite_of_card_ne_zero (by omega)
    by_contra hg
    have hk : f.ker.index ∣ 2 := by
      rw [Subgroup.index_ker, ← hC]; exact Subgroup.card_subgroup_dvd_card _
    have ne : f.ker.index ≠ 1 := fun h => hg (by
      rw [Subgroup.index_eq_one] at h
      exact MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g))
    have two := (Nat.dvd_prime Nat.prime_two).mp hk |>.resolve_left ne
    have := f.ker.card_mul_index
    rw [two, card_a4] at this
    exact no_six f.ker (by omega)
  · intro G _ H hi
    classical
    have m : ∀ x y : G, x * y ∈ H ↔ (x ∈ H ↔ y ∈ H) := fun x y =>
      Subgroup.mul_mem_iff_of_index_two hi
    let f : G →* Multiplicative (ZMod 2) :=
      { toFun := fun g => if g ∈ H then 1 else Multiplicative.ofAdd 1
        map_one' := by simp
        map_mul' := by
          intro x y
          have := m x y
          by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [hx, hy, this]
          rfl }
    have ker : f.ker = H := by
      ext g
      rw [MonoidHom.mem_ker]
      change (if g ∈ H then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = 1 ↔ _
      by_cases hg : g ∈ H <;> simp [hg]
    have out : ∀ g, g ∉ H → f g = Multiplicative.ofAdd 1 := fun g hg => ite_eq_right hg
    refine ⟨f, by simp, ?_, ker, out⟩
    have : ∃ g, g ∉ H := by
      by_contra! all
      rw [(Subgroup.eq_top_iff' H).mpr all, Subgroup.index_top] at hi
      omega
    obtain ⟨g, hg⟩ := this
    intro z
    have : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    rcases this z with rfl | rfl
    · exact ⟨1, map_one f⟩
    · exact ⟨g, out g hg⟩

/-- The claim `only-a4`. -/
theorem only_a4 : Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
    ∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 12 ↔ H = alternatingGroup (Fin 4) := by
  have c24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  refine ⟨c24, fun H => ⟨fun h => ?_, fun h => h ▸ card_a4⟩⟩
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [h, c24] at this; omega
  -- every element of `A₄` is a square in `S₄`
  have sq : ∀ g : A4, ∃ x : Equiv.Perm (Fin 4), x ^ 2 = g := by
    decide +kernel
  have le : alternatingGroup (Fin 4) ≤ H := by
    intro g hg
    obtain ⟨x, rfl⟩ := sq ⟨g, hg⟩
    exact index_two_squares H hi x
  exact (Subgroup.eq_of_le_of_card_ge le (by rw [h]; exact card_a4.ge)).symm

/-- The claim `nothing-between-c3`. -/
theorem nothing_between_c3 :
    (Subgroup.zpowers c).index = 4 ∧
    ¬ ∃ H : Subgroup A4, Subgroup.zpowers c < H ∧ H < ⊤ := by
  have three : Nat.card (Subgroup.zpowers c) = 3 := by rw [Nat.card_zpowers, order_c]
  constructor
  · have := (Subgroup.zpowers c).card_mul_index
    rw [three, card_a4] at this; omega
  · rintro ⟨H, h1, h2⟩
    have a : 3 ∣ Nat.card H := three ▸ Subgroup.card_dvd_of_le h1.le
    have b : Nat.card H ∣ 12 := card_a4 ▸ Subgroup.card_subgroup_dvd_card H
    have n3 : Nat.card H ≠ 3 := fun h =>
      h1.ne (Subgroup.eq_of_le_of_card_ge h1.le (by rw [h, three]))
    have n12 : Nat.card H ≠ 12 := fun h =>
      h2.ne (Subgroup.eq_top_of_card_eq H (by rw [h, card_a4]))
    have n6 := no_six H
    have le := Nat.le_of_dvd (by norm_num) b
    interval_cases Nat.card H <;> omega


end Arche.Drills.Claims.AlternatingFour
