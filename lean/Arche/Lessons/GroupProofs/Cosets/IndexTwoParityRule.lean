import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Card
import Arche.Lessons.GroupProofs.Cosets.CosetPartitionInversion
import Arche.Lessons.GroupProofs.Cosets.IndexTwoNormality

/-!
# The parity rule of a subgroup of index two, and how such a subgroup meets another one

The group `{1, -1}` is `ℤˣ`, the units of the integers. `H.index = 2` says that `H` has exactly two
left cosets, in a group that may be infinite.
-/

namespace Arche.Lessons.GroupProofs.Cosets.IndexTwoParityRule

open MulOpposite
open scoped Pointwise Classical
open IndexTwoNormality

variable {G : Type*} [Group G]

/-- The parity map of `H`, as a function: `1` on `H` and `-1` outside. -/
noncomputable def parity (H : Subgroup G) (g : G) : ℤˣ := if g ∈ H then 1 else -1

theorem parity_eq_one (H : Subgroup G) (g : G) : parity H g = 1 ↔ g ∈ H := by
  unfold parity
  split_ifs with hg <;> simp [hg]

/-- Part 2, by the case split on `a`; outside `H` it uses that `aH` is the complement of `H`. -/
theorem product_inside_iff (H : Subgroup G) (two : H.index = 2) (a b : G) :
    a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
  by_cases ha : a ∈ H
  · have : a * b ∈ H ↔ b ∈ H :=
      ⟨fun h => by simpa using H.mul_mem (H.inv_mem ha) h, fun hb => H.mul_mem ha hb⟩
    simp [this, ha]
  · have inCoset : a * b ∈ a • (H : Set G) ↔ b ∈ H := by
      constructor
      · rintro ⟨h, hh, eq⟩
        have same : h = b := mul_left_cancel (a := a) eq
        exact same ▸ hh
      · exact fun hb => ⟨b, hb, rfl⟩
    rw [left_complement H two ha, Set.mem_compl_iff] at inCoset
    change a * b ∉ H ↔ b ∈ H at inCoset
    tauto

/-- Part 3, by induction on the number of factors, splitting off the last one. -/
theorem list_product_inside_iff (H : Subgroup G) (two : H.index = 2) (l : List G) :
    l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.prod_append, List.prod_singleton, product_inside_iff H two, ih, List.countP_append]
    by_cases hx : x ∈ H
    · simp [hx]
    · simp [hx, Nat.even_add_one]

/-- Part 4: the parity map as a homomorphism. -/
noncomputable def parityHom (H : Subgroup G) (two : H.index = 2) : G →* ℤˣ :=
  MonoidHom.mk' (parity H) fun a b => by
    have rule := product_inside_iff H two a b
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp_all [parity]

theorem parityHom_ker (H : Subgroup G) (two : H.index = 2) : (parityHom H two).ker = H :=
  Subgroup.ext fun g => MonoidHom.mem_ker.trans (parity_eq_one H g)

theorem parityHom_surjective (H : Subgroup G) (two : H.index = 2) :
    Function.Surjective (parityHom H two) := by
  obtain ⟨a, ha⟩ := exists_outside H (by
    rintro rfl
    rw [Subgroup.index_top] at two
    omega)
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨a, ite_eq_right ha⟩

/-- Part 5, first half: if `φ a = -1`, the cosets of `K = ker φ` are `K` and `aK`. -/
theorem ker_index_two (φ : G →* ℤˣ) (onto : Function.Surjective φ) : φ.ker.index = 2 := by
  obtain ⟨a, ha⟩ := onto (-1)
  refine (Nat.card_eq_two_iff' ((1 : G) : G ⧸ φ.ker)).mpr ⟨(a : G ⧸ φ.ker), fun same => ?_, ?_⟩
  · have inside : φ a = 1 := (coset_one_iff φ.ker a).mp same
    rw [ha] at inside
    exact absurd inside (by decide)
  · intro C
    refine QuotientGroup.induction_on C fun g different => ?_
    have outside : φ g ≠ 1 := fun inside => different ((coset_one_iff φ.ker g).mpr inside)
    have value : φ g = -1 := (Int.units_eq_one_or _).resolve_left outside
    refine (QuotientGroup.eq.mpr (MonoidHom.mem_ker.mpr ?_)).symm
    rw [map_mul, map_inv, ha, value]
    decide

/-- Part 5, second half: `φ` is the parity map of its kernel. -/
theorem eq_parity_ker (φ : G →* ℤˣ) (g : G) : φ g = parity φ.ker g := by
  by_cases hg : g ∈ φ.ker
  · rw [(parity_eq_one _ g).mpr hg, MonoidHom.mem_ker.mp hg]
  · rw [(Int.units_eq_one_or (φ g)).resolve_left hg]
    exact (ite_eq_right hg).symm

/-- `grp.cosets.index-two-parity.proof-only-two-cosets`. All five parts and the inverse bijections.
Part 2 is a case split using `aH = G ∖ H`, part 3 an induction on the number of factors, part 4 reads
part 2 in signs, and part 5 exhibits the two cosets of a kernel. -/
theorem parity_rule :
    (∀ H : Subgroup G, H.index = 2 →
      (∀ a : G, a⁻¹ ∈ H ↔ a ∈ H) ∧
      (∀ a b : G, a * b ∈ H ↔ (a ∈ H ∧ b ∈ H) ∨ (a ∉ H ∧ b ∉ H)) ∧
      (∀ l : List G, l.prod ∈ H ↔ Even (l.countP fun g => decide (g ∉ H))) ∧
      (∀ a b : G, parity H (a * b) = parity H a * parity H b) ∧
      ∃ ε : G →* ℤˣ, (∀ g, ε g = parity H g) ∧ Function.Surjective ε ∧ ε.ker = H) ∧
    (∀ φ : G →* ℤˣ, Function.Surjective φ → φ.ker.index = 2 ∧ ∀ g, φ g = parity φ.ker g) ∧
    ∃ e : {H : Subgroup G // H.index = 2} ≃ {φ : G →* ℤˣ // Function.Surjective φ},
      (∀ H g, (e H).1 g = parity H.1 g) ∧ ∀ φ, (e.symm φ).1 = φ.1.ker := by
  refine ⟨fun H two => ⟨fun a => ⟨fun h => inv_inv a ▸ H.inv_mem h, H.inv_mem⟩, fun a b => ?_,
      list_product_inside_iff H two, map_mul (parityHom H two), parityHom H two, fun _ => rfl,
      parityHom_surjective H two, parityHom_ker H two⟩,
    fun φ onto => ⟨ker_index_two φ onto, eq_parity_ker φ⟩, ?_⟩
  · rw [product_inside_iff H two]
    tauto
  · exact ⟨
      { toFun := fun H => ⟨parityHom H.1 H.2, parityHom_surjective H.1 H.2⟩
        invFun := fun φ => ⟨φ.1.ker, ker_index_two φ.1 φ.2⟩
        left_inv := fun H => Subtype.ext (parityHom_ker H.1 H.2)
        right_inv := fun φ => Subtype.ext (MonoidHom.ext fun g => (eq_parity_ker φ.1 g).symm) },
      fun _ _ => rfl, fun _ => rfl⟩

/-- The multiplication table of a group with two elements: a product is the identity exactly when
its factors are equal. -/
theorem two_element_table {Q : Type*} [Group Q] (two : Nat.card Q = 2) (x y : Q) :
    x * y = 1 ↔ x = y := by
  obtain ⟨C, hC, only⟩ := (Nat.card_eq_two_iff' (1 : Q)).mp two
  have square : C * C = 1 := by
    by_contra h
    exact hC (mul_eq_left.mp (only _ h))
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · simp [hx, hy]
  · simp [hx, hy, Ne.symm hy]
  · simp [hx, hy]
  · simp [only x hx, only y hy, square]

/-- `grp.cosets.index-two-parity.proof-multiply-in-the-quotient`. `H` is normal, so `G ⧸ H` is a group
with two elements; `ab ∈ H` says that `(aH)(bH)` is its identity, which by the table means `aH = bH`,
that is, both factors inside or both outside. -/
theorem binary_parity_in_quotient (H : Subgroup G) (two : H.index = 2) (a b : G) :
    a * b ∈ H ↔ (a ∈ H ∧ b ∈ H) ∨ (a ∉ H ∧ b ∉ H) := by
  have : H.Normal := (index_two_normal_by_complements H two).2.2.1
  obtain ⟨C, -, only⟩ := (Nat.card_eq_two_iff' (1 : G ⧸ H)).mp two
  have inside (g : G) : (g : G ⧸ H) = 1 ↔ g ∈ H := QuotientGroup.eq_one_iff g
  have sameCoset : (a : G ⧸ H) = (b : G ⧸ H) ↔ (a ∈ H ∧ b ∈ H) ∨ (a ∉ H ∧ b ∉ H) := by
    rw [← inside a, ← inside b]
    constructor
    · intro same
      rw [same]
      tauto
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · rw [ha, hb]
      · rw [only _ ha, only _ hb]
  rw [← inside, QuotientGroup.mk_mul, two_element_table two, sameCoset]

/-- The claim of `grp.cosets.index-two-meets-subgroup`. The index `[K : K ∩ H]` is that of
`(K ⊓ H).subgroupOf K`, the intersection as a subgroup of `K`. Exactly one of (a) and (b) holds, and
in case (b) all the listed consequences hold. -/
def MeetsClaim (H K : Subgroup G) : Prop :=
  Xor (K ≤ H) (((K ⊓ H).subgroupOf K).index = 2) ∧
  (((K ⊓ H).subgroupOf K).index = 2 →
    ((K ⊓ H).subgroupOf K).Normal ∧
    (K : Set G) * (H : Set G) = Set.univ ∧ (H : Set G) * (K : Set G) = Set.univ ∧
    (∀ k ∈ (K : Set G) \ H, (K : Set G) \ H = k • ((K ⊓ H : Subgroup G) : Set G)) ∧
    (Finite K → Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K))

theorem mem_cut (H K : Subgroup G) (x : K) : x ∈ (K ⊓ H).subgroupOf K ↔ (x : G) ∈ H := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  exact and_iff_right x.2

/-- `[K : K ∩ H] = 1` exactly when `K ⊆ H`. -/
theorem cut_index_one_iff (H K : Subgroup G) :
    ((K ⊓ H).subgroupOf K).index = 1 ↔ K ≤ H := by
  rw [Subgroup.index_eq_one, Subgroup.eq_top_iff']
  exact ⟨fun all x hx => (mem_cut H K ⟨x, hx⟩).mp (all _), fun le x => (mem_cut H K x).mpr (le x.2)⟩

/-- Lagrange's theorem in `K`, when the index of `K ∩ H` is two. -/
theorem half_inside (H K : Subgroup G) (two : ((K ⊓ H).subgroupOf K).index = 2) :
    Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K := by
  rw [← ((K ⊓ H).subgroupOf K).card_mul_index, two,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : K ⊓ H ≤ K)).toEquiv]

/-- With `k ∈ K ∖ H`, the product `KH` contains `H ∪ kH`, which is the whole group. -/
theorem product_full_left (H K : Subgroup G) (two : H.index = 2) {k : G} (hk : k ∈ K)
    (out : k ∉ H) : (K : Set G) * (H : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases hg : g ∈ H
  · exact ⟨1, K.one_mem, g, hg, one_mul g⟩
  · have : g ∈ k • (H : Set G) := by
      rw [left_complement H two out]
      exact hg
    obtain ⟨h, hh, eq⟩ := this
    exact ⟨k, hk, h, hh, eq⟩

/-- With `k ∈ K ∖ H`, the product `HK` contains `H ∪ Hk`, which is the whole group. -/
theorem product_full_right (H K : Subgroup G) (two : H.index = 2) {k : G} (hk : k ∈ K)
    (out : k ∉ H) : (H : Set G) * (K : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases hg : g ∈ H
  · exact ⟨g, hg, 1, K.one_mem, mul_one g⟩
  · have : g ∈ op k • (H : Set G) := by
      rw [right_complement H two out]
      exact hg
    obtain ⟨h, hh, eq⟩ := this
    exact ⟨h, hh, k, hk, eq⟩

/-- The rule `k(K ∩ H) ↦ kH`. -/
def cosetMap (H K : Subgroup G) : K ⧸ (K ⊓ H).subgroupOf K → G ⧸ H :=
  Quotient.map' (fun k : K => (k : G)) fun a b related =>
    QuotientGroup.leftRel_apply.mpr
      ((mem_cut H K (a⁻¹ * b)).mp (QuotientGroup.leftRel_apply.mp related))

theorem cosetMap_injective (H K : Subgroup G) : Function.Injective (cosetMap H K) := by
  intro C D
  refine Quotient.inductionOn₂ C D fun a b same => ?_
  have inside : (a : G)⁻¹ * (b : G) ∈ H := QuotientGroup.eq.mp same
  exact QuotientGroup.eq.mpr ((mem_cut H K (a⁻¹ * b)).mpr inside)

/-- `grp.cosets.index-two-meets-subgroup.proof-inject-cosets`. The cosets of `K ∩ H` in `K` inject into
the two cosets of `H`, so there are one or two of them, and one exactly when `K ⊆ H`. In case (b) the
theorem on subgroups of index two, applied inside `K`, gives normality and the coset `K ∖ H`. -/
theorem meets_by_injecting_cosets (H K : Subgroup G) (two : H.index = 2) : MeetsClaim H K := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (two.trans_ne two_ne_zero)
  have : Finite (K ⧸ (K ⊓ H).subgroupOf K) := Finite.of_injective _ (cosetMap_injective H K)
  have bound : ((K ⊓ H).subgroupOf K).index ≤ 2 :=
    (Nat.card_le_card_of_injective _ (cosetMap_injective H K)).trans_eq two
  have positive : 0 < ((K ⊓ H).subgroupOf K).index := Nat.card_pos
  have one := cut_index_one_iff H K
  refine ⟨?_, fun cut => ?_⟩
  · by_cases le : K ≤ H
    · exact Or.inl ⟨le, by have := one.mpr le; omega⟩
    · exact Or.inr ⟨by have := mt one.mp le; omega, le⟩
  · have inner := index_two_normal_by_complements _ cut
    have notLe : ¬ K ≤ H := fun le => by have := one.mpr le; omega
    obtain ⟨k, hk, out⟩ := not_le_iff_exists_mem_notMem.mp notLe
    refine ⟨inner.2.2.1, product_full_left H K two hk out, product_full_right H K two hk out, ?_,
      fun _ => half_inside H K cut⟩
    rintro k ⟨hk, out⟩
    have coset := (inner.1 ⟨k, hk⟩ fun h => out ((mem_cut H K _).mp h)).1
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have : (⟨x, hx⟩ : K) ∈ (⟨k, hk⟩ : K) • (((K ⊓ H).subgroupOf K : Subgroup K) : Set K) := by
        rw [coset]
        exact fun h => hx' ((mem_cut H K _).mp h)
      obtain ⟨y, hy, eq⟩ := this
      exact ⟨y, hy, congrArg Subtype.val eq⟩
    · rintro ⟨y, hy, rfl⟩
      have : (⟨k, hk⟩ * ⟨y, hy.1⟩ : K) ∈ (((K ⊓ H).subgroupOf K : Subgroup K) : Set K)ᶜ := by
        rw [← coset]
        exact ⟨⟨y, hy.1⟩, hy, rfl⟩
      exact ⟨K.mul_mem hk hy.1, fun h => this ((mem_cut H K _).mpr h)⟩

/-- `grp.cosets.index-two-meets-subgroup.proof-restrict-the-parity-map`. The restriction `ψ` of the
parity map to `K` has kernel `K ∩ H`. If `K ⊄ H` it is onto `{1, -1}`, so its kernel has index two;
normality, the coset `K ∖ H` and the two products are then read off from signs. -/
theorem meets_by_restricting_parity (H K : Subgroup G) (two : H.index = 2) : MeetsClaim H K := by
  obtain ⟨ε, isParity, -, kernel⟩ := (parity_rule.1 H two).2.2.2.2
  have plus (g : G) : ε g = 1 ↔ g ∈ H := by rw [isParity, parity_eq_one]
  have minus (g : G) (hg : g ∉ H) : ε g = -1 :=
    (Int.units_eq_one_or _).resolve_left (mt (plus g).mp hg)
  let ψ : K →* ℤˣ := ε.comp K.subtype
  have kernelψ : ψ.ker = (K ⊓ H).subgroupOf K :=
    Subgroup.ext fun x => MonoidHom.mem_ker.trans ((plus x).trans (mem_cut H K x).symm)
  have caseB (notLe : ¬ K ≤ H) : ((K ⊓ H).subgroupOf K).index = 2 := by
    obtain ⟨k, hk, out⟩ := not_le_iff_exists_mem_notMem.mp notLe
    have onto : Function.Surjective ψ := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one ψ⟩
      · exact ⟨⟨k, hk⟩, minus k out⟩
    rw [← kernelψ]
    exact (parity_rule.2.1 ψ onto).1
  refine ⟨?_, fun cut => ?_⟩
  · by_cases le : K ≤ H
    · exact Or.inl ⟨le, by rw [(cut_index_one_iff H K).mpr le]; decide⟩
    · exact Or.inr ⟨caseB le, le⟩
  · have notLe : ¬ K ≤ H := fun le => by
      rw [(cut_index_one_iff H K).mpr le] at cut
      exact absurd cut (by decide)
    obtain ⟨k, hk, out⟩ := not_le_iff_exists_mem_notMem.mp notLe
    -- an outside element `g` differs from `k` by an element of `H`, on either side
    have leftSign {k g : G} (hk : k ∉ H) (hg : g ∉ H) : k⁻¹ * g ∈ H := by
      rw [← plus, map_mul, map_inv, minus k hk, minus g hg]
      decide
    have rightSign {k g : G} (hk : k ∉ H) (hg : g ∉ H) : g * k⁻¹ ∈ H := by
      rw [← plus, map_mul, map_inv, minus k hk, minus g hg]
      decide
    refine ⟨⟨fun y hy x => ?_⟩, ?_, ?_, ?_, fun _ => half_inside H K cut⟩
    · rw [← kernelψ, MonoidHom.mem_ker] at hy ⊢
      rw [map_mul, map_mul, hy, mul_one, map_inv, mul_inv_cancel]
    · refine Set.eq_univ_of_forall fun g => ?_
      by_cases hg : g ∈ H
      · exact ⟨1, K.one_mem, g, hg, one_mul g⟩
      · exact ⟨k, hk, k⁻¹ * g, leftSign out hg, mul_inv_cancel_left k g⟩
    · refine Set.eq_univ_of_forall fun g => ?_
      by_cases hg : g ∈ H
      · exact ⟨g, hg, 1, K.one_mem, mul_one g⟩
      · exact ⟨g * k⁻¹, rightSign out hg, k, hk, inv_mul_cancel_right g k⟩
    · rintro k ⟨hk, out⟩
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨k⁻¹ * x, ⟨K.mul_mem (K.inv_mem hk) hx, leftSign out hx'⟩, mul_inv_cancel_left k x⟩
      · rintro ⟨y, ⟨hyK, hyH⟩, rfl⟩
        refine ⟨K.mul_mem hk hyK, fun inside => ?_⟩
        have sign : ε (k * y) = 1 := (plus _).mpr inside
        rw [map_mul, minus k out, (plus y).mpr hyH] at sign
        exact absurd sign (by decide)

/-- The product formula `|KH| |K ∩ H| = |K| |H|`, by the fibres of the multiplication `K × H → KH`:
the pairs with product `k₀h₀` are `(k₀d, d⁻¹h₀)` for `d ∈ K ∩ H`. -/
theorem product_formula (K H : Subgroup G) [Finite K] [Finite H] :
    Nat.card K * Nat.card H =
      ((K : Set G) * (H : Set G)).ncard * Nat.card (K ⊓ H : Subgroup G) := by
  let f : K × H → ((K : Set G) * (H : Set G) : Set G) :=
    fun p => ⟨p.1 * p.2, Set.mul_mem_mul p.1.2 p.2.2⟩
  have onto : Function.Surjective f := by
    rintro ⟨_, k, hk, h, hh, rfl⟩
    exact ⟨(⟨k, hk⟩, ⟨h, hh⟩), rfl⟩
  have : Finite ((K : Set G) * (H : Set G) : Set G) := Finite.of_surjective f onto
  rw [← Nat.card_prod, ← Nat.card_coe_set_eq]
  refine CosetPartitionInversion.card_of_equal_fibres f _ fun y => ?_
  obtain ⟨⟨k₀, h₀⟩, rfl⟩ := onto y
  have equation (p : {p : K × H // f p = f (k₀, h₀)}) :
      (p.1.1 : G) * (p.1.2 : G) = (k₀ : G) * (h₀ : G) := congrArg Subtype.val p.2
  have shift (p : {p : K × H // f p = f (k₀, h₀)}) :
      (k₀ : G)⁻¹ * (p.1.1 : G) = (h₀ : G) * (p.1.2 : G)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← equation p, mul_inv_cancel_right]
  refine Nat.card_congr
    { toFun := fun p => ⟨(k₀ : G)⁻¹ * p.1.1, K.mul_mem (K.inv_mem k₀.2) p.1.1.2, ?_⟩
      invFun := fun d => ⟨(⟨k₀ * d, K.mul_mem k₀.2 d.2.1⟩,
        ⟨(d : G)⁻¹ * h₀, H.mul_mem (H.inv_mem d.2.2) h₀.2⟩), Subtype.ext ?_⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      right_inv := fun d => Subtype.ext (inv_mul_cancel_left (k₀ : G) d) }
  · rw [shift p]
    exact H.mul_mem h₀.2 (H.inv_mem p.1.2.2)
  · change (k₀ : G) * d * ((d : G)⁻¹ * h₀) = k₀ * h₀
    group
  · exact mul_inv_cancel_left (k₀ : G) (p.1.1 : G)
  · change ((k₀ : G)⁻¹ * (p.1.1 : G))⁻¹ * (h₀ : G) = p.1.2
    rw [shift p]
    group

/-- `grp.cosets.index-two-meets-subgroup.proof-product-formula`. With `k ∈ K ∖ H` the set `KH` contains
`H ∪ kH = G`; the product formula and `|G| = 2|H|` then give `|K| = 2|K ∩ H|`. -/
theorem meets_finite_by_product_formula [Finite G] (H K : Subgroup G) (two : H.index = 2)
    (notLe : ¬ K ≤ H) :
    (K : Set G) * (H : Set G) = Set.univ ∧
      (Nat.card (K ⊓ H : Subgroup G) : ℚ) = Nat.card K / 2 := by
  obtain ⟨k, hk, out⟩ := not_le_iff_exists_mem_notMem.mp notLe
  have full := product_full_left H K two hk out
  refine ⟨full, ?_⟩
  have count := product_formula K H
  rw [full, Set.ncard_univ, ← H.card_mul_index, two, mul_assoc, mul_comm (Nat.card K)] at count
  have half : Nat.card K = 2 * Nat.card (K ⊓ H : Subgroup G) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos count
  rw [half, Nat.cast_mul]
  simp

end Arche.Lessons.GroupProofs.Cosets.IndexTwoParityRule
