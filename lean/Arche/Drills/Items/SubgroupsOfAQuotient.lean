import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.grp.homs.correspondence.subgroups-of-a-quotient.yaml`.
The image of a subgroup `H` in the quotient `G ⧸ N` is `H.map (QuotientGroup.mk' N)`: the set of cosets
`hN` with `h` in `H`. The index of an infinite family of cosets is written `0`.
-/

namespace Arche.Drills.Items.SubgroupsOfAQuotient

open QuotientGroup

/-! ### There and back -/

/-- The homomorphism `x ↦ 5x` on the residues modulo 20. -/
def five : ZMod 20 →+ ZMod 20 := AddMonoidHom.mulLeft 5

/-- `dev.grp.homs.correspondence.subgroups-of-a-quotient/two-journeys`. Let `f` be `x ↦ 5x` on the residues
modulo 20. Its kernel is `K = {0, 4, 8, 12, 16}` and its image `{0, 5, 10, 15}`. The four sets have
`5`, `10`, `5` and `2` elements: the first is `1 + K`, the second consists of the even residues, the third is
`K` again, since `K` and the image have only `0` in common, and the last is `{0, 10}`, the even residues among
the values of `f`. -/
theorem two_journeys :
    ((∀ x, five x = 5 * x) ∧ (five.ker : Set (ZMod 20)) = {0, 4, 8, 12, 16} ∧
      (five.range : Set (ZMod 20)) = {0, 5, 10, 15}) ∧
    ((five ⁻¹' (five '' {1})).ncard = 5 ∧
      (five ⁻¹' (five '' {0, 10})).ncard = 10 ∧
      (five ⁻¹' {0, 4, 8, 12, 16}).ncard = 5 ∧
      (five '' (five ⁻¹' {x | Even x.val})).ncard = 2) ∧
    five ⁻¹' (five '' {1}) = (fun k => 1 + k) '' (five.ker : Set (ZMod 20)) ∧
    five ⁻¹' (five '' {0, 10}) = {x | Even x.val} ∧
    (five ⁻¹' {0, 4, 8, 12, 16} = {x | 5 * x = 0} ∧
      five ⁻¹' {0, 4, 8, 12, 16} = {0, 4, 8, 12, 16} ∧
      (five.ker : Set (ZMod 20)) ∩ five.range = {0}) ∧
    five '' (five ⁻¹' {x | Even x.val}) = {0, 10} ∧
    {x : ZMod 20 | Even x.val} ∩ five.range = {0, 10} := by
  have k : (five.ker : Set (ZMod 20)) = {0, 4, 8, 12, 16} := by
    ext x
    change 5 * x = 0 ↔ x = 0 ∨ x = 4 ∨ x = 8 ∨ x = 12 ∨ x = 16
    revert x; decide
  have i : (five.range : Set (ZMod 20)) = {0, 5, 10, 15} := by
    ext x
    change (∃ y, 5 * y = x) ↔ x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15
    revert x; decide
  have a : five ⁻¹' (five '' {1}) = {1, 5, 9, 13, 17} := by
    ext x
    rw [Set.image_singleton]
    change 5 * x = 5 * 1 ↔ x = 1 ∨ x = 5 ∨ x = 9 ∨ x = 13 ∨ x = 17
    revert x; decide
  have b : five ⁻¹' (five '' {0, 10}) = {x | Even x.val} := by
    ext x
    rw [Set.image_pair]
    change (5 * x = 5 * 0 ∨ 5 * x = 5 * 10) ↔ Even x.val
    revert x; decide
  have c : five ⁻¹' {0, 4, 8, 12, 16} = {0, 4, 8, 12, 16} := by
    ext x
    change (5 * x = 0 ∨ 5 * x = 4 ∨ 5 * x = 8 ∨ 5 * x = 12 ∨ 5 * x = 16) ↔
      x = 0 ∨ x = 4 ∨ x = 8 ∨ x = 12 ∨ x = 16
    revert x; decide
  have d : five '' (five ⁻¹' {x | Even x.val}) = {0, 10} := by
    ext x
    change (∃ y : ZMod 20, Even (5 * y).val ∧ 5 * y = x) ↔ x = 0 ∨ x = 10
    revert x; decide
  refine ⟨⟨fun _ => rfl, k, i⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, b, ⟨?_, c, ?_⟩, d, ?_⟩
  · rw [a, Set.ncard_eq_toFinset_card']; decide
  · rw [b, Set.ncard_eq_toFinset_card']; decide
  · rw [c, Set.ncard_eq_toFinset_card']; decide
  · rw [d, Set.ncard_eq_toFinset_card']; decide
  · rw [a, k]
    ext x
    change (x = 1 ∨ x = 5 ∨ x = 9 ∨ x = 13 ∨ x = 17) ↔
      ∃ y, (y = 0 ∨ y = 4 ∨ y = 8 ∨ y = 12 ∨ y = 16) ∧ 1 + y = x
    revert x; decide
  · rw [c, ← k]; rfl
  · rw [k, i]
    ext x
    change ((x = 0 ∨ x = 4 ∨ x = 8 ∨ x = 12 ∨ x = 16) ∧ (x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15)) ↔ x = 0
    revert x; decide
  · rw [i]
    ext x
    change (Even x.val ∧ (x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15)) ↔ x = 0 ∨ x = 10
    revert x; decide

/-! ### Ask it in the quotient -/

/-- The subgroup is not the whole group, and no other subgroup lies between the two. -/
def NothingBetween {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H ≠ ⊤ ∧ ¬ ∃ K : Subgroup G, H < K ∧ K < ⊤

/-- The pairs of residues modulo 2. -/
abbrev Pairs := Multiplicative (ZMod 2 × ZMod 2)

/-- The pairs `(0, 0)` and `(1, 0)`. -/
def firsts : Subgroup Pairs where
  carrier := {x | x = .ofAdd (0, 0) ∨ x = .ofAdd (1, 0)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b
    change (a = _ ∨ a = _) → (b = _ ∨ b = _) → (a * b = _ ∨ a * b = _)
    revert a b; decide
  inv_mem' := by
    intro a
    change (a = _ ∨ a = _) → (a⁻¹ = _ ∨ a⁻¹ = _)
    revert a; decide

/-- The permutations of three things. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup of `S₃` with three elements: the even permutations. -/
abbrev A3 : Subgroup S3 := alternatingGroup (Fin 3)

/-- Going down to the quotient and up again gives back a subgroup that contains `N`. -/
theorem down_up {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {H : Subgroup G} (h : N ≤ H) :
    (H.map (mk' N)).comap (mk' N) = H :=
  Subgroup.comap_map_eq_self (by rwa [ker_mk'])

/-- Going up and down again gives back every subgroup of the quotient. -/
theorem up_down {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N)) :
    (S.comap (mk' N)).map (mk' N) = S :=
  Subgroup.map_comap_eq_self_of_surjective (mk'_surjective N) S

/-- Among subgroups that contain `N`, a strict inclusion holds above exactly when it holds below. -/
theorem lt_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {H K : Subgroup G}
    (h : N ≤ H) (k : N ≤ K) : H.map (mk' N) < K.map (mk' N) ↔ H < K := by
  rw [← Subgroup.comap_lt_comap_of_surjective (mk'_surjective N), down_up N h, down_up N k]

theorem map_top {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (⊤ : Subgroup G).map (mk' N) = ⊤ :=
  Subgroup.map_top_of_surjective _ (mk'_surjective N)

/-- `dev.grp.homs.correspondence.subgroups-of-a-quotient/which-questions-move`. For every normal subgroup `N`
of a group `G`, finite or not, and every subgroup `H` that contains `N`: nothing lies between `H` and `G`
exactly when nothing lies between `H/N` and `G/N`; `H` is normal exactly when `H/N` is; the indices are equal,
so one is 7 exactly when the other is. This fails for "cyclic" and for "abelian". In the four pairs of residues
modulo 2, with `N = {(0, 0), (1, 0)}` and `H = G`, `H/N` has two elements and is cyclic, and `H` is not; for
`H = G = S₃` and `N` of order 3, `H/N` is abelian and `H` is not. The subgroups strictly between `H` and `G`
contain `N`, and those strictly between `H/N` and `G/N` are their images. -/
theorem which_questions_move :
    (∀ (G : Type*) [Group G] (N H : Subgroup G) [N.Normal], N ≤ H →
      (NothingBetween H ↔ NothingBetween (H.map (mk' N))) ∧
      (H.Normal ↔ (H.map (mk' N)).Normal) ∧
      (H.index = 7 ↔ (H.map (mk' N)).index = 7) ∧
      H.index = (H.map (mk' N)).index ∧
      (∀ K, H < K → K < ⊤ → N ≤ K ∧ H.map (mk' N) < K.map (mk' N) ∧ K.map (mk' N) < ⊤) ∧
      (∀ S, H.map (mk' N) < S → S < ⊤ → ∃ K, H < K ∧ K < ⊤ ∧ K.map (mk' N) = S)) ∧
    (¬ ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal], N ≤ H →
      (IsCyclic H ↔ IsCyclic (H.map (mk' N)))) ∧
    (¬ ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal], N ≤ H →
      ((∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ↔
        ∀ a ∈ H.map (mk' N), ∀ b ∈ H.map (mk' N), a * b = b * a)) ∧
    (Nat.card Pairs = 4 ∧
      (firsts : Set Pairs) = {.ofAdd (0, 0), .ofAdd (1, 0)} ∧
      Nat.card ((⊤ : Subgroup Pairs).map (mk' firsts)) = 2 ∧
      IsCyclic ((⊤ : Subgroup Pairs).map (mk' firsts)) ∧ ¬ IsCyclic (⊤ : Subgroup Pairs)) ∧
    (Nat.card A3 = 3 ∧ (∀ a b : S3 ⧸ A3, a * b = b * a) ∧ ¬ ∀ a b : S3, a * b = b * a) := by
  have two : Nat.card ((⊤ : Subgroup Pairs).map (mk' firsts)) = 2 := by
    rw [map_top, Subgroup.card_top]
    have h := firsts.card_eq_card_quotient_mul_card_subgroup
    have c : Nat.card firsts = 2 := by
      change ({.ofAdd (0, 0), .ofAdd (1, 0)} : Set Pairs).ncard = 2
      exact Set.ncard_pair (by decide)
    have p : Nat.card Pairs = 4 := by rw [Nat.card_eq_fintype_card]; decide
    rw [c, p] at h
    omega
  have cyc : IsCyclic ((⊤ : Subgroup Pairs).map (mk' firsts)) :=
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    isCyclic_of_prime_card two
  have ncyc : ¬ IsCyclic (⊤ : Subgroup Pairs) := by
    rintro ⟨⟨g, _⟩, hg⟩
    have key : ∀ g : Pairs, ∃ x : Pairs, x ≠ 1 ∧ x ≠ g := by decide
    have sq : ∀ g : Pairs, g * g = 1 := by decide
    obtain ⟨x, x1, xg⟩ := key g
    obtain ⟨n, hn⟩ := hg ⟨x, trivial⟩
    have hn : g ^ n = x := congrArg Subtype.val hn
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, zpow_two, sq, one_zpow] at hn
      exact x1 hn.symm
    · rw [zpow_add, zpow_mul, zpow_two, sq, one_zpow, one_mul, zpow_one] at hn
      exact xg hn.symm
  have three : Nat.card A3 = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have ab : ∀ a b : S3 ⧸ A3, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := mk'_surjective A3 a
    obtain ⟨b, rfl⟩ := mk'_surjective A3 b
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq.mpr ?_
    rw [Equiv.Perm.mem_alternatingGroup]
    revert a b; decide
  have nab : ¬ ∀ a b : S3, a * b = b * a := by decide
  refine ⟨fun G _ N H _ h => ?_, fun all => ncyc ((all Pairs firsts ⊤ le_top).mpr cyc),
    fun all => nab fun a b => (all S3 A3 ⊤ le_top).mpr (fun a _ b _ => ab a b) a trivial b trivial,
    ⟨by rw [Nat.card_eq_fintype_card]; decide, rfl, two, cyc, ncyc⟩, three, ab, nab⟩
  have ind : H.index = (H.map (mk' N)).index :=
    (Subgroup.index_map_eq H (mk'_surjective N) (by rwa [ker_mk'])).symm
  have down : ∀ K, H < K → K < ⊤ →
      N ≤ K ∧ H.map (mk' N) < K.map (mk' N) ∧ K.map (mk' N) < ⊤ := fun K hK K' => by
    have k := h.trans hK.le
    refine ⟨k, (lt_iff N h k).mpr hK, ?_⟩
    rw [← map_top N, lt_iff N k le_top]
    exact K'
  have up : ∀ S, H.map (mk' N) < S → S < ⊤ → ∃ K, H < K ∧ K < ⊤ ∧ K.map (mk' N) = S :=
    fun S hS S' => by
      have k : N ≤ S.comap (mk' N) := by
        conv_lhs => rw [← ker_mk' N]
        exact Subgroup.ker_le_comap _ _
      refine ⟨S.comap (mk' N), ?_, ?_, up_down N S⟩
      · rwa [← lt_iff N h k, up_down]
      · rwa [← lt_iff N k le_top, up_down, map_top]
  refine ⟨?_, ⟨fun n => n.map _ (mk'_surjective N), fun n => ?_⟩, by rw [ind], ind, down, up⟩
  · refine and_congr (not_congr ?_) (not_congr ⟨?_, ?_⟩)
    · rw [← map_top N]
      exact ⟨fun e => by rw [e], fun e => by rw [← down_up N h, e, down_up N le_top]⟩
    · rintro ⟨K, a, b⟩
      exact ⟨_, (down K a b).2⟩
    · rintro ⟨S, a, b⟩
      obtain ⟨K, a, b, -⟩ := up S a b
      exact ⟨K, a, b⟩
  · rw [← down_up N h]
    exact n.comap _

/-! ### How many subgroups? -/

open AddSubgroup (zmultiples)

/-- The subgroups of the quotient `A ⧸ N` are as many as the subgroups of `A` that contain `N`. -/
theorem card_add {A : Type*} [AddCommGroup A] (N : AddSubgroup A) :
    Nat.card (AddSubgroup (A ⧸ N)) = {K : AddSubgroup A | N ≤ K}.ncard :=
  Nat.card_congr (QuotientAddGroup.comapMk'OrderIso N).toEquiv

/-- Every subgroup of the integers consists of the multiples of some natural number. -/
theorem exists_nat (K : AddSubgroup ℤ) : ∃ d : ℕ, K = zmultiples (d : ℤ) := by
  obtain ⟨⟨a, m⟩, h⟩ := AddSubgroup.isAddCyclic K
  refine ⟨a.natAbs, ?_⟩
  rw [Int.zmultiples_natAbs]
  refine le_antisymm (fun x hx => ?_) (AddSubgroup.zmultiples_le.mpr m)
  obtain ⟨n, hn⟩ := h ⟨x, hx⟩
  exact ⟨n, congrArg Subtype.val hn⟩

/-- Different natural numbers have different sets of multiples. -/
theorem nat_injective : Function.Injective fun d : ℕ => zmultiples (d : ℤ) := by
  intro a b h
  have h1 := Int.zmultiples_le_zmultiples_iff.mp (le_of_eq h)
  have h2 := Int.zmultiples_le_zmultiples_iff.mp (ge_of_eq h)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h2) (Int.natCast_dvd_natCast.mp h1)

/-- The subgroups of the integers that contain the multiples of `36` are the `dℤ` with `d` dividing `36`. -/
theorem above_36 : {K : AddSubgroup ℤ | zmultiples 36 ≤ K} =
    (fun d : ℕ => zmultiples (d : ℤ)) '' (Nat.divisors 36 : Finset ℕ) := by
  ext K
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := exists_nat K
    have h := Int.zmultiples_le_zmultiples_iff.mp h
    exact ⟨d, by simpa using Int.natCast_dvd_natCast.mp h, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    have hd : d ∣ 36 := by simpa using hd
    exact Int.zmultiples_le_zmultiples_iff.mpr (Int.natCast_dvd_natCast.mpr hd)

/-- Between the multiples of `32` and those of `2` lie the multiples of `2, 4, 8, 16, 32`. -/
theorem between : {K : AddSubgroup ℤ | zmultiples 32 ≤ K ∧ K ≤ zmultiples 2} =
    (fun d : ℕ => zmultiples (d : ℤ)) '' (({2, 4, 8, 16, 32} : Finset ℕ) : Set ℕ) := by
  have list : ∀ d : ℕ, d ∣ 32 ∧ 2 ∣ d ↔ d ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
    intro d
    constructor
    · rintro ⟨a, b⟩
      have := Nat.le_of_dvd (by norm_num) a
      interval_cases d <;> revert a b <;> decide
    · intro h
      fin_cases h <;> decide
  ext K
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨d, rfl⟩ := exists_nat K
    have h := Int.zmultiples_le_zmultiples_iff.mp h
    have h' := Int.zmultiples_le_zmultiples_iff.mp h'
    exact ⟨d, (list d).mp ⟨Int.natCast_dvd_natCast.mp h, Int.natCast_dvd_natCast.mp h'⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨a, b⟩ := (list d).mpr hd
    exact ⟨Int.zmultiples_le_zmultiples_iff.mpr (Int.natCast_dvd_natCast.mpr a),
      Int.zmultiples_le_zmultiples_iff.mpr (Int.natCast_dvd_natCast.mpr b)⟩

/-- The reduction of the integers modulo 60. -/
def red : ℤ →+ ZMod 60 := Int.castAddHom (ZMod 60)

theorem red_surjective : Function.Surjective red := ZMod.intCast_surjective

/-- For a divisor `d` of 60, the integers whose residue lies in the subgroup generated by `d` are the
multiples of `d`. -/
theorem comap_red {d : ℕ} (h : d ∣ 60) :
    (zmultiples (d : ZMod 60)).comap red = zmultiples (d : ℤ) := by
  have e : zmultiples (d : ZMod 60) = (zmultiples (d : ℤ)).map red := by
    rw [AddMonoidHom.map_zmultiples]; simp [red]
  rw [e]
  refine AddSubgroup.comap_map_eq_self fun x hx => ?_
  have hx : ((x : ℤ) : ZMod 60) = 0 := hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  exact Int.mem_zmultiples_iff.mpr ((Int.natCast_dvd_natCast.mpr h).trans hx)

/-- The four generators give different subgroups of the residues modulo 60. -/
theorem four_injective : Set.InjOn (fun d : ℕ => zmultiples (d : ZMod 60))
    (({1, 2, 5, 10} : Finset ℕ) : Set ℕ) := by
  have div : ∀ d ∈ ({1, 2, 5, 10} : Finset ℕ), d ∣ 60 := by decide
  intro a ha b hb h
  apply nat_injective
  change zmultiples (a : ℤ) = zmultiples (b : ℤ)
  rw [← comap_red (div a ha), ← comap_red (div b hb)]
  exact congrArg (AddSubgroup.comap red) h

/-- The subgroups of the residues modulo 60 that contain `10` are generated by `1, 2, 5, 10`. -/
theorem above_10 : {K : AddSubgroup (ZMod 60) | zmultiples 10 ≤ K} =
    (fun d : ℕ => zmultiples (d : ZMod 60)) '' (({1, 2, 5, 10} : Finset ℕ) : Set ℕ) := by
  have list : ∀ d : ℕ, d ∣ 10 ↔ d ∈ ({1, 2, 5, 10} : Finset ℕ) := by
    intro d
    constructor
    · intro a
      have := Nat.le_of_dvd (by norm_num) a
      interval_cases d <;> revert a <;> decide
    · intro h
      fin_cases h <;> decide
  ext K
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_nat (K.comap red)
    have m : (10 : ℤ) ∈ K.comap red := h (AddSubgroup.mem_zmultiples (10 : ZMod 60))
    rw [hd, Int.mem_zmultiples_iff] at m
    refine ⟨d, (list d).mp (Int.natCast_dvd_natCast.mp m), ?_⟩
    change zmultiples (d : ZMod 60) = K
    rw [← AddSubgroup.map_comap_eq_self_of_surjective red_surjective K, hd,
      AddMonoidHom.map_zmultiples]
    simp [red]
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨c, hc⟩ := (list d).mpr hd
    refine AddSubgroup.zmultiples_le.mpr ⟨c, ?_⟩
    have : ((10 : ℕ) : ZMod 60) = ((d * c : ℕ) : ZMod 60) := by rw [← hc]
    simpa [mul_comm] using this.symm

/-- The permutations of four things. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- `e`, `(1 2)(3 4)`, `(1 3)(2 4)` and `(1 4)(2 3)`, with the four things called `0, 1, 2, 3`. -/
def pairs : Finset S4 := {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}

/-- The subgroup `V` of `S₄` that consists of these four permutations. -/
def V : Subgroup S4 where
  carrier := pairs
  one_mem' := by change _ ∈ pairs; decide
  mul_mem' := by
    intro a b
    change a ∈ pairs → b ∈ pairs → a * b ∈ pairs
    have : ∀ a ∈ pairs, ∀ b ∈ pairs, a * b ∈ pairs := by decide +kernel
    exact fun ha hb => this a ha b hb
  inv_mem' := by
    intro a
    change a ∈ pairs → a⁻¹ ∈ pairs
    have : ∀ a ∈ pairs, a⁻¹ ∈ pairs := by decide +kernel
    exact this a

instance : V.Normal := ⟨by
  change ∀ n ∈ pairs, ∀ g, g * n * g⁻¹ ∈ pairs
  decide +kernel⟩

/-- A permutation of three things, as a permutation of four that leaves the first in its place. -/
def fixFirst : S3 →* S4 where
  toFun p := Equiv.Perm.decomposeFin.symm (0, p)
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- `S₄ ⧸ V` is isomorphic to `S₃`: each coset of `V` contains exactly one permutation that leaves the first
thing in its place. -/
theorem quotient_iso : Nonempty (S3 ≃* S4 ⧸ V) := by
  have inj : Function.Injective ((mk' V).comp fixFirst) := by
    rw [injective_iff_map_eq_one]
    intro a h
    have h : fixFirst a ∈ pairs := (QuotientGroup.eq_one_iff (fixFirst a)).mp h
    have all : ∀ a, fixFirst a ∈ pairs → a = 1 := by decide +kernel
    exact all a h
  have c : Nat.card (S4 ⧸ V) = 6 := by
    have h := V.card_eq_card_quotient_mul_card_subgroup
    have v : Nat.card V = 4 := by
      change (pairs : Set S4).ncard = 4
      rw [Set.ncard_coe_finset]; decide +kernel
    have s : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide +kernel
    rw [s, v] at h
    omega
  refine ⟨MulEquiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩)⟩
  rw [c, Nat.card_eq_fintype_card]
  decide

/-- The listed sets of permutations of three things contain `e`, products and inverses. -/
abbrev Closed (s : Finset S3) : Prop :=
  1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s

/-- A subgroup of `S₃` is a finite set that contains `e`, products and inverses. -/
noncomputable def asFinset : Subgroup S3 ≃ {s : Finset S3 // Closed s} where
  toFun H := ⟨(Set.toFinite (H : Set S3)).toFinset, by
    simpa [Closed] using fun a ha b hb => H.mul_mem ha hb⟩
  invFun s :=
    { carrier := s.1
      one_mem' := s.2.1
      mul_mem' := fun {a b} ha hb => s.2.2.1 a ha b hb
      inv_mem' := fun {a} ha => s.2.2.2 a ha }
  left_inv H := by ext; simp
  right_inv s := by ext; simp

/-- The number of subgroups of `S₃` with `n` elements is the number of such sets. -/
theorem of_size (n : ℕ) : {H : Subgroup S3 | Nat.card H = n}.ncard =
    (Finset.univ.filter fun s : Finset S3 => Closed s ∧ s.card = n).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun H _ => (asFinset H).1) ?_ ?_ ?_
  · intro H h
    have h : Nat.card H = n := h
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (asFinset H).2, ?_⟩)
    rw [← h]
    exact (Set.ncard_eq_toFinset_card _ _).symm
  · intro H K _ _ h
    exact asFinset.injective (Subtype.ext h)
  · intro s h
    obtain ⟨-, c, h⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
    refine ⟨asFinset.symm ⟨s, c⟩, ?_, by simp⟩
    change (s : Set S3).ncard = n
    rw [Set.ncard_coe_finset, h]

/-- `dev.grp.homs.correspondence.subgroups-of-a-quotient/how-many-subgroups`. The quotient groups `ℤ/36ℤ`,
`2ℤ/32ℤ`, `ℤ/60` modulo the subgroup generated by `10`, and `S₄/V` have 9, 5, 4 and 6 subgroups. The
subgroups of `ℤ` that contain `36ℤ` are the `dℤ` with `d` dividing 36, nine different ones; between `32ℤ` and
`2ℤ` lie the multiples of 2, 4, 8, 16 and 32; the subgroups of `ℤ/60` that contain 10 are generated by 1, 2, 5
and 10. `V` is normal in `S₄`, the quotient is isomorphic to `S₃`, and `S₃` has one subgroup of order 1, three of
order 2, one of order 3 and one of order 6. -/
theorem how_many_subgroups :
    (Nat.card (AddSubgroup (ℤ ⧸ zmultiples (36 : ℤ))) = 9 ∧
      Nat.card (AddSubgroup (zmultiples (2 : ℤ) ⧸
        (zmultiples (32 : ℤ)).addSubgroupOf (zmultiples 2))) = 5 ∧
      Nat.card (AddSubgroup (ZMod 60 ⧸ zmultiples (10 : ZMod 60))) = 4 ∧
      Nat.card (Subgroup (S4 ⧸ V)) = 6) ∧
    ({K : AddSubgroup ℤ | zmultiples 36 ≤ K} = {K | ∃ d : ℕ, d ∣ 36 ∧ zmultiples (d : ℤ) = K} ∧
      (Nat.divisors 36).card = 9) ∧
    (zmultiples (32 : ℤ) ≤ zmultiples 2 ∧
      {K : AddSubgroup ℤ | zmultiples 32 ≤ K ∧ K ≤ zmultiples 2} =
        {zmultiples 2, zmultiples 4, zmultiples 8, zmultiples 16, zmultiples 32}) ∧
    {K : AddSubgroup (ZMod 60) | 10 ∈ K} =
      {zmultiples 1, zmultiples 2, zmultiples 5, zmultiples 10} ∧
    ((V : Set S4) = {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} ∧ V.Normal ∧
      Nonempty (S4 ⧸ V ≃* S3)) ∧
    ({H : Subgroup S3 | Nat.card H = 1}.ncard = 1 ∧ {H : Subgroup S3 | Nat.card H = 2}.ncard = 3 ∧
      {H : Subgroup S3 | Nat.card H = 3}.ncard = 1 ∧ {H : Subgroup S3 | Nat.card H = 6}.ncard = 1 ∧
      Nat.card (Subgroup S3) = 6) := by
  have le : zmultiples (32 : ℤ) ≤ zmultiples 2 :=
    Int.zmultiples_le_zmultiples_iff.mpr (by decide)
  have s3 : Nat.card (Subgroup S3) = 6 := by
    rw [Nat.card_congr asFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  obtain ⟨iso⟩ := quotient_iso
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, by decide +kernel⟩, ⟨le, ?_⟩, ?_, ⟨?_, inferInstance, ⟨iso.symm⟩⟩,
    ?_, ?_, ?_, ?_, s3⟩
  · rw [card_add, above_36, Set.ncard_image_of_injective _ nat_injective, Set.ncard_coe_finset]
    decide +kernel
  · rw [card_add]
    have e : {K : AddSubgroup ℤ | zmultiples 32 ≤ K ∧ K ≤ zmultiples 2} =
        (fun K => K.map (zmultiples (2 : ℤ)).subtype) ''
          {K | (zmultiples (32 : ℤ)).addSubgroupOf (zmultiples 2) ≤ K} := by
      ext K
      constructor
      · rintro ⟨a, b⟩
        exact ⟨K.addSubgroupOf (zmultiples 2), AddSubgroup.comap_mono a,
          AddSubgroup.map_addSubgroupOf_eq_of_le b⟩
      · rintro ⟨K, h, rfl⟩
        refine ⟨?_, AddSubgroup.map_subtype_le K⟩
        rw [← AddSubgroup.map_addSubgroupOf_eq_of_le le]
        exact AddSubgroup.map_mono h
    rw [← Set.ncard_image_of_injective _
        (AddSubgroup.map_injective (zmultiples (2 : ℤ)).subtype_injective), ← e, between,
      Set.ncard_image_of_injective _ nat_injective, Set.ncard_coe_finset]
    decide
  · rw [card_add, above_10, four_injective.ncard_image, Set.ncard_coe_finset]
    decide
  · rw [← Nat.card_congr iso.mapSubgroup.toEquiv, s3]
  · rw [above_36]
    ext K
    simp
  · rw [between]
    simp [Set.image_insert_eq]
  · have e : {K : AddSubgroup (ZMod 60) | 10 ∈ K} = {K | zmultiples 10 ≤ K} := by
      ext K
      exact AddSubgroup.zmultiples_le.symm
    rw [e, above_10]
    simp [Set.image_insert_eq]
  · change (pairs : Set S4) = _
    simp [pairs]
  all_goals
    rw [of_size]
    decide +kernel

/-! ### The same image -/

/-- The conjugate `gHg⁻¹`. -/
def conjugate {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- The subgroup of `S₃` with the two elements `e` and `(1 2)`, where the three things are called `0, 1, 2`. -/
def two : Subgroup S3 where
  carrier := {1, Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b
    change (a = _ ∨ a = _) → (b = _ ∨ b = _) → (a * b = _ ∨ a * b = _)
    revert a b; decide
  inv_mem' := by
    intro a
    change (a = _ ∨ a = _) → (a⁻¹ = _ ∨ a⁻¹ = _)
    revert a; decide

/-- What every normal subgroup `N` and every subgroup `H` satisfy. -/
theorem facts {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    (H ⊔ N).map (mk' N) = H.map (mk' N) ∧
    (∀ n ∈ N, (conjugate n H).map (mk' N) = H.map (mk' N)) ∧
    (∀ x, x ∈ H ⊔ N ↔ ∃ h ∈ H, ∃ n ∈ N, h * n = x) ∧
    (∀ h, ∀ n ∈ N, mk' N (h * n) = mk' N h ∧ mk' N n = 1 ∧ mk' N (n * h * n⁻¹) = mk' N h) ∧
    (∀ g, (conjugate g H).map (mk' N) = conjugate (mk' N g) (H.map (mk' N))) ∧
    ((H ⊓ N).map (mk' N) = ⊥ ∧ ((H ⊓ N).map (mk' N) = H.map (mk' N) ↔ H ≤ N)) ∧
    ((⊤ : Subgroup G).map (mk' N) = ⊤ ∧
      ((⊤ : Subgroup G).map (mk' N) = (⊥ : Subgroup G).map (mk' N) ↔ N = ⊤)) := by
  have one : ∀ n ∈ N, mk' N n = 1 := fun n hn => (QuotientGroup.eq_one_iff n).mpr hn
  have conj : ∀ g, (conjugate g H).map (mk' N) = conjugate (mk' N g) (H.map (mk' N)) := by
    intro g
    rw [conjugate, conjugate, Subgroup.map_map, Subgroup.map_map]
    congr 1
  have triv : ∀ K : Subgroup G, K.map (mk' N) = ⊥ ↔ K ≤ N := fun K => by
    rw [Subgroup.map_eq_bot_iff, ker_mk']
  have bot : (H ⊓ N).map (mk' N) = ⊥ := (triv _).mpr inf_le_right
  refine ⟨?_, fun n hn => ?_, fun x => Subgroup.mem_sup_of_normal_right, fun h n hn => ?_, conj,
    ⟨bot, ?_⟩, map_top N, ?_⟩
  · rw [Subgroup.map_sup, (triv N).mpr le_rfl, sup_bot_eq]
  · rw [conj, one n hn, conjugate, map_one]
    exact Subgroup.map_id _
  · rw [map_mul, map_mul, map_mul, map_inv, one n hn]
    simp
  · rw [bot, eq_comm, triv]
  · rw [Subgroup.map_bot, triv, top_le_iff]

/-- `dev.grp.homs.correspondence.subgroups-of-a-quotient/same-image`. For every normal subgroup `N` of a group
`G` and every subgroup `H`, the subgroup `HN` and the conjugates `nHn⁻¹` with `n` in `N` have the same image in
`G/N` as `H`. For `H ∩ N`, for `gHg⁻¹` with an arbitrary `g`, and for `G`, this is not so for all `G`, `N`, `H`.
The products `hn` form a subgroup, and `hn` lies in the coset `hN`; `nhn⁻¹` has the same image as `h`; the
image of `gHg⁻¹` is the conjugate of the image of `H` by `gN`; the image of `H ∩ N` is trivial, and is that of
`H` only if `H` lies in `N`; the image of `G` is `G/N`, and is that of the trivial subgroup only if `N = G`. -/
theorem same_image :
    (∀ (G : Type*) [Group G] (N H : Subgroup G) [N.Normal],
      (H ⊔ N).map (mk' N) = H.map (mk' N) ∧
      (∀ n ∈ N, (conjugate n H).map (mk' N) = H.map (mk' N)) ∧
      (∀ x, x ∈ H ⊔ N ↔ ∃ h ∈ H, ∃ n ∈ N, h * n = x) ∧
      (∀ h, ∀ n ∈ N, mk' N (h * n) = mk' N h ∧ mk' N n = 1 ∧ mk' N (n * h * n⁻¹) = mk' N h) ∧
      (∀ g, (conjugate g H).map (mk' N) = conjugate (mk' N g) (H.map (mk' N))) ∧
      ((H ⊓ N).map (mk' N) = ⊥ ∧ ((H ⊓ N).map (mk' N) = H.map (mk' N) ↔ H ≤ N)) ∧
      ((⊤ : Subgroup G).map (mk' N) = ⊤ ∧
        ((⊤ : Subgroup G).map (mk' N) = (⊥ : Subgroup G).map (mk' N) ↔ N = ⊤))) ∧
    (¬ ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal],
      (H ⊓ N).map (mk' N) = H.map (mk' N)) ∧
    (¬ ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal] (g : G),
      (conjugate g H).map (mk' N) = H.map (mk' N)) ∧
    (¬ ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal],
      (⊤ : Subgroup G).map (mk' N) = H.map (mk' N)) := by
  have ne : (⊥ : Subgroup S3) ≠ ⊤ := bot_ne_top
  refine ⟨fun G _ N H _ => facts N H, fun all => ?_, fun all => ?_, fun all => ?_⟩
  · have h := ((facts (G := S3) ⊥ ⊤).2.2.2.2.2.1.2).mp (all S3 ⊥ ⊤)
    exact ne (top_le_iff.mp h)
  · have h := congrArg (Subgroup.comap (mk' (⊥ : Subgroup S3)))
      (all S3 ⊥ two (Equiv.swap 0 2))
    rw [down_up _ bot_le, down_up _ bot_le] at h
    have m : Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ ∈ two := by
      rw [← h]
      exact ⟨_, Or.inr rfl, rfl⟩
    change _ = (1 : S3) ∨ _ = (Equiv.swap 0 1 : S3) at m
    revert m
    decide
  · exact ne (((facts (G := S3) ⊥ ⊥).2.2.2.2.2.2.2).mp (all S3 ⊥ ⊥))

/-! ### The image of a normal subgroup -/

/-- `dev.grp.homs.correspondence.subgroups-of-a-quotient/image-of-normal`. No. Let `G` consist of `e` and
`(1 2)`, and let `f` send each to itself in `S₃`: then `A = G` is normal in `G`, and its image is not normal in
`S₃`. For every homomorphism `f : G → Q` and every normal subgroup `A` of `G`, `f(A)` is normal in the group of
all values, by `f(g)f(a)f(g)⁻¹ = f(gag⁻¹)`; if `f` reaches all of `Q`, then `f(A)` is normal in `Q`. The preimage
of a normal subgroup is normal for every homomorphism. -/
theorem image_of_normal :
    (¬ ∀ (G Q : Type) [Group G] [Group Q] (f : G →* Q) (A : Subgroup G),
      A.Normal → (A.map f).Normal) ∧
    ((two : Set S3) = {1, Equiv.swap 0 1} ∧ Nat.card two = 2 ∧ (∀ g : two, two.subtype g = g) ∧
      (⊤ : Subgroup two).Normal ∧ ¬ ((⊤ : Subgroup two).map two.subtype).Normal) ∧
    (∀ (G Q : Type*) [Group G] [Group Q] (f : G →* Q),
      (∀ g a, f g * f a * (f g)⁻¹ = f (g * a * g⁻¹)) ∧
      (∀ A : Subgroup G, A.Normal → A.map f ≤ f.range ∧ ((A.map f).subgroupOf f.range).Normal ∧
        (Function.Surjective f → (A.map f).Normal)) ∧
      ∀ B : Subgroup Q, B.Normal → (B.comap f).Normal) := by
  have no : ¬ ((⊤ : Subgroup two).map two.subtype).Normal := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    intro n
    have m : Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = (1 : S3) ∨
        Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = (Equiv.swap 0 1 : S3) :=
      n.conj_mem (Equiv.swap 0 1) (Or.inr rfl) (Equiv.swap 0 2)
    revert m
    decide
  refine ⟨fun all => no (all two S3 two.subtype ⊤ inferInstance),
    ⟨rfl, ?_, fun _ => rfl, inferInstance, no⟩, fun G Q _ _ f => ⟨?_, fun A n =>
      ⟨Subgroup.map_le_range f A, ⟨?_⟩, fun s => n.map f s⟩, fun B n => n.comap f⟩⟩
  · change ({1, Equiv.swap 0 1} : Set S3).ncard = 2
    exact Set.ncard_pair (by decide)
  · intro g a
    rw [map_mul, map_mul, map_inv]
  · rintro ⟨_, a', rfl⟩ ⟨a, ha, e⟩ ⟨_, g, rfl⟩
    refine ⟨g * a * g⁻¹, n.conj_mem a ha g, ?_⟩
    have e : f a = f a' := e
    rw [map_mul, map_mul, map_inv, e]
    rfl

end Arche.Drills.Items.SubgroupsOfAQuotient
