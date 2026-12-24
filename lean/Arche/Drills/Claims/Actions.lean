import Arche.Developments.LagrangeEqualCosets.Shared
import Arche.Developments.LagrangeEqualCosets.Check02
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Order.Setoid.Partition
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Drills.Claims.Actions

open Pointwise Arche.Developments.LagrangeEqualCosets.Shared

/-!
Certificates for claims of `docs/proposals/mastery/claims.yaml` about two cuts and about orbits:
`free-action`, `carried-onto-itself`, `two-cuts` and `double-cosets-partition`.
-/

/-- The claim `free-action`. The set is cut into orbits, and `g ↦ g · x` is a bijection from `G` to
the orbit of `x`. -/
theorem free_action (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    (free : ∀ (g : G) (x : X), g • x = x → g = 1) : Nat.card G ∣ Nat.card X := by
  have orbit (x : X) : Nat.card (MulAction.orbit G x) = Nat.card G := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun g : G => (⟨g • x, g, rfl⟩ : MulAction.orbit G x)) ⟨fun g h e => ?_, ?_⟩)).symm
    · have e : g • x = h • x := congrArg Subtype.val e
      have := free (h⁻¹ * g) x (by rw [mul_smul, e, inv_smul_smul])
      exact (inv_mul_eq_one.1 this).symm
    · rintro ⟨_, g, rfl⟩
      exact ⟨g, rfl⟩
  classical
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel G X))
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma,
    Finset.sum_congr rfl (fun ω _ => orbit _), Finset.sum_const, smul_eq_mul]
  exact Dvd.intro_left _ rfl

/-- The claim `carried-onto-itself`. As on the page, some `gⁱs = gʲs` gives a finite order, and then
`S` is a union of right cosets `Cs` of the powers `C` of `g`, that is, of orbits of `C`. -/
theorem carried_onto_itself (G : Type*) [Group G] (S : Set G) (fin : S.Finite) (ne : S.Nonempty)
    (g : G) (h : g • S = S) : IsOfFinOrder g ∧ orderOf g ∣ S.ncard := by
  have fix : ∀ c ∈ Subgroup.zpowers g, c • S = S := by
    intro c hc
    have : Subgroup.zpowers g ≤ MulAction.stabilizer G S := by
      rw [Subgroup.zpowers_le]
      exact h
    exact this hc
  have keep (c : Subgroup.zpowers g) (s : S) : (c : G) * s ∈ S := by
    have : (c : G) • (s : G) ∈ (c : G) • S := Set.smul_mem_smul_set s.2
    rwa [fix c c.2] at this
  have : Finite S := fin
  have finC : Finite (Subgroup.zpowers g) := by
    obtain ⟨s, hs⟩ := ne
    refine Finite.of_injective (fun c => (⟨c * s, keep c ⟨s, hs⟩⟩ : S)) fun c d e => ?_
    exact Subtype.ext (mul_right_cancel (congrArg Subtype.val e))
  let _ : MulAction (Subgroup.zpowers g) S :=
    { smul := fun c s => ⟨c * s, keep c s⟩
      one_smul := fun s => Subtype.ext (one_mul _)
      mul_smul := fun c d s => Subtype.ext (mul_assoc _ _ _) }
  refine ⟨finite_zpowers.1 finC, ?_⟩
  rw [← Nat.card_zpowers]
  refine free_action (Subgroup.zpowers g) S fun c s e => Subtype.ext ?_
  have e : (c : G) * s = s := congrArg Subtype.val e
  exact mul_eq_right.1 e

/-- The claim `two-cuts`. In `ℤ` a class modulo 4 that meets a class modulo 6 meets it in a class
modulo 12. -/
theorem two_cuts :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (a b : G),
      a • (H : Set G) ∩ b • (K : Set G) = ∅ ∨
      ∃ x : G, a • (H : Set G) ∩ b • (K : Set G) = x • ((H ⊓ K : Subgroup G) : Set G)) ∧
    AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6 = AddSubgroup.zmultiples 12 ∧
    ∀ a b : ℤ,
      let meet : Set ℤ := (a +ᵥ (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ)) ∩
        (b +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ))
      (meet.Nonempty ↔ (a % 4 % 2 = 0 ∧ b % 6 % 2 = 0) ∨ (a % 4 % 2 = 1 ∧ b % 6 % 2 = 1)) ∧
      ∀ x ∈ meet, meet = x +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) := by
  have mem (n c x : ℤ) : x ∈ c +ᵥ (AddSubgroup.zmultiples n : Set ℤ) ↔ n ∣ -c + x := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    exact mem_multiples n (-c + x)
  refine ⟨fun G _ H K a b => ?_, ?_, fun a b => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rcases Set.eq_empty_or_nonempty (a • (H : Set G) ∩ b • (K : Set G)) with h | ⟨x, hx, hx'⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, ?_⟩
      -- rename both cosets
      rw [(coset_eq_iff H a x).2 hx, (coset_eq_iff K b x).2 hx']
      ext y
      rw [Set.mem_inter_iff, mem_translate, mem_translate, mem_translate]
      rfl
  · ext x
    rw [AddSubgroup.mem_inf, mem_multiples, mem_multiples, mem_multiples]
    omega
  · rintro ⟨x, hx, hx'⟩
    rw [mem] at hx hx'
    omega
  · intro h
    -- `4b - 3a` is `a` modulo 4, and modulo 6 it is `b`, since `3(b - a)` is a multiple of 6
    refine ⟨4 * b - 3 * a, ?_, ?_⟩
    · rw [mem]; omega
    · rw [mem]; omega
  · rintro x ⟨hx, hx'⟩
    rw [mem] at hx hx'
    ext y
    rw [Set.mem_inter_iff, mem, mem, mem]
    omega

/-- The double coset `HgK`. -/
def double {G : Type*} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  {x | ∃ h ∈ H, ∃ k ∈ K, x = h * g * k}

/-- `H × K` acts on `G` by `(h, k) · g = hgk⁻¹`. -/
abbrev act {G : Type*} [Group G] (H K : Subgroup G) : MulAction (H × K) G where
  smul p g := p.1 * g * (p.2 : G)⁻¹
  one_smul g := by
    show ((1 : H) : G) * g * ((1 : K) : G)⁻¹ = g
    simp
  mul_smul p q g := by
    show ((p.1 * q.1 : H) : G) * g * ((p.2 * q.2 : K) : G)⁻¹ =
      p.1 * (q.1 * g * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
    push_cast
    group

/-- The orbit of `g` is `HgK`. -/
theorem orbit_eq {G : Type*} [Group G] (H K : Subgroup G) (g : G) :
    letI := act H K
    MulAction.orbit (H × K) g = double H K g := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.1.2, (p.2 : G)⁻¹, K.inv_mem p.2.2, rfl⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨(⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩), ?_⟩
    show h * g * (k⁻¹)⁻¹ = h * g * k
    rw [inv_inv]

/-- The double cosets of any two subgroups partition the group: they are the orbits of an action. -/
theorem partition {G : Type*} [Group G] (H K : Subgroup G) :
    Setoid.IsPartition (Set.range (double H K)) := by
  let _ := act H K
  have : Set.range (double H K) = (MulAction.orbitRel (H × K) G).classes := by
    ext D
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (orbit_eq H K g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, (orbit_eq H K g).symm⟩
  rw [this]
  exact Setoid.isPartition_classes _

/-- The symmetric group on three letters, with `1, 2, 3` written `0, 1, 2`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
abbrev H₀ : Subgroup S3 := Arche.Developments.LagrangeEqualCosets.Check02.H

/-- The four products `hgk` with `h, k` in `{e, (1 2)}`. -/
def four (g : S3) : Finset S3 :=
  {g, Equiv.swap 0 1 * g, g * Equiv.swap 0 1, Equiv.swap 0 1 * g * Equiv.swap 0 1}

theorem double_eq_four (g : S3) : double H₀ H₀ g = four g := by
  ext x
  simp only [four, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, rfl | rfl, k, rfl | rfl, rfl⟩ <;> simp
  · have o : (1 : S3) ∈ H₀ := Or.inl rfl
    have s : (Equiv.swap 0 1 : S3) ∈ H₀ := Or.inr rfl
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, o, 1, o, by simp⟩
    · exact ⟨_, s, 1, o, by simp⟩
    · exact ⟨1, o, _, s, by simp⟩
    · exact ⟨_, s, _, s, rfl⟩

/-- The claim `double-cosets-partition`. In `S₃` there are two double cosets of `{e, (1 2)}`: this
subgroup itself and the other four elements. -/
theorem double_cosets_partition :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (∃ A : MulAction (H × K) G, (∀ (p : H × K) (g : G), A.smul p g = p.1 * g * (p.2 : G)⁻¹) ∧
        ∀ g : G, letI := A
          MulAction.orbit (H × K) g = double H K g) ∧
      Setoid.IsPartition (Set.range (double H K))) ∧
    Set.range (double H₀ H₀) = {(H₀ : Set S3), (H₀ : Set S3)ᶜ} ∧
    (H₀ : Set S3).ncard = 2 ∧ ((H₀ : Set S3)ᶜ).ncard = 4 := by
  have small : (H₀ : Set S3) = ({1, Equiv.swap 0 1} : Finset S3) := by
    ext x
    simp [Arche.Developments.LagrangeEqualCosets.Check02.mem_H]
  have large : (H₀ : Set S3)ᶜ = (({1, Equiv.swap 0 1} : Finset S3)ᶜ : Finset S3) := by
    rw [small, Finset.coe_compl]
  refine ⟨fun G _ H K => ⟨⟨act H K, fun _ _ => rfl, orbit_eq H K⟩, partition H K⟩, ?_, ?_, ?_⟩
  · rw [large, small]
    have all : ∀ g : S3, four g = {1, Equiv.swap 0 1} ∨ four g = {1, Equiv.swap 0 1}ᶜ := by decide
    ext D
    constructor
    · rintro ⟨g, rfl⟩
      rw [double_eq_four]
      rcases all g with h | h
      · exact Or.inl (congrArg _ h)
      · exact Or.inr (congrArg _ h)
    · rintro (rfl | rfl)
      · exact ⟨1, by rw [double_eq_four, show four 1 = {1, Equiv.swap 0 1} by decide]⟩
      · exact ⟨Equiv.swap 0 2, by
          rw [double_eq_four, show four (Equiv.swap 0 2) = {1, Equiv.swap 0 1}ᶜ by decide]⟩
  · rw [small, Set.ncard_coe_finset]
    decide
  · rw [large, Set.ncard_coe_finset]
    decide

end Arche.Drills.Claims.Actions
