import Mathlib
import Arche.Drills.Claims.AlternatingFour

/-! Certificates for the claims of `library/pages/grp.cosets.index-multiplicative`.

`G ⧸ H` is the set of left cosets of `H`, and `(g : G ⧸ H)` is `gH`. The left cosets of `K` in `H`
are `H ⧸ K.subgroupOf H`. `H.index` is 0 when there are infinitely many cosets, so statements about
infinite indices are given as bijections. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.Tower

/-- The claim `fibre-of-gk-to-gh`: there is a map `f` with `f (gK) = gH`; the `x` with `f x = aH`
are the `ahK`; `hK ↦ ahK` is a bijection `e` onto them, and its inverse sends `gK` to `a⁻¹gK`. -/
theorem fibre_of_gk_to_gh {G : Type*} [Group G] (K H : Subgroup G) (le : K ≤ H) :
    ∃ f : G ⧸ K → G ⧸ H, (∀ g : G, f (g : G ⧸ K) = (g : G ⧸ H)) ∧
      ∀ a : G,
        {x : G ⧸ K | f x = (a : G ⧸ H)} = {x : G ⧸ K | ∃ h ∈ H, x = ((a * h : G) : G ⧸ K)} ∧
        ∃ e : (H ⧸ K.subgroupOf H) ≃ {x : G ⧸ K // f x = (a : G ⧸ H)},
          (∀ h : H, (e (h : H ⧸ K.subgroupOf H) : G ⧸ K) = ((a * h : G) : G ⧸ K)) ∧
          ∀ (g : G) (hg : f (g : G ⧸ K) = (a : G ⧸ H)), ∃ mem : a⁻¹ * g ∈ H,
            e.symm ⟨(g : G ⧸ K), hg⟩ = ((⟨a⁻¹ * g, mem⟩ : H) : H ⧸ K.subgroupOf H) := by
  let f : G ⧸ K → G ⧸ H := Quotient.map' id fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact le h
  have hf : ∀ g : G, f (g : G ⧸ K) = (g : G ⧸ H) := fun g => rfl
  refine ⟨f, hf, fun a => ⟨?_, ?_⟩⟩
  · ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      constructor
      · intro h
        have h : (g : G ⧸ H) = (a : G ⧸ H) := h
        exact ⟨a⁻¹ * g, QuotientGroup.eq.mp h.symm, by simp⟩
      · rintro ⟨h, hh, e⟩
        change f _ = _
        rw [e, hf]
        exact (QuotientGroup.eq.mpr (by simpa using hh)).symm
  · let u : (H ⧸ K.subgroupOf H) → {x : G ⧸ K // f x = (a : G ⧸ H)} := fun q =>
      ⟨Quotient.map' (fun h : H => a * (h : G)) (fun x y h => by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          simpa [Subgroup.mem_subgroupOf, mul_assoc] using h) q, by
        induction q using QuotientGroup.induction_on with
        | H h => exact (QuotientGroup.eq.mpr (by simp)).symm⟩
    have hu : ∀ h : H, (u (h : H ⧸ K.subgroupOf H) : G ⧸ K) = ((a * h : G) : G ⧸ K) :=
      fun h => rfl
    have inj : Function.Injective u := by
      intro p q
      induction p using QuotientGroup.induction_on with
      | H p =>
        induction q using QuotientGroup.induction_on with
        | H q =>
          intro h
          have h := congrArg Subtype.val h
          rw [hu, hu, QuotientGroup.eq] at h
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          simpa [mul_assoc] using h
    have back : ∀ (g : G) (hg : f (g : G ⧸ K) = (a : G ⧸ H)), ∃ mem : a⁻¹ * g ∈ H,
        u ((⟨a⁻¹ * g, mem⟩ : H) : H ⧸ K.subgroupOf H) = ⟨(g : G ⧸ K), hg⟩ := by
      intro g hg
      refine ⟨QuotientGroup.eq.mp (hf g ▸ hg).symm, Subtype.ext ?_⟩
      rw [hu]; simp
    have sur : Function.Surjective u := by
      rintro ⟨x, hx⟩
      induction x using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨mem, h⟩ := back g hx
        exact ⟨_, h⟩
    refine ⟨Equiv.ofBijective u ⟨inj, sur⟩, hu, fun g hg => ?_⟩
    obtain ⟨mem, h⟩ := back g hg
    exact ⟨mem, (Equiv.symm_apply_eq _).mpr h.symm⟩

/-- The claim `chosen-names`. `A` has exactly one element in each `gH`, and `B` is a subset of `H`
with exactly one element in each `xK`, `x ∈ H`. Nothing is finite. -/
theorem chosen_names {G : Type*} [Group G] (K H : Subgroup G) (le : K ≤ H) (A B : Set G)
    (hA : ∀ g : G, ∃! a, a ∈ A ∧ a ∈ g • (H : Set G))
    (sub : B ⊆ H) (hB : ∀ x ∈ H, ∃! h, h ∈ B ∧ h ∈ x • (K : Set G)) :
    Function.Bijective fun p : A × B => (((p.1 : G) * (p.2 : G) : G) : G ⧸ K) := by
  have mem : ∀ (L : Subgroup G) (g x : G), x ∈ g • (L : Set G) ↔ g⁻¹ * x ∈ L := by
    intro L g x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [mem] at hA hB
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨h, hh⟩⟩ ⟨⟨b, hb⟩, ⟨h₁, hh₁⟩⟩ e
    have e : (a * h)⁻¹ * (b * h₁) ∈ K := QuotientGroup.eq.mp e
    have ab : a⁻¹ * b ∈ H := by
      have := H.mul_mem (H.mul_mem (sub hh) (le e)) (H.inv_mem (sub hh₁))
      simpa [mul_assoc] using this
    obtain rfl : a = b := (hA a).unique ⟨ha, by simp⟩ ⟨hb, ab⟩
    have hk : h⁻¹ * h₁ ∈ K := by simpa [mul_assoc] using e
    obtain rfl : h = h₁ := (hB h (sub hh)).unique ⟨hh, by simp⟩ ⟨hh₁, hk⟩
    rfl
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ⟨ha, h1⟩, -⟩ := hA g
      have h1' : a⁻¹ * g ∈ H := by simpa using H.inv_mem h1
      obtain ⟨h, ⟨hh, h2⟩, -⟩ := hB _ h1'
      refine ⟨(⟨a, ha⟩, ⟨h, hh⟩), QuotientGroup.eq.mpr ?_⟩
      simpa [mul_assoc] using K.inv_mem h2

/-- The claim `two-steps-to-six`. -/
theorem two_steps_to_six :
    (AddSubgroup.zmultiples (6 : ℤ)).index = 6 ∧ (AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧
    AddSubgroup.zmultiples (6 : ℤ) ≤ AddSubgroup.zmultiples 2 ∧
    (AddSubgroup.zmultiples (6 : ℤ)).relIndex (AddSubgroup.zmultiples 2) = 3 ∧
    (∀ n : ℤ, Even n ↔ n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4) ∧
    (∀ n : ℤ, Odd n ↔ n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5) := by
  have six : (AddSubgroup.zmultiples (6 : ℤ)).index = 6 := by simp [Int.index_zmultiples]
  have two : (AddSubgroup.zmultiples (2 : ℤ)).index = 2 := by simp [Int.index_zmultiples]
  have le : AddSubgroup.zmultiples (6 : ℤ) ≤ AddSubgroup.zmultiples 2 := by
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]; decide
  refine ⟨six, two, le, ?_, fun n => ?_, fun n => ?_⟩
  · have := AddSubgroup.relIndex_mul_index le
    rw [six, two] at this; omega
  · rw [Int.even_iff]; omega
  · rw [Int.odd_iff]; omega

/-- The claim `nothing-between`; `AlternatingFour.c` is `(1 2 3)`. `G` may be infinite. -/
theorem nothing_between :
    (∀ (G : Type*) [Group G] (K H : Subgroup G), K.index.Prime → K ≤ H → H = K ∨ H = ⊤) ∧
    (Subgroup.zpowers AlternatingFour.c).index = 4 ∧ ¬ Nat.Prime 4 ∧
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)),
      Subgroup.zpowers AlternatingFour.c < H ∧ H < ⊤ := by
  refine ⟨fun G _ K H p le => ?_, AlternatingFour.nothing_between_c3.1, by norm_num,
    AlternatingFour.nothing_between_c3.2⟩
  have tower := Subgroup.relIndex_mul_index le
  rcases (Nat.dvd_prime p).mp (Dvd.intro_left _ tower) with h | h
  · exact Or.inr (Subgroup.index_eq_one.mp h)
  · left
    rw [h] at tower
    have : K.relIndex H = 1 := Nat.eq_of_mul_eq_mul_right p.pos (by rw [tower, one_mul])
    exact le_antisymm (Subgroup.relIndex_eq_one.mp this) le

/-- The claim `intersection-tower`. The bijection is the equation for infinite indices; the numbers
follow. For `H = K` the index is `[G:H]`, and it is not `[G:H][G:H]` when it is finite and larger
than 1. -/
theorem intersection_tower {G : Type*} [Group G] :
    (∀ H K : Subgroup G,
      Nonempty (G ⧸ (H ⊓ K) ≃ (G ⧸ H) × (H ⧸ (H ⊓ K).subgroupOf H)) ∧
      (H ⊓ K).index = H.index * (H ⊓ K).relIndex H) ∧
    (∀ H : Subgroup G, H ⊓ H = H ∧
      (Finite (G ⧸ H) → 1 < H.index → (H ⊓ H).index ≠ H.index * H.index)) := by
  refine ⟨fun H K => ⟨⟨Subgroup.quotientEquivProdOfLE inf_le_left⟩, ?_⟩, fun H => ⟨inf_idem _, ?_⟩⟩
  · rw [mul_comm, Subgroup.relIndex_mul_index inf_le_left]
  · intro _ h
    rw [inf_idem]
    have : H.index * 1 < H.index * H.index := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega

/-- The claim `vector-counting`. The first equation needs no finite field. -/
theorem vector_counting {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U W : Submodule F V) (le : U ≤ W) :
    Module.finrank F (V ⧸ U) =
      Module.finrank F (V ⧸ W) + Module.finrank F (W ⧸ U.comap W.subtype) ∧
    ∀ q : ℕ, Finite F → Nat.card F = q →
      U.toAddSubgroup.index = q ^ Module.finrank F (V ⧸ U) := by
  constructor
  · have a := U.finrank_quotient_add_finrank
    have b := W.finrank_quotient_add_finrank
    have c := (U.comap W.subtype).finrank_quotient_add_finrank
    have d := (Submodule.comapSubtypeEquivOfLe le).finrank_eq
    omega
  · rintro q _ rfl
    have := Module.natCard_eq_pow_finrank (K := F) (V := V ⧸ U)
    exact this


end Arche.Drills.Claims.Tower
