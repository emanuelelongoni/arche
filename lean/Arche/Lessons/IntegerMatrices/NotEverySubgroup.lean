import Arche.Lessons.IntegerMatrices.FreeProduct
import Arche.Lessons.IntegerMatrices.NineLetters
import Arche.Lessons.IntegerMatrices.PrimePowers
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-! A subgroup of finite index in `SL_2(ℤ)` that is not a congruence subgroup
(`grp.congruence.not-every-subgroup`). -/

namespace Arche.Lessons.IntegerMatrices.NotEverySubgroup

open Matrix Function Equiv Equiv.Perm
open scoped MatrixGroups

/-- The alternating group `A_9`. -/
abbrev A9 := alternatingGroup (Fin 9)

lemma card_A9 : Nat.card A9 = 181440 := by
  have h := nat_card_alternatingGroup (α := Fin 9)
  rw [h, Nat.card_fin]; decide

instance simple_A9 : IsSimpleGroup A9 := alternatingGroup.isSimpleGroup (by simp)

/-- A homomorphism whose image contains generators is surjective. -/
lemma onto_of_generators {S G : Type*} [Group S] [Group G] {x y : G} {A : Subgroup G}
    (h : Subgroup.closure {x, y} = A) (hx : x ∈ A) (hy : y ∈ A) (f : S →* A)
    (h1 : (⟨x, hx⟩ : A) ∈ f.range) (h2 : (⟨y, hy⟩ : A) ∈ f.range) : Surjective f := by
  intro a
  have hle : A ≤ f.range.map A.subtype := by
    conv_lhs => rw [← h]
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, h1, rfl⟩
    · exact ⟨_, h2, rfl⟩
  obtain ⟨b, ⟨c, rfl⟩, e⟩ := hle a.2
  exact ⟨c, Subtype.ext e⟩

lemma pow_in {G : Type*} [Group G] {A : Subgroup G} {g : G} (hg : g ∈ A) {n : ℕ}
    (h : g ^ n = 1) : (⟨g, hg⟩ : A) ^ n = 1 := Subtype.ext h

/-- Step 2. There is a surjective homomorphism from `SL_2(ℤ)` to `A_9`. -/
lemma onto_A9 : ∃ f : SL(2, ℤ) →* A9, Surjective f := by
  have hx : NineLetters.x ∈ alternatingGroup (Fin 9) := NineLetters.generate ▸ NineLetters.x_mem
  have hy : NineLetters.y ∈ alternatingGroup (Fin 9) := NineLetters.generate ▸ NineLetters.y_mem
  obtain ⟨f, f1, f2⟩ := FreeProduct.exists_hom (⟨NineLetters.x, hx⟩ : A9) ⟨NineLetters.y, hy⟩
    (pow_in hx NineLetters.x_sq) (pow_in hy NineLetters.y_cube)
  exact ⟨f, onto_of_generators NineLetters.generate hx hy f ⟨_, f1⟩ ⟨_, f2⟩⟩

/-- `(1 2 3)` and `(4 5 6)`. -/
def r : A9 := ⟨PermutationGroups.Jordan.cyc 0 1 2, by change sign _ = 1; decide⟩
def s : A9 := ⟨PermutationGroups.Jordan.cyc 3 4 5, by change sign _ = 1; decide⟩

lemma r_three : r ^ 3 = 1 := Subtype.ext (by decide +kernel)
lemma s_three : s ^ 3 = 1 := Subtype.ext (by decide +kernel)
lemma rs_comm : r * s = s * r := Subtype.ext (by decide +kernel)

/-- `A_9` is not a `p`-group. -/
lemma not_pGroup (p : ℕ) (hp : p.Prime) : ¬ IsPGroup p A9 := by
  intro h
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h
  rw [card_A9] at hn
  have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (hn ▸ (by norm_num : 2 ∣ 181440))
  have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (hn ▸ (by norm_num : 3 ∣ 181440))
  rcases (Nat.dvd_prime hp).mp h2 with h | h
  · omega
  · rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega

/-- A Sylow `3`-subgroup of `A_9` contains conjugates of `(1 2 3)` and `(4 5 6)`, so it is not
cyclic. -/
lemma sylow_not_cyclic (Q : Sylow 3 A9) : ¬ IsCyclic Q := by
  intro hc
  -- `⟨(1 2 3), (4 5 6)⟩` is a `3`-group
  let B : Subgroup A9 := Subgroup.zpowers r ⊔ Subgroup.zpowers s
  have hr : IsPGroup 3 (Subgroup.zpowers r) := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one (by simpa using r_three))
  have hs : IsPGroup 3 (Subgroup.zpowers s) := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one (by simpa using s_three))
  have hB : IsPGroup 3 B := by
    refine hr.to_sup_of_normal_right' hs ?_
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    have hk : ∀ k : ℤ, r * s ^ k * r⁻¹ = s ^ k := fun k => by
      rw [((show Commute r s from rs_comm).zpow_right k).eq, mul_inv_cancel_right]
    intro h
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hk k).symm⟩
    · rintro ⟨k, hh⟩
      refine ⟨k, ?_⟩
      have e : r * s ^ k * r⁻¹ = r * h * r⁻¹ := (hk k).trans hh
      simpa using e
  obtain ⟨P, hP⟩ := hB.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A9 P Q
  have hc' : IsCyclic P := isCyclic_of_surjective (P.equivSMul g).symm (P.equivSMul g).symm.surjective
  have hrP : r ∈ P := hP (Subgroup.mem_sup_left (Subgroup.mem_zpowers r))
  have hsP : s ∈ P := hP (Subgroup.mem_sup_right (Subgroup.mem_zpowers s))
  -- a cyclic group has at most three elements with `a ^ 3 = 1`
  classical
  have := Fintype.ofFinite P
  have hle := IsCyclic.card_pow_eq_one_le (α := P) (n := 3) (by norm_num)
  let T : Finset P := {1, ⟨r, hrP⟩, ⟨s, hsP⟩, ⟨r, hrP⟩ * ⟨s, hsP⟩}
  have hT : T.card = 4 := by
    have h1 : r ≠ 1 := fun h => absurd (congrArg Subtype.val h) (by decide +kernel)
    have h2 : s ≠ 1 := fun h => absurd (congrArg Subtype.val h) (by decide +kernel)
    have h3 : r ≠ s := fun h => absurd (congrArg Subtype.val h) (by decide +kernel)
    have h4 : r * s ≠ 1 := fun h => absurd (congrArg Subtype.val h) (by decide +kernel)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals simp [Subtype.ext_iff (p := fun x => x ∈ P), h1, h2, h3, h1.symm, h2.symm, h4.symm]
  have hsub : T ⊆ Finset.univ.filter fun a : P => a ^ 3 = 1 := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · exact r_three
    · exact s_three
    · change (r * s) ^ 3 = 1
      rw [Commute.mul_pow rs_comm, r_three, s_three, one_mul]
  have := (Finset.card_le_card hsub).trans hle
  omega

section Field
variable (p : ℕ) [Fact p.Prime]

/-- `|SL_2(ℤ/p)| = p (p - 1) (p + 1)`. -/
lemma card_SL : Nat.card SL(2, ZMod p) = p * (p - 1) * (p + 1) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have e1 : (q + 2) ^ 2 - 1 = (q + 1) * (q + 3) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  have e2 : (q + 2) ^ 2 - (q + 2) = (q + 2) * (q + 1) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [e1, e2]
  refine Nat.div_eq_of_eq_mul_left (by omega) ?_
  have : q + 2 - 1 = q + 1 := by omega
  rw [this]; ring

/-- The diagonal matrices of determinant `1`. -/
def diag : (ZMod p)ˣ →* SL(2, ZMod p) where
  toFun a := ⟨!![(a : ZMod p), 0; 0, (a⁻¹ : (ZMod p)ˣ)], by rw [det_fin_two_of, Units.mul_inv]; ring⟩
  map_one' := by
    apply Subtype.ext
    change !![((1 : (ZMod p)ˣ) : ZMod p), 0; 0, ((1 : (ZMod p)ˣ)⁻¹ : (ZMod p)ˣ)] = 1
    rw [inv_one, Units.val_one, one_fin_two]
  map_mul' a b := by
    apply Subtype.ext
    change !![((a * b : (ZMod p)ˣ) : ZMod p), 0; 0, ((a * b)⁻¹ : (ZMod p)ˣ)] =
      !![(a : ZMod p), 0; 0, (a⁻¹ : (ZMod p)ˣ)] * !![(b : ZMod p), 0; 0, (b⁻¹ : (ZMod p)ˣ)]
    rw [mul_fin_two, mul_inv, Units.val_mul, Units.val_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]

lemma diag_injective : Injective (diag p) := fun _ _ h =>
  Units.ext (congrArg (fun M : SL(2, ZMod p) => M 0 0) h)

/-- The field `E` with `p²` elements. -/
abbrev E := GaloisField p 2

/-- The elements `a` of `E` with `a ^ (p + 1) = 1`. -/
noncomputable def normOne : Subgroup (E p)ˣ := (powMonoidHom (p + 1)).ker

lemma card_E : Nat.card (E p) = p ^ 2 := GaloisField.card p 2 (by norm_num)

lemma card_normOne : Nat.card (normOne p) = p + 1 := by
  have hc : Nat.card (E p)ˣ = (p + 1) * (p - 1) := by
    rw [Nat.card_units, card_E]
    simpa using Nat.sq_sub_sq p 1
  have h := IsCyclic.card_powMonoidHom_ker (G := (E p)ˣ) (p + 1)
  rw [normOne, h, hc]
  exact Nat.gcd_eq_right (Dvd.intro _ rfl)

/-- Multiplication by `a` on `E`, written as a matrix. Its determinant is the norm
`a ^ (p + 1) = 1`. -/
noncomputable def mult (b : Module.Basis (Fin 2) (ZMod p) (E p)) : normOne p →* SL(2, ZMod p) where
  toFun a := ⟨Algebra.leftMulMatrix b (a.1 : E p), by
    rw [← Algebra.norm_eq_matrix_det b]
    apply (algebraMap (ZMod p) (E p)).injective
    have hp := (Fact.out : p.Prime).two_le
    rw [FiniteField.algebraMap_norm_eq_pow, card_E, Nat.card_zmod, map_one]
    have : (p ^ 2 - 1) / (p - 1) = p + 1 := by
      have : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
      rw [this]; exact Nat.mul_div_cancel _ (by omega)
    rw [this]
    exact congrArg Units.val a.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a c := by
    apply Subtype.ext
    exact map_mul (Algebra.leftMulMatrix b) (a.1 : E p) (c.1 : E p)

lemma mult_injective (b : Module.Basis (Fin 2) (ZMod p) (E p)) : Injective (mult p b) :=
  fun _ _ h => Subtype.ext (Units.ext (Algebra.leftMulMatrix_injective b (congrArg Subtype.val h)))

/-- If a cyclic group `C` embeds into `G` and `|G| / |C|` is not divisible by `3`, then
`G` has a cyclic Sylow `3`-subgroup. -/
lemma cyclic_sylow {G C : Type*} [Group G] [Finite G] [Group C] [IsCyclic C] (j : C →* G)
    (hj : Injective j) {d : ℕ} (hd : Nat.card G = Nat.card C * d) (h3 : ¬ 3 ∣ d) :
    ∃ Q : Sylow 3 G, IsCyclic Q := by
  have := Finite.of_injective j hj
  obtain ⟨P⟩ : Nonempty (Sylow 3 C) := inferInstance
  have hP : IsPGroup 3 (P.map j) := P.isPGroup.map j
  have hidx : ¬ 3 ∣ (P.map j).index := by
    have hc : Nat.card (P.map j) = Nat.card P :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ j hj).symm.toEquiv
    have h1 := (P.map j).card_mul_index
    have h2 := P.card_mul_index
    rw [hc, hd, ← h2, mul_assoc] at h1
    have h4 := Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    rw [h4]
    exact fun h => ((Nat.Prime.dvd_mul Nat.prime_three).mp h).elim P.not_dvd_index h3
  refine ⟨hP.toSylow hidx, ?_⟩
  change IsCyclic (P.map j)
  exact isCyclic_of_surjective (Subgroup.equivMapOfInjective _ j hj) (MulEquiv.surjective _)

/-- For `p ≠ 3` the Sylow `3`-subgroups of `SL_2(ℤ/p)` are cyclic. -/
lemma sylow_cyclic (h3 : p ≠ 3) : ∃ Q : Sylow 3 SL(2, ZMod p), IsCyclic Q := by
  have hp : p.Prime := Fact.out
  have hp3 : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hp2 := hp.two_le
  by_cases h : 3 ∣ p - 1
  · refine cyclic_sylow (diag p) (diag_injective p) (d := p * (p + 1)) ?_ ?_
    · rw [card_SL, Nat.card_units, Nat.card_zmod]; ring
    · rw [Nat.Prime.dvd_mul Nat.prime_three]; omega
  · have b : Module.Basis (Fin 2) (ZMod p) (E p) :=
      Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (by norm_num))
    refine cyclic_sylow (mult p b) (mult_injective p b) (d := p * (p - 1)) ?_ ?_
    · rw [card_SL, card_normOne]; ring
    · rw [Nat.Prime.dvd_mul Nat.prime_three]; omega

/-- Step 4. There is no surjective homomorphism from `SL_2(ℤ/p)` to `A_9`. -/
lemma no_surjection (h : SL(2, ZMod p) →* A9) : ¬ Surjective h := by
  intro hh
  by_cases h3 : p = 3
  · -- `24` is not divisible by `81`
    subst h3
    have h1 : Nat.card A9 ∣ Nat.card SL(2, ZMod 3) := Subgroup.card_dvd_of_surjective hh
    have h81 : 81 ∣ Nat.card SL(2, ZMod 3) := (by rw [card_A9]; norm_num : 81 ∣ Nat.card A9).trans h1
    rw [card_SL] at h81
    norm_num at h81
  · obtain ⟨Q, hQ⟩ := sylow_cyclic p h3
    refine sylow_not_cyclic (Q.mapSurjective hh) ?_
    change IsCyclic (Q.map h)
    exact isCyclic_of_surjective (h.subgroupMap Q) (h.subgroupMap_surjective Q)

end Field

/-- **`grp.congruence.not-every-subgroup.proof`.** There is a surjective homomorphism
`f : SL_2(ℤ) → A_9`; its kernel has the index `9! / 2` and is not a congruence subgroup. -/
theorem notEverySubgroup : ∃ f : SL(2, ℤ) →* alternatingGroup (Fin 9), Surjective f ∧
    f.ker.index = Nat.factorial 9 / 2 ∧ f.ker.FiniteIndex ∧ ¬ Reduction.IsCongruence f.ker := by
  obtain ⟨f, hf⟩ := onto_A9
  have hi : f.ker.index = Nat.factorial 9 / 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, card_A9]; decide
  refine ⟨f, hf, hi, ⟨by rw [hi]; decide⟩, ?_⟩
  rintro ⟨m, hm, hle⟩
  -- Step 3
  have hs := Reduction.elementary_suffice (Reduction.generated 2 m hm)
  obtain ⟨p, hp, h, hh⟩ := PrimePowers.to_prime (A := A9) not_pGroup (by omega : m ≠ 0)
    ((SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod m))).liftOfSurjective hs ⟨f, hle⟩)
    fun a => by
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨_, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩
  have := Fact.mk hp
  exact no_surjection p h hh

end Arche.Lessons.IntegerMatrices.NotEverySubgroup
