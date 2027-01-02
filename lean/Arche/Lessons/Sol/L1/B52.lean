import Mathlib

/-! Certificates for worked solutions of exercises on cosets and the Dedekind law
(lane 1, batch 52). -/

namespace Arche.Lessons.Sol.L1.B52

open Subgroup Equiv
open scoped Pointwise

/-- x.grp.cosets.conjugation.10.solution -/
theorem conjugation10 :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G),
      Function.Bijective (fun h : H => (⟨g * h * g⁻¹, h, h.2, rfl⟩ :
        (fun x => g * x * g⁻¹) '' (H : Set G)))) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G), Finite H →
      (fun x => g * x * g⁻¹) '' (H : Set G) ⊆ H → (fun x => g * x * g⁻¹) '' (H : Set G) = H) ∧
    (Set.range (fun m : ℤ => 2 * m) = {n : ℤ | Even n} ∧ Function.Injective (fun m : ℤ => 2 * m) ∧
      {n : ℤ | Even n} ⊂ Set.univ) ∧
    (∃ (A : Subgroup (Perm ℚ)) (a t : Perm ℚ),
      (∀ f : Perm ℚ, f ∈ A ↔ ∃ c d : ℚ, c ≠ 0 ∧ ∀ q, f q = c * q + d) ∧ a ∈ A ∧ t ∈ A ∧
      (∀ q, a q = 2 * q) ∧ (∀ q, t q = q + 1) ∧
      (∀ q, (a * t * a⁻¹) q = q + 2) ∧
      (fun x => a * x * a⁻¹) '' (zpowers t : Set (Perm ℚ))
        = {f : Perm ℚ | ∃ n : ℤ, ∀ q, f q = q + 2 * n} ∧
      (fun x => a * x * a⁻¹) '' (zpowers t : Set (Perm ℚ)) ⊂ (zpowers t : Set (Perm ℚ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ H g
    refine ⟨fun x y h => ?_, fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    have := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
  · intro G _ H g hH hsub
    have : Finite (H : Set G) := hH
    exact Set.eq_of_subset_of_ncard_le hsub
      (Set.ncard_image_of_injective (H : Set G) (MulAut.conj g).injective).ge (Set.toFinite _)
  · refine ⟨?_, fun a b h => by simpa using h, Set.ssubset_univ_iff.mpr ?_⟩
    · ext n
      simp only [Set.mem_range, Set.mem_ofPred_eq, even_iff_two_dvd]
      exact ⟨fun ⟨m, h⟩ => ⟨m, h.symm⟩, fun ⟨m, h⟩ => ⟨m, h.symm⟩⟩
    · intro h
      have : (1 : ℤ) ∈ {n : ℤ | Even n} := h ▸ Set.mem_univ _
      exact Int.not_even_one this
  · let A : Subgroup (Perm ℚ) :=
      { carrier := {f | ∃ c d : ℚ, c ≠ 0 ∧ ∀ q, f q = c * q + d}
        one_mem' := ⟨1, 0, one_ne_zero, fun q => by simp⟩
        mul_mem' := by
          rintro f g ⟨c, d, hc, hf⟩ ⟨c', d', hc', hg⟩
          exact ⟨c * c', c * d' + d, mul_ne_zero hc hc', fun q => by
            rw [Perm.mul_apply, hg, hf]; ring⟩
        inv_mem' := by
          rintro f ⟨c, d, hc, hf⟩
          refine ⟨c⁻¹, -(c⁻¹ * d), inv_ne_zero hc, fun q => ?_⟩
          apply f.injective
          rw [Perm.coe_inv, f.apply_symm_apply, hf]
          field_simp
          ring }
    let a : Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
    let t : Perm ℚ := Equiv.addRight 1
    have ha : ∀ q, a q = 2 * q := fun q => rfl
    have ht : ∀ q, t q = q + 1 := fun q => rfl
    have hcon : a * t * a⁻¹ = Equiv.addRight (2 : ℚ) := by
      rw [mul_inv_eq_iff_eq_mul]
      ext q
      simp only [Perm.mul_apply, ha, ht, coe_addRight]
      ring
    have hz : ∀ (n : ℤ) (q : ℚ), (t ^ n) q = q + n := by
      intro n q
      simp [t, zsmul_eq_mul]
    have hz2 : ∀ (n : ℤ) (q : ℚ), (a * t ^ n * a⁻¹) q = q + 2 * n := by
      intro n q
      rw [← conj_zpow, hcon]
      simp [zsmul_eq_mul, mul_comm]
    have himg : (fun x => a * x * a⁻¹) '' (zpowers t : Set (Perm ℚ))
        = {f : Perm ℚ | ∃ n : ℤ, ∀ q, f q = q + 2 * n} := by
      ext f
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hx
        exact ⟨n, hz2 n⟩
      · rintro ⟨n, hn⟩
        refine ⟨t ^ n, zpow_mem (mem_zpowers t) n, ?_⟩
        ext q
        rw [hn q]
        exact hz2 n q
    refine ⟨A, a, t, fun f => Iff.rfl, ⟨2, 0, two_ne_zero, fun q => by simp [ha]⟩,
      ⟨1, 1, one_ne_zero, fun q => by simp [ht]⟩, ha, ht, fun q => by rw [hcon]; rfl, himg, ?_⟩
    rw [himg]
    refine ⟨?_, ?_⟩
    · rintro f ⟨n, hn⟩
      refine mem_zpowers_iff.mpr ⟨2 * n, ?_⟩
      ext q
      rw [hz, hn]
      push_cast
      ring
    · intro h
      obtain ⟨n, hn⟩ := h (mem_zpowers t)
      have h0 := hn 0
      rw [ht] at h0
      have : (1 : ℤ) = 2 * n := by
        have : (1 : ℚ) = 2 * n := by simpa using h0
        exact_mod_cast this
      omega

/-- The subgroup `{e, x}` for an involution `x`. -/
def pair {G : Type*} [Group G] (x : G) (hx : x * x = 1) : Subgroup G where
  carrier := {g | g = 1 ∨ g = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hx]
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right hx)

lemma mem_pair {G : Type*} [Group G] (x : G) (hx : x * x = 1) (g : G) :
    g ∈ pair x hx ↔ g = 1 ∨ g = x := Iff.rfl

instance {G : Type*} [Group G] [DecidableEq G] (x : G) (hx : x * x = 1) :
    DecidablePred (· ∈ pair x hx) := fun g => inferInstanceAs (Decidable (g = 1 ∨ g = x))

lemma coe_pair {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    (pair x hx : Set G) = {1, x} := by
  ext g; rfl

abbrev S3 := Perm (Fin 3)
/-- The transposition (1 2), with points numbered from 0. -/
abbrev s12 : S3 := swap 0 1
abbrev s13 : S3 := swap 0 2
abbrev s23 : S3 := swap 1 2
/-- The cycle (1 2 3). -/
abbrev c123 : S3 := finRotate 3
/-- The cycle (1 3 2). -/
abbrev c132 : S3 := finRotate 3 * finRotate 3
abbrev H12 : Subgroup S3 := pair s12 (by decide)
abbrev H23 : Subgroup S3 := pair s23 (by decide)

/-- The three left and the three right cosets of `{e, (1 2)}` in `S_3`. -/
def S3Cosets : Prop :=
  (1 : S3) • (H12 : Set S3) = {1, s12} ∧ s13 • (H12 : Set S3) = {s13, c123} ∧
  s23 • (H12 : Set S3) = {s23, c132} ∧
  MulOpposite.op (1 : S3) • (H12 : Set S3) = {1, s12} ∧
  MulOpposite.op s13 • (H12 : Set S3) = {s13, c132} ∧
  MulOpposite.op s23 • (H12 : Set S3) = {s23, c123} ∧
  (∀ g : S3, g • (H12 : Set S3) = {1, s12} ∨ g • (H12 : Set S3) = {s13, c123} ∨
    g • (H12 : Set S3) = {s23, c132}) ∧
  (∀ g : S3, MulOpposite.op g • (H12 : Set S3) = {1, s12} ∨
    MulOpposite.op g • (H12 : Set S3) = {s13, c132} ∨
    MulOpposite.op g • (H12 : Set S3) = {s23, c123})

lemma s3cosets : S3Cosets := by
  have L : ∀ g : S3, g • (H12 : Set S3) = (({g, g * s12} : Finset S3) : Set S3) := by
    intro g
    rw [coe_pair, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one,
      Finset.coe_insert, Finset.coe_singleton]
  have R : ∀ g : S3, MulOpposite.op g • (H12 : Set S3)
      = (({g, s12 * g} : Finset S3) : Set S3) := by
    intro g
    rw [coe_pair, Set.smul_set_insert, Set.smul_set_singleton, Finset.coe_insert,
      Finset.coe_singleton]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
  have c : ∀ a b : S3, ({a, b} : Set S3) = (({a, b} : Finset S3) : Set S3) := by
    intro a b; rw [Finset.coe_insert, Finset.coe_singleton]
  unfold S3Cosets
  simp only [L, R, c, Finset.coe_inj]
  decide

/-- x.grp.cosets.cosets.03.solution -/
theorem cosets03 :
    S3Cosets ∧ (∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G), a • (H : Set G) = b • (H : Set G) →
      MulOpposite.op a⁻¹ • (H : Set G) = MulOpposite.op b⁻¹ • (H : Set G)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a b c : G), a • (H : Set G) = b • (H : Set G) →
      (c * a) • (H : Set G) = (c * b) • (H : Set G)) ∧
    (s13 • (H12 : Set S3) = c123 • (H12 : Set S3) ∧
      s13⁻¹ • (H12 : Set S3) ≠ c123⁻¹ • (H12 : Set S3) ∧
      s13⁻¹ = s13 ∧ c123⁻¹ = c132 ∧
      s13⁻¹ • (H12 : Set S3) = {s13, c123} ∧ c123⁻¹ • (H12 : Set S3) = {c132, s23}) ∧
    ((1 : S3) • (H12 : Set S3) = s12 • (H12 : Set S3) ∧
      (1 * s13) • (H12 : Set S3) ≠ (s12 * s13) • (H12 : Set S3) ∧
      (1 : S3) • (H12 : Set S3) = (H12 : Set S3) ∧
      (1 * s13) • (H12 : Set S3) = {s13, c123} ∧ s12 * s13 = c132 ∧
      (s12 * s13) • (H12 : Set S3) = {c132, s23}) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G),
      (a⁻¹ • (H : Set G) = b⁻¹ • (H : Set G) ↔ a * b⁻¹ ∈ H) ∧
      (∀ c, (a * c)⁻¹ * (b * c) = c⁻¹ * (a⁻¹ * b) * c)) ∧
    ((∃ x y : S3, x * y ≠ y * x) ∧ Nat.card S3 = 6 ∧
      ∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ x y : G, x * y = y * x) := by
  have img : ∀ g : S3, g • (H12 : Set S3) = {g, g * s12} := by
    intro g
    rw [coe_pair, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one]
  have key : ∀ (G : Type) [Group G], True := fun _ _ => trivial
  refine ⟨s3cosets, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ H a b h
    have hab : a⁻¹ * b ∈ H := (leftCoset_eq_iff H).mp h
    rw [rightCoset_eq_iff]
    have : b⁻¹ * a⁻¹⁻¹ = (a⁻¹ * b)⁻¹ := by group
    rw [this]
    exact inv_mem hab
  · intro G _ H a b c h
    rw [mul_smul, mul_smul, h]
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · rw [leftCoset_eq_iff]; decide
    · rw [Ne, leftCoset_eq_iff]; decide
    · rw [img]
      have h1 : s13⁻¹ = s13 := by decide
      have h2 : s13 * s12 = c123 := by decide
      rw [h1, h2]
    · rw [img]
      have h1 : c123⁻¹ = c132 := by decide
      have h2 : c132 * s12 = s23 := by decide
      rw [h1, h2]
  · refine ⟨?_, ?_, one_smul _ _, ?_, by decide, ?_⟩
    · rw [leftCoset_eq_iff]; decide
    · rw [Ne, leftCoset_eq_iff]; decide
    · rw [img]
      have h1 : (1 : S3) * s13 = s13 := by decide
      have h2 : s13 * s12 = c123 := by decide
      rw [h1, h2]
    · rw [img]
      have h1 : s12 * s13 = c132 := by decide
      have h2 : c132 * s12 = s23 := by decide
      rw [h1, h2]
  · intro G _ H a b
    refine ⟨?_, fun c => by group⟩
    rw [leftCoset_eq_iff, inv_inv]
  · refine ⟨⟨s12, s13, by decide⟩, by simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl, ?_⟩
    intro G _ _ h x y
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hc : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 := by omega
    rcases hc with h1 | h1 | h1 | h1 | h1
    · have := (Nat.card_eq_one_iff_unique.mp h1).1
      exact congrArg₂ (· * ·) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := isCyclic_of_prime_card h1
      exact (IsCyclic.commGroup (α := G)).mul_comm x y
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := isCyclic_of_prime_card h1
      exact (IsCyclic.commGroup (α := G)).mul_comm x y
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) h1).mul_comm x y
    · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have := isCyclic_of_prime_card h1
      exact (IsCyclic.commGroup (α := G)).mul_comm x y

/-- `T` is a left transversal of `H12`, in a decidable form. -/
def LT (T : Finset S3) : Prop := ∀ g : S3, (T.filter fun t => t⁻¹ * g ∈ H12).card = 1
def RT (T : Finset S3) : Prop := ∀ g : S3, (T.filter fun t => g * t⁻¹ ∈ H12).card = 1
instance : DecidablePred LT := fun T => by unfold LT; infer_instance
instance : DecidablePred RT := fun T => by unfold RT; infer_instance

lemma card_filter_one {α : Type*} [DecidableEq α] (T : Finset α) (p : α → Prop) [DecidablePred p] :
    (T.filter p).card = 1 ↔ ∃! t : (T : Set α), p t := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have : a ∈ T.filter p := by rw [ha]; simp
    rw [Finset.mem_filter] at this
    refine ⟨⟨a, this.1⟩, this.2, fun y hy => Subtype.ext ?_⟩
    have : (y : α) ∈ T.filter p := Finset.mem_filter.mpr ⟨y.2, hy⟩
    rw [ha] at this
    simpa using this
  · rintro ⟨⟨a, haT⟩, hpa, huniq⟩
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨haT, hpa⟩, ?_⟩⟩
    intro b hb
    rw [Finset.mem_filter] at hb
    exact congrArg Subtype.val (huniq ⟨b, hb.1⟩ hb.2)

lemma LT_iff (T : Finset S3) : IsComplement (T : Set S3) (H12 : Set S3) ↔ LT T := by
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  exact forall_congr' fun g => (card_filter_one T (fun t => t⁻¹ * g ∈ H12)).symm

lemma RT_iff (T : Finset S3) : IsComplement (H12 : Set S3) (T : Set S3) ↔ RT T := by
  rw [isComplement_iff_existsUnique_mul_inv_mem]
  exact forall_congr' fun g => (card_filter_one T (fun t => g * t⁻¹ ∈ H12)).symm

lemma card_sets (p : Set S3 → Prop) (q : Finset S3 → Prop) [DecidablePred q]
    (h : ∀ T : Finset S3, p T ↔ q T) :
    Nat.card {T : Set S3 // p T} = (Finset.univ.filter q).card := by
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_congr ?_).symm
  exact Equiv.subtypeEquiv Fintype.finsetEquivSet fun T => by
    simp [h]

/-- x.grp.cosets.cosets.07.solution -/
theorem cosets07 :
    S3Cosets ∧ (IsComplement (({1, s13, c132} : Finset S3) : Set S3) (H12 : Set S3) ∧
      ¬ IsComplement (H12 : Set S3) (({1, s13, c132} : Finset S3) : Set S3)) ∧
    ((alternatingGroup (Fin 3) : Set S3) = {1, c123, c132} ∧
      IsComplement (alternatingGroup (Fin 3) : Set S3) (H12 : Set S3) ∧
      IsComplement (H12 : Set S3) (alternatingGroup (Fin 3) : Set S3)) ∧
    (IsComplement (({s12, c123, c132} : Finset S3) : Set S3) (H12 : Set S3) ∧
      IsComplement (H12 : Set S3) (({s12, c123, c132} : Finset S3) : Set S3) ∧
      (1 : S3) ∉ ({s12, c123, c132} : Finset S3)) ∧
    (Nat.card {T : Set S3 // IsComplement T (H12 : Set S3)} = 8 ∧
      Nat.card {T : Set S3 // IsComplement T (H12 : Set S3) ∧ IsComplement (H12 : Set S3) T}
        = 4) := by
  have hA : (alternatingGroup (Fin 3) : Set S3) = (({1, c123, c132} : Finset S3) : Set S3) := by
    ext g
    rw [SetLike.mem_coe, Finset.mem_coe, Perm.mem_alternatingGroup]
    revert g; decide
  refine ⟨s3cosets, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LT_iff, RT_iff]; decide
  · refine ⟨by rw [hA]; simp, ?_, ?_⟩
    · rw [hA, LT_iff]; decide
    · rw [hA, RT_iff]; decide
  · rw [LT_iff, RT_iff]; decide
  · rw [card_sets _ LT LT_iff]; decide +kernel
  · rw [card_sets _ (fun T => LT T ∧ RT T) (fun T => and_congr (LT_iff T) (RT_iff T))]
    decide +kernel

def circle : Subgroup ℂˣ where
  carrier := {z | ‖(z : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Units.val_mul, norm_mul, ha, hb, mul_one]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

def posReals : Subgroup ℂˣ where
  carrier := {z | ∃ t : ℝ, 0 < t ∧ (z : ℂ) = t}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    exact ⟨s * t, mul_pos hs ht, by simp [ha, hb]⟩
  inv_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s⁻¹, inv_pos.mpr hs, by rw [Units.val_inv_eq_inv_val, ha, Complex.ofReal_inv]⟩

/-- x.grp.cosets.cosets.11.solution -/
theorem cosets11 :
    (∀ z w : ℂˣ, w ∈ z • (circle : Set ℂˣ) ↔ ‖(w : ℂ)‖ = ‖(z : ℂ)‖) ∧
    (∀ z w : ℂˣ, w ∈ z • (posReals : Set ℂˣ) ↔ ∃ t : ℝ, 0 < t ∧ (w : ℂ) = t * z) ∧
    (∀ z : ℂˣ, z • (circle : Set ℂˣ) = MulOpposite.op z • (circle : Set ℂˣ) ∧
      z • (posReals : Set ℂˣ) = MulOpposite.op z • (posReals : Set ℂˣ)) ∧
    (∀ (ρ : ℝ), 0 < ρ → ∀ z : ℂˣ,
      {w : ℂ | ‖w‖ = ρ ∧ ∃ t : ℝ, 0 < t ∧ w = t * z} = {(ρ : ℂ) * z / (‖(z : ℂ)‖ : ℂ)}) ∧
    (∀ a b : ℂˣ, ∃! w : ℂˣ, w ∈ a • (circle : Set ℂˣ) ∧ w ∈ b • (posReals : Set ℂˣ)) ∧
    IsComplement (posReals : Set ℂˣ) (circle : Set ℂˣ) ∧
    IsComplement (circle : Set ℂˣ) (posReals : Set ℂˣ) ∧
    (∀ w : ℂˣ, ∃! p : ℝ × ℂ, 0 < p.1 ∧ ‖p.2‖ = 1 ∧ (w : ℂ) = p.1 * p.2) := by
  have hc : ∀ z w : ℂˣ, w ∈ z • (circle : Set ℂˣ) ↔ ‖(w : ℂ)‖ = ‖(z : ℂ)‖ := by
    intro z w
    rw [mem_leftCoset_iff]
    change ‖((z⁻¹ * w : ℂˣ) : ℂ)‖ = 1 ↔ _
    have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.ne_zero
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, inv_mul_eq_one₀ hz]
    exact eq_comm
  have hp : ∀ z w : ℂˣ, w ∈ z • (posReals : Set ℂˣ) ↔ ∃ t : ℝ, 0 < t ∧ (w : ℂ) = t * z := by
    intro z w
    rw [mem_leftCoset_iff]
    change (∃ t : ℝ, 0 < t ∧ ((z⁻¹ * w : ℂˣ) : ℂ) = t) ↔ _
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_iff_eq_mul₀ z.ne_zero, mul_comm]
  have comm : ∀ (S : Set ℂˣ) (z : ℂˣ), z • S = MulOpposite.op z • S := by
    intro S z
    ext w
    simp only [Set.mem_smul_set, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      mul_comm]
  have hmeet : ∀ (ρ : ℝ), 0 < ρ → ∀ z : ℂˣ,
      {w : ℂ | ‖w‖ = ρ ∧ ∃ t : ℝ, 0 < t ∧ w = t * z} = {(ρ : ℂ) * z / (‖(z : ℂ)‖ : ℂ)} := by
    intro ρ hρ z
    have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    have e : (ρ : ℂ) * z / (‖(z : ℂ)‖ : ℂ) = ((ρ / ‖(z : ℂ)‖ : ℝ) : ℂ) * z := by
      push_cast; ring
    have n : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * z‖ = t * ‖(z : ℂ)‖ := fun t ht => by
      rw [norm_mul, Complex.norm_of_nonneg ht.le]
    ext w
    rw [Set.mem_singleton_iff, e]
    constructor
    · rintro ⟨h1, t, ht, rfl⟩
      rw [n t ht] at h1
      rw [← h1, mul_div_cancel_right₀ _ hz.ne']
    · rintro rfl
      refine ⟨?_, _, div_pos hρ hz, rfl⟩
      rw [n _ (div_pos hρ hz), div_mul_cancel₀ _ hz.ne']
  have huniq : ∀ a b : ℂˣ, ∃! w : ℂˣ, w ∈ a • (circle : Set ℂˣ) ∧
      w ∈ b • (posReals : Set ℂˣ) := by
    intro a b
    have ha : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
    have hb : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr b.ne_zero
    have h0 : (‖(a : ℂ)‖ : ℂ) * b / (‖(b : ℂ)‖ : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by exact_mod_cast ha.ne') b.ne_zero) (by exact_mod_cast hb.ne')
    have hs := hmeet _ ha b
    have hmem : (‖(a : ℂ)‖ : ℂ) * b / (‖(b : ℂ)‖ : ℂ) ∈
        {w : ℂ | ‖w‖ = ‖(a : ℂ)‖ ∧ ∃ t : ℝ, 0 < t ∧ w = t * b} := by
      rw [hs]; rfl
    refine ⟨Units.mk0 _ h0, ⟨(hc _ _).mpr hmem.1, (hp _ _).mpr hmem.2⟩, fun w hw => ?_⟩
    have : (w : ℂ) ∈ {w : ℂ | ‖w‖ = ‖(a : ℂ)‖ ∧ ∃ t : ℝ, 0 < t ∧ w = t * b} :=
      ⟨(hc _ _).mp hw.1, (hp _ _).mp hw.2⟩
    rw [hs] at this
    exact Units.ext this
  have polar : ∀ w : ℂˣ, ∃! p : ℝ × ℂ, 0 < p.1 ∧ ‖p.2‖ = 1 ∧ (w : ℂ) = p.1 * p.2 := by
    intro w
    have hw : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.ne_zero
    have hw' : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    refine ⟨(‖(w : ℂ)‖, w / ‖(w : ℂ)‖), ⟨hw, ?_, ?_⟩, ?_⟩
    · rw [norm_div, Complex.norm_of_nonneg hw.le, div_self hw.ne']
    · exact (mul_div_cancel₀ _ hw').symm
    · rintro ⟨t, u⟩ ⟨ht, hu, h⟩
      have htw : t = ‖(w : ℂ)‖ := by
        rw [h, norm_mul, Complex.norm_of_nonneg ht.le, hu, mul_one]
      refine Prod.ext htw ?_
      change u = w / ‖(w : ℂ)‖
      rw [eq_div_iff hw', ← htw, h, mul_comm]
  have compl : ∀ (A B : Subgroup ℂˣ), (∀ a : ℂˣ, ∃! x : ℂˣ, x ∈ A ∧ x⁻¹ * a ∈ B) →
      IsComplement (A : Set ℂˣ) (B : Set ℂˣ) := by
    intro A B h
    rw [isComplement_iff_existsUnique_inv_mul_mem]
    intro g
    obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := h g
    exact ⟨⟨x, hx⟩, hx', fun y hy => Subtype.ext (hu y ⟨y.2, hy⟩)⟩
  have one_coset : ∀ A : Subgroup ℂˣ, (1 : ℂˣ) • (A : Set ℂˣ) = A := fun A => one_smul _ _
  have mem_swap : ∀ (B : Subgroup ℂˣ) (x g : ℂˣ), x⁻¹ * g ∈ B ↔ x ∈ g • (B : Set ℂˣ) := by
    intro B x g
    rw [mem_leftCoset_iff, SetLike.mem_coe, ← inv_mem_iff, mul_inv_rev, inv_inv]
  refine ⟨hc, hp, fun z => ⟨comm _ _, comm _ _⟩, hmeet, huniq, ?_, ?_, polar⟩
  · refine compl _ _ fun g => ?_
    have := huniq g 1
    rw [one_coset] at this
    simp only [mem_swap]
    simpa only [and_comm, SetLike.mem_coe] using this
  · refine compl _ _ fun g => ?_
    have := huniq 1 g
    rw [one_coset] at this
    simpa only [mem_swap, SetLike.mem_coe] using this

lemma right_coset_unique {G : Type*} [Group G] (H K : Subgroup G) (a b : G)
    (h : MulOpposite.op a • (H : Set G) = MulOpposite.op b • (K : Set G)) : H = K := by
  have key : ∀ (H K : Subgroup G) (a b : G),
      MulOpposite.op a • (H : Set G) ⊆ MulOpposite.op b • (K : Set G) → H ≤ K := by
    intro H K a b h x hx
    have m : ∀ y ∈ H, y * a * b⁻¹ ∈ K := by
      intro y hy
      have : y * a ∈ MulOpposite.op b • (K : Set G) := h ⟨y, hy, rfl⟩
      exact (mem_rightCoset_iff b).mp this
    have h1 := m 1 H.one_mem
    have h2 := m x hx
    have := mul_mem h2 (inv_mem h1)
    have e : x * a * b⁻¹ * (1 * a * b⁻¹)⁻¹ = x := by group
    rwa [e] at this
  exact le_antisymm (key H K a b h.le) (key K H b a h.ge)

/-- x.grp.cosets.cosets.12.solution -/
theorem cosets12 :
    S3Cosets ∧ (∀ (G : Type*) [Group G] (H K : Subgroup G) (a b : G),
      (a • (H : Set G) ⊆ b • (K : Set G) → H ≤ K) ∧
      (a • (H : Set G) = b • (K : Set G) → H = K) ∧
      a • (H : Set G) ∩ a • (K : Set G) = a • ((H : Set G) ∩ (K : Set G)) ∧
      (∃ C : Subgroup G, (C : Set G) = (fun h => a * h * a⁻¹) '' (H : Set G) ∧
        a • (H : Set G) = MulOpposite.op a • (C : Set G))) ∧
    (s13 * s12 * s13 = s23 ∧
      (fun h => s13 * h * s13⁻¹) '' (H12 : Set S3) = (H23 : Set S3) ∧
      s13 • (H12 : Set S3) = {s13, c123} ∧
      s13 • (H12 : Set S3) = MulOpposite.op s13 • (H23 : Set S3) ∧
      H23 ≠ H12 ∧
      (∀ g : S3, s13 • (H12 : Set S3) ≠ MulOpposite.op g • (H12 : Set S3)) ∧
      (∀ (K : Subgroup S3) (g : S3),
        s13 • (H12 : Set S3) = MulOpposite.op g • (K : Set S3) → K = H23)) := by
  have gen : ∀ (G : Type _) [Group G] (H K : Subgroup G) (a b : G),
      a • (H : Set G) ⊆ b • (K : Set G) → H ≤ K := by
    intro G _ H K a b h x hx
    have haK : a ∈ b • (K : Set G) := h ((mem_leftCoset_iff a).mpr (by simp))
    have e : a • (K : Set G) = b • (K : Set G) :=
      (leftCoset_eq_iff K).mpr (by
        have := inv_mem ((mem_leftCoset_iff b).mp haK)
        simpa [mul_inv_rev] using this)
    rw [← e] at h
    exact Set.smul_set_subset_smul_set_iff.mp h hx
  have img : s13 • (H12 : Set S3) = {s13, c123} := by
    rw [coe_pair, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one]
    have : s13 * s12 = c123 := by decide
    rw [this]
  have conj : (fun h => s13 * h * s13⁻¹) '' (H12 : Set S3) = (H23 : Set S3) := by
    rw [coe_pair, coe_pair, Set.image_insert_eq, Set.image_singleton]
    have h1 : s13 * 1 * s13⁻¹ = 1 := by decide
    have h2 : s13 * s12 * s13⁻¹ = s23 := by decide
    rw [h1, h2]
  have side : s13 • (H12 : Set S3) = MulOpposite.op s13 • (H23 : Set S3) := by
    rw [img, coe_pair s23, Set.smul_set_insert, Set.smul_set_singleton]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
    have : s23 * s13 = c123 := by decide
    rw [this]
  have ne : H23 ≠ H12 := by
    intro h
    have : s23 ∈ H12 := h ▸ (Or.inr rfl : s23 ∈ H23)
    revert this; decide
  refine ⟨s3cosets, ?_, by decide, conj, img, side, ne, ?_, ?_⟩
  · intro G _ H K a b
    refine ⟨gen G H K a b, fun h => le_antisymm (gen G H K a b h.le) (gen G K H b a h.ge),
      (Set.smul_set_inter).symm, H.map (MulAut.conj a).toMonoidHom, ?_, ?_⟩
    · rw [coe_map]; rfl
    · ext x
      simp only [coe_map, Set.mem_smul_set, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        smul_eq_mul, Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨_, ⟨h, hh, rfl⟩, by group⟩
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        exact ⟨h, hh, by group⟩
  · intro g h
    rw [side] at h
    exact ne (right_coset_unique _ _ _ _ h)
  · intro K g h
    rw [side] at h
    exact (right_coset_unique _ _ _ _ h).symm

/-- x.grp.cosets.cosets.16.solution -/
theorem cosets16 :
    (∀ (G : Type*) [Group G] (y : G) (n : ℕ), (y⁻¹) ^ n = (y ^ n)⁻¹) ∧
    (∀ (A : Type*) [CommGroup A] (n : ℕ), 1 ≤ n → ∀ c : A,
      ∃ T : Subgroup A, (T : Set A) = {x | x ^ n = 1} ∧
        ({x : A | x ^ n = c} = ∅ ∨ ∃ x₀ : A, x₀ ^ n = c ∧ {x : A | x ^ n = c} = x₀ • (T : Set A))) ∧
    (({x : ZMod 12 | 4 • x = 0} = {0, 3, 6, 9}) ∧ ({x : ZMod 12 | 4 * x = 4} = {1, 4, 7, 10}) ∧
      ({1, 4, 7, 10} : Set (ZMod 12)) = (fun y => 1 + y) '' ({0, 3, 6, 9} : Set (ZMod 12))) ∧
    ({x : S3 | x ^ 2 = 1} = {1, s12, s13, s23} ∧
      (∀ (K : Subgroup S3) (g : S3), {x : S3 | x ^ 2 = 1} ≠ g • (K : Set S3) ∧
        {x : S3 | x ^ 2 = 1} ≠ MulOpposite.op g • (K : Set S3))) ∧
    (s12 ^ 2 = 1 ∧ s13 ^ 2 = 1 ∧ s12 * s13⁻¹ = c132 ∧ c132 ^ 2 = c123 ∧ c123 ≠ 1 ∧
      (s12 * s13⁻¹) ^ 2 ≠ s12 ^ 2 * (s13 ^ 2)⁻¹ ∧
      (∀ x : S3, ((1 : S3)⁻¹ * x) ^ 2 = ((1 : S3) ^ 2)⁻¹ * x ^ 2) ∧
      c132⁻¹ * s12 = c123 * s12 ∧ c123 * s12 = s13 ∧ (c132⁻¹ * s12) ^ 2 = 1 ∧
      (c132 ^ 2)⁻¹ * s12 ^ 2 = c132) := by
  have hX : {x : S3 | x ^ 2 = 1} = {1, s12, s13, s23} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  refine ⟨fun G _ y n => inv_pow y n, ?_, ?_, ⟨hX, ?_⟩, ?_⟩
  · intro A _ n _ c
    refine ⟨(powMonoidHom n : A →* A).ker, ?_, ?_⟩
    · ext x; simp
    · by_cases h : ∃ x₀ : A, x₀ ^ n = c
      · obtain ⟨x₀, h0⟩ := h
        refine Or.inr ⟨x₀, h0, ?_⟩
        ext x
        rw [Set.mem_ofPred_eq, mem_leftCoset_iff, SetLike.mem_coe, MonoidHom.mem_ker,
          powMonoidHom_apply, mul_pow, inv_pow, h0, inv_mul_eq_one]
        exact eq_comm
      · exact Or.inl (Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩)
  · refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x; decide
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x; decide
    · rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      rfl
  · intro K g
    have notsub : ∀ K : Subgroup S3, {x : S3 | x ^ 2 = 1} ≠ (K : Set S3) := by
      intro K h
      have h1 : s12 ∈ K := by
        rw [← SetLike.mem_coe, ← h]; exact (by decide : s12 ^ 2 = 1)
      have h2 : s13 ∈ K := by
        rw [← SetLike.mem_coe, ← h]; exact (by decide : s13 ^ 2 = 1)
      have h3 := mul_mem h1 h2
      rw [← SetLike.mem_coe, ← h] at h3
      exact (by decide : ¬ (s12 * s13) ^ 2 = 1) h3
    have one : (1 : S3) ∈ {x : S3 | x ^ 2 = 1} := one_pow 2
    constructor
    · intro h
      have hg : g⁻¹ ∈ K := by
        have := (mem_leftCoset_iff g).mp (h ▸ one)
        simpa using this
      apply notsub K
      rw [h, leftCoset_mem_leftCoset K (inv_mem_iff.mp hg)]
    · intro h
      have hg : g⁻¹ ∈ K := by
        have := (mem_rightCoset_iff g).mp (h ▸ one)
        simpa using this
      apply notsub K
      rw [h, rightCoset_mem_rightCoset K (inv_mem_iff.mp hg)]
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun x => by simp,
      by decide, by decide, by decide, by decide⟩

lemma blocks {G : Type*} [Group G] (H : Subgroup G) [Finite H] (g : G) :
    let D := DoubleCoset.doubleCoset g (H : Set G) H
    g ∈ D ∧ (∀ g', D = DoubleCoset.doubleCoset g' (H : Set G) H ∨
        Disjoint D (DoubleCoset.doubleCoset g' (H : Set G) H)) ∧
    (∀ x ∈ D, x • (H : Set G) ⊆ D ∧ MulOpposite.op x • (H : Set G) ⊆ D) ∧
    (∀ x ∈ D, ∀ y ∈ D, (x • (H : Set G) ∩ MulOpposite.op y • (H : Set G)).Nonempty) ∧
    {S : Set G | ∃ x ∈ D, S = x • (H : Set G)}.ncard * Nat.card H = D.ncard ∧
    {S : Set G | ∃ x ∈ D, S = x • (H : Set G)}.ncard
      = {S : Set G | ∃ x ∈ D, S = MulOpposite.op x • (H : Set G)}.ncard := by
  intro D
  have eqc : ∀ x ∈ D, DoubleCoset.doubleCoset x (H : Set G) H = D := fun x hx =>
    DoubleCoset.doubleCoset_eq_of_mem hx
  have mem : ∀ x ∈ D, ∀ h ∈ H, ∀ k ∈ H, h * x * k ∈ D := by
    intro x hx h hh k hk
    rw [← eqc x hx]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨h, hh, k, hk, rfl⟩
  have gD : g ∈ D := DoubleCoset.mem_doubleCoset_self H H g
  let L : Set G → Set (Set G) := fun E => {S | ∃ x ∈ E, S = x • (H : Set G)}
  have inv_cls : DoubleCoset.doubleCoset g⁻¹ (H : Set G) H = D⁻¹ := by
    ext x
    rw [Set.mem_inv, DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, by group⟩
    · rintro ⟨h, hh, k, hk, e⟩
      exact ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, by rw [← inv_inv x, e]; group⟩
  have sat : ∀ a : G, (QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' DoubleCoset.doubleCoset a (H : Set G) H)
      = DoubleCoset.doubleCoset a (H : Set G) H := by
    intro a
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro x ⟨y, hy, e⟩
    have hyx : y⁻¹ * x ∈ H := QuotientGroup.eq.mp e
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨h, hh, k * ((h * a * k)⁻¹ * x), mul_mem hk hyx, by group⟩
  have coset : ∀ x : G, (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {(x : G ⧸ H)} = x • (H : Set G) := by
    intro x
    ext z
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_leftCoset_iff, eq_comm, QuotientGroup.eq]
    rfl
  have count : ∀ a : G, (L (DoubleCoset.doubleCoset a (H : Set G) H)).ncard * Nat.card H
      = (DoubleCoset.doubleCoset a (H : Set G) H).ncard := by
    intro a
    let E := DoubleCoset.doubleCoset a (H : Set G) H
    have e1 : L E = (fun q : G ⧸ H => (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {q}) ''
        ((QuotientGroup.mk : G → G ⧸ H) '' E) := by
      rw [Set.image_image]
      ext S
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, coset x⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, coset x⟩
    have inj : Function.Injective
        (fun q : G ⧸ H => (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {q}) := fun p q h =>
      Set.singleton_injective (QuotientGroup.mk_surjective.preimage_injective h)
    have c := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H
      ((QuotientGroup.mk : G → G ⧸ H) '' E))
    rw [sat a, Nat.card_prod] at c
    change (L E).ncard * Nat.card H = E.ncard
    rw [e1, Set.ncard_image_of_injective _ inj, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, c, mul_comm]
  have right : {S : Set G | ∃ x ∈ D, S = MulOpposite.op x • (H : Set G)}
      = (fun S : Set G => S⁻¹) '' L D⁻¹ := by
    have key : ∀ x : G, (x⁻¹ • (H : Set G))⁻¹ = MulOpposite.op x • (H : Set G) := by
      intro x
      ext z
      rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, SetLike.mem_coe,
        SetLike.mem_coe, ← inv_mem_iff (x := z * x⁻¹), mul_inv_rev, inv_inv]
    ext S
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x⁻¹ • (H : Set G), ⟨x⁻¹, Set.inv_mem_inv.mpr hx, rfl⟩, key x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y⁻¹, hy, ?_⟩
      have := key y⁻¹
      rwa [inv_inv] at this
  refine ⟨gD, ?_, ?_, ?_, count g, ?_⟩
  · intro g'
    by_cases h : Disjoint D (DoubleCoset.doubleCoset g' (H : Set G) H)
    · exact Or.inr h
    · obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp h
      exact Or.inl ((eqc x hx).symm.trans (DoubleCoset.doubleCoset_eq_of_mem hx'))
  · intro x hx
    constructor
    · intro z hz
      have h := (mem_leftCoset_iff x).mp hz
      have := mem x hx 1 H.one_mem _ h
      simpa using this
    · intro z hz
      have h := (mem_rightCoset_iff x).mp hz
      have := mem x hx _ h 1 H.one_mem
      simpa using this
  · intro x hx y hy
    rw [← eqc x hx] at hy
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    refine ⟨x * k, (mem_leftCoset_iff x).mpr (by simpa using hk),
      (mem_rightCoset_iff _).mpr ?_⟩
    have : x * k * (h * x * k)⁻¹ = h⁻¹ := by group
    rw [this]; exact inv_mem hh
  · have c1 := count g
    have c2 := count g⁻¹
    rw [inv_cls, Set.ncard_inv] at c2
    rw [right, Set.ncard_image_of_injective _ inv_injective]
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) (c1.trans c2.symm)

lemma common_transversal {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    ∃ T : Set G, IsComplement T (H : Set G) ∧ IsComplement (H : Set G) T := by
  classical
  let cls : G → Set G := fun g => DoubleCoset.doubleCoset g (H : Set G) H
  have self : ∀ g, g ∈ cls g := fun g => DoubleCoset.mem_doubleCoset_self H H g
  have eqc : ∀ g x, x ∈ cls g → cls x = cls g := fun g x hx =>
    DoubleCoset.doubleCoset_eq_of_mem hx
  have inv_cls : ∀ g x, x ∈ cls g → x⁻¹ ∈ cls g⁻¹ := by
    intro g x hx
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    exact DoubleCoset.mem_doubleCoset.mpr ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, by group⟩
  have inv_eq : ∀ g, (cls g)⁻¹ = cls g⁻¹ := by
    intro g
    ext x
    rw [Set.mem_inv]
    constructor
    · intro hx; simpa using inv_cls g x⁻¹ hx
    · intro hx; simpa using inv_cls g⁻¹ x hx
  have sat : ∀ g (x : G), (x : G ⧸ H) ∈ ((QuotientGroup.mk : G → G ⧸ H) '' cls g) → x ∈ cls g := by
    rintro g x ⟨y, hy, e⟩
    have hyx : y⁻¹ * x ∈ H := QuotientGroup.eq.mp e
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨h, hh, k * ((h * g * k)⁻¹ * x), mul_mem hk hyx, by group⟩
  have pre : ∀ g, (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' cls g) = cls g := by
    intro g
    exact Set.Subset.antisymm (fun x hx => sat g x hx) (Set.subset_preimage_image _ _)
  have fin : ∀ g, (cls g).Finite := by
    intro g
    have hH : (H : Set G).Finite := Set.toFinite _
    exact ((hH.mul (Set.finite_singleton g)).mul hH)
  have cnt : ∀ g, Nat.card ((QuotientGroup.mk : G → G ⧸ H) '' cls g : Set (G ⧸ H)) * Nat.card H
      = Nat.card (cls g) := by
    intro g
    have e := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H
      ((QuotientGroup.mk : G → G ⧸ H) '' cls g))
    rw [pre, Nat.card_prod] at e
    rw [e, mul_comm]
  have eq_card : ∀ g, Nat.card ((QuotientGroup.mk : G → G ⧸ H) '' cls g : Set (G ⧸ H))
      = Nat.card ((QuotientGroup.mk : G → G ⧸ H) '' cls g⁻¹ : Set (G ⧸ H)) := by
    intro g
    have hpos : 0 < Nat.card H := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [cnt, cnt, ← inv_eq, Set.natCard_inv]
  have equiv : ∀ D : Set G, (∃ g, D = cls g) → Nonempty
      (((QuotientGroup.mk : G → G ⧸ H) '' D : Set (G ⧸ H)) ≃ ((QuotientGroup.mk : G → G ⧸ H) '' D⁻¹ : Set (G ⧸ H))) := by
    rintro D ⟨g, rfl⟩
    rw [inv_eq]
    have f1 : Finite ((QuotientGroup.mk : G → G ⧸ H) '' cls g : Set (G ⧸ H)) := ((fin g).image _).to_subtype
    have f2 : Finite ((QuotientGroup.mk : G → G ⧸ H) '' cls g⁻¹ : Set (G ⧸ H)) := ((fin _).image _).to_subtype
    exact Finite.card_eq.mp (eq_card g)
  -- the pairing, as a function of the block
  let f : ∀ D : Set G, (∃ g, D = cls g) → G ⧸ H → G ⧸ H := fun D hD q =>
    if h : q ∈ ((QuotientGroup.mk : G → G ⧸ H) '' D : Set (G ⧸ H)) then (equiv D hD).some ⟨q, h⟩ else q
  let D : G ⧸ H → Set G := fun q => cls q.out
  have hD : ∀ q, ∃ g, D q = cls g := fun q => ⟨_, rfl⟩
  have qD : ∀ q, q ∈ ((QuotientGroup.mk : G → G ⧸ H) '' D q : Set (G ⧸ H)) := fun q =>
    ⟨q.out, self _, QuotientGroup.out_eq' q⟩
  let p : G ⧸ H → G ⧸ H := fun q => f (D q) (hD q) q
  have pmem : ∀ q, p q ∈ ((QuotientGroup.mk : G → G ⧸ H) '' (D q)⁻¹ : Set (G ⧸ H)) := by
    intro q
    have : p q = ((equiv (D q) (hD q)).some ⟨q, qD q⟩ : G ⧸ H) := dif_pos (qD q)
    rw [this]
    exact Subtype.coe_prop _
  -- every left coset in a block meets every right coset in it
  have meet : ∀ q, ∃ t : G, (t : G ⧸ H) = q ∧ ((t⁻¹ : G) : G ⧸ H) = p q := by
    intro q
    obtain ⟨y, hy, hyp⟩ := pmem q
    rw [Set.mem_inv] at hy
    obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.mem_doubleCoset.mp hy
    refine ⟨q.out * k, ?_, ?_⟩
    · conv_rhs => rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.mpr ?_
      have : (q.out * k)⁻¹ * q.out = k⁻¹ := by group
      rw [this]; exact inv_mem hk
    · rw [← hyp]
      refine QuotientGroup.eq.mpr ?_
      have ey : y = (h * q.out * k)⁻¹ := by rw [← e, inv_inv]
      have : (q.out * k)⁻¹⁻¹ * y = h⁻¹ := by rw [ey]; group
      rw [this]; exact inv_mem hh
  choose t ht1 ht2 using meet
  have tD : ∀ q, cls (t q) = D q := by
    intro q
    apply eqc
    apply sat
    rw [ht1]
    exact qD q
  have pinj : Function.Injective p := by
    intro q q' h
    have blk : D q = D q' := by
      have a : (t q)⁻¹ ∈ cls (t q')⁻¹ := by
        have : t q' * 1 = t q' := mul_one _
        have hm : (t q')⁻¹ ∈ cls (t q')⁻¹ := self _
        have e : (((t q')⁻¹ : G) : G ⧸ H) = (((t q)⁻¹ : G) : G ⧸ H) := by rw [ht2, ht2, h]
        exact sat _ _ ⟨_, hm, e⟩
      have b := eqc _ _ a
      rw [← inv_eq, ← inv_eq, inv_inj] at b
      rw [← tD q, ← tD q', b]
    have key : ∀ (E E' : Set G) (hE : ∃ g, E = cls g) (hE' : ∃ g, E' = cls g), E = E' →
        q ∈ ((QuotientGroup.mk : G → G ⧸ H) '' E : Set (G ⧸ H)) → q' ∈ ((QuotientGroup.mk : G → G ⧸ H) '' E' : Set (G ⧸ H)) →
        f E hE q = f E' hE' q' → q = q' := by
      intro E E' hE hE' hEE hq hq' hf
      subst hEE
      simp only [f, dif_pos hq, dif_pos hq'] at hf
      have := (equiv E hE).some.injective (Subtype.ext hf)
      exact congrArg Subtype.val this
    exact key _ _ (hD q) (hD q') blk (qD q) (qD q') h
  have psurj : Function.Surjective p := by
    intro r
    let g : G := r.out⁻¹
    have hE : ∃ g', cls g = cls g' := ⟨g, rfl⟩
    have hr : r ∈ ((QuotientGroup.mk : G → G ⧸ H) '' (cls g)⁻¹ : Set (G ⧸ H)) := by
      refine ⟨r.out, ?_, QuotientGroup.out_eq' r⟩
      rw [Set.mem_inv]
      exact self _
    let x := (equiv (cls g) hE).some.symm ⟨r, hr⟩
    refine ⟨x.1, ?_⟩
    have blk : D x.1 = cls g := by
      apply eqc
      apply sat
      rw [QuotientGroup.out_eq']
      exact x.2
    have key : ∀ (E : Set G) (hE' : ∃ g', E = cls g'), E = cls g → f E hE' x.1 = r := by
      intro E hE' h
      subst h
      simp only [f, dif_pos x.2]
      exact congrArg Subtype.val ((equiv (cls g) hE).some.apply_symm_apply ⟨r, hr⟩)
    exact key _ (hD x.1) blk
  have tinj : ∀ q q', t q = t q' → q = q' := fun q q' h => by
    rw [← ht1 q, ← ht1 q', h]
  refine ⟨Set.range t, ?_, ?_⟩
  · rw [isComplement_iff_existsUnique_inv_mul_mem]
    intro g
    refine ⟨⟨t g, ⟨_, rfl⟩⟩, QuotientGroup.eq.mp (ht1 (g : G ⧸ H)), ?_⟩
    rintro ⟨_, q, rfl⟩ h
    have : q = (g : G ⧸ H) := by
      rw [← ht1 q]; exact QuotientGroup.eq.mpr h
    subst this
    rfl
  · rw [isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    obtain ⟨q, hq⟩ := psurj ((g⁻¹ : G) : G ⧸ H)
    have mem : ∀ s : G, g * s⁻¹ ∈ H ↔ ((s⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H) := by
      intro s
      rw [QuotientGroup.eq, inv_inv, ← inv_mem_iff, mul_inv_rev, inv_inv]
    refine ⟨⟨t q, ⟨_, rfl⟩⟩, (mem _).mpr (by rw [ht2, hq]), ?_⟩
    rintro ⟨_, q', rfl⟩ h
    have h' := (mem _).mp h
    rw [ht2, ← hq] at h'
    have := pinj h'
    subst this
    rfl

/-- x.grp.cosets.cosets.19.solution -/
theorem cosets19 :
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      ∃ T : Set G, IsComplement T (H : Set G) ∧ IsComplement (H : Set G) T) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [Finite H],
      ∃ T : Set G, IsComplement T (H : Set G) ∧ IsComplement (H : Set G) T) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [Finite H] (g : G),
      Nat.card (DoubleCoset.doubleCoset g (H : Set G) H) ≤ Nat.card H ^ 2) ∧
    (IsComplement (({1, s13, s23} : Finset S3) : Set S3) (H12 : Set S3) ∧
      IsComplement (H12 : Set S3) (({1, s13, s23} : Finset S3) : Set S3)) ∧
    Nat.card {T : Set S3 // IsComplement T (H12 : Set S3) ∧ IsComplement (H12 : Set S3) T} = 4 ∧
    (DoubleCoset.doubleCoset (1 : S3) (H12 : Set S3) H12 = H12 ∧
      ∀ g : S3, g ∉ H12 → DoubleCoset.doubleCoset g (H12 : Set S3) H12 = (H12 : Set S3)ᶜ) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [Finite H] (g : G),
      let D := DoubleCoset.doubleCoset g (H : Set G) H;
      g ∈ D ∧ (∀ g', D = DoubleCoset.doubleCoset g' (H : Set G) H ∨
          Disjoint D (DoubleCoset.doubleCoset g' (H : Set G) H)) ∧
      (∀ x ∈ D, x • (H : Set G) ⊆ D ∧ MulOpposite.op x • (H : Set G) ⊆ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, (x • (H : Set G) ∩ MulOpposite.op y • (H : Set G)).Nonempty) ∧
      {S : Set G | ∃ x ∈ D, S = x • (H : Set G)}.ncard * Nat.card H = D.ncard ∧
      {S : Set G | ∃ x ∈ D, S = x • (H : Set G)}.ncard
        = {S : Set G | ∃ x ∈ D, S = MulOpposite.op x • (H : Set G)}.ncard) := by
  refine ⟨fun G _ _ H => common_transversal H, fun G _ H _ => common_transversal H, ?_, ?_,
    cosets07.2.2.2.2.2, ?_, ?_⟩
  · intro G _ H _ g
    have e : DoubleCoset.doubleCoset g (H : Set G) H
        = Set.range (fun p : H × H => (p.1 : G) * g * p.2) := by
      ext x
      rw [DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, a.2, b, b.2, rfl⟩
    rw [e, sq, ← Nat.card_prod]
    exact Finite.card_range_le _
  · rw [LT_iff, RT_iff]; decide
  · have m : ∀ g x : S3, x ∈ DoubleCoset.doubleCoset g (H12 : Set S3) H12 ↔
        ∃ a ∈ ({1, s12} : Finset S3), ∃ b ∈ ({1, s12} : Finset S3), x = a * g * b := by
      intro g x
      rw [DoubleCoset.mem_doubleCoset]
      simp only [Finset.mem_insert, Finset.mem_singleton, SetLike.mem_coe, mem_pair]
    have h1 : ∀ x : S3, (∃ a ∈ ({1, s12} : Finset S3), ∃ b ∈ ({1, s12} : Finset S3),
        x = a * 1 * b) ↔ (x = 1 ∨ x = s12) := by decide
    have h2 : ∀ g x : S3, ¬ (g = 1 ∨ g = s12) →
        ((∃ a ∈ ({1, s12} : Finset S3), ∃ b ∈ ({1, s12} : Finset S3), x = a * g * b)
          ↔ ¬ (x = 1 ∨ x = s12)) := by decide
    refine ⟨?_, fun g hg => ?_⟩
    · ext x
      rw [m, h1]; rfl
    · ext x
      rw [m, h2 g x hg]; rfl
  · intro G _ H _ g
    exact blocks H g

lemma sup_int (a b d u v : ℤ) (h : d = u * a + v * b) (ha : d ∣ a) (hb : d ∣ b) :
    AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b = AddSubgroup.zmultiples d := by
  apply le_antisymm
  · exact sup_le (AddSubgroup.zmultiples_le.mpr (Int.mem_zmultiples_iff.mpr ha))
      (AddSubgroup.zmultiples_le.mpr (Int.mem_zmultiples_iff.mpr hb))
  · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_sup]
    exact ⟨u * a, Int.mem_zmultiples_iff.mpr (dvd_mul_left _ _), v * b,
      Int.mem_zmultiples_iff.mpr (dvd_mul_left _ _), h.symm⟩

/-- x.grp.cosets.dedekind-law.01.solution -/
theorem dedekind01 :
    let H := AddSubgroup.zmultiples (60 : ℤ);
    let L := AddSubgroup.zmultiples (6 : ℤ);
    let K := AddSubgroup.zmultiples (45 : ℤ);
    let L' := AddSubgroup.zmultiples (9 : ℤ);
    (K ⊓ L = AddSubgroup.zmultiples 90 ∧ H ⊔ (K ⊓ L) = AddSubgroup.zmultiples 30 ∧
      H ⊔ K = AddSubgroup.zmultiples 15 ∧ (H ⊔ K) ⊓ L = AddSubgroup.zmultiples 30 ∧ H ≤ L) ∧
    (K ⊓ L' = AddSubgroup.zmultiples 45 ∧ K ⊓ L' = K ∧
      H ⊔ (K ⊓ L') = AddSubgroup.zmultiples 15 ∧
      H ⊔ K = AddSubgroup.zmultiples 15 ∧ (H ⊔ K) ⊓ L' = AddSubgroup.zmultiples 45 ∧
      H ⊔ (K ⊓ L') ≠ (H ⊔ K) ⊓ L' ∧ ¬ H ≤ L') := by
  intro H L K L'
  have inf : ∀ a b m : ℤ, (∀ x : ℤ, (a ∣ x ∧ b ∣ x) ↔ m ∣ x) →
      AddSubgroup.zmultiples a ⊓ AddSubgroup.zmultiples b = AddSubgroup.zmultiples m := by
    intro a b m h
    ext x
    simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff, h]
  have e1 : K ⊓ L = AddSubgroup.zmultiples 90 := inf _ _ _ fun x => by omega
  have e2 : H ⊔ AddSubgroup.zmultiples (90 : ℤ) = AddSubgroup.zmultiples 30 :=
    sup_int 60 90 30 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have e3 : H ⊔ K = AddSubgroup.zmultiples 15 :=
    sup_int 60 45 15 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have e4 : AddSubgroup.zmultiples (15 : ℤ) ⊓ L = AddSubgroup.zmultiples 30 :=
    inf _ _ _ fun x => by omega
  have e5 : K ⊓ L' = AddSubgroup.zmultiples 45 := inf _ _ _ fun x => by omega
  have e6 : H ⊔ AddSubgroup.zmultiples (45 : ℤ) = AddSubgroup.zmultiples 15 := e3
  have e7 : AddSubgroup.zmultiples (15 : ℤ) ⊓ L' = AddSubgroup.zmultiples 45 :=
    inf _ _ _ fun x => by omega
  refine ⟨⟨e1, by rw [e1, e2], e3, by rw [e3, e4], ?_⟩, e5, e5, by rw [e5, e6], e3,
    by rw [e3, e7], ?_, ?_⟩
  · exact AddSubgroup.zmultiples_le.mpr (Int.mem_zmultiples_iff.mpr (by norm_num))
  · rw [e5, e6, e7]
    intro h
    have : (15 : ℤ) ∈ AddSubgroup.zmultiples (45 : ℤ) := h ▸ AddSubgroup.mem_zmultiples _
    rw [Int.mem_zmultiples_iff] at this
    omega
  · intro h
    have := Int.mem_zmultiples_iff.mp (h (AddSubgroup.mem_zmultiples (60 : ℤ)))
    omega

lemma dedekind_set {G : Type*} [Group G] (L : Subgroup G) (H K : Set G) (hH : H ⊆ L) :
    H * K ∩ L = H * (K ∩ L) := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
    refine ⟨h, hh, k, ⟨hk, ?_⟩, rfl⟩
    have := mul_mem (inv_mem (hH hh)) hx
    simpa using this
  · rintro x ⟨h, hh, k, ⟨hk, hkL⟩, rfl⟩
    exact ⟨⟨h, hh, k, hk, rfl⟩, mul_mem (hH hh) hkL⟩

/-- x.grp.cosets.dedekind-law.04.solution -/
theorem dedekind04 :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L →
      ((K : Set G) ∩ L) * (H : Set G) = (K : Set G) * H ∩ L) ∧
    (let H : Subgroup S3 := H12; let L : Subgroup S3 := pair s13 (by decide);
     let K : Subgroup S3 := ⊥;
     (H : Set S3) * ((K : Set S3) ∩ L) = H ∧ (H : Set S3) * (K : Set S3) ∩ L = (H : Set S3) ∩ L ∧
       (H : Set S3) * ((K : Set S3) ∩ L) ≠ (H : Set S3) * K ∩ L) ∧
    (∃ H K L : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      (H : Set (Multiplicative (ZMod 2 × ZMod 2))) * ((K : Set _) ∩ (L : Set _)) = (H : Set _) ∧
      (H : Set (Multiplicative (ZMod 2 × ZMod 2))) * (K : Set _) ∩
        ((H : Set _) * (L : Set _)) = Set.univ ∧
      (H : Set (Multiplicative (ZMod 2 × ZMod 2))) ≠ Set.univ) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G),
      (H : Set G) * ((K : Set G) ∩ L) ⊆ (H : Set G) * K ∩ ((H : Set G) * L)) ∧
    (let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0);
     let K : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 1);
     let L : Subgroup (DihedralGroup 4) := ⊤;
     H ≤ L ∧ (H : Set (DihedralGroup 4)) * ((K : Set (DihedralGroup 4)) ∩ (L : Set (DihedralGroup 4))) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) =
         {1, DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.r 1} ∧
       DihedralGroup.r 1 ∈ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       ¬ ∃ M : Subgroup (DihedralGroup 4), (M : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * ((K : Set (DihedralGroup 4)) ∩ (L : Set (DihedralGroup 4)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ H K L hHL
    apply Set.Subset.antisymm
    · rintro x ⟨k, ⟨hk, hkL⟩, h, hh, rfl⟩
      exact ⟨⟨k, hk, h, hh, rfl⟩, mul_mem hkL (hHL hh)⟩
    · rintro x ⟨⟨k, hk, h, hh, rfl⟩, hx⟩
      refine ⟨k, ⟨hk, ?_⟩, h, hh, rfl⟩
      have := mul_mem hx (inv_mem (hHL hh))
      simpa using this
  · intro H L K
    have e1 : (K : Set S3) ∩ L = {1} := by
      rw [coe_bot]
      exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr L.one_mem)
    have e2 : (H : Set S3) * (K : Set S3) = H := by
      rw [coe_bot, Set.singleton_one, mul_one]
    have a : (H : Set S3) * ((K : Set S3) ∩ L) = H := by
      rw [e1, Set.singleton_one, mul_one]
    refine ⟨a, by rw [e2], ?_⟩
    rw [a, e2]
    intro h
    have : s12 ∈ (H : Set S3) := (Or.inr rfl : s12 = 1 ∨ s12 = s12)
    rw [h] at this
    exact (by decide : ¬ (s12 = 1 ∨ s12 = s13)) this.2
  · let x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let y : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    let z : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 1)
    let H := pair x (by decide)
    let K := pair y (by decide)
    let L := pair z (by decide)
    have a : (K : Set (Multiplicative (ZMod 2 × ZMod 2))) ∩ L = {1} := by
      ext g
      change (g = 1 ∨ g = y) ∧ (g = 1 ∨ g = z) ↔ g = 1
      revert g; decide
    have full : ∀ (w : Multiplicative (ZMod 2 × ZMod 2)) (hw : w * w = 1),
        (∀ g : Multiplicative (ZMod 2 × ZMod 2), g = 1 ∨ g = w ∨ g = x * 1 ∨ g = x * w) →
        (H : Set (Multiplicative (ZMod 2 × ZMod 2))) * (pair w hw : Set (Multiplicative (ZMod 2 × ZMod 2))) = Set.univ := by
      intro w hw h
      refine Set.eq_univ_of_forall fun g => ?_
      rcases h g with rfl | rfl | rfl | rfl
      · exact ⟨1, H.one_mem, 1, (pair _ hw).one_mem, mul_one _⟩
      · exact ⟨1, H.one_mem, _, Or.inr rfl, one_mul _⟩
      · exact ⟨x, Or.inr rfl, 1, (pair w hw).one_mem, rfl⟩
      · exact ⟨x, Or.inr rfl, w, Or.inr rfl, rfl⟩
    refine ⟨H, K, L, ?_, ?_, ?_⟩
    · rw [a, Set.singleton_one, mul_one]
    · rw [full y _ (by decide), full z _ (by decide), Set.inter_self]
    · intro h
      have : y ∈ (H : Set _) := h ▸ Set.mem_univ _
      exact (by decide : ¬ (y = 1 ∨ y = x)) this
  · intro G _ H K L
    rintro x ⟨h, hh, k, ⟨hk, hkL⟩, rfl⟩
    exact ⟨⟨h, hh, k, hk, rfl⟩, ⟨h, hh, k, hkL, rfl⟩⟩
  · intro H K L
    have zp : ∀ i : ZMod 4, (zpowers (DihedralGroup.sr i : DihedralGroup 4) : Set (DihedralGroup 4))
        = {1, DihedralGroup.sr i} := by
      intro i
      have hx : (DihedralGroup.sr i : DihedralGroup 4) * DihedralGroup.sr i = 1 := by
        rw [DihedralGroup.sr_mul_sr, sub_self]; rfl
      have : zpowers (DihedralGroup.sr i) = pair (DihedralGroup.sr i : DihedralGroup 4) hx := by
        apply le_antisymm
        · exact zpowers_le.mpr (Or.inr rfl)
        · rintro g (rfl | rfl)
          · exact one_mem _
          · exact mem_zpowers _
      rw [this, coe_pair]
    have HK : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) =
        {1, DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.r 1} := by
      have h1 : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by
        decide
      change (zpowers (DihedralGroup.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) * (zpowers (DihedralGroup.sr 1 : DihedralGroup 4) : Set (DihedralGroup 4)) = _
      rw [zp, zp]
      ext g
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, h1]
      constructor
      · rintro ((h | h) | (h | h)) <;> subst h <;> simp
      · rintro (h | h | h | h) <;> subst h <;> simp
    have r2 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) := by
      rw [HK]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    have r1 : DihedralGroup.r 1 ∈ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) := by
      rw [HK]; simp
    have hKL : (K : Set (DihedralGroup 4)) ∩ (L : Set (DihedralGroup 4)) = K := by
      rw [coe_top, Set.inter_univ]
    refine ⟨le_top, by rw [hKL], HK, r1, r2, ?_⟩
    rintro ⟨M, hM⟩
    rw [hKL] at hM
    apply r2
    rw [← hM] at r1 ⊢
    exact pow_mem (show _ ∈ M from r1) 2

/-- x.grp.cosets.dedekind-law.08.solution -/
theorem dedekind08 :
    (∀ (G : Type*) [Group G] (L : Subgroup G) (H K : Set G), H ⊆ L →
      H * K ∩ L = H * (K ∩ L)) ∧
    (let L : Set ℤ := {0, 1}; let H : Set ℤ := {1}; let K : Set ℤ := {-1, 0};
     H ⊆ L ∧ H + K = {0, 1} ∧ (H + K) ∩ L = {0, 1} ∧ K ∩ L = {0} ∧ H + (K ∩ L) = {1} ∧
       (H + K) ∩ L ≠ H + (K ∩ L) ∧ (0 : ℤ) = 1 + -1 ∧ (0 : ℤ) ∈ L ∧ (-1 : ℤ) = 0 - 1 ∧
       (-1 : ℤ) ∉ L) := by
  refine ⟨fun G _ L H K h => dedekind_set L H K h, ?_⟩
  intro L H K
  have s : H + K = {0, 1} := by
    change ({1} : Set ℤ) + {-1, 0} = {0, 1}
    rw [Set.singleton_add, Set.image_insert_eq, Set.image_singleton]
    rfl
  have i : K ∩ L = {0} := by
    ext x
    change (x = -1 ∨ x = 0) ∧ (x = 0 ∨ x = 1) ↔ x = 0
    omega
  have t : H + (K ∩ L) = {1} := by
    rw [i]
    change ({1} : Set ℤ) + {0} = {1}
    rw [Set.singleton_add_singleton]
    rfl
  have u : (H + K) ∩ L = {0, 1} := by rw [s]; exact Set.inter_self _
  refine ⟨Set.singleton_subset_iff.mpr (Or.inr rfl), s, u, i, t, ?_, by norm_num, Or.inl rfl,
    by norm_num, ?_⟩
  · rw [u, t]
    intro h
    have : (0 : ℤ) ∈ ({1} : Set ℤ) := h ▸ Or.inl rfl
    exact zero_ne_one this
  · change ¬ ((-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1)
    omega

/-- x.grp.cosets.dedekind-law.10.solution -/
theorem dedekind10.{u} :
    (∀ (G : Type u) [Group G] (N H : Subgroup G),
      (∃ M : Subgroup G, (M : Set G) = (N : Set G) * H) → Finite N → H.index ≠ 0 →
      Nat.Coprime H.index (Nat.card N) → N ≤ H) ∧
    (let H : Subgroup S3 := H12; let N : Subgroup S3 := pair s13 (by decide);
     H = zpowers s12 ∧ N = zpowers s13 ∧ H.index = 3 ∧ Nat.card N = 2 ∧
       Nat.Coprime H.index (Nat.card N) ∧ ¬ N ≤ H ∧
       (N : Set S3) * H = {1, s12, s13, c123} ∧ s13 * s12 = c123 ∧
       ((N : Set S3) * H).ncard = 4 ∧ ¬ (4 ∣ 6) ∧
       ¬ ∃ M : Subgroup S3, (M : Set S3) = (N : Set S3) * H) ∧
    (∀ (G : Type u) [Group G] (N H : Subgroup G) [N.Normal], Finite N → H.index ≠ 0 →
      Nat.Coprime H.index (Nat.card N) → N ≤ H) := by
  have main : ∀ (G : Type u) [Group G] (N H : Subgroup G),
      (∃ M : Subgroup G, (M : Set G) = (N : Set G) * H) → Finite N → H.index ≠ 0 →
      Nat.Coprime H.index (Nat.card N) → N ≤ H := by
    rintro G _ N H ⟨M, hM⟩ _ _ hco
    have mem : ∀ x, x ∈ M ↔ ∃ n ∈ N, ∃ h ∈ H, n * h = x := by
      intro x
      rw [← SetLike.mem_coe, hM]
      rfl
    have hHM : H ≤ M := fun h hh => (mem h).mpr ⟨1, N.one_mem, h, hh, one_mul h⟩
    have hNM : N ≤ M := fun n hn => (mem n).mpr ⟨n, hn, 1, H.one_mem, mul_one n⟩
    have eq : H.relIndex N = H.relIndex M := by
      let f : N ⧸ H.subgroupOf N → M ⧸ H.subgroupOf M :=
        Quotient.map' (inclusion hNM) (fun a b h => by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          exact h)
      have finj : Function.Injective f := by
        intro a b
        induction a using QuotientGroup.induction_on with | _ a =>
        induction b using QuotientGroup.induction_on with | _ b =>
        intro h
        exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp h : _)
      have fsurj : Function.Surjective f := by
        intro b
        induction b using QuotientGroup.induction_on with | _ b =>
        obtain ⟨n, hn, h, hh, e⟩ := (mem b).mp b.2
        refine ⟨QuotientGroup.mk ⟨n, hn⟩, QuotientGroup.eq.mpr ?_⟩
        change n⁻¹ * (b : G) ∈ H
        rw [← e, inv_mul_cancel_left]
        exact hh
      exact Nat.card_congr (Equiv.ofBijective f ⟨finj, fsurj⟩)
    have d1 : H.relIndex M ∣ Nat.card N := eq ▸ relIndex_dvd_card H N
    have d2 : H.relIndex M ∣ H.index := relIndex_dvd_index_of_le hHM
    have : H.relIndex M = 1 := Nat.eq_one_of_dvd_coprimes hco d2 d1
    exact hNM.trans (relIndex_eq_one.mp this)
  refine ⟨main, ?_, ?_⟩
  · intro H N
    have zp : ∀ (x : S3) (hx : x * x = 1), pair x hx = zpowers x := by
      intro x hx
      apply le_antisymm
      · rintro g (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
      · exact zpowers_le.mpr (Or.inr rfl)
    have cardpair : ∀ (x : S3) (hx : x * x = 1), x ≠ 1 → Nat.card (pair x hx) = 2 := by
      intro x hx h1
      change Nat.card (pair x hx : Set S3) = 2
      rw [Nat.card_coe_set_eq, coe_pair, Set.ncard_pair h1.symm]
    have hcard : Nat.card S3 = 6 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have hH : Nat.card H = 2 := cardpair _ _ (by decide)
    have hN : Nat.card N = 2 := cardpair _ _ (by decide)
    have idx : H.index = 3 := by
      have := H.card_mul_index
      rw [hH, hcard] at this
      omega
    have nle : ¬ N ≤ H := by
      intro h
      have : s13 ∈ H := h (Or.inr rfl)
      exact (by decide : ¬ (s13 = 1 ∨ s13 = s12)) this
    have prod : (N : Set S3) * H = (({1, s12, s13, c123} : Finset S3) : Set S3) := by
      have h1 : s13 * s12 = c123 := by decide
      change (pair s13 _ : Set S3) * (pair s12 _ : Set S3) = _
      rw [coe_pair, coe_pair]
      ext g
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, one_mul, mul_one, h1, Finset.coe_insert, Finset.coe_singleton]
      constructor
      · rintro ((h | h) | (h | h)) <;> subst h <;> simp
      · rintro (h | h | h | h) <;> subst h <;> simp
    have n4 : ((N : Set S3) * H).ncard = 4 := by
      rw [prod, Set.ncard_coe_finset]; decide
    refine ⟨zp _ _, zp _ _, idx, hN, by rw [idx, hN]; decide, nle, by rw [prod]; simp,
      by decide, n4, by decide, ?_⟩
    rintro ⟨M, hM⟩
    have : Nat.card M ∣ Nat.card S3 := card_subgroup_dvd_card M
    have e : Nat.card M = 4 := by
      change Nat.card (M : Set S3) = 4
      rw [Nat.card_coe_set_eq, hM, n4]
    rw [e, hcard] at this
    exact absurd this (by decide)
  · intro G _ N H _ hf hi hco
    exact main G N H ⟨N ⊔ H, (normal_mul N H)⟩ hf hi hco

/-- x.grp.cosets.index.02.solution -/
theorem index02 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → K.index = 60 → K.relIndex H = 12 →
      H.index = 5) ∧
    (let S4 : Subgroup (Perm (Fin 5)) := MulAction.stabilizer (Perm (Fin 5)) (4 : Fin 5);
     let A4 : Subgroup (Perm (Fin 5)) := alternatingGroup (Fin 5) ⊓ S4;
     Nonempty (S4 ≃* Perm (Fin 4)) ∧ Nat.card S4 = 24 ∧ S4.index = 5 ∧ A4.relIndex S4 = 2 ∧ Nat.card A4 = 12 ∧ A4.index = 10) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → H.index = 3 → K.relIndex H = 0 →
      K.index = 0) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), K ≤ H → K.index = 35 →
      H.index = 1 ∨ H.index = 5 ∨ H.index = 7 ∨ H.index = 35) ∧
    (∀ d : ℕ, d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 35 →
      AddSubgroup.zmultiples (35 : ℤ) ≤ AddSubgroup.zmultiples (d : ℤ) ∧
      (AddSubgroup.zmultiples (35 : ℤ)).index = 35 ∧
      (AddSubgroup.zmultiples (d : ℤ)).index = d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ H K h h1 h2
    have := relIndex_mul_index h
    rw [h1, h2] at this
    omega
  · intro S4 A4
    have c5 : Nat.card (Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have hS : Nat.card S4 = 24 := by
      have e : Nat.card S4 = Fintype.card {g : Perm (Fin 5) // g 4 = 4} := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun g => Iff.rfl)
      rw [e]; decide +kernel
    have hA : Nat.card A4 = 12 := by
      have e : Nat.card A4 =
          Fintype.card {g : Perm (Fin 5) // Perm.sign g = 1 ∧ g 4 = 4} := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by
          change (g ∈ alternatingGroup (Fin 5) ∧ g 4 = 4) ↔ _
          rw [Perm.mem_alternatingGroup])
      rw [e]; decide +kernel
    have iS : S4.index = 5 := by
      have := S4.card_mul_index
      rw [hS, c5] at this
      omega
    have iA : A4.index = 10 := by
      have := A4.card_mul_index
      rw [hA, c5] at this
      omega
    have r : A4.relIndex S4 = 2 := by
      have := relIndex_mul_index (show A4 ≤ S4 from inf_le_right)
      rw [iS, iA] at this
      omega
    refine ⟨?_, hS, iS, r, hA, iA⟩
    let φ := Perm.ofSubtype (p := fun x : Fin 5 => x ≠ 4)
    have le : φ.range ≤ S4 := by
      rintro _ ⟨f, rfl⟩
      exact Perm.ofSubtype_apply_of_not_mem f (by simp)
    have inj : Function.Injective φ := Perm.ofSubtype_injective
    have cr : Nat.card φ.range = 24 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_perm]
      rfl
    have e : φ.range = S4 := eq_of_le_of_card_ge le (by rw [hS, cr])
    exact ⟨((MulEquiv.subgroupCongr e.symm).trans (MonoidHom.ofInjective inj).symm).trans
      (finSuccAboveEquiv (4 : Fin 5)).symm.permCongrHom⟩
  · intro G _ H K h _ h2
    have := relIndex_mul_index h
    rw [h2, zero_mul] at this
    exact this.symm
  · intro G _ H K h h1
    have d : H.index ∣ 35 := h1 ▸ index_dvd_of_le h
    have le : H.index ≤ 35 := Nat.le_of_dvd (by norm_num) d
    have key : ∀ n < 36, n ∣ 35 → n = 1 ∨ n = 5 ∨ n = 7 ∨ n = 35 := by decide
    exact key _ (by omega) d
  · intro d hd
    refine ⟨AddSubgroup.zmultiples_le.mpr (Int.mem_zmultiples_iff.mpr ?_),
      Int.index_zmultiples 35, Int.index_zmultiples d⟩
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num

abbrev rr : Perm (Fin 6) := finRotate 6
/-- (2 6)(3 5), with points numbered from 0. -/
abbrev ss : Perm (Fin 6) := swap 1 5 * swap 2 4
def D6 : Finset (Perm (Fin 6)) :=
  (Finset.range 6).image (fun i => rr ^ i) ∪ (Finset.range 6).image (fun i => rr ^ i * ss)
def HH : Finset (Perm (Fin 6)) := {1, rr ^ 2, rr ^ 4, ss, rr ^ 2 * ss, rr ^ 4 * ss}
def KK : Finset (Perm (Fin 6)) := {1, ss}

set_option maxHeartbeats 2000000 in
/-- x.grp.cosets.index.09.solution -/
theorem index09 :
    ((closure {rr, ss} : Subgroup (Perm (Fin 6))) : Set (Perm (Fin 6))) = D6 ∧ D6.card = 12 ∧
    ss * rr * ss⁻¹ = rr⁻¹ ∧ (∀ j : ℤ, ss * rr ^ j = rr ^ (-j) * ss) ∧
    (∃ H K : Subgroup (Perm (Fin 6)), (H : Set (Perm (Fin 6))) = HH ∧
      (K : Set (Perm (Fin 6))) = KK ∧ K ≤ H ∧ H ≤ closure {rr, ss}) ∧
    -- (a)
    HH = (Finset.range 3).image (fun i => rr ^ (2 * i)) ∪
      (Finset.range 3).image (fun i => rr ^ (2 * i) * ss) ∧
    D6 \ HH = (Finset.range 3).image (fun i => rr ^ (2 * i + 1)) ∪
      (Finset.range 3).image (fun i => rr ^ (2 * i + 1) * ss) ∧
    rr * ss ∈ D6 \ HH ∧
    (∀ g ∈ D6, (({1, rr * ss} : Finset (Perm (Fin 6))).filter fun x => x⁻¹ * g ∈ HH).card = 1) ∧
    (∀ g ∈ HH, (({1, rr ^ 2 * ss, rr ^ 4} : Finset (Perm (Fin 6))).filter
      fun x => x⁻¹ * g ∈ KK).card = 1) ∧
    -- (b)
    (rr * ss * (rr ^ 2 * ss) = rr ^ 5 ∧ rr * ss * rr ^ 4 = rr ^ 3 * ss ∧
      1 * (1 : Perm (Fin 6)) = 1 ∧ 1 * (rr ^ 2 * ss) = rr ^ 2 * ss ∧ 1 * rr ^ 4 = rr ^ 4 ∧
      rr * ss * 1 = rr * ss) ∧
    (∀ g ∈ D6, (({1, rr ^ 2 * ss, rr ^ 4, rr ^ 5, rr ^ 3 * ss, rr * ss} :
      Finset (Perm (Fin 6))).filter fun x => x⁻¹ * g ∈ KK).card = 1) := by
  have conj : ss * rr * ss⁻¹ = rr⁻¹ := by decide
  have mulD : ∀ a ∈ D6, ∀ b ∈ D6, a * b ∈ D6 := by decide +kernel
  have invD : ∀ a ∈ D6, a⁻¹ ∈ D6 := by decide +kernel
  have r6 : rr ∈ D6 := by decide +kernel
  have s6 : ss ∈ D6 := by decide +kernel
  have one6 : (1 : Perm (Fin 6)) ∈ D6 := by decide +kernel
  let D : Subgroup (Perm (Fin 6)) :=
    { carrier := D6
      mul_mem' := fun ha hb => mulD _ ha _ hb
      one_mem' := one6
      inv_mem' := fun ha => invD _ ha }
  have cl : (closure {rr, ss} : Subgroup (Perm (Fin 6))) = D := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact r6
      · exact s6
    · intro x hx
      have hr : rr ∈ closure ({rr, ss} : Set (Perm (Fin 6))) := subset_closure (Or.inl rfl)
      have hs : ss ∈ closure ({rr, ss} : Set (Perm (Fin 6))) := subset_closure (Or.inr rfl)
      have hx' : x ∈ D6 := hx
      rw [D6, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx'
      rcases hx' with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact pow_mem hr i
      · exact mul_mem (pow_mem hr i) hs
  let H : Subgroup (Perm (Fin 6)) :=
    { carrier := HH
      mul_mem' := fun {a b} ha hb => (by decide +kernel : ∀ a ∈ HH, ∀ b ∈ HH, a * b ∈ HH) a ha b hb
      one_mem' := (by decide +kernel : (1 : Perm (Fin 6)) ∈ HH)
      inv_mem' := fun {a} ha => (by decide +kernel : ∀ a ∈ HH, a⁻¹ ∈ HH) a ha }
  let K : Subgroup (Perm (Fin 6)) :=
    { carrier := KK
      mul_mem' := fun {a b} ha hb => (by decide +kernel : ∀ a ∈ KK, ∀ b ∈ KK, a * b ∈ KK) a ha b hb
      one_mem' := (by decide +kernel : (1 : Perm (Fin 6)) ∈ KK)
      inv_mem' := fun {a} ha => (by decide +kernel : ∀ a ∈ KK, a⁻¹ ∈ KK) a ha }
  have KH : ∀ x ∈ KK, x ∈ HH := by decide +kernel
  have HD : ∀ x ∈ HH, x ∈ D6 := by decide +kernel
  refine ⟨by rw [cl]; rfl, by decide +kernel, conj, ?_, ⟨H, K, rfl, rfl, KH, ?_⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · intro j
    have := conj_zpow (i := j) (a := ss) (b := rr)
    rw [conj, inv_zpow'] at this
    rw [this, inv_mul_cancel_right]
  · rw [cl]; exact HD

/-- x.grp.cosets.index.14.solution -/
theorem index14 (G : Type*) [Group G] (H K : Subgroup G) (hKH : K ≤ H) (hK : K.index ≠ 0) :
    (∀ g g' : G, (g : G ⧸ K) = g' → g⁻¹ * g' ∈ K ∧ g⁻¹ * g' ∈ H ∧ (g : G ⧸ H) = g') ∧
    (∃ f : G ⧸ K → G ⧸ H, (∀ g : G, f g = g) ∧ Function.Surjective f) ∧
    Nat.card (G ⧸ H) ≤ Nat.card (G ⧸ K) ∧ H.index ≠ 0 ∧
    (∃ i : H ⧸ K.subgroupOf H → G ⧸ K, (∀ h : H, i h = ((h : G) : G ⧸ K)) ∧
      Function.Injective i) ∧
    Nat.card (H ⧸ K.subgroupOf H) ≤ Nat.card (G ⧸ K) ∧ K.relIndex H ≠ 0 := by
  have fin : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero hK
  have wd : ∀ g g' : G, (g : G ⧸ K) = g' → g⁻¹ * g' ∈ K ∧ g⁻¹ * g' ∈ H ∧ (g : G ⧸ H) = g' := by
    intro g g' h
    have h1 := QuotientGroup.eq.mp h
    exact ⟨h1, hKH h1, QuotientGroup.eq.mpr (hKH h1)⟩
  let f : G ⧸ K → G ⧸ H := Quotient.map' id (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact hKH h)
  have fs : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with | _ g => exact ⟨g, rfl⟩
  let i : H ⧸ K.subgroupOf H → G ⧸ K := Quotient.map' (fun h : H => (h : G)) (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h)
  have ii : Function.Injective i := by
    intro a b
    induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
    intro h
    exact QuotientGroup.eq.mpr (QuotientGroup.eq.mp h : _)
  have c1 := Nat.card_le_card_of_surjective f fs
  have c2 := Nat.card_le_card_of_injective i ii
  have : Finite (G ⧸ H) := Finite.of_surjective f fs
  have : Finite (H ⧸ K.subgroupOf H) := Finite.of_injective i ii
  refine ⟨wd, ⟨f, fun g => rfl, fs⟩, c1, ?_, ⟨i, fun h => rfl, ii⟩, c2, ?_⟩
  · have : Nonempty (G ⧸ H) := ⟨(1 : G)⟩
    exact (Nat.card_pos (α := G ⧸ H)).ne'
  · have : Nonempty (H ⧸ K.subgroupOf H) := ⟨(1 : H)⟩
    exact (Nat.card_pos (α := H ⧸ K.subgroupOf H)).ne'

end Arche.Lessons.Sol.L1.B52
