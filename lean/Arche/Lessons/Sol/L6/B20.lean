import Mathlib
import Arche.Lessons.Sol.L6.B11

/-!
Solutions of the commutator calculus exercises 4 to 11 (lane 6, batch B20).
The commutator is `[x, y] = x⁻¹ y⁻¹ x y` and the conjugate is `x^y = y⁻¹ x y`, as in the atoms.
Permutations of `{1, ..., n}` are read on `Fin n`, the point `i` being `i - 1`.
The subgroup `[H, K]` is Mathlib's `⁅H, K⁆`, and `γ_n` is `lowerCentralSeries (n - 1)`.
-/

namespace Arche.Lessons.Sol.L6.B20

open Equiv Subgroup
open Arche.Lessons.Sol.L6.B11 (cm cj jac)
open scoped commutatorElement

set_option maxRecDepth 4000

/-! ### General facts -/

/-- `[γ₂, γ₂] ≤ γ₄` in every group. -/
lemma gamma22 (G : Type*) [Group G] :
    ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G).lowerCentralSeries 1⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries 3 := by
  change ⁅⁅(⊤ : Subgroup G), ⊤⁆, ⁅(⊤ : Subgroup G), ⊤⁆⁆ ≤ ⁅⁅⁅(⊤ : Subgroup G), ⊤⁆, ⊤⁆, ⊤⁆
  set D : Subgroup G :=
    ⁅⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ with hD
  let f := QuotientGroup.mk' D
  have top : (⊤ : Subgroup G).map f = ⊤ :=
    map_top_of_surjective f (QuotientGroup.mk'_surjective D)
  have h4 : ⁅⁅⁅(⊤ : Subgroup (G ⧸ D)), (⊤ : Subgroup (G ⧸ D))⁆, (⊤ : Subgroup (G ⧸ D))⁆, (⊤ : Subgroup (G ⧸ D))⁆ = ⊥ := by
    have : (⁅⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆).map f
        = ⊥ := by
      rw [← hD]; exact QuotientGroup.map_mk'_self D
    simpa only [Subgroup.map_commutator, top] using this
  have key : ⁅⁅(⊤ : Subgroup (G ⧸ D)), (⊤ : Subgroup (G ⧸ D))⁆, ⁅(⊤ : Subgroup (G ⧸ D)), (⊤ : Subgroup (G ⧸ D))⁆⁆ = ⊥ := by
    apply commutator_commutator_eq_bot_of_rotate
    · rw [commutator_comm (⊤ : Subgroup (G ⧸ D))]; exact h4
    · exact h4
  have : (⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆).map f = ⊥ := by
    simpa only [Subgroup.map_commutator, top] using key
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this

lemma comm_derived_of_gamma4 {G : Type*} [Group G]
    (h : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) :
    ∀ a ∈ _root_.commutator G, ∀ b ∈ _root_.commutator G, a * b = b * a := by
  intro a ha b hb
  have h1 : ⁅_root_.commutator G, _root_.commutator G⁆ = ⊥ :=
    le_bot_iff.1 (h ▸ gamma22 G)
  rw [commutator_eq_bot_iff_le_centralizer] at h1
  exact (mem_centralizer_iff.1 (h1 ha) b hb).symm

/-! ### Exercise 4 -/

/-- The elements `e, (12)(34), (13)(24), (14)(23)`. -/
abbrev IsV (g : Perm (Fin 4)) : Prop :=
  g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2

def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {g | IsV g}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have : ∀ a b : Perm (Fin 4), IsV a → IsV b → IsV (a * b) := by decide
    exact this a b ha hb
  inv_mem' {a} ha := by
    have : ∀ a : Perm (Fin 4), IsV a → IsV a⁻¹ := by decide
    exact this a ha

lemma mem_V4 {g : Perm (Fin 4)} : g ∈ V4 ↔ IsV g := Iff.rfl

instance : V4.Normal := ⟨fun n hn g => by
  have : ∀ n g : Perm (Fin 4), IsV n → IsV (g * n * g⁻¹) := by decide
  exact this n g hn⟩

lemma mem_zp2 {G : Type*} [Group G] {t g : G} (ht : t * t = 1) (h : g ∈ zpowers t) :
    g = 1 ∨ g = t := by
  let S : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = t}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb) <;> subst ha <;> subst hb <;> simp [ht]
      inv_mem' := by
        rintro a (ha | ha) <;> subst ha
        · simp
        · exact Or.inr (inv_eq_of_mul_eq_one_right ht) }
  exact (zpowers_le (H := S)).2 (Or.inr rfl) h

lemma v4_k : ⁅V4, zpowers (swap 0 1 : Perm (Fin 4))⁆ =
    zpowers (swap 0 1 * swap 2 3 : Perm (Fin 4)) := by
  apply le_antisymm
  · rw [commutator_le]
    intro v hv k hk
    have key : ∀ v : Perm (Fin 4), IsV v →
        ⁅v, (swap 0 1 : Perm (Fin 4))⁆ = 1 ∨
        ⁅v, (swap 0 1 : Perm (Fin 4))⁆ = swap 0 1 * swap 2 3 := by decide
    rcases mem_zp2 (by decide) hk with rfl | rfl
    · simp
    · rcases key v hv with e | e <;> rw [e]
      exacts [one_mem _, mem_zpowers _]
  · rw [zpowers_le]
    have e : (swap 0 1 * swap 2 3 : Perm (Fin 4)) =
        ⁅(swap 0 2 * swap 1 3 : Perm (Fin 4)), swap 0 1⁆ := by decide
    rw [e]
    exact commutator_mem_commutator (mem_V4.2 (Or.inr (Or.inr (Or.inl rfl)))) (mem_zpowers _)

open DihedralGroup in
lemma dih_step (k : ZMod 16) [(zpowers (r k : DihedralGroup 16)).Normal] :
    ⁅zpowers (r k : DihedralGroup 16), ⊤⁆ = zpowers (r (2 * k)) := by
  apply le_antisymm
  · rw [commutator_le]
    intro h hh g _
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hh
    rw [r_zpow]
    cases g with
    | r i =>
      have : ⁅(r (k * m) : DihedralGroup 16), r i⁆ = 1 := by
        rw [commutatorElement_eq_one_iff_mul_comm, r_mul_r, r_mul_r, add_comm]
      rw [this]; exact one_mem _
    | sr i =>
      have : ⁅(r (k * m) : DihedralGroup 16), sr i⁆ = (r (2 * k)) ^ m := by
        rw [r_zpow, commutatorElement_def, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
        congr 1; ring
      rw [this]; exact zpow_mem (mem_zpowers _) _
  · rw [zpowers_le]
    have e : (r (2 * k) : DihedralGroup 16) = ⁅(r k : DihedralGroup 16), sr 0⁆ := by
      rw [commutatorElement_def, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
      congr 1; ring
    rw [e]
    exact commutator_mem_commutator (mem_zpowers _) (mem_top _)

open DihedralGroup in
lemma dih_normal (k : ZMod 16) : (zpowers (r k : DihedralGroup 16)).Normal := by
  constructor
  intro x hx g
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hx
  cases g with
  | r i =>
    have : r i * (r k : DihedralGroup 16) ^ m * (r i)⁻¹ = r k ^ m := by
      rw [r_zpow, inv_r, r_mul_r, r_mul_r]; congr 1; ring
    rw [this]; exact zpow_mem (mem_zpowers _) _
  | sr i =>
    have : sr i * (r k : DihedralGroup 16) ^ m * (sr i)⁻¹ = (r k ^ m)⁻¹ := by
      rw [r_zpow, inv_sr, inv_r, sr_mul_r, sr_mul_sr]; congr 1; ring
    rw [this]; exact inv_mem (zpow_mem (mem_zpowers _) _)

open DihedralGroup in
/-- The lower central series of the dihedral group of order `32`. -/
lemma d16 :
    (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1 = zpowers (r 2) ∧
    (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3 = zpowers (r 8) := by
  have := dih_normal 1
  have := dih_normal 2
  have := dih_normal 4
  have h1 : (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1 = zpowers (r 2) := by
    change ⁅(⊤ : Subgroup (DihedralGroup 16)), ⊤⁆ = _
    apply le_antisymm
    · rw [commutator_le]
      intro a _ b _
      have key : ∀ a b : DihedralGroup 16, ∃ j : Fin 8, ⁅a, b⁆ = (r 2) ^ (j : ℕ) := by decide
      obtain ⟨j, e⟩ := key a b
      rw [e]; exact pow_mem (mem_zpowers _) _
    · rw [zpowers_le]
      have e : (r 2 : DihedralGroup 16) = ⁅(r 1 : DihedralGroup 16), sr 0⁆ := by decide
      rw [e]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  have h2 : (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 2 = zpowers (r 4) := by
    change ⁅(⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1, ⊤⁆ = _
    rw [h1, dih_step]; congr 2
  refine ⟨h1, ?_⟩
  change ⁅(⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 2, ⊤⁆ = _
  rw [h2, dih_step]; congr 2

open DihedralGroup in
/-- x.grp.nilpotent.commutator-calculus.04.solution -/
theorem ex04 :
    -- (a) false
    ((⁅(⊤ : Subgroup (Perm (Fin 3))).lowerCentralSeries 1,
          (⊤ : Subgroup (Perm (Fin 3))).lowerCentralSeries 1⁆ = ⊥ ∧
        (⊤ : Subgroup (Perm (Fin 3))).lowerCentralSeries 1 = alternatingGroup (Fin 3) ∧
        (⊤ : Subgroup (Perm (Fin 3))).lowerCentralSeries 3 = alternatingGroup (Fin 3) ∧
        alternatingGroup (Fin 3) ≠ ⊥) ∧
      (Group.IsNilpotent (DihedralGroup 16) ∧
        (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1 = zpowers (r 2) ∧
        IsMulCommutative (zpowers (r 2 : DihedralGroup 16)) ∧
        (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3 = zpowers (r 8) ∧
        Nat.card (zpowers (r 8 : DihedralGroup 16)) = 2) ∧
      (∀ (G : Type*) [Group G],
        ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G).lowerCentralSeries 1⁆ ≤
          (⊤ : Subgroup G).lowerCentralSeries 3) ∧
      ¬ ∀ (G : Type) [Group G],
        ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G).lowerCentralSeries 1⁆ =
          (⊤ : Subgroup G).lowerCentralSeries 3) ∧
    -- (b) true
    (∀ (G : Type*) [Group G], ∀ x ∈ upperCentralSeries G 2,
      (∀ c ∈ _root_.commutator G, x * c = c * x) ∧
      (∀ g, cm x g ∈ center G) ∧ (∀ g h, cm x (g * h) = cm x g * cm x h)) ∧
    -- (c) false
    ((∀ v : Perm (Fin 4), IsV v → cm v (swap 0 1) = 1 ∨ cm v (swap 0 1) = swap 0 1 * swap 2 3) ∧
      cm (swap 0 1 * swap 2 3 : Perm (Fin 4)) (swap 0 1) = 1 ∧
      cm (swap 0 2 * swap 1 3 : Perm (Fin 4)) (swap 0 1) = swap 0 1 * swap 2 3 ∧
      cm (swap 0 3 * swap 1 2 : Perm (Fin 4)) (swap 0 1) = swap 0 1 * swap 2 3 ∧
      V4.Normal ∧
      ⁅V4, zpowers (swap 0 1 : Perm (Fin 4))⁆ = zpowers (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∧
      cj (swap 0 1 * swap 2 3 : Perm (Fin 4)) c[0, 1, 2] = swap 0 2 * swap 1 3 ∧
      ¬ (zpowers (swap 0 1 * swap 2 3 : Perm (Fin 4))).Normal ∧
      (∀ (G : Type*) [Group G] (H K : Subgroup G) [H.Normal],
        ⁅H, K⁆ ≤ H ∧ ∀ g ∈ H ⊔ K, ∀ c ∈ ⁅H, K⁆, g * c * g⁻¹ ∈ ⁅H, K⁆) ∧
      ¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal → ⁅H, K⁆.Normal) ∧
    -- (d) true
    (∀ (G : Type*) [Group G], (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ →
      ∀ a ∈ _root_.commutator G, ∀ b ∈ _root_.commutator G, a * b = b * a) := by
  have s3a : ⁅(⊤ : Subgroup (Perm (Fin 3))).lowerCentralSeries 1,
      (⊤ : Subgroup (Perm (Fin 3))).lowerCentralSeries 1⁆ = ⊥ := by
    have h := Arche.Lessons.Sol.L6.B11.s3_lower_series.{0}.2.2.2.2.1
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one] at h
    exact h
  have s3l := Arche.Lessons.Sol.L6.B11.s3_lower
  have s3n := Arche.Lessons.Sol.L6.B11.s3_alt_ne_bot
  have d8 : Nat.card (zpowers (r 8 : DihedralGroup 16)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have nil : Group.IsNilpotent (DihedralGroup 16) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsPGroup 2 (DihedralGroup 16) :=
      IsPGroup.of_card (n := 5) (by rw [DihedralGroup.nat_card]; norm_num)
    exact this.isNilpotent
  have nn : ¬ (zpowers (swap 0 1 * swap 2 3 : Perm (Fin 4))).Normal := by
    intro h
    have := h.conj_mem _ (mem_zpowers _) (c[0, 1, 2] : Perm (Fin 4))⁻¹
    rcases mem_zp2 (by decide) this with e | e <;> revert e <;> decide
  refine ⟨⟨⟨s3a, s3l 0, s3l 2, s3n⟩, ⟨nil, d16.1, inferInstance, d16.2, d8⟩,
      fun G _ => gamma22 G, ?_⟩, ?_,
    ⟨by unfold cm; decide, by unfold cm; decide, by unfold cm; decide, by unfold cm; decide,
      inferInstance, v4_k, by unfold cj; decide, nn, ?_, ?_⟩,
    fun G _ h => comm_derived_of_gamma4 h⟩
  · intro h
    have e := h (Perm (Fin 3))
    rw [s3a, s3l 2] at e
    exact s3n e.symm
  · intro G _ x hx
    have hc : ∀ g, cm x g ∈ center G := by
      intro g
      have := (mem_upperCentralSeries_succ_iff.1 hx) g⁻¹
      rw [upperCentralSeries_one] at this
      have h2 := (mem_upperCentralSeries_succ_iff.1 hx)
      have e : cm x g = (x⁻¹ * ⁅x, g⁻¹⁆ * x)⁻¹ := by
        unfold cm; rw [commutatorElement_def]; group
      rw [e]
      refine inv_mem ?_
      have h3 := (inferInstance : (center G).Normal).conj_mem _ this x⁻¹
      rwa [inv_inv] at h3
    have hm : ∀ g h, cm x (g * h) = cm x g * cm x h := by
      intro g h
      have e : cm x (g * h) = cm x h * (h⁻¹ * cm x g * h) := by unfold cm; group
      have z := mem_center_iff.1 (hc g)
      rw [e, mul_assoc h⁻¹, ← z h, inv_mul_cancel_left]
      exact mem_center_iff.1 (hc g) _
    refine ⟨?_, hc, hm⟩
    intro c hcm
    let f : G →* center G := MonoidHom.mk' (fun g => ⟨cm x g, hc g⟩) (fun g h => Subtype.ext (hm g h))
    let _ : CommGroup (center G) :=
      { (inferInstance : Group (center G)) with
        mul_comm := fun a b => Subtype.ext (mem_center_iff.1 b.2 a.1) }
    have := Abelianization.commutator_subset_ker f hcm
    have e : cm x c = 1 := congrArg Subtype.val this
    have : x * c = c * x * cm x c := by unfold cm; group
    rw [this, e, mul_one]
  · intro G _ H K _
    refine ⟨commutator_le_left H K, fun g hg c hc => ?_⟩
    have hmap : ∀ g ∈ H ⊔ K, ⁅H, K⁆.map (MulAut.conj g).toMonoidHom ≤ ⁅H, K⁆ := by
      intro g hg
      have key : H ⊔ K ≤ normalizer ((⁅H, K⁆ : Subgroup G) : Set G) := by
        refine sup_le ?_ ?_
        · intro a ha
          rw [mem_normalizer_iff]
          have step : ∀ a ∈ H, ∀ c ∈ ⁅H, K⁆, a * c * a⁻¹ ∈ ⁅H, K⁆ := by
            intro a ha c hc
            have : ⁅H, K⁆.map (MulAut.conj a).toMonoidHom ≤ ⁅H, K⁆ := by
              rw [Subgroup.map_commutator, commutator_def H K, commutator_le]
              rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
              have e : ⁅(MulAut.conj a).toMonoidHom h, (MulAut.conj a).toMonoidHom k⁆ =
                  ⁅a * h, k⁆ * ⁅a, k⁆⁻¹ := by
                simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
                  commutatorElement_def]
                group
              rw [e, ← commutator_def H K]
              exact mul_mem (commutator_mem_commutator (mul_mem ha hh) hk)
                (inv_mem (commutator_mem_commutator ha hk))
            exact this ⟨c, hc, rfl⟩
          intro c
          refine ⟨step a ha c, fun h => ?_⟩
          have := step a⁻¹ (inv_mem ha) _ h
          simpa [mul_assoc] using this
        · intro a ha
          rw [mem_normalizer_iff]
          have step : ∀ a ∈ K, ∀ c ∈ ⁅H, K⁆, a * c * a⁻¹ ∈ ⁅H, K⁆ := by
            intro a ha c hc
            have : ⁅H, K⁆.map (MulAut.conj a).toMonoidHom ≤ ⁅H, K⁆ := by
              rw [Subgroup.map_commutator, commutator_le]
              rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
              refine commutator_mem_commutator ?_ ?_
              · exact (inferInstance : H.Normal).conj_mem h hh a
              · exact mul_mem (mul_mem ha hk) (inv_mem ha)
            exact this ⟨c, hc, rfl⟩
          intro c
          refine ⟨step a ha c, fun h => ?_⟩
          have := step a⁻¹ (inv_mem ha) _ h
          simpa [mul_assoc] using this
      exact fun y ⟨c, hc, e⟩ => e ▸ (mem_normalizer_iff.1 (key hg) c).1 hc
    exact hmap g hg ⟨c, hc, rfl⟩
  · intro h
    have := h (Perm (Fin 4)) V4 (zpowers (swap 0 1)) inferInstance
    rw [v4_k] at this
    exact nn this

/-! ### Exercise 5 -/

/-- x.grp.nilpotent.commutator-calculus.05.solution -/
theorem ex05 {G : Type*} [Group G] (H K L : Subgroup G)
    (hyp : ∀ h ∈ H, ∀ k ∈ K, ∀ l ∈ L, cm (cm l h⁻¹) k = 1) :
    {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h⁻¹} = {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} ∧
    ⁅L, H⁆ = closure {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} ∧
    ⁅L, H⁆ ≤ centralizer (K : Set G) ∧
    (∀ c ∈ ⁅L, H⁆, ∀ k ∈ K, cm c k = 1) ∧
    ⁅⁅L, H⁆, K⁆ = ⊥ := by
  have e1 : {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h⁻¹} = {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} := by
    ext c
    constructor
    · rintro ⟨l, hl, h, hh, rfl⟩
      exact ⟨l, hl, h⁻¹, inv_mem hh, rfl⟩
    · rintro ⟨l, hl, h, hh, rfl⟩
      exact ⟨l, hl, h⁻¹, inv_mem hh, by rw [inv_inv]⟩
  have br : ∀ a b : G, ⁅a, b⁆ = cm a⁻¹ b⁻¹ := fun a b => by
    simp [cm, commutatorElement_def]
  have e2 : ⁅L, H⁆ = closure {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} := by
    apply le_antisymm
    · rw [commutator_le]
      intro l hl h hh
      exact subset_closure ⟨l⁻¹, inv_mem hl, h⁻¹, inv_mem hh, br l h⟩
    · rw [closure_le]
      rintro _ ⟨l, hl, h, hh, rfl⟩
      have : cm l h = ⁅l⁻¹, h⁻¹⁆ := by rw [br, inv_inv, inv_inv]
      rw [this]
      exact commutator_mem_commutator (inv_mem hl) (inv_mem hh)
  have e3 : ⁅L, H⁆ ≤ centralizer (K : Set G) := by
    rw [e2, ← e1, closure_le]
    rintro _ ⟨l, hl, h, hh, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro k hk
    have t := hyp h hh k hk l hl
    have : cm l h⁻¹ * k = k * cm l h⁻¹ * cm (cm l h⁻¹) k := by
      unfold cm; group
    rw [this, t, mul_one]
  refine ⟨e1, e2, e3, fun c hc k hk => ?_, commutator_eq_bot_iff_le_centralizer.2 e3⟩
  have := mem_centralizer_iff.1 (e3 hc) k hk
  unfold cm
  rw [mul_assoc, ← this]; group

/-! ### Exercise 6 -/

/-- x.grp.nilpotent.commutator-calculus.06.solution -/
theorem ex06 :
    (∀ (G : Type*) [Group G] (x y z : G),
      let u := x * z * x⁻¹ * y * x
      let v := y * x * y⁻¹ * z * y
      let w := z * y * z⁻¹ * x * z
      -- E
      (cm x y⁻¹ = x⁻¹ * y * x * y⁻¹ ∧ (cm x y⁻¹)⁻¹ = y * x⁻¹ * y⁻¹ * x) ∧
      -- B
      cm (cm x y⁻¹) z = y * x⁻¹ * y⁻¹ * x * z⁻¹ * (x⁻¹ * y * x * y⁻¹) * z ∧
      -- I
      cj (cm (cm x y⁻¹) z) y = x⁻¹ * y⁻¹ * x * z⁻¹ * x⁻¹ * (y * x * y⁻¹ * z * y) ∧
      -- D
      cj (cm (cm x y⁻¹) z) y = u⁻¹ * v ∧
      -- H
      cj (cm (cm y z⁻¹) x) z = v⁻¹ * w ∧
      -- A
      cj (cm (cm z x⁻¹) y) x = w⁻¹ * u ∧
      -- F
      cj (cm (cm x y⁻¹) z) y * cj (cm (cm y z⁻¹) x) z * cj (cm (cm z x⁻¹) y) x = 1 ∧
      -- reason why G fails
      cm x y⁻¹ = (cj (cm x y) y⁻¹)⁻¹) ∧
    -- C is false in general
    (let x : Perm (Fin 4) := swap 0 1
     let y : Perm (Fin 4) := swap 0 2
     let z : Perm (Fin 4) := swap 0 3
     let u := x * z * x⁻¹ * y * x
     let v := y * x * y⁻¹ * z * y
     u = c[0, 3, 1, 2] ∧ v = c[0, 1, 2, 3] ∧ u * v ≠ v * u) ∧
    -- G is false in general
    (cm (swap 0 1 : Perm (Fin 3)) (swap 0 2)⁻¹ ≠ (cm (swap 0 1) (swap 0 2))⁻¹) := by
  refine ⟨?_, ⟨by decide, by decide, by decide⟩, by unfold cm; decide⟩
  intro G _ x y z u v w
  simp only [u, v, w, cm, cj]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> group

/-! ### Exercise 7 -/

/-- x.grp.nilpotent.commutator-calculus.07.solution -/
theorem ex07 :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), ⁅⁅H, K⁆, L⁆ = ⊥ → ⁅⁅K, L⁆, H⁆ = ⊥ →
      -- steps (1), (2), (3)
      (∀ h ∈ H, ∀ k ∈ K, ∀ l ∈ L, cm (cm h k⁻¹) l = 1 ∧ cm (cm k l⁻¹) h = 1 ∧
        cj (cm (cm l h⁻¹) k) h = 1 ∧ cm (cm l h⁻¹) k = 1) ∧
      -- repair of step (4), then step (5)
      ⁅L, H⁆ ≤ centralizer (K : Set G) ∧
      (∀ c ∈ ⁅L, H⁆, ∀ k ∈ K, cm c k = 1) ∧
      -- step (6) and the conclusion
      ⁅⁅L, H⁆, K⁆ = closure {d | ∃ c ∈ ⁅L, H⁆, ∃ k ∈ K, ⁅c, k⁆ = d} ∧
      ⁅⁅L, H⁆, K⁆ = ⊥) ∧
    -- step (4) is false: the example in S3
    (let L : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1)
     let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2)
     {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} = {1, c[0, 1, 2]} ∧
     {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h⁻¹} = {1, c[0, 1, 2]} ∧
     ⁅L, H⁆ = alternatingGroup (Fin 3) ∧ (c[0, 2, 1] : Perm (Fin 3)) ∈ ⁅L, H⁆ ∧
     ¬ ∀ c ∈ ⁅L, H⁆, ∃ l ∈ L, ∃ h ∈ H, c = cm l h⁻¹) ∧
    -- the example in S4
    (let L : Subgroup (Perm (Fin 4)) := zpowers (swap 0 1 * swap 2 3)
     let H : Subgroup (Perm (Fin 4)) := zpowers c[0, 1, 2]
     {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} = {1, swap 0 3 * swap 1 2, swap 0 2 * swap 1 3} ∧
     ⁅L, H⁆ = V4 ∧ (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∈ ⁅L, H⁆ ∧
     (swap 0 1 * swap 2 3 : Perm (Fin 4)) = (swap 0 3 * swap 1 2) * (swap 0 2 * swap 1 3) ∧
     ¬ ∃ l ∈ L, ∃ h ∈ H, (swap 0 1 * swap 2 3 : Perm (Fin 4)) = cm l h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H K L h1 h2
    have br : ∀ a b : G, cm a b = ⁅a⁻¹, b⁻¹⁆ := fun a b => by
      simp [cm, commutatorElement_def]
    have mem : ∀ (A B : Subgroup G), ∀ a ∈ A, ∀ b ∈ B, cm a b ∈ ⁅A, B⁆ := by
      intro A B a ha b hb
      rw [br]; exact commutator_mem_commutator (inv_mem ha) (inv_mem hb)
    have triv : ∀ (A B C : Subgroup G), ⁅⁅A, B⁆, C⁆ = ⊥ →
        ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, cm (cm a b) c = 1 := by
      intro A B C h a ha b hb c hc
      have := mem _ _ _ (mem A B a ha b hb) c hc
      rwa [h, mem_bot] at this
    have steps : ∀ h ∈ H, ∀ k ∈ K, ∀ l ∈ L, cm (cm h k⁻¹) l = 1 ∧ cm (cm k l⁻¹) h = 1 ∧
        cj (cm (cm l h⁻¹) k) h = 1 ∧ cm (cm l h⁻¹) k = 1 := by
      intro h hh k hk l hl
      have s1 := triv H K L h1 h hh k⁻¹ (inv_mem hk) l hl
      have s2 := triv K L H h2 k hk l⁻¹ (inv_mem hl) h hh
      have hw : cj (cm (cm h k⁻¹) l) k * cj (cm (cm k l⁻¹) h) l * cj (cm (cm l h⁻¹) k) h = 1 := by
        unfold cm cj; group
      rw [s1, s2] at hw
      have s3 : cj (cm (cm l h⁻¹) k) h = 1 := by
        simpa [cj] using hw
      refine ⟨s1, s2, s3, ?_⟩
      have e : cm (cm l h⁻¹) k = h * cj (cm (cm l h⁻¹) k) h * h⁻¹ := by unfold cj; group
      rw [e, s3]; group
    have five := ex05 H K L (fun h hh k hk l hl => (steps h hh k hk l hl).2.2.2)
    exact ⟨steps, five.2.2.1, five.2.2.2.1, commutator_def _ _, five.2.2.2.2⟩
  · intro L H
    have x2 : (swap 0 1 : Perm (Fin 3)) * swap 0 1 = 1 := by decide
    have y2 : (swap 0 2 : Perm (Fin 3)) * swap 0 2 = 1 := by decide
    have set1 : {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} = {1, c[0, 1, 2]} := by
      ext c
      constructor
      · rintro ⟨l, hl, h, hh, rfl⟩
        rcases mem_zp2 x2 hl with rfl | rfl <;> rcases mem_zp2 y2 hh with rfl | rfl <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cm] <;> decide
      · rintro (rfl | hc)
        · exact ⟨1, one_mem _, 1, one_mem _, by simp [cm]⟩
        · rw [Set.mem_singleton_iff] at hc
          subst hc
          exact ⟨_, mem_zpowers _, _, mem_zpowers _, by unfold cm; decide⟩
    have set2 : {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h⁻¹} = {1, c[0, 1, 2]} := by
      rw [← set1]
      ext c
      constructor
      · rintro ⟨l, hl, h, hh, rfl⟩
        exact ⟨l, hl, h⁻¹, inv_mem hh, rfl⟩
      · rintro ⟨l, hl, h, hh, rfl⟩
        exact ⟨l, hl, h⁻¹, inv_mem hh, by rw [inv_inv]⟩
    have eq : ⁅L, H⁆ = alternatingGroup (Fin 3) := by
      apply le_antisymm
      · rw [commutator_le]
        intro a _ b _
        rw [Perm.mem_alternatingGroup, commutatorElement_def]
        simp [mul_right_comm]
      · intro g hg
        have gen : ⁅(swap 0 1 : Perm (Fin 3)), swap 0 2⁆ ∈ ⁅L, H⁆ :=
          commutator_mem_commutator (mem_zpowers _) (mem_zpowers _)
        have : ∀ g : Perm (Fin 3), Perm.sign g = 1 → g = 1 ∨
            g = ⁅(swap 0 1 : Perm (Fin 3)), swap 0 2⁆ ∨
            g = ⁅(swap 0 1 : Perm (Fin 3)), swap 0 2⁆ ^ 2 := by decide
        rcases this g (Perm.mem_alternatingGroup.1 hg) with e | e | e <;> rw [e]
        exacts [one_mem _, gen, pow_mem gen 2]
    have m : (c[0, 2, 1] : Perm (Fin 3)) ∈ ⁅L, H⁆ := by
      rw [eq, Perm.mem_alternatingGroup]; decide
    refine ⟨set1, set2, eq, m, fun h => ?_⟩
    have : (c[0, 2, 1] : Perm (Fin 3)) ∈ {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h⁻¹} := h _ m
    rw [set2] at this
    rcases this with e | e
    · exact absurd e (by decide)
    · rw [Set.mem_singleton_iff] at e; exact absurd e (by decide)
  · intro L H
    have x2 : (swap 0 1 * swap 2 3 : Perm (Fin 4)) * (swap 0 1 * swap 2 3) = 1 := by decide
    have o : orderOf (c[0, 1, 2] : Perm (Fin 4)) = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)
    have memH : ∀ h ∈ H, h = 1 ∨ h = c[0, 1, 2] ∨ h = c[0, 1, 2] ^ 2 := by
      intro h hh
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
      rw [← zpow_mod_orderOf, o]
      have h0 := Int.emod_nonneg k (show ((3 : ℕ) : ℤ) ≠ 0 by norm_num)
      have h3 := Int.emod_lt_of_pos k (show (0 : ℤ) < ((3 : ℕ) : ℤ) by norm_num)
      obtain ⟨n, hn⟩ : ∃ n, k % ((3 : ℕ) : ℤ) = n := ⟨_, rfl⟩
      rw [hn] at h0 h3 ⊢
      push_cast at h3
      interval_cases n
      exacts [Or.inl (zpow_zero _), Or.inr (Or.inl (zpow_one _)), Or.inr (Or.inr (zpow_ofNat _ 2))]
    have set1 : {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} =
        {1, swap 0 3 * swap 1 2, swap 0 2 * swap 1 3} := by
      ext c
      constructor
      · rintro ⟨l, hl, h, hh, rfl⟩
        rcases mem_zp2 x2 hl with rfl | rfl <;> rcases memH h hh with rfl | rfl | rfl <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cm] <;> decide
      · rintro (hc | hc | hc)
        · exact ⟨1, one_mem _, 1, one_mem _, by simp [cm, hc]⟩
        · subst hc
          have : (swap 0 3 * swap 1 2 : Perm (Fin 4)) = cm (swap 0 1 * swap 2 3) c[0, 1, 2] ∨
              (swap 0 3 * swap 1 2 : Perm (Fin 4)) = cm (swap 0 1 * swap 2 3) (c[0, 1, 2] ^ 2) := by
            unfold cm; decide
          rcases this with e | e
          · exact ⟨_, mem_zpowers _, _, mem_zpowers _, e⟩
          · exact ⟨_, mem_zpowers _, _, pow_mem (mem_zpowers _) 2, e⟩
        · rw [Set.mem_singleton_iff] at hc
          subst hc
          have : (swap 0 2 * swap 1 3 : Perm (Fin 4)) = cm (swap 0 1 * swap 2 3) c[0, 1, 2] ∨
              (swap 0 2 * swap 1 3 : Perm (Fin 4)) = cm (swap 0 1 * swap 2 3) (c[0, 1, 2] ^ 2) := by
            unfold cm; decide
          rcases this with e | e
          · exact ⟨_, mem_zpowers _, _, mem_zpowers _, e⟩
          · exact ⟨_, mem_zpowers _, _, pow_mem (mem_zpowers _) 2, e⟩
    have br : ∀ a b : Perm (Fin 4), cm a b = ⁅a⁻¹, b⁻¹⁆ := fun a b => by
      simp [cm, commutatorElement_def]
    have mem : ∀ c ∈ ({1, swap 0 3 * swap 1 2, swap 0 2 * swap 1 3} : Set (Perm (Fin 4))),
        c ∈ ⁅L, H⁆ := by
      intro c hc
      rw [← set1] at hc
      obtain ⟨l, hl, h, hh, rfl⟩ := hc
      rw [br]; exact commutator_mem_commutator (inv_mem hl) (inv_mem hh)
    have m3 := mem (swap 0 3 * swap 1 2) (by simp)
    have m2 := mem (swap 0 2 * swap 1 3) (by simp)
    have prod : (swap 0 1 * swap 2 3 : Perm (Fin 4)) =
        (swap 0 3 * swap 1 2) * (swap 0 2 * swap 1 3) := by decide
    have m1 : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∈ ⁅L, H⁆ := prod ▸ mul_mem m3 m2
    have eq : ⁅L, H⁆ = V4 := by
      apply le_antisymm
      · rw [commutator_le]
        intro l hl h hh
        have key : ∀ h : Perm (Fin 4), h = 1 ∨ h = c[0, 1, 2] ∨ h = c[0, 1, 2] ^ 2 →
            IsV ⁅(swap 0 1 * swap 2 3 : Perm (Fin 4)), h⁆ := by
          rintro h (rfl | rfl | rfl) <;> decide
        rcases mem_zp2 x2 hl with rfl | rfl
        · simp
        · exact key h (memH h hh)
      · rintro g (rfl | rfl | rfl | rfl)
        exacts [one_mem _, m1, m2, m3]
    refine ⟨set1, eq, m1, prod, fun h => ?_⟩
    have : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∈ {c | ∃ l ∈ L, ∃ h ∈ H, c = cm l h} := h
    rw [set1] at this
    rcases this with e | e | e
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · rw [Set.mem_singleton_iff] at e; exact absurd e (by decide)

/-! ### Exercise 8 -/

lemma part_a {G : Type*} [Group G] (H K : Subgroup G) (h : ⁅⁅H, K⁆, K⁆ = ⊥) :
    ∀ x ∈ H, ∀ c ∈ ⁅K, K⁆, x * c = c * x := by
  have h1 : ⁅⁅K, K⁆, H⁆ = ⊥ := by
    apply commutator_commutator_eq_bot_of_rotate
    · rw [commutator_comm K H]; exact h
    · exact h
  intro x hx c hc
  rw [commutator_eq_bot_iff_le_centralizer] at h1
  exact mem_centralizer_iff.1 (h1 hc) x hx

/-- x.grp.nilpotent.commutator-calculus.08.solution -/
theorem ex08 {G : Type*} [Group G] :
    (∀ H K : Subgroup G, ⁅⁅H, K⁆, K⁆ = ⊥ → ∀ x ∈ H, ∀ c ∈ ⁅K, K⁆, x * c = c * x) ∧
    (∀ K : Subgroup G, ⁅⁅(⊤ : Subgroup G), K⁆, K⁆ = ⊥ → ⁅K, K⁆ ≤ center G) ∧
    ⁅⁅(⊤ : Subgroup G), upperCentralSeries G 2⁆, upperCentralSeries G 2⁆ = ⊥ := by
  refine ⟨fun H K h => part_a H K h, fun K h c hc => ?_, ?_⟩
  · rw [mem_center_iff]
    intro g
    exact part_a ⊤ K h g (mem_top _) c hc
  · have h1 : ⁅(⊤ : Subgroup G), upperCentralSeries G 2⁆ ≤ center G := by
      rw [commutator_comm, commutator_le]
      intro a ha b _
      have := (mem_upperCentralSeries_succ_iff.1 ha) b
      rwa [upperCentralSeries_one] at this
    rw [commutator_eq_bot_iff_le_centralizer]
    intro g hg
    rw [mem_centralizer_iff]
    intro x _
    exact mem_center_iff.1 (h1 hg) x

/-! ### Exercise 9 -/

lemma commutator_mul_central {Q : Type*} [Group Q] (a b z w : Q) (hz : z ∈ center Q)
    (hw : w ∈ center Q) : ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have c1 : ∀ (a b z : Q), z ∈ center Q → ⁅a * z, b⁆ = ⁅a, b⁆ := by
    intro a b z hz
    have h := mem_center_iff.1 hz b
    simp only [commutatorElement_def, mul_inv_rev]
    rw [mul_assoc a z b, ← h]; group
  have c2 : ∀ (a b w : Q), w ∈ center Q → ⁅a, b * w⁆ = ⁅a, b⁆ := by
    intro a b w hw
    rw [← commutatorElement_inv, c1 b a w hw, commutatorElement_inv]
  rw [c1 a (b * w) z hz, c2 a b w hw]

/-- x.grp.nilpotent.commutator-calculus.09.solution -/
theorem ex09 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (A : Subgroup (MulAut G)),
      (∀ α ∈ A, ∀ n ∈ N, α n = n) → (∀ α ∈ A, ∀ g : G, g⁻¹ * α g ∈ N) →
      (∀ α ∈ A, ∀ β ∈ A, α * β = β * α) ∧
      (∀ g ∈ _root_.commutator G, ∀ α ∈ A, g⁻¹ * α g ∈ ⁅N, (⊤ : Subgroup G)⁆) ∧
      (N ≤ center G → ∀ α ∈ A, ∀ g ∈ _root_.commutator G, α g = g)) ∧
    -- (c)
    (let v : Perm (Fin 4) := swap 0 1 * swap 2 3
     let α : MulAut (Perm (Fin 4)) := MulAut.conj v
     let A : Subgroup (MulAut (Perm (Fin 4))) := zpowers α
     V4.Normal ∧ (∀ β ∈ A, ∀ n ∈ V4, β n = n) ∧ (∀ β ∈ A, ∀ g, g⁻¹ * β g ∈ V4) ∧
     (c[0, 1, 2] : Perm (Fin 4)) ∈ alternatingGroup (Fin 4) ∧
     (c[0, 1, 2] : Perm (Fin 4)) ∈ _root_.commutator (Perm (Fin 4)) ∧
     α c[0, 1, 2] = c[0, 3, 1] ∧ α c[0, 1, 2] ≠ c[0, 1, 2] ∧
     ⁅V4, (⊤ : Subgroup (Perm (Fin 4)))⁆ = V4 ∧
     (c[0, 1, 2] : Perm (Fin 4))⁻¹ * c[0, 3, 1] ∈ V4 ∧ ¬ V4 ≤ center (Perm (Fin 4))) := by
  constructor
  · intro G _ N _ A fix diff
    have b : ∀ g ∈ _root_.commutator G, ∀ α ∈ A, g⁻¹ * α g ∈ ⁅N, (⊤ : Subgroup G)⁆ := by
      intro g hg α hα
      set M : Subgroup G := ⁅N, (⊤ : Subgroup G)⁆ with hM
      let f := QuotientGroup.mk' M
      have cen : ∀ n ∈ N, f n ∈ center (G ⧸ M) := by
        intro n hn
        rw [mem_center_iff]
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
        have : ⁅f n, f x⁆ = 1 := by
          rw [← map_commutatorElement]
          change ((⁅n, x⁆ : G) : G ⧸ M) = 1
          rw [QuotientGroup.eq_one_iff]
          exact commutator_mem_commutator hn (mem_top _)
        exact (commutatorElement_eq_one_iff_mul_comm.1 this).symm
      have le : _root_.commutator G ≤ (f.comp α.toMonoidHom).eqLocus f := by
        rw [_root_.commutator_def, commutator_le]
        intro x _ y _
        change f (α ⁅x, y⁆) = f ⁅x, y⁆
        have split : ∀ x, f (α x) = f x * f (x⁻¹ * α x) := fun x => by
          rw [← map_mul, mul_inv_cancel_left]
        have e : α ⁅x, y⁆ = ⁅α x, α y⁆ := map_commutatorElement α x y
        rw [e, map_commutatorElement, map_commutatorElement, split x, split y]
        exact commutator_mul_central _ _ _ _ (cen _ (diff α hα x)) (cen _ (diff α hα y))
      have : f (α g) = f g := le hg
      exact QuotientGroup.eq.1 this.symm
    refine ⟨?_, b, ?_⟩
    · intro α hα β hβ
      apply MulEquiv.ext
      intro g
      have comm : ∀ α ∈ A, ∀ n ∈ N, (g⁻¹ * α g) * n = n * (g⁻¹ * α g) := by
        intro α hα n hn
        have hc : g * n * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hn g
        have h := fix α hα _ hc
        rw [map_mul, map_mul, map_inv, fix α hα n hn] at h
        calc (g⁻¹ * α g) * n = g⁻¹ * (α g * n * (α g)⁻¹) * α g := by group
          _ = g⁻¹ * (g * n * g⁻¹) * α g := by rw [h]
          _ = n * (g⁻¹ * α g) := by group
      have two : ∀ α ∈ A, ∀ β ∈ A, α (β g) = g * (g⁻¹ * α g) * (g⁻¹ * β g) := by
        intro α hα β hβ
        have : β g = g * (g⁻¹ * β g) := by group
        conv_lhs => rw [this]
        rw [map_mul, fix α hα _ (diff β hβ g), mul_inv_cancel_left]
      rw [MulAut.mul_apply, MulAut.mul_apply, two α hα β hβ, two β hβ α hα, mul_assoc g, mul_assoc g,
        comm α hα _ (diff β hβ g)]
    · intro hN α hα g hg
      have := b g hg α hα
      have e : ⁅N, (⊤ : Subgroup G)⁆ = ⊥ := by
        rw [commutator_eq_bot_iff_le_centralizer]
        intro n hn
        rw [mem_centralizer_iff]
        intro x _
        exact mem_center_iff.1 (hN hn) x
      rw [e, mem_bot, inv_mul_eq_one] at this
      exact this.symm
  · intro v α A
    have vmem : v ∈ V4 := mem_V4.2 (Or.inr (Or.inl rfl))
    have afix : ∀ n ∈ V4, α n = n := by
      intro n hn
      have key : ∀ n : Perm (Fin 4), IsV n →
          (swap 0 1 * swap 2 3) * n * (swap 0 1 * swap 2 3 : Perm (Fin 4))⁻¹ = n := by decide
      exact key n hn
    have adiff : ∀ g, g⁻¹ * α g ∈ V4 := by
      intro g
      have e : g⁻¹ * α g = (g⁻¹ * v * g) * v⁻¹ := by
        simp only [α, MulAut.conj_apply]; group
      rw [e]
      refine mul_mem ?_ (inv_mem vmem)
      have := (inferInstance : V4.Normal).conj_mem v vmem g⁻¹
      rwa [inv_inv] at this
    -- the automorphisms that satisfy both conditions form a subgroup
    let S : Subgroup (MulAut (Perm (Fin 4))) :=
      { carrier := {β | (∀ n ∈ V4, β n = n) ∧ (∀ g, g⁻¹ * β g ∈ V4)}
        one_mem' := ⟨fun n _ => rfl, fun g => by simp⟩
        mul_mem' := by
          rintro β γ ⟨b1, b2⟩ ⟨g1, g2⟩
          refine ⟨fun n hn => by rw [MulAut.mul_apply, g1 n hn, b1 n hn], fun g => ?_⟩
          have e : g⁻¹ * (β * γ) g = (g⁻¹ * β g) * (g⁻¹ * γ g) := by
            have : γ g = g * (g⁻¹ * γ g) := by group
            rw [MulAut.mul_apply]
            conv_lhs => rw [this]
            rw [map_mul, b1 _ (g2 g)]; group
          rw [e]; exact mul_mem (b2 g) (g2 g)
        inv_mem' := by
          rintro β ⟨b1, b2⟩
          have fixinv : ∀ n ∈ V4, β⁻¹ n = n := fun n hn => by
            conv_lhs => rw [← b1 n hn]
            exact β.symm_apply_apply n
          refine ⟨fixinv, fun g => ?_⟩
          have e : g⁻¹ * β⁻¹ g = (g⁻¹ * β g)⁻¹ := by
            have h1 : β⁻¹ g = g * (g⁻¹ * β g)⁻¹ := by
              have : β (g * (g⁻¹ * β g)⁻¹) = g := by
                rw [map_mul, b1 _ (inv_mem (b2 g))]; group
              conv_lhs => rw [← this]
              exact β.symm_apply_apply _
            rw [h1, inv_mul_cancel_left]
          rw [e]; exact inv_mem (b2 g) }
    have le : A ≤ S := (zpowers_le).2 ⟨afix, adiff⟩
    have img : α c[0, 1, 2] = c[0, 3, 1] := by
      simp only [α, v, MulAut.conj_apply]; decide
    have comm : (c[0, 1, 2] : Perm (Fin 4)) ∈ _root_.commutator (Perm (Fin 4)) := by
      have : ∃ a b : Perm (Fin 4), ⁅a, b⁆ = c[0, 1, 2] := by decide
      obtain ⟨a, b, e⟩ := this
      rw [← e, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    have eqV : ⁅V4, (⊤ : Subgroup (Perm (Fin 4)))⁆ = V4 := by
      apply le_antisymm (commutator_le_left _ _)
      intro g hg
      have key : ∀ g : Perm (Fin 4), IsV g → ∃ n : Perm (Fin 4), IsV n ∧ ∃ h, ⁅n, h⁆ = g := by
        decide
      obtain ⟨n, hn, h, e⟩ := key g hg
      rw [← e]
      exact commutator_mem_commutator (mem_V4.2 hn) (mem_top _)
    refine ⟨inferInstance, fun β hβ => (le hβ).1, fun β hβ => (le hβ).2,
      by rw [Perm.mem_alternatingGroup]; decide, comm, img,
      by rw [img]; decide, eqV, mem_V4.2 (by decide), ?_⟩
    intro h
    have := mem_center_iff.1 (h vmem) c[0, 1, 2]
    simp only [v] at this
    exact absurd this (by decide)

/-! ### Exercises 10 and 11 -/

/-- x.grp.nilpotent.commutator-calculus.10.solution -/
theorem ex10 (G : Type*) [Group G] :
    ((∀ a ∈ _root_.commutator G, ∀ b ∈ _root_.commutator G, a * b = b * a) →
      ∀ x y z : G, jac x y z = 1) ∧
    (∀ x y z : G, jac x y z ∈ Subgroup.derivedSeries G 2) := by
  refine ⟨fun h x y z => Arche.Lessons.Sol.L6.B11.jac_of_meta h x y z, fun x y z => ?_⟩
  let D := Subgroup.derivedSeries G 2
  have : D.Normal := Subgroup.derivedSeries_normal G 2
  let f := QuotientGroup.mk' D
  have top : (⊤ : Subgroup G).map f = ⊤ :=
    map_top_of_surjective f (QuotientGroup.mk'_surjective D)
  have img : (_root_.commutator G).map f = _root_.commutator (G ⧸ D) := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator, top]
  have hmeta : Arche.Lessons.Sol.L6.B11.Meta (G ⧸ D) := by
    intro a ha b hb
    rw [← img] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have m : ⁅a', b'⁆ ∈ D := by
      change ⁅a', b'⁆ ∈ Subgroup.derivedSeries G 2
      rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
      exact commutator_mem_commutator ha' hb'
    have : f ⁅a', b'⁆ = 1 := (QuotientGroup.eq_one_iff _).2 m
    rw [map_commutatorElement] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have := Arche.Lessons.Sol.L6.B11.jac_of_meta hmeta (f x) (f y) (f z)
  have hom : f (jac x y z) = jac (f x) (f y) (f z) := by
    simp only [jac, cm, map_mul, map_inv]
  rw [← hom] at this
  exact (QuotientGroup.eq_one_iff _).1 this

/-- x.grp.nilpotent.commutator-calculus.11.solution -/
theorem ex11 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 24 → ∀ x y z : G, jac x y z = 1) ∧
    Nat.card (Perm (Fin 4)) = 24 ∧ (∃ x y z : Perm (Fin 4), jac x y z ≠ 1) := by
  refine ⟨fun G _ _ h x y z => Arche.Lessons.Sol.L6.B11.jac_of_meta
      (Arche.Lessons.Sol.L6.B11.meta_of_card_lt h) x y z, ?_,
    c[0, 1, 2, 3], c[0, 1, 2, 3], swap 0 3, by decide⟩
  rw [Nat.card_eq_fintype_card]; rfl

end Arche.Lessons.Sol.L6.B20
