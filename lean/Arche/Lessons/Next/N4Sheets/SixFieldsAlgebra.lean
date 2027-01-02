import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Arche.Lessons.Next.N4Sheets.Cubic

set_option autoImplicit false

/-! `top.sheets.six-fields`, part (a): the fields between `ℂ(u³ + 1/u³)` and `ℂ(u)` belong to the
subgroups of the group `G` of the six maps. The coverings are in `SixFields.lean`. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.SixFieldsAlgebra
open Set Topology IntermediateField
open Arche.Lessons.Next.N4Sheets.Cubic hiding r
open DihedralGroup (r sr)

/-! ### The six subgroups -/

/-- The two maps `u` and `ω^k/u`. -/
def refl (k : ZMod 3) : Subgroup G where
  carrier := {1, sr (-k)}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact .inl rfl
    · exact .inr (one_mul _)
    · exact .inr (mul_one _)
    · exact .inl (DihedralGroup.sr_mul_self _)
  inv_mem' := by rintro _ (rfl | rfl); exacts [.inl inv_one, .inr rfl]

/-- The three maps `u`, `ωu`, `ω²u`. -/
def rot : Subgroup G where
  carrier := range r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

lemma mem_refl {k : ZMod 3} {a : G} : a ∈ refl k ↔ a = 1 ∨ a = sr (-k) := Iff.rfl
lemma mem_rot {a : G} : a ∈ rot ↔ ∃ i, r i = a := Iff.rfl
lemma r_inj : Function.Injective (r : ZMod 3 → G) := fun _ _ h => by injection h

lemma card_G : Nat.card G = 6 := DihedralGroup.nat_card
lemma card_refl (k : ZMod 3) : Nat.card (refl k) = 2 := by
  change Nat.card ({1, sr (-k)} : Set G) = 2
  rw [Nat.card_coe_set_eq, ncard_pair]
  intro h
  cases h
lemma card_rot : Nat.card rot = 3 := by
  change Nat.card (range (r : ZMod 3 → G)) = 3
  rw [Nat.card_coe_set_eq, ← image_univ, ncard_image_of_injective _ r_inj, ncard_univ, Nat.card_zmod]

lemma generate : ∀ i : ZMod 3, i ≠ 0 → ∀ j, j = 0 ∨ j = i ∨ j = i + i := by decide

/-- There are no other subgroups. -/
lemma subgroups (H : Subgroup G) : H = ⊥ ∨ (∃ k, H = refl k) ∨ H = rot ∨ H = ⊤ := by
  by_cases hr : ∃ i ≠ 0, r i ∈ H
  · obtain ⟨i, hi, hm⟩ := hr
    have all (j) : r j ∈ H := by
      rcases generate i hi j with rfl | rfl | rfl
      exacts [H.one_mem, hm, H.mul_mem hm hm]
    by_cases hs : ∃ j, sr j ∈ H
    · obtain ⟨j, hj⟩ := hs
      refine .inr (.inr (.inr (H.eq_top_iff'.2 ?_)))
      rintro (l | l)
      · exact all l
      · have : sr j * r (l - j) ∈ H := H.mul_mem hj (all _)
        rwa [DihedralGroup.sr_mul_r, add_sub_cancel] at this
    · push Not at hs
      refine .inr (.inr (.inl (Subgroup.ext ?_)))
      rintro (l | l)
      · exact ⟨fun _ => ⟨l, rfl⟩, fun _ => all l⟩
      · exact ⟨fun h => absurd h (hs l), fun ⟨_, h⟩ => by cases h⟩
  · push Not at hr
    have zero {i} (h : r i ∈ H) : i = 0 := by by_contra h0; exact hr i h0 h
    by_cases hs : ∃ j, sr j ∈ H
    · obtain ⟨j, hj⟩ := hs
      refine .inr (.inl ⟨-j, Subgroup.ext ?_⟩)
      have m (a : G) : a ∈ refl (-j) ↔ a = 1 ∨ a = sr j := by rw [mem_refl, neg_neg]
      refine fun a => Iff.trans ?_ (m a).symm
      revert a
      rintro (l | l)
      · refine ⟨fun h => .inl (by rw [zero h]; rfl), ?_⟩
        rintro (h | h)
        · rw [h]; exact H.one_mem
        · cases h
      · constructor
        · intro h
          have : sr j * sr l ∈ H := H.mul_mem hj h
          rw [DihedralGroup.sr_mul_sr] at this
          rw [sub_eq_zero.1 (zero this)]
          exact .inr rfl
        · rintro (h | h)
          · cases h
          · rw [h]; exact hj
    · push Not at hs
      refine .inl ((Subgroup.eq_bot_iff_forall H).2 ?_)
      rintro (l | l) h
      · rw [zero h]; rfl
      · exact absurd h (hs l)

/-- The list of the six subgroups. -/
def six : ZMod 3 ⊕ Fin 3 → Subgroup G
  | .inl k => refl k
  | .inr 0 => ⊥
  | .inr 1 => rot
  | .inr 2 => ⊤

lemma card_six : ∀ x, Nat.card (six x) = Sum.elim (fun _ => 2) ![1, 3, 6] x
  | .inl k => card_refl k
  | .inr 0 => Subgroup.card_bot
  | .inr 1 => card_rot
  | .inr 2 => Subgroup.card_top.trans card_G

lemma six_bij : Function.Bijective six := by
  constructor
  · intro a b h
    have e := (card_six a).symm.trans ((congrArg (fun H : Subgroup G => Nat.card H) h).trans
      (card_six b))
    rcases a with a | a <;> rcases b with b | b
    · have : sr (-a) ∈ refl b := (show refl a = refl b from h) ▸ .inr rfl
      rcases this with e | e
      · cases e
      · injection e with e; rw [neg_inj.1 e]
    · fin_cases b <;> simp at e
    · fin_cases a <;> simp at e
    · fin_cases a <;> fin_cases b <;> first | rfl | simp at e
  · intro H
    rcases subgroups H with rfl | ⟨k, rfl⟩ | rfl | rfl
    exacts [⟨.inr 0, rfl⟩, ⟨.inl k, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inr 2, rfl⟩]

lemma card_subgroups : Nat.card (Subgroup G) = 6 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ six_bij)]; simp

/-! ### Step 1 -/

/-- The field `ℂ(u)`. -/
abbrev L := RatFunc ℂ
abbrev X : L := RatFunc.X
abbrev c : ℂ →+* L := algebraMap ℂ L
/-- `w = u³ + 1/u³`. -/
def W : L := X ^ 3 + 1 / X ^ 3
abbrev K : IntermediateField ℂ L := ℂ⟮W⟯

lemma X_ne : X ≠ 0 := RatFunc.X_ne_zero
lemma c_ne (i : ZMod 3) : c (w i) ≠ 0 := (map_ne_zero _).2 (w_ne i)
lemma c_cube (i : ZMod 3) : c (w i) ^ 3 = 1 := by rw [← map_pow, w_cube, map_one]

/-- What the map takes `u` to; the function `F` goes to `F ∘ a⁻¹`. -/
def image : G → L
  | .r i => c (w (-i)) * X
  | .sr i => (c (w i) * X)⁻¹

lemma image_transcendental (a : G) : Transcendental ℂ (image a) := by
  have hX : Transcendental ℂ X := RatFunc.transcendental_X
  have mul (i : ZMod 3) : Transcendental ℂ (c (w i) * X) := fun h => hX (by
    have := (isAlgebraic_algebraMap (R := ℂ) (A := L) (w i)⁻¹).mul h
    rwa [map_inv₀, inv_mul_cancel_left₀ (c_ne i)] at this)
  rcases a with i | i
  · exact mul _
  · exact fun h => mul i (by simpa [image] using h.inv)

lemma ext_hom {φ ψ : L →ₐ[ℂ] L} (h : φ X = ψ X) (x : L) : φ x = ψ x := by
  have hx : x ∈ ℂ⟮X⟯ := RatFunc.adjoin_X (K := ℂ) ▸ mem_top
  induction hx using adjoin_induction with
  | mem x hx => rw [mem_singleton_iff.1 hx]; exact h
  | algebraMap x => rw [φ.commutes, ψ.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- The substitution. -/
def sub (a : G) : L →ₐ[ℂ] L :=
  RatFunc.liftAlgHom (Polynomial.aeval (image a)) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_iff_injective.1 (image_transcendental a)))

lemma sub_X (a : G) : sub a X = image a := by
  have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (image a))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.1 (image_transcendental a))) Polynomial.X 1
  simpa [sub, RatFunc.algebraMap_X] using this

lemma sub_W (a : G) : sub a W = W := by
  have h := X_ne
  rw [W, map_add, map_div₀, map_one, map_pow, sub_X]
  rcases a with i | i
  · change (c (w (-i)) * X) ^ 3 + 1 / (c (w (-i)) * X) ^ 3 = _
    rw [mul_pow, c_cube, one_mul]
  · change ((c (w i) * X)⁻¹) ^ 3 + 1 / ((c (w i) * X)⁻¹) ^ 3 = _
    rw [inv_pow, mul_pow, c_cube, one_mul, one_div, inv_inv, one_div, add_comm]

/-- The substitutions fix `w`, so they fix `K`. -/
lemma sub_K (a : G) (x : K) : sub a x = x := by
  obtain ⟨x, hx⟩ := x
  change sub a x = x
  induction hx using adjoin_induction with
  | mem x hx => rw [mem_singleton_iff.1 hx]; exact sub_W a
  | algebraMap x => exact (sub a).commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

def subK : G →* (L →ₐ[K] L) where
  toFun a := { (sub a).toRingHom with commutes' := sub_K a }
  map_one' := AlgHom.ext fun x => ext_hom (φ := sub 1) (ψ := .id ℂ L) (by
    rw [sub_X]; change c (w (-0)) * X = X; simp) x
  map_mul' a b := AlgHom.ext fun x => ext_hom (φ := sub (a * b)) (ψ := (sub a).comp (sub b)) (by
    have h := X_ne
    rw [AlgHom.comp_apply, sub_X, sub_X]
    have cc (j) : sub a (c (w j)) = c (w j) := (sub a).commutes _
    have cn (i j) : c (w (i - j)) = c (w i) / c (w j) := by rw [w_sub, map_div₀]
    have cz : c (w 0) = 1 := by simp
    rcases a with i | i <;> rcases b with j | j
    · change c (w (-(i + j))) * X = sub _ (c (w (-j)) * X)
      rw [map_mul, cc, sub_X]
      change _ = c (w (-j)) * (c (w (-i)) * X)
      rw [neg_add, w_add, map_mul]; ring
    · change (c (w (j - i)) * X)⁻¹ = sub _ ((c (w j) * X)⁻¹)
      rw [map_inv₀, map_mul, cc, sub_X]
      change _ = (c (w j) * (c (w (-i)) * X))⁻¹
      rw [sub_eq_add_neg, w_add, map_mul, mul_assoc]
    · change (c (w (i + j)) * X)⁻¹ = sub _ (c (w (-j)) * X)
      rw [map_mul, cc, sub_X]
      change _ = c (w (-j)) * (c (w i) * X)⁻¹
      have := c_ne i; have := c_ne j
      rw [w_add, map_mul, ← zero_sub, cn, cz]; field_simp
    · change c (w (-(j - i))) * X = sub _ ((c (w j) * X)⁻¹)
      rw [map_inv₀, map_mul, cc, sub_X]
      change _ = (c (w j) * (c (w i) * X)⁻¹)⁻¹
      have := c_ne i; have := c_ne j
      rw [neg_sub, cn]; field_simp) x

/-- The six substitutions as automorphisms of `L` over `K`. -/
def ρ : G →* Gal(L/K) := (AlgEquiv.algHomUnitsEquiv K L).toMonoidHom.comp subK.toHomUnits

lemma ρ_apply (a : G) (x : L) : ρ a x = sub a x := rfl

/-- The substitutions are different. -/
lemma ρ_inj : Function.Injective ρ := by
  refine (injective_iff_map_eq_one ρ).2 fun a ha => ?_
  have h : image a = X := by rw [← sub_X, ← ρ_apply, ha]; rfl
  have hc {z t : ℂ} (h : c z = c t) : z = t := (algebraMap ℂ L).injective h
  rcases a with i | i
  · have : c (w (-i)) = c (w 0) := by
      rw [w_zero, map_one]; exact (mul_eq_right₀ X_ne).1 h
    rw [neg_eq_zero.1 (w_inj (hc this))]; rfl
  · have h : (c (w i) * X)⁻¹ = X := h
    rw [inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ X_ne] at h
    have := (isAlgebraic_algebraMap (R := ℂ) (A := L) (w i)⁻¹)
    refine absurd (IsAlgebraic.of_pow (n := 2) (by norm_num) ?_) (RatFunc.transcendental_X (K := ℂ))
    convert this using 1
    rw [map_inv₀]
    refine (mul_eq_one_iff_eq_inv₀ (c_ne i)).1 ?_
    linear_combination h

/-- If `u` is a root of a monic polynomial of degree `n` over `F`, then `[L : F] ≤ n`. -/
lemma degree_le (F : IntermediateField ℂ L) (p : Polynomial F) (hp : p.Monic)
    (h0 : Polynomial.aeval X p = 0) :
    FiniteDimensional F L ∧ Module.finrank F L ≤ p.natDegree := by
  have int : IsIntegral F X := ⟨p, hp, h0⟩
  have top : F⟮X⟯ = ⊤ := RatFunc.IntermediateField.adjoin_X F
  have fin := adjoin.finiteDimensional int
  have rank := adjoin.finrank int
  rw [top] at fin rank
  rw [finrank_top'] at rank
  refine ⟨Module.Finite.equiv (topEquiv (F := F) (E := L)).toLinearEquiv, ?_⟩
  rw [rank]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F X h0) hp.ne_zero

lemma gen_mem (z : L) : z ∈ ℂ⟮z⟯ := mem_adjoin_simple_self ℂ z

open Polynomial in
/-- `u` is a root of `T⁶ - wT³ + 1`. -/
lemma over_K : FiniteDimensional K L ∧ Module.finrank K L ≤ 6 := by
  let W' : K := ⟨W, gen_mem W⟩
  have d : (Polynomial.X ^ 6 - Polynomial.C W' * Polynomial.X ^ 3 + 1 : K[X]).natDegree = 6 := by
    compute_degree!
  have m : (Polynomial.X ^ 6 - Polynomial.C W' * Polynomial.X ^ 3 + 1 : K[X]).Monic := by
    monicity!
  rw [← d]
  refine degree_le K _ m ?_
  have h := X_ne
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
  change SixFieldsAlgebra.X ^ 6 - W * SixFieldsAlgebra.X ^ 3 + 1 = 0
  unfold W; field_simp; ring

instance : FiniteDimensional K L := over_K.1

/-- By Artin's theorem the degree over the fixed field is the order of the group. -/
lemma degree_six : Module.finrank K L = 6 ∧ Nat.card Gal(L/K) = 6 := by
  have h1 : 6 ≤ Nat.card Gal(L/K) := card_G ▸ Nat.card_le_card_of_injective ρ ρ_inj
  have h2 := finrank_fixedField_eq_card (⊤ : Subgroup Gal(L/K))
  rw [Subgroup.card_top] at h2
  have h3 := Module.finrank_mul_finrank K (fixedField (⊤ : Subgroup Gal(L/K))) L
  have h4 := over_K.2
  have h5 : 0 < Module.finrank K (fixedField (⊤ : Subgroup Gal(L/K))) := Module.finrank_pos
  rw [h2] at h3
  constructor <;> nlinarith

instance galois : IsGalois K L :=
  IsGalois.of_card_aut_eq_finrank K L (degree_six.2.trans degree_six.1.symm)

def ρIso : G ≃* Gal(L/K) := MulEquiv.ofBijective ρ
  ((Nat.bijective_iff_injective_and_card _).2 ⟨ρ_inj, card_G.trans degree_six.2.symm⟩)

/-- The field `L^H`. -/
def fixed (H : Subgroup G) : IntermediateField K L := fixedField (H.map ρ)

lemma card_map (H : Subgroup G) : Nat.card (H.map ρ) = Nat.card H :=
  Nat.card_congr (H.equivMapOfInjective ρ ρ_inj).toEquiv.symm

lemma mem_fixed {H : Subgroup G} {x : L} : x ∈ fixed H ↔ ∀ a ∈ H, sub a x = x := by
  rw [fixed, mem_fixedField_iff]
  exact ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩

lemma fixed_top (H : Subgroup G) : Module.finrank (fixed H) L = Nat.card H :=
  (finrank_fixedField_eq_card _).trans (card_map H)

/-- `[L^H : K]` is the index of `H`. -/
lemma fixed_degree (H : Subgroup G) : Module.finrank K (fixed H) = H.index := by
  have h := Module.finrank_mul_finrank K (fixed H) L
  rw [fixed_top, degree_six.1] at h
  have h' := H.index_mul_card
  rw [card_G] at h'
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans h'.symm)

/-- The correspondence between subgroups and fields in between. -/
lemma fixed_bij : Function.Bijective fixed := by
  have e : fixed = fun H => IsGalois.intermediateFieldEquivSubgroup.symm
      (OrderDual.toDual (ρIso.mapSubgroup H)) := rfl
  rw [e]
  exact IsGalois.intermediateFieldEquivSubgroup.symm.bijective.comp
    (OrderDual.toDual.bijective.comp ρIso.mapSubgroup.bijective)

/-- A function `z` that `H` fixes, such that `u` has a degree `≤ |H|` over `ℂ(z)`, generates `L^H`. -/
lemma table (H : Subgroup G) (z : L) (hz : ∀ a ∈ H, sub a z = z) (p : Polynomial ℂ⟮z⟯) (hp : p.Monic)
    (h0 : Polynomial.aeval X p = 0) (d : p.natDegree = Nat.card H) :
    (fixed H).restrictScalars ℂ = ℂ⟮z⟯ := by
  obtain ⟨fin, le⟩ := degree_le _ p hp h0
  symm
  refine eq_of_le_of_finrank_le' ?_ ?_
  · rw [adjoin_simple_le_iff]; exact mem_fixed.2 hz
  · refine le.trans (d.trans ?_).le
    exact (fixed_top H).symm

lemma sub_refl (k : ZMod 3) : sub (sr (-k)) (c (w k) * X) = (c (w k) * X)⁻¹ := by
  rw [map_mul, (sub _).commutes, sub_X]
  change c (w k) * (c (w (-k)) * X)⁻¹ = _
  have h := X_ne; have := c_ne k
  rw [← zero_sub, w_sub, w_zero, map_div₀, map_one]
  field_simp
  have := c_cube k
  linear_combination this

open Polynomial in
lemma field_bot : (fixed ⊥).restrictScalars ℂ = ℂ⟮SixFieldsAlgebra.X⟯ := by
  refine table ⊥ _ ?_ (Polynomial.X - Polynomial.C ⟨SixFieldsAlgebra.X, gen_mem _⟩) (monic_X_sub_C _) ?_ ?_
  · intro a ha
    rw [Subgroup.mem_bot.1 ha]
    exact congrArg (fun φ : L →ₐ[K] L => φ SixFieldsAlgebra.X) subK.map_one
  · simp only [map_sub, aeval_X, aeval_C]; exact sub_self _
  · rw [natDegree_X_sub_C, Subgroup.card_bot]

open Polynomial in
lemma field_refl (k : ZMod 3) : (fixed (refl k)).restrictScalars ℂ =
    ℂ⟮c (w k) * SixFieldsAlgebra.X + 1 / (c (w k) * SixFieldsAlgebra.X)⟯ := by
  set z := c (w k) * SixFieldsAlgebra.X + 1 / (c (w k) * SixFieldsAlgebra.X) with hz
  let z' : ℂ⟮z⟯ := ⟨z, gen_mem _⟩
  let k' : ℂ⟮z⟯ := algebraMap ℂ _ (w (-k))
  have d : (Polynomial.X ^ 2 - Polynomial.C (z' * k') * Polynomial.X + Polynomial.C (k' ^ 2) :
      ℂ⟮z⟯[X]).natDegree = 2 := by compute_degree!
  refine table (refl k) z ?_ _ (by monicity!) ?_ (d.trans (card_refl k).symm)
  · rintro a (rfl | rfl)
    · exact congrArg (fun φ : L →ₐ[K] L => φ z) subK.map_one
    · rw [hz, map_add, map_div₀, map_one, sub_refl]
      simp only [one_div, inv_inv]
      exact add_comm _ _
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    change SixFieldsAlgebra.X ^ 2 - z * c (w (-k)) * SixFieldsAlgebra.X + c (w (-k)) ^ 2 = 0
    have h := X_ne; have := c_ne k
    rw [hz, ← zero_sub, w_sub, w_zero, map_div₀, map_one]
    field_simp
    ring

open Polynomial in
lemma field_rot : (fixed rot).restrictScalars ℂ = ℂ⟮SixFieldsAlgebra.X ^ 3⟯ := by
  refine table rot _ ?_ (Polynomial.X ^ 3 - Polynomial.C ⟨SixFieldsAlgebra.X ^ 3, gen_mem _⟩)
    (monic_X_pow_sub_C _ (by norm_num)) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    rw [map_pow, sub_X]
    change (c (w (-i)) * SixFieldsAlgebra.X) ^ 3 = _
    rw [mul_pow, c_cube, one_mul]
  · simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
  · rw [natDegree_X_pow_sub_C, card_rot]

lemma field_top : fixed ⊤ = ⊥ := by
  rw [fixed, ← fixedField_top_eq]
  congr 1
  exact Subgroup.map_top_of_surjective _ ρIso.surjective
where fixedField_top_eq : fixedField (⊤ : Subgroup Gal(L/K)) = ⊥ := IsGalois.fixedField_top

end Arche.Lessons.Next.N4Sheets.SixFieldsAlgebra
