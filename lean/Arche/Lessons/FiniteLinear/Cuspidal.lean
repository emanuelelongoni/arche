import Arche.Lessons.FiniteLinear.SupportB
import Arche.Lessons.FiniteLinear.Classes

/-!
# Cuspidal representations (`grp.finite-linear.cuspidal`)
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Cuspidal
open Representation hiding ind
open Matrix Module _root_.Arche.Lessons.Induction.Support SupportB Setting
  Classes
open scoped Classical ComplexConjugate
attribute [local instance 2000] Fintype.ofFinite

section General
variable {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]

/-- The elements `g` with `g x g⁻¹ = y` form a coset of the centraliser of `x`, or there are none. -/
lemma card_carry (x y : G) : ((Finset.univ.filter fun g : G => y = g * x * g⁻¹).card : ℂ) =
    if IsConj x y then (Nat.card (Subgroup.centralizer {x}) : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨c, hc⟩ := isConj_iff.mp h
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    congr 1
    refine Nat.card_congr ⟨fun g => ⟨c⁻¹ * g.1, ?_⟩, fun g => ⟨c * g.1, ?_⟩, fun g => ?_, fun g => ?_⟩
    · have := g.2.symm.trans hc.symm
      rw [mul_inv_eq_iff_eq_mul] at this
      refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      change c⁻¹ * g.1 * x = x * (c⁻¹ * g.1)
      rw [mul_assoc, this]
      simp [mul_assoc]
    · have : g.1 * x = x * g.1 := Subgroup.mem_centralizer_singleton_iff.mp g.2
      rw [← hc, eq_mul_inv_iff_mul_eq]
      simp [mul_assoc, this]
    · simp
    · simp
  · rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ e
      exact h (isConj_iff.mpr ⟨g, e.symm⟩)

/-- The formula for the induced character, with the centraliser of `x` and the elements of the
subgroup that are conjugate to `x`. -/
lemma ind_class (i : H →* G) (φ : H → ℂ) (x : G) :
    ind i φ x = (Nat.card H : ℂ)⁻¹ * (Nat.card (Subgroup.centralizer {x}) : ℂ) *
      ∑ h : H, if IsConj x (i h) then φ h else 0 := by
  unfold Induction.Support.ind
  rw [Finset.sum_comm, mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_carry]
  split_ifs <;> simp

/-- The same, with the conjugates in the subgroup described by `P`. -/
lemma ind_val {i : H →* G} {φ : H → ℂ} {x : G} {P : H → Prop} [DecidablePred P] {n : ℕ} {S : ℂ}
    (hP : ∀ h, IsConj x (i h) ↔ P h) (hn : Nat.card (Subgroup.centralizer {x}) = n)
    (hS : ∑ h, (if P h then φ h else 0) = S) :
    ind i φ x = (Nat.card H : ℂ)⁻¹ * n * S := by
  rw [ind_class, hn, ← hS]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
  by_cases p : P h
  · rw [ite_eq_left p, ite_eq_left ((hP h).mpr p)]
  · rw [ite_eq_right p, ite_eq_right fun q => p ((hP h).mp q)]

/-- Without conjugates in the subgroup the value is `0`. -/
lemma ind_none {i : H →* G} {φ : H → ℂ} {x : G} (hP : ∀ h, ¬ IsConj x (i h)) : ind i φ x = 0 := by
  rw [ind_class, Finset.sum_eq_zero fun h _ => ite_eq_right (hP h), mul_zero]

end General

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The inclusion of `F ∖ {0}` in `E ∖ {0}`. -/
def inc (F E : Type*) [Field F] [Field E] [Algebra F E] : Fˣ →* Eˣ :=
  Units.map (algebraMap F E).toMonoidHom

lemma inc_injective : Function.Injective (inc F E) :=
  Units.map_injective (algebraMap F E).injective

/-- The group `ZU`: the pair `(a, x)` stands for the matrix `a u(x)`. -/
def zu (F : Type*) [Field F] : Fˣ × Multiplicative F →* GL (Fin 2) F where
  toFun p := sc p.1 * uni p.2.toAdd
  map_one' := gl_ext (by simp [one_fin_two])
  map_mul' p r := gl_ext (by simp [mul_add]; ring_nf)

lemma zu_val (a : Fˣ) (x : F) : (zu F (a, .ofAdd x)).val = !![(a : F), a * x; 0, (a : F)] := by
  simp [zu]

lemma zu_injective : Function.Injective (zu F) := by
  rintro ⟨a, x⟩ ⟨c, y⟩ h
  have h := congrArg Units.val h
  rw [show x = .ofAdd x.toAdd from rfl, show y = .ofAdd y.toAdd from rfl, zu_val, zu_val] at h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h0 h1
  obtain rfl : a = c := Units.ext h0
  rw [mul_right_inj' a.ne_zero] at h1
  exact Prod.ext rfl h1

lemma zu_range : Set.range (zu F) = {g | ∃ z ∈ Z F, ∃ u ∈ U F, z * u = g} := by
  ext g
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨x, rfl⟩, rfl⟩; exact ⟨(a, x), rfl⟩

lemma mz_injective (b : Basis (Fin 2) F E) : Function.Injective (mz b) := fun _ _ h =>
  Units.ext (Algebra.leftMulMatrix_injective b (congrArg Units.val h))

lemma mz_inc (b : Basis (Fin 2) F E) (a : Fˣ) : mz b (inc F E a) = sc a := by
  apply gl_ext
  change Algebra.leftMulMatrix b (algebraMap F E a) = _
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The character `ω(a u(x)) = θ(a) ψ(x)` of `ZU`. -/
def om (θ : Eˣ →* ℂˣ) (ψ : Multiplicative F →* ℂˣ) : Fˣ × Multiplicative F →* ℂˣ :=
  (θ.comp (inc F E)).coprod ψ

section Finite
variable [Finite F]

/-- As `|F| > 1`, the additive group has a character that is not trivial. -/
lemma exists_psi (F : Type*) [Field F] [Finite F] : ∃ ψ : Multiplicative F →* ℂˣ, ψ ≠ 1 := by
  have : 1 < Nat.card (Multiplicative F →* ℂˣ) := by
    rw [card_dual]; exact Finite.one_lt_card (α := F)
  have : Nontrivial (Multiplicative F →* ℂˣ) := (Finite.one_lt_card_iff_nontrivial).mp this
  exact exists_ne 1

/-- A nontrivial character of the additive group. -/
def psi (F : Type*) [Field F] [Finite F] : Multiplicative F →* ℂˣ := (exists_psi F).choose

lemma sum_psi : ∑ x : F, (if x ≠ 0 then (psi F (.ofAdd x) : ℂ) else 0) = -1 := by
  have h : ∑ x : F, (psi F (.ofAdd x) : ℂ) = 0 :=
    (sum_ch (psi F)).trans (ite_eq_right (exists_psi F).choose_spec)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)] at h
  rw [← Finset.sum_filter, Finset.filter_ne' _ 0]
  simp only [ofAdd_zero, map_one, Units.val_one] at h
  linear_combination h

variable [Finite E]

/-- The function `Ind_{ZU} ω - Ind_K θ`. -/
def cus (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) : GL (Fin 2) F → ℂ :=
  ind (zu F) (fun p => (om θ (psi F) p : ℂ)) - ind (mz b) (fun z => (θ z : ℂ))

/-- A class function that has the values in the table. -/
structure Tab (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) (f : GL (Fin 2) F → ℂ) : Prop where
  cls : ∀ g x, f (g * x * g⁻¹) = f x
  sc : ∀ a, f (sc a) = (Nat.card F - 1) * θ (inc F E a)
  uu : ∀ a, f (uu a) = -θ (inc F E a)
  dg : ∀ a c, a ≠ c → f (dg a c) = 0
  mz : ∀ z, Out F z → f (mz b z) = -θ z - θ (z ^ Nat.card F)


/-! ### Step 1: the values -/

lemma chars_lin {H : Type*} [Group H] (χ : H →* ℂˣ) : (fun h => (χ h : ℂ)) ∈ Chars ℂ H := by
  have : (fun h => (χ h : ℂ)) = (lin χ).character := by ext h; simp
  rw [this]; exact char_mem _

lemma cus_virt (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) : cus b θ ∈ Virt ℂ (GL (Fin 2) F) :=
  sub_mem (chars_virt (chars_ind _ (chars_lin _))) (chars_virt (chars_ind _ (chars_lin _)))

omit [Finite F] in
lemma zu_zero (a : Fˣ) : zu F (a, 1) = sc a := gl_ext (by simp [zu])

omit [Finite F] [Finite E] [Field E] [Algebra F E] in
lemma zu_ns {a : Fˣ} {x : F} (hx : x ≠ 0) : ¬ ∃ c, zu F (a, .ofAdd x) = sc c := fun ⟨c, h⟩ => by
  have := congrArg (fun x : GL (Fin 2) F => x.val 0 1) h
  simp only [zu_val] at this
  simp [hx] at this

omit [Finite F] in
lemma sc_zu (a : Fˣ) (p : Fˣ × Multiplicative F) : IsConj (sc a) (zu F p) ↔ p = (a, 1) := by
  rw [sc_conj, ← zu_zero, zu_injective.eq_iff]

omit [Finite F] in
lemma uu_zu (a c : Fˣ) (x : F) : IsConj (uu a) (zu F (c, .ofAdd x)) ↔ c = a ∧ x ≠ 0 := by
  by_cases hx : x = 0
  · subst hx
    rw [show (Multiplicative.ofAdd (0 : F)) = 1 from rfl, zu_zero, isConj_comm, sc_conj]
    exact iff_of_false (fun h => uu_ns a ⟨c, h⟩) (fun h => h.2 rfl)
  · rw [conj_iff (uu_ns a) (zu_ns hx), charpoly_iff]
    simp only [trace_fin_two, det_fin_two, uu_val, zu_val]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero,
      sub_zero]
    constructor
    · rintro ⟨s, p⟩
      have : ((c : F) - a) * (c - a) = 0 := by linear_combination (-(c : F)) * s + p
      exact ⟨Units.ext (sub_eq_zero.mp (mul_self_eq_zero.mp this)), hx⟩
    · rintro ⟨rfl, _⟩; exact ⟨rfl, rfl⟩

omit [Finite F] in
lemma dg_zu {a d : Fˣ} (h : a ≠ d) (p : Fˣ × Multiplicative F) : ¬ IsConj (dg a d) (zu F p) := by
  obtain ⟨c, x⟩ := p
  intro k
  obtain ⟨s, p⟩ := conj_inv k
  rw [show x = .ofAdd x.toAdd from rfl, zu_val] at s p
  simp only [trace_fin_two, det_fin_two, dg_val] at s p
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero,
      sub_zero] at s p
  have h1 : ((a : F) - c) * (a - c) = 0 := by linear_combination (a : F) * s - p
  have h2 : ((d : F) - c) * (d - c) = 0 := by linear_combination (d : F) * s - p
  exact h (Units.ext ((sub_eq_zero.mp (mul_self_eq_zero.mp h1)).trans
    (sub_eq_zero.mp (mul_self_eq_zero.mp h2)).symm))

omit [Finite F] in
lemma zu_B (p : Fˣ × Multiplicative F) : zu F p ∈ B F := by
  obtain ⟨c, x⟩ := p
  rw [show x = .ofAdd x.toAdd from rfl, mem_B, zu_val]; simp

omit [Finite E] in
/-- The elements of `K` outside `Z` have no eigenvalue in `F`, so an element of `B` that is not
scalar has no conjugate in `K`. -/
lemma ns_mz (b : Basis (Fin 2) F E) {x : GL (Fin 2) F} (hx : x ∈ B F) (h : ¬ ∃ c, x = sc c)
    (w : Eˣ) : ¬ IsConj x (mz b w) := by
  intro k
  by_cases hw : Out F w
  · exact mz_B b hw k.symm hx
  · obtain ⟨a, rfl⟩ := not_out hw
    rw [mz_sc, isConj_comm, sc_conj] at k
    exact h ⟨a, k⟩

omit [Finite E] in
lemma out_mz (b : Basis (Fin 2) F E) {z : Eˣ} (hz : Out F z) (w : Eˣ) :
    IsConj (mz b z) (mz b w) ↔ w = z ∨ w = z ^ Nat.card F := by
  by_cases hw : Out F w
  · exact mz_iff b hz hw
  · refine iff_of_false (fun k => ?_) ?_
    · obtain ⟨a, rfl⟩ := not_out hw
      rw [mz_sc, isConj_comm, sc_conj] at k
      exact mz_ns b hz ⟨a, k⟩
    · rintro (rfl | rfl)
      · exact hw hz
      · exact hw (out_pow hz)

omit [Finite F] in
lemma card_Eu (b : Basis (Fin 2) F E) : (Nat.card Eˣ : ℂ) = (Nat.card F : ℂ) ^ 2 - 1 := by
  have h := Finite.one_lt_card (α := E)
  rw [Nat.card_units, Nat.cast_sub h.le, card_E b]; push_cast; ring

lemma card_Fu : (Nat.card Fˣ : ℂ) = (Nat.card F : ℂ) - 1 := by
  rw [Nat.card_units, Nat.cast_sub (Finite.one_lt_card (α := F)).le]; push_cast; ring

lemma q_ne : (Nat.card F : ℂ) ≠ 0 ∧ (Nat.card F : ℂ) - 1 ≠ 0 ∧ (Nat.card F : ℂ) + 1 ≠ 0 := by
  have h := card_two (F := F)
  refine ⟨by exact_mod_cast (by omega), ?_, by exact_mod_cast (by omega : Nat.card F + 1 ≠ 0)⟩
  rw [sub_ne_zero]
  exact_mod_cast (by omega : Nat.card F ≠ 1)

lemma sum_prod_fin {A C : Type*} [Finite A] [Finite C] (g : A × C → ℂ) :
    ∑ p, g p = ∑ a, ∑ c, g (a, c) := by
  have := Fintype.sum_prod_type g
  convert this

omit [Finite F] in
/-- The centraliser of `x` is all of `G` if `x` is scalar. -/
lemma cent_sc (a : Fˣ) : Nat.card (Subgroup.centralizer {sc a}) = Nat.card (GL (Fin 2) F) := by
  have : Subgroup.centralizer {sc a} = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    refine Subgroup.mem_centralizer_singleton_iff.mpr (gl_ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [this, Subgroup.card_top]

omit [Finite F] in
/-- `ZU` has `q (q - 1)` elements, as many as the centraliser of `u_a`. -/
lemma card_ZU : Nat.card (Fˣ × Multiplicative F) = Nat.card F * (Nat.card F - 1) := by
  rw [Nat.card_prod, Nat.card_units, mul_comm]; rfl

lemma cus_cls (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) (g x : GL (Fin 2) F) :
    cus b θ (g * x * g⁻¹) = cus b θ x := by
  simp only [cus, Pi.sub_apply, ind_conj]

lemma cus_sc (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) (a : Fˣ) :
    cus b θ (sc a) = (Nat.card F - 1) * θ (inc F E a) := by
  obtain ⟨h1, h2, h3⟩ := q_ne (F := F)
  have h4 : (Nat.card F : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (Nat.card F : ℂ) ^ 2 - 1 = (Nat.card F - 1) * (Nat.card F + 1) by ring]
    exact mul_ne_zero h2 h3
  have k (w : Eˣ) : IsConj (sc a) (mz b w) ↔ w = inc F E a := by
    rw [sc_conj, ← mz_inc b, (mz_injective b).eq_iff]
  have e1 := ind_val (φ := fun p => (om θ (psi F) p : ℂ)) (sc_zu a) (cent_sc a)
    (S := θ (inc F E a)) (by simp [om])
  have e2 := ind_val (φ := fun w => (θ w : ℂ)) k (cent_sc a) (S := θ (inc F E a)) (by simp)
  rw [cus, Pi.sub_apply, e1, e2, card_G', card_Eu b, Nat.card_prod, Nat.cast_mul, card_Fu,
    show Nat.card (Multiplicative F) = Nat.card F from rfl]
  field_simp
  ring

lemma cus_uu (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) (a : Fˣ) :
    cus b θ (uu a) = -θ (inc F E a) := by
  have hc : (Nat.card (Fˣ × Multiplicative F) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e1 := ind_val (φ := fun p => (om θ (psi F) p : ℂ)) (S := -θ (inc F E a))
    (P := fun p : Fˣ × Multiplicative F => p.1 = a ∧ p.2.toAdd ≠ 0)
    (fun p => uu_zu a p.1 p.2.toAdd) ((cent_uu a).trans card_ZU.symm) (by
      rw [sum_prod_fin, Finset.sum_eq_single a]
      · rw [← mul_neg_one, ← sum_psi (F := F), Finset.mul_sum]
        change ∑ x : F, (if a = a ∧ x ≠ 0 then (om θ (psi F) (a, .ofAdd x) : ℂ) else 0) = _
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [true_and, mul_ite, mul_zero]
        rfl
      · intro c _ hc
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ite_eq_right]
        exact fun h => hc h.1
      · simp)
  rw [cus, Pi.sub_apply, e1, ind_none (ns_mz b (uu_B a) (uu_ns a))]
  field_simp
  ring

lemma cus_dg (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) {a c : Fˣ} (h : a ≠ c) :
    cus b θ (dg a c) = 0 := by
  rw [cus, Pi.sub_apply, ind_none (dg_zu h), ind_none (ns_mz b (dg_B a c) (dg_ns h)), sub_zero]

lemma cus_mz (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) {z : Eˣ} (hz : Out F z) :
    cus b θ (mz b z) = -θ z - θ (z ^ Nat.card F) := by
  have hc : (Nat.card Eˣ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e2 := ind_val (φ := fun w => (θ w : ℂ)) (S := θ z + θ (z ^ Nat.card F)) (out_mz b hz)
    ((cent_mz b hz).trans (by rw [← card_E b, ← Nat.card_units])) (by
      rw [← Finset.sum_filter, show (Finset.univ.filter fun w => w = z ∨ w = z ^ Nat.card F) =
        {z, z ^ Nat.card F} by ext; simp, Finset.sum_pair (pow_ne hz).symm])
  rw [cus, Pi.sub_apply, ind_none fun p h => mz_B b hz h (zu_B p), e2]
  field_simp
  ring

/-- Step 1. -/
theorem cus_tab (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) : Tab b θ (cus b θ) :=
  ⟨cus_cls b θ, cus_sc b θ, cus_uu b θ, fun _ _ => cus_dg b θ, fun _ => cus_mz b θ⟩

/-! ### Step 2: the inner products -/

omit [Finite E] in
lemma pow_inc (a : Fˣ) : inc F E a ^ Nat.card F = inc F E a := by
  rw [← map_pow, show a ^ Nat.card F = a from Units.ext (by
    rw [Units.val_pow_eq_pow_val, Nat.card_eq_fintype_card, FiniteField.pow_card])]

omit [Finite F] in
lemma pow_pow (b : Basis (Fin 2) F E) (z : Eˣ) : (z ^ Nat.card F) ^ Nat.card F = z := by
  apply Units.ext
  rw [← pow_mul, ← sq, ← card_E b, Units.val_pow_eq_pow_val, Nat.card_eq_fintype_card,
    FiniteField.pow_card]

omit [Finite F] in
lemma th_pow (b : Basis (Fin 2) F E) (θ : Eˣ →* ℂˣ) :
    (θ ^ Nat.card F) ^ Nat.card F = θ := by
  ext z
  rw [MonoidHom.pow_apply, MonoidHom.pow_apply, ← map_pow, ← map_pow, pow_pow b]

lemma sum_out (T : Eˣ → ℂ) : ∑ z : Eˣ, (if Out F z then T z else 0) =
    ∑ z, T z - ∑ a : Fˣ, T (inc F E a) := by
  have h : ∑ a : Fˣ, T (inc F E a) = ∑ z : Eˣ, (if Out F z then 0 else T z) := by
    rw [← Finset.sum_image (f := T) (s := Finset.univ) (g := inc F E)
      (fun _ _ _ _ h => inc_injective h), Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩ h; exact h ⟨a, rfl⟩
    · intro h; obtain ⟨a, rfl⟩ := not_out h; exact ⟨a, rfl⟩
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- Step 2. -/
theorem inner (b : Basis (Fin 2) F E) {θ θ' : Eˣ →* ℂˣ} {f f' : GL (Fin 2) F → ℂ}
    (h : Tab b θ f) (h' : Tab b θ' f') :
    ip f f' = (if θ' = θ then 1 else 0) + (if θ' = θ ^ Nat.card F then 1 else 0) := by
  obtain ⟨h1, h2, h3⟩ := q_ne (F := F)
  set M : ℂ := (if θ' = θ then 1 else 0) + (if θ' = θ ^ Nat.card F then 1 else 0) with hM
  set S : ℂ := ∑ a : Fˣ, (θ (inc F E a) : ℂ) * conj (θ' (inc F E a) : ℂ) with hS
  let T : Eˣ → ℂ := fun z => ((θ z : ℂ) + θ (z ^ Nat.card F)) * conj ((θ' z : ℂ) + θ' (z ^ Nat.card F))
  have total : ∑ z, T z = 2 * ((Nat.card F : ℂ) ^ 2 - 1) * M := by
    have e (z : Eˣ) : T z = (θ z : ℂ) * conj (θ' z : ℂ)
        + ((θ ^ Nat.card F) z : ℂ) * conj ((θ' ^ Nat.card F) z : ℂ)
        + ((θ ^ Nat.card F) z : ℂ) * conj (θ' z : ℂ)
        + (θ z : ℂ) * conj ((θ' ^ Nat.card F) z : ℂ) := by
      simp only [T, map_pow, MonoidHom.pow_apply, map_add]; ring
    simp_rw [e, Finset.sum_add_distrib, sum_ch_conj, card_Eu b]
    have e1 : θ ^ Nat.card F = θ' ^ Nat.card F ↔ θ' = θ :=
      ⟨fun h => by rw [← th_pow b θ, h, th_pow b], fun h => by rw [h]⟩
    have e2 : θ = θ' ^ Nat.card F ↔ θ' = θ ^ Nat.card F :=
      ⟨fun h => by rw [h, th_pow b], fun h => by rw [h, th_pow b]⟩
    simp only [e1, e2, eq_comm (a := θ) (b := θ'), eq_comm (a := θ ^ Nat.card F) (b := θ'), hM]
    split_ifs <;> ring
  have inF : ∑ a : Fˣ, T (inc F E a) = 4 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [T, pow_inc, map_add]; ring
  have out : ∑ z : Eˣ, (if Out F z then f (mz b z) * conj (f' (mz b z)) else 0) =
      2 * ((Nat.card F : ℂ) ^ 2 - 1) * M - 4 * S := by
    rw [← total, ← inF, ← sum_out]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [h.mz z hz, h'.mz z hz]
      simp only [T, map_sub, map_add, map_neg]; ring
    · rfl
  have s1 : ∑ a, f (sc a) * conj (f' (sc a)) = (Nat.card F - 1 : ℂ) ^ 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.sc, h'.sc]
    simp only [map_mul, map_sub, map_natCast, map_one]; ring
  have s2 : ∑ a, f (uu a) * conj (f' (uu a)) = S := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.uu, h'.uu]; simp
  have s3 : ∑ a : Fˣ, ∑ c : Fˣ, (if a ≠ c then f (dg a c) * conj (f' (dg a c)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs with hac
    · rw [h.dg a c hac, zero_mul]
    · rfl
  unfold ip
  rw [sum_class b (fun g => f g * conj (f' g)) (fun g x => by simp only [h.cls, h'.cls]),
    s1, s2, s3, out, card_G']
  field_simp
  ring

/-! ### Step 3: the representation -/

omit [Finite E] in
lemma Tab.one {b : Basis (Fin 2) F E} {θ : Eˣ →* ℂˣ} {f : GL (Fin 2) F → ℂ} (h : Tab b θ f) :
    f 1 = ((Nat.card F - 1 : ℕ) : ℂ) := by
  rw [← sc_one, h.sc, Nat.cast_sub (by have := card_two (F := F); omega)]
  simp

/-- Step 3, part (a). -/
theorem cus_irr (b : Basis (Fin 2) F E) {θ : Eˣ →* ℂˣ} (hθ : θ ^ Nat.card F ≠ θ) :
    cus b θ ∈ Irr ℂ (GL (Fin 2) F) := by
  refine irr_of_norm (cus_virt b θ) ?_ (cus_tab b θ).one
  rw [← ip_eq_pr _ (cus_virt b θ), inner b (cus_tab b θ) (cus_tab b θ), ite_eq_left rfl,
    ite_eq_right hθ.symm, add_zero]

/-- Step 3, the first sentence of (b), for the characters. -/
theorem cus_eq (b : Basis (Fin 2) F E) {θ θ' : Eˣ →* ℂˣ} (hθ : θ ^ Nat.card F ≠ θ)
    (hθ' : θ' ^ Nat.card F ≠ θ') :
    cus b θ = cus b θ' ↔ θ' = θ ∨ θ' = θ ^ Nat.card F := by
  have h := inner b (cus_tab b θ) (cus_tab b θ')
  rw [ip_eq_pr _ (cus_virt b θ'), pr_irr_irr (cus_irr b hθ) (cus_irr b hθ')] at h
  constructor
  · intro c
    by_contra! q
    rw [ite_eq_left c, ite_eq_right q.1, ite_eq_right q.2] at h
    norm_num at h
  · intro c
    by_contra q
    rw [ite_eq_right q] at h
    rcases c with c | c
    · rw [ite_eq_left c, ite_eq_right (fun e => hθ (e.symm.trans c))] at h
      norm_num at h
    · rw [ite_eq_left c, ite_eq_right (fun e => hθ (c.symm.trans e))] at h
      norm_num at h

/-! ### Step 4: the number -/

lemma cyclic_count {A : Type*} [CommGroup A] [Finite A] [IsCyclic A] {d : ℕ}
    (h : d ∣ Nat.card A) : Nat.card {x : A // x ^ d = 1} = d :=
  (IsCyclic.card_powMonoidHom_ker A d).trans (Nat.gcd_eq_right h)

/-- The characters of a finite cyclic group form a cyclic group: they are given by the value at a
generator. -/
lemma dual_cyclic (A : Type*) [CommGroup A] [Finite A] [IsCyclic A] : IsCyclic (A →* ℂˣ) := by
  exact (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some.isCyclic.mpr inferInstance

/-- The characters `θ` with `θ ^ q ≠ θ`. -/
abbrev Reg (F E : Type*) [Field F] [Field E] [Algebra F E] : Type _ :=
  {θ : Eˣ →* ℂˣ // θ ^ Nat.card F ≠ θ}

/-- There are `(q² - 1) - (q - 1)` characters with `θ ^ q ≠ θ`. -/
lemma card_reg (b : Basis (Fin 2) F E) : Nat.card (Reg F E) = Nat.card F * (Nat.card F - 1) := by
  have h2 := card_two (F := F)
  have cE : Nat.card (Eˣ →* ℂˣ) = Nat.card F ^ 2 - 1 := by
    rw [card_dual, Nat.card_units, card_E b]
  have := dual_cyclic Eˣ
  obtain ⟨k, hk⟩ : ∃ k, Nat.card F = k + 1 := ⟨Nat.card F - 1, by omega⟩
  have e : Nat.card F ^ 2 - 1 = k * (k + 2) := by
    rw [hk, Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
  have c := cyclic_count (A := Eˣ →* ℂˣ) (d := k) (by rw [cE, e]; exact Dvd.intro _ rfl)
  have c' : Nat.card {θ : Eˣ →* ℂˣ // θ ^ Nat.card F = θ} = k := by
    rw [← c]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun θ => ?_)
    rw [hk, show θ ^ (k + 1) = θ ^ k * θ from pow_succ θ k]
    exact mul_eq_right (a := θ ^ k)
  have t := Fintype.card_subtype_compl (fun θ : Eˣ →* ℂˣ => θ ^ Nat.card F = θ)
  simp only [← Nat.card_eq_fintype_card] at t
  rw [c', cE, e] at t
  refine t.trans ?_
  rw [hk, Nat.add_sub_cancel, Nat.sub_eq_iff_eq_add (Nat.le_mul_of_pos_right _ (by omega))]
  ring

/-- Step 4: the characters with `θ ^ q ≠ θ` are divided into pairs `θ, θ ^ q`. -/
theorem count (b : Basis (Fin 2) F E) :
    (Set.range fun θ : Reg F E => cus b θ.1).ncard = Nat.card F * (Nat.card F - 1) / 2 := by
  have h := card_two_to_one (fun θ : Reg F E => (⟨θ.1 ^ Nat.card F, fun h => θ.2 (by
      rwa [th_pow b, eq_comm] at h)⟩ : Reg F E)) (fun θ : Reg F E => cus b θ.1)
    (fun θ h => θ.2 (congrArg Subtype.val h))
    (fun θ θ' => by rw [cus_eq b θ.2 θ'.2]; rw [Subtype.ext_iff, Subtype.ext_iff])
  rw [card_reg b] at h
  omega

/-! ### Step 5: no fixed vectors -/

omit [Finite F] in
/-- For `x ≠ 0` the matrix `u(x)` is conjugate to `u_1`. -/
lemma uni_conj {x : F} (hx : x ≠ 0) : IsConj (uu 1) (uni x) := by
  have : uni x = zu F (1, .ofAdd x) := gl_ext (by rw [zu_val]; simp)
  rw [this, uu_zu]
  exact ⟨rfl, hx⟩

omit [Finite E] in
/-- The sum over `U` is `(q - 1) - (q - 1) = 0`. -/
lemma sum_U {b : Basis (Fin 2) F E} {θ : Eˣ →* ℂˣ} {f : GL (Fin 2) F → ℂ} (h : Tab b θ f) :
    ∑ x : F, f (uni x) = 0 := by
  have e (x : F) (hx : x ≠ 0) : f (uni x) = -1 := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (uni_conj hx)
    rw [← hc, h.cls, h.uu]; simp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
    Finset.sum_congr rfl fun x hx => e x (Finset.ne_of_mem_erase hx), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    uni_zero, h.one, nsmul_eq_mul]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite E] in
/-- Step 5: only `0` is fixed by all elements of `U`. -/
theorem no_fixed {b : Basis (Fin 2) F E} {θ : Eˣ →* ℂˣ} (π : Representation ℂ (GL (Fin 2) F) V)
    (h : Tab b θ π.character) (v : V) (hv : ∀ u ∈ U F, π u v = v) : v = 0 := by
  let τ : Representation ℂ (Multiplicative F) V := π.comp (uniHom F)
  have z : pr τ.character (lin (1 : Multiplicative F →* ℂˣ)).character = 0 := by
    unfold pr
    simp only [lin_char, MonoidHom.one_apply, Units.val_one, mul_one]
    exact mul_eq_zero_of_right _ (sum_U h)
  rw [pr_char, Nat.cast_eq_zero, finrank_eq_zero_iff_of_free] at z
  let A : (lin (1 : Multiplicative F →* ℂˣ)).IntertwiningMap τ :=
    ⟨LinearMap.toSpanSingleton ℂ V v, fun x => by
      ext
      have : π (uni x.toAdd) v = v := hv _ ⟨x, rfl⟩
      simpa [τ, uniHom] using this.symm⟩
  have e : A = 0 := Subsingleton.elim _ _
  have e := congrArg (fun B : (lin (1 : Multiplicative F →* ℂˣ)).IntertwiningMap τ => B 1) e
  have e' : (1 : ℂ) • v = 0 := e
  simpa using e'

omit [Finite E] in
/-- Step 5: so `π` does not occur in `I(α, β)`. -/
theorem no_principal {b : Basis (Fin 2) F E} {θ : Eˣ →* ℂˣ}
    (π : Representation ℂ (GL (Fin 2) F) V) (h : Tab b θ π.character) (α β : Fˣ →* ℂˣ)
    (f : π.IntertwiningMap (I α β)) : f = 0 := by
  by_contra hf
  have p := (pr_ne_iff π (I α β)).mpr ⟨f, hf⟩
  -- by Frobenius reciprocity the restriction to `B` contains the character of degree one
  have r1 : (I α β).character = ind (B F).subtype (lin (chB α β)).character := coind_character _ _
  have r2 := reciprocity (B F).subtype (lin (chB α β)).character π.character h.cls
  rw [r1, r2, pr_symm] at p
  obtain ⟨g, hg⟩ := (pr_ne_iff (lin (chB α β)) (π.comp (B F).subtype)).mp p
  apply hg
  -- the image of `1` is fixed by `U`
  have hv : g 1 = 0 := by
    refine no_fixed π h _ fun u hu => ?_
    obtain ⟨x, rfl⟩ := mem_U.mp hu
    have hB : uni x ∈ B F := by simp [mem_B]
    have t : chB α β (⟨uni x, hB⟩ : B F) = 1 := by
      rw [chB_apply, show diagB F (⟨uni x, hB⟩ : B F) = 1 by ext <;> simp [diagB]]; simp
    have : g (lin (chB α β) (⟨uni x, hB⟩ : B F) 1) = π (uni x) (g 1) :=
      IntertwiningMap.isIntertwining _ _ g (⟨uni x, hB⟩ : B F) 1
    rw [lin_apply, t] at this
    simpa using this.symm
  ext
  exact hv

/-- `grp.finite-linear.cuspidal.proof`. For every character `θ` of `E ∖ {0}` with `θ ^ q ≠ θ`:
(a) there is an irreducible representation `π θ` of degree `q - 1` whose character has the values in
the table; (b) `π θ` and `π θ'` are isomorphic exactly if `θ' = θ` or `θ' = θ ^ q`, and the number of
the different characters of the `π θ` is `q (q - 1) / 2`; (c) only `0` is fixed by all elements of
`U`, and every homomorphism from `π θ` to some `I(α, β)` is `0`. -/
theorem cuspidal (b : Basis (Fin 2) F E) :
    ∃ π : Reg F E → Representation ℂ (GL (Fin 2) F) (Fin (Nat.card F - 1) → ℂ),
      -- (a)
      (∀ θ, IsIrreducible (π θ) ∧ (π θ).character = cus b θ.1 ∧
        (∀ a, (π θ).character (sc a) = (Nat.card F - 1) * θ.1 (inc F E a)) ∧
        (∀ a, (π θ).character (uu a) = -θ.1 (inc F E a)) ∧
        (∀ a c, a ≠ c → (π θ).character (dg a c) = 0) ∧
        ∀ z, Out F z → (π θ).character (mz b z) = -θ.1 z - θ.1 (z ^ Nat.card F)) ∧
      -- (b)
      (∀ θ θ', Nonempty ((π θ).Equiv (π θ')) ↔ θ'.1 = θ.1 ∨ θ'.1 = θ.1 ^ Nat.card F) ∧
      (Set.range fun θ => (π θ).character).ncard = Nat.card F * (Nat.card F - 1) / 2 ∧
      -- (c)
      (∀ θ v, (∀ u ∈ U F, π θ u v = v) → v = 0) ∧
      ∀ θ (α β : Fˣ →* ℂˣ) (f : (π θ).IntertwiningMap (I α β)), f = 0 := by
  have ex (θ : Reg F E) : ∃ ρ : Representation ℂ (GL (Fin 2) F) (Fin (Nat.card F - 1) → ℂ),
      IsIrreducible ρ ∧ ρ.character = cus b θ.1 := by
    obtain ⟨n, ρ, hρ, e⟩ := cus_irr b θ.2
    have h1 := congrFun e 1
    rw [char_one, (cus_tab b θ.1).one, Nat.cast_inj, finrank_fin_fun] at h1
    subst h1
    exact ⟨ρ, hρ, e⟩
  choose π irr ch using ex
  have tab (θ : Reg F E) : Tab b θ.1 (π θ).character := by rw [ch]; exact cus_tab b θ.1
  refine ⟨π, fun θ => ⟨irr θ, ch θ, (tab θ).sc, (tab θ).uu, (tab θ).dg, (tab θ).mz⟩,
    fun θ θ' => ?_, ?_, fun θ => no_fixed _ (tab θ), fun θ => no_principal _ (tab θ)⟩
  · rw [← cus_eq b θ.2 θ'.2, ← ch, ← ch]
    have := irr θ
    exact ⟨fun ⟨e⟩ => char_iso e, fun h => iso_of_char _ _ h.symm⟩
  · simp_rw [ch]; exact count b

end Finite
end Arche.Lessons.FiniteLinear.Cuspidal
