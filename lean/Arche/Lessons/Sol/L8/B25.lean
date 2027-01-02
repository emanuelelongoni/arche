import Mathlib
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
import Arche.Lessons.Astra.ClassificationOrder1.Largest

/-!
Certificates for worked solutions: conjugacy of `u` with `u⁻¹` in `SL₂(𝔽_p)`, subgroups of
`PSL₂(𝔽₇)`, subgroups of `GL₂(𝔽₃)`, and four exercises on the quaternion group.
-/

namespace Arche.Lessons.Sol.L8.B25

open Subgroup Matrix
open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1

/-! ### Exercise 14 -/

section E14
variable (p : ℕ) [Fact p.Prime]

/-- The matrix `u`. -/
def uu : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1,1;0,1], by simp [det_fin_two]⟩

lemma uu_inv : ((uu p)⁻¹).val = !![1,-1;0,1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  simp [uu, adjugate_fin_two]

lemma conj_iff_square : IsConj (uu p) (uu p)⁻¹ ↔ IsSquare (-1 : ZMod p) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [mul_inv_eq_iff_eq_mul] at hk
    have h := congrArg Subtype.val hk
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, uu_inv] at h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [uu, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hd := k.det_coe
    rw [det_fin_two, h00] at hd
    have he : k.val 1 1 = -k.val 0 0 := by linear_combination h01
    rw [he] at hd
    exact ⟨k.val 0 0, by linear_combination hd⟩
  · rintro ⟨a, ha⟩
    have hdet : Matrix.det !![a,0;0,-a] = 1 := by
      rw [det_fin_two_of]; linear_combination ha
    obtain ⟨k, hk⟩ : ∃ k : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), k.val = !![a,0;0,-a] :=
      ⟨⟨!![a,0;0,-a], hdet⟩, rfl⟩
    refine ⟨k, mul_inv_eq_iff_eq_mul.mpr ?_⟩
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, uu_inv, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uu, Matrix.mul_apply, Fin.sum_univ_two]

/-- x.grp.zoo.matrix-groups-over-small-fields.14.solution -/
theorem conjugate_to_inverse (hp : p ≠ 2) :
    (IsConj (uu p) (uu p)⁻¹ ↔ IsSquare (-1 : ZMod p)) ∧
    (IsConj (uu p) (uu p)⁻¹ ↔ p % 4 = 1) ∧
    (p = 3 ∨ p = 7 ∨ p = 11 → ¬ IsConj (uu p) (uu p)⁻¹) ∧
    (p = 5 ∨ p = 13 → IsConj (uu p) (uu p)⁻¹) ∧
    (IsConj (Seven.proj p (uu p)) (Seven.proj p (uu p))⁻¹ ↔ p % 4 = 1) ∧
    IsConj (Matrix.SpecialLinearGroup.toGL (uu p)) (Matrix.SpecialLinearGroup.toGL (uu p))⁻¹ := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have h4 : IsConj (uu p) (uu p)⁻¹ ↔ p % 4 = 1 := by
    rw [conj_iff_square, ZMod.exists_sq_eq_neg_one_iff]
    omega
  refine ⟨conj_iff_square p, h4, fun h => by rw [h4]; omega, fun h => by rw [h4]; omega, ?_, ?_⟩
  · rw [← h4, ← map_inv]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := isConj_iff.mp h
      obtain ⟨z, rfl⟩ := Seven.onto p g
      rw [← map_inv, ← map_mul, ← map_mul, Seven.peq] at hg
      rcases hg with hg | hg
      · exact isConj_iff.mpr ⟨z, hg⟩
      · exfalso
        have ht := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => x.val.trace) hg
        have h1 : (z * uu p * z⁻¹).val.trace = (uu p).val.trace :=
          Matrix.trace_units_conj (Matrix.SpecialLinearGroup.toGL z) (uu p).val
        have h2 : (-(uu p)⁻¹).val.trace = -2 := by
          change (-((uu p)⁻¹).val).trace = -2
          rw [trace_neg, uu_inv, trace_fin_two_of]; norm_num
        simp only [h1, h2] at ht
        have h3 : (uu p).val.trace = 2 := by
          simp [uu, trace_fin_two_of]; norm_num
        rw [h3] at ht
        have h5 : ((4 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination ht
        rw [ZMod.natCast_eq_zero_iff] at h5
        have h6 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (n := 2) (by simpa using h5)
        exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h6)
    · intro h
      exact (Seven.proj p).map_isConj h
  · rw [isConj_iff]
    have hd : IsUnit (Matrix.det !![(1 : ZMod p),0;0,-1]) := by
      rw [det_fin_two_of]; simp
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;0,-1] hd.ne_zero, ?_⟩
    rw [← map_inv, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change !![(1 : ZMod p),0;0,-1] * (uu p).val = ((uu p)⁻¹).val * !![1,0;0,-1]
    rw [uu_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uu, Matrix.mul_apply, Fin.sum_univ_two]

end E14

/-! ### Exercises 15 and 16 -/

abbrev L := Seven.P 7

lemma count_prime_order {G : Type*} [Group G] [Finite G] (q : ℕ) [Fact q.Prime] :
    {x : G | orderOf x = q}.ncard = {H : Subgroup G | Nat.card H = q}.ncard * (q - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  have hq : q.Prime := Fact.out
  have hmaps : Set.MapsTo (fun x : G => zpowers x) ↑({x : G | orderOf x = q}.toFinset)
      ↑({H : Subgroup G | Nat.card H = q}.toFinset) := by
    intro x hx
    rw [Set.coe_toFinset] at hx ⊢
    change Nat.card (zpowers x) = q
    rw [Nat.card_zpowers]; exact hx
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' {H : Subgroup G | Nat.card H = q},
    Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_const_nat
  intro H hH
  rw [Set.mem_toFinset] at hH
  change Nat.card H = q at hH
  have e : ({x : G | orderOf x = q}.toFinset.filter fun x => zpowers x = H) =
      (H : Set G).toFinset.erase 1 := by
    ext x
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_erase,
      SetLike.mem_coe]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨?_, mem_zpowers x⟩
      rintro rfl
      rw [orderOf_one] at h
      exact hq.one_lt.ne h
    · rintro ⟨h1, hx⟩
      have d : orderOf x ∣ q := hH ▸ Subgroup.orderOf_dvd_natCard H hx
      have o : orderOf x = q :=
        (hq.eq_one_or_self_of_dvd _ d).resolve_left (fun h => h1 (orderOf_eq_one_iff.mp h))
      exact ⟨o, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx)
        (by rw [Nat.card_zpowers, o, hH])⟩
  rw [e, Finset.card_erase_of_mem (by simp), Set.toFinset_card, ← hH, Nat.card_eq_fintype_card]
  rfl

lemma sylow_facts {G : Type*} [Group G] [Finite G] (q : ℕ) [Fact q.Prime]
    (hf : q ^ (Nat.card G).factorization q = q) :
    (∀ H K : Subgroup G, Nat.card H = q → Nat.card K = q →
      ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) ∧
    (∀ H : Subgroup G, Nat.card H = q →
      (normalizer (H : Set G)).index = {H : Subgroup G | Nat.card H = q}.ncard) := by
  have mk : ∀ H : Subgroup G, Nat.card H = q → ∃ P : Sylow q G, (P : Subgroup G) = H :=
    fun H h => ⟨Sylow.ofCard H (h.trans hf.symm), rfl⟩
  have sz : ∀ P : Sylow q G, Nat.card (P : Subgroup G) = q := fun P =>
    (P.card_eq_multiplicity).trans hf
  have num : Nat.card (Sylow q G) = {H : Subgroup G | Nat.card H = q}.ncard := by
    change _ = Nat.card {H : Subgroup G // Nat.card H = q}
    refine Nat.card_congr (Equiv.ofBijective (fun P : Sylow q G => ⟨(P : Subgroup G), sz P⟩) ⟨?_, ?_⟩)
    · intro a b h
      exact Sylow.ext (congrArg Subtype.val h)
    · rintro ⟨H, h⟩
      obtain ⟨P, hP⟩ := mk H h
      exact ⟨P, Subtype.ext hP⟩
  constructor
  · intro H K hH hK
    obtain ⟨P, rfl⟩ := mk H hH
    obtain ⟨Q, rfl⟩ := mk K hK
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    exact ⟨g, congrArg (fun S : Sylow q G => (S : Subgroup G)) hg⟩
  · intro H hH
    obtain ⟨P, rfl⟩ := mk H hH
    rw [← num]
    exact (Sylow.card_eq_index_normalizer P).symm

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma L_card : Nat.card L = 168 := Seven.psl

lemma L_fac3 : 3 ^ (Nat.card L).factorization 3 = 3 := by
  have h : (168 : ℕ).factorization 3 = 1 := by
    rw [show (168 : ℕ) = 3 * 56 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 56)]
  rw [L_card, h, pow_one]

lemma L_fac7 : 7 ^ (Nat.card L).factorization 7 = 7 := by
  have h : (168 : ℕ).factorization 7 = 1 := by
    rw [show (168 : ℕ) = 7 * 24 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self (by decide),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 24)]
  rw [L_card, h, pow_one]

lemma L_elts3 : {x : L | orderOf x = 3}.ncard = 56 := Seven.seven.2.2.2.2.2.1 2
lemma L_elts7 : {x : L | orderOf x = 7}.ncard = 48 := Seven.seven.2.2.2.2.2.1 4

lemma L_num3 : {H : Subgroup L | Nat.card H = 3}.ncard = 28 := by
  have h := count_prime_order (G := L) 3
  rw [L_elts3] at h
  omega

lemma L_num7 : {H : Subgroup L | Nat.card H = 7}.ncard = 8 := by
  have h := count_prime_order (G := L) 7
  rw [L_elts7] at h
  omega

lemma L_norm3 (H : Subgroup L) (h : Nat.card H = 3) : Nat.card (normalizer (H : Set L)) = 6 := by
  have i := (sylow_facts 3 L_fac3).2 H h
  rw [L_num3] at i
  have := (normalizer (H : Set L)).card_mul_index
  rw [i, L_card] at this
  omega

lemma L_norm7 (H : Subgroup L) (h : Nat.card H = 7) : Nat.card (normalizer (H : Set L)) = 21 := by
  have i := (sylow_facts 7 L_fac7).2 H h
  rw [L_num7] at i
  have := (normalizer (H : Set L)).card_mul_index
  rw [i, L_card] at this
  omega

/-- `t` and `m`. -/
def tt : L := Seven.proj 7 (Seven.T 1)
def mm : L := Seven.proj 7 (Seven.diag 3 5 (by decide))

/-- The classes of upper triangular matrices. -/
def upper : Set L :=
  Seven.proj 7 '' {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) | g.val 1 0 = 0}

lemma tt_order : orderOf tt = 7 := Seven.orders 4

lemma mm_order : orderOf mm = 3 := by
  apply orderOf_eq_prime
  · rw [mm, ← map_pow, ← map_one (Seven.proj 7), Seven.peq]
    right; decide +kernel
  · rw [mm, ← map_one (Seven.proj 7), Ne, Seven.peq]
    decide +kernel

lemma conj_t (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) (hg : g.val 1 0 = 0) :
    g * Seven.T 1 = Seven.T (g.val 0 0 ^ 2) * g := by
  have hd := g.det_coe
  rw [det_fin_two, hg, mul_zero, sub_zero] at hd
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Seven.T, Matrix.mul_apply, Fin.sum_univ_two, hg]
  linear_combination -(g.val 0 0) * hd

lemma T_pow (k : ℕ) : Seven.T 1 ^ k = Seven.T (k : ZMod 7) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Seven.T]
  | succ k ih =>
    rw [pow_succ, ih]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Seven.T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma upper_le : upper ⊆ (normalizer (zpowers tt : Set L) : Set L) := by
  rintro _ ⟨g, hg, rfl⟩
  have c : Seven.proj 7 g * tt * (Seven.proj 7 g)⁻¹ = tt ^ (g.val 0 0 ^ 2).val := by
    rw [mul_inv_eq_iff_eq_mul, tt, ← map_pow, ← map_mul, ← map_mul, T_pow, ZMod.natCast_zmod_val,
      conj_t g hg]
  have le : (zpowers tt).map (MulAut.conj (Seven.proj 7 g)).toMonoidHom ≤ zpowers tt := by
    rw [MonoidHom.map_zpowers, zpowers_le]
    change Seven.proj 7 g * tt * (Seven.proj 7 g)⁻¹ ∈ zpowers tt
    rw [c]
    exact Subgroup.npow_mem_zpowers _ _
  have eq : (zpowers tt).map (MulAut.conj (Seven.proj 7 g)).toMonoidHom = zpowers tt :=
    Subgroup.eq_of_le_of_card_ge le
      (Subgroup.card_map_of_injective (MulAut.conj (Seven.proj 7 g)).injective).ge
  change Seven.proj 7 g ∈ normalizer (zpowers tt : Set L)
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact eq ▸ ⟨h, hh, rfl⟩
  · intro hh
    have hh' : Seven.proj 7 g * h * (Seven.proj 7 g)⁻¹ ∈
        (zpowers tt).map (MulAut.conj (Seven.proj 7 g)).toMonoidHom := by rw [eq]; exact hh
    obtain ⟨y, hy, e⟩ := hh'
    have : y = h := (MulAut.conj (Seven.proj 7 g)).injective e
    exact this ▸ hy

def tm (p : Fin 7 × Fin 3) : L := tt ^ p.1.val * mm ^ p.2.val

lemma tm_injective : Function.Injective tm := by
  have dis : zpowers tt ⊓ zpowers mm = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h7, h3⟩
    have d7 : orderOf x ∣ 7 := by
      have := Subgroup.orderOf_dvd_natCard _ h7
      rwa [Nat.card_zpowers, tt_order] at this
    have d3 : orderOf x ∣ 3 := by
      have := Subgroup.orderOf_dvd_natCard _ h3
      rwa [Nat.card_zpowers, mm_order] at this
    have d1 : orderOf x ∣ 1 := by
      have := Nat.dvd_gcd d7 d3
      rwa [show Nat.gcd 7 3 = 1 by decide] at this
    rw [Subgroup.mem_bot, ← orderOf_eq_one_iff]
    exact Nat.dvd_one.mp d1
  intro a b h
  have inj := Subgroup.mul_injective_of_disjoint (H₁ := zpowers tt) (H₂ := zpowers mm)
    (disjoint_iff.mpr dis)
  have := @inj (⟨_, Subgroup.npow_mem_zpowers tt a.1.val⟩, ⟨_, Subgroup.npow_mem_zpowers mm a.2.val⟩)
    (⟨_, Subgroup.npow_mem_zpowers tt b.1.val⟩, ⟨_, Subgroup.npow_mem_zpowers mm b.2.val⟩) h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  apply Prod.ext
  · exact Fin.ext (pow_injOn_Iio_orderOf (by rw [tt_order]; exact a.1.isLt)
      (by rw [tt_order]; exact b.1.isLt) this.1)
  · exact Fin.ext (pow_injOn_Iio_orderOf (by rw [mm_order]; exact a.2.isLt)
      (by rw [mm_order]; exact b.2.isLt) this.2)

lemma normaliser_t :
    (normalizer (zpowers tt : Set L) : Set L) = upper ∧
    normalizer (zpowers tt : Set L) = Subgroup.closure {tt, mm} ∧
    Set.range tm = upper := by
  have h21 : (normalizer (zpowers tt : Set L) : Set L).ncard = 21 := by
    rw [← Nat.card_coe_set_eq]
    exact L_norm7 _ (by rw [Nat.card_zpowers, tt_order])
  have tU : tt ∈ upper := ⟨Seven.T 1, show (Seven.T 1).val 1 0 = 0 by decide, rfl⟩
  have mU : mm ∈ upper := ⟨Seven.diag 3 5 (by decide),
    show (Seven.diag 3 5 (by decide)).val 1 0 = 0 by decide, rfl⟩
  let U : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) :=
    { carrier := {g | g.val 1 0 = 0}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
        ring
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
        simp [ha] }
  have eU : ((U.map (Seven.proj 7) : Subgroup L) : Set L) = upper := rfl
  have sub : Set.range tm ⊆ upper := by
    rintro _ ⟨p, rfl⟩
    rw [← eU]
    exact mul_mem (pow_mem (show tt ∈ U.map (Seven.proj 7) by rw [← SetLike.mem_coe, eU]; exact tU) _)
      (pow_mem (show mm ∈ U.map (Seven.proj 7) by rw [← SetLike.mem_coe, eU]; exact mU) _)
  have r21 : (Set.range tm).ncard = 21 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ tm_injective, Set.ncard_univ]
    simp
  have e1 : Set.range tm = (normalizer (zpowers tt : Set L) : Set L) :=
    Set.eq_of_subset_of_ncard_le (sub.trans upper_le) (by rw [h21, r21])
  have e2 : (normalizer (zpowers tt : Set L) : Set L) = upper :=
    Set.Subset.antisymm (e1 ▸ sub) upper_le
  refine ⟨e2, le_antisymm ?_ ?_, e1.trans e2⟩
  · intro x hx
    rw [← SetLike.mem_coe, ← e1] at hx
    obtain ⟨p, rfl⟩ := hx
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _) (pow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact upper_le tU
    · exact upper_le mU

/-- x.grp.zoo.matrix-groups-over-small-fields.15.solution -/
theorem psl27_sylow :
    {H : Subgroup L | Nat.card H = 3}.ncard = 28 ∧
    {H : Subgroup L | Nat.card H = 7}.ncard = 8 ∧
    (∀ H : Subgroup L, Nat.card H = 3 → Nat.card (normalizer (H : Set L)) = 6) ∧
    (∀ H : Subgroup L, Nat.card H = 7 → Nat.card (normalizer (H : Set L)) = 21) ∧
    {x : L | orderOf x = 3}.ncard = 56 ∧ {x : L | orderOf x = 7}.ncard = 48 ∧
    (∀ H K : Subgroup L, Nat.card H = 3 → Nat.card K = 3 →
      ∃ g : L, H.map (MulAut.conj g).toMonoidHom = K) ∧
    (∀ H K : Subgroup L, Nat.card H = 7 → Nat.card K = 7 →
      ∃ g : L, H.map (MulAut.conj g).toMonoidHom = K) ∧
    orderOf tt = 7 ∧
    (normalizer (zpowers tt : Set L) : Set L) = upper ∧ upper.ncard = 21 ∧
    normalizer (zpowers tt : Set L) = Subgroup.closure {tt, mm} ∧
    Function.Injective tm ∧ Set.range tm = upper := by
  obtain ⟨a, b, c⟩ := normaliser_t
  refine ⟨L_num3, L_num7, L_norm3, L_norm7, L_elts3, L_elts7, (sylow_facts 3 L_fac3).1,
    (sylow_facts 7 L_fac7).1, tt_order, a, ?_, b, tm_injective, c⟩
  rw [← a, ← Nat.card_coe_set_eq]
  exact L_norm7 _ (by rw [Nat.card_zpowers, tt_order])

lemma L_index (H : Subgroup L) (hH : H ≠ ⊤) : 168 ∣ H.index.factorial := by
  have : IsSimpleGroup L := Seven.seven.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hc : H.normalCore = ⊥ := by
    rcases H.normalCore_normal.eq_bot_or_eq_top with h | h
    · exact h
    · exact (hH (top_le_iff.mp (h ▸ H.normalCore_le))).elim
  have inj : Function.Injective (MulAction.toPermHom L (L ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hc]
  have d := Subgroup.card_dvd_of_injective _ inj
  rw [L_card, Nat.card_perm] at d
  exact d

/-- x.grp.zoo.matrix-groups-over-small-fields.16.solution -/
theorem psl27_missing_orders (H : Subgroup L) :
    Nat.card H ≠ 14 ∧ Nat.card H ≠ 28 ∧ Nat.card H ≠ 56 ∧ Nat.card H ≠ 84 ∧ Nat.card H ≠ 42 := by
  have big : ∀ n i : ℕ, Nat.card H = n → n * i = 168 → n < 168 → ¬ 168 ∣ i.factorial → False := by
    intro n i hn hi hlt hd
    have hne : H ≠ ⊤ := by
      rintro rfl
      rw [Subgroup.card_top, L_card] at hn
      omega
    have m := H.card_mul_index
    rw [L_card, hn] at m
    have : H.index = i := by
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h] at hi; omega
        · exact h
      exact Nat.eq_of_mul_eq_mul_left hn0 (m.trans hi.symm)
    exact hd (this ▸ L_index H hne)
  refine ⟨?_, fun h => big 28 6 h (by norm_num) (by norm_num) (by decide),
    fun h => big 56 3 h (by norm_num) (by norm_num) (by decide),
    fun h => big 84 2 h (by norm_num) (by norm_num) (by decide),
    fun h => big 42 4 h (by norm_num) (by norm_num) (by decide)⟩
  intro h
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 (by rw [h]; norm_num)
  have hK : Nat.card (zpowers (k : L)) = 7 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hk]
  have nk : (zpowers k).Normal := by
    apply Subgroup.normal_of_index_eq_two
    have m := (zpowers k).card_mul_index
    rw [Nat.card_zpowers, hk, h] at m
    omega
  have le : H ≤ normalizer (zpowers (k : L) : Set L) := by
    have e : (zpowers k).map H.subtype = zpowers (k : L) := by
      rw [MonoidHom.map_zpowers]; rfl
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    have fwd : ∀ g : H, ∀ y ∈ zpowers (k : L), (g : L) * y * (g : L)⁻¹ ∈ zpowers (k : L) := by
      intro g y hy
      rw [← e] at hy ⊢
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨g * z * g⁻¹, nk.conj_mem z hz g, rfl⟩
    intro y
    constructor
    · exact fwd ⟨x, hx⟩ y
    · intro hy
      have := fwd ⟨x, hx⟩⁻¹ _ hy
      simpa [mul_assoc] using this
  have d := Subgroup.card_dvd_of_le le
  rw [L_norm7 _ hK, h] at d
  norm_num at d

/-! ### Exercise 17 -/

abbrev M3 := Matrix (Fin 2) (Fin 2) (ZMod 3)
abbrev G3 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

def ga : G3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;-1,0] (by rw [det_fin_two_of]; decide)
def gb : G3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,1;1,-1] (by rw [det_fin_two_of]; decide)
def gc : G3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,-1;-1,-1] (by rw [det_fin_two_of]; decide)
def gd : G3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;0,-1] (by rw [det_fin_two_of]; decide)

def dfun : DihedralGroup 4 → G3
  | .r i => ga ^ i.val
  | .sr i => gd * ga ^ i.val

def dh : DihedralGroup 4 →* G3 :=
  MonoidHom.mk' dfun (by
    have h : ∀ x y, dfun (x * y) = dfun x * dfun y := by decide +kernel
    exact h)

def qfun : QuaternionGroup 2 → G3
  | .a i => ga ^ i.val
  | .xa i => gb * ga ^ i.val

def qh : QuaternionGroup 2 →* G3 :=
  MonoidHom.mk' qfun (by
    have h : ∀ x y, qfun (x * y) = qfun x * qfun y := by decide +kernel
    exact h)

def Qset : Finset G3 := {1, -1, ga, -ga, gb, -gb, gc, -gc}

lemma qh_injective : Function.Injective qh := by
  have h : ∀ x y, qfun x = qfun y → x = y := by decide +kernel
  exact fun x y => h x y

lemma dh_injective : Function.Injective dh := by
  have h : ∀ x y, dfun x = dfun y → x = y := by decide +kernel
  exact fun x y => h x y

lemma qh_range : Set.range qh = ↑Qset := by
  have h : Finset.univ.image qfun = Qset := by decide +kernel
  rw [← h, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

lemma monomial : Set.range dh =
    {g : G3 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2} := by
  have fwd : ∀ x : DihedralGroup 4,
      (Finset.univ.filter fun p : Fin 2 × Fin 2 => (dfun x).val p.1 p.2 = 0).card = 2 := by
    decide +kernel
  have back : ∀ a b c d : ZMod 3,
      (Finset.univ.filter fun p : Fin 2 × Fin 2 => (!![a,b;c,d] : M3) p.1 p.2 = 0).card = 2 →
      a * d - b * c ≠ 0 → ∃ x : DihedralGroup 4, (dfun x).val = !![a,b;c,d] := by
    decide +kernel
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact fwd x
  · intro g hg
    have e := Matrix.eta_fin_two g.val
    have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    rw [det_fin_two] at hd
    change (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2 at hg
    rw [e] at hg
    obtain ⟨x, hx⟩ := back _ _ _ _ hg hd
    exact ⟨x, Units.ext (hx.trans e.symm)⟩

lemma M3_order4 (M : M3) : M * M * (M * M) = 1 → M * M ≠ 1 → M * M = -1 := by
  have h : ∀ a b c d : ZMod 3, let M : M3 := !![a,b;c,d]
      M * M * (M * M) = 1 → M * M ≠ 1 → M * M = -1 := by decide +kernel
  rw [Matrix.eta_fin_two M]
  exact h _ _ _ _

lemma M3_sqneg (M : M3) : M * M = -1 →
    M = ga.val ∨ M = -ga.val ∨ M = gb.val ∨ M = -gb.val ∨ M = gc.val ∨ M = -gc.val := by
  have h : ∀ a b c d : ZMod 3, let M : M3 := !![a,b;c,d]
      M * M = -1 → M = ga.val ∨ M = -ga.val ∨ M = gb.val ∨ M = -gb.val ∨ M = gc.val ∨
        M = -gc.val := by decide +kernel
  rw [Matrix.eta_fin_two M]
  exact h _ _ _ _

lemma only_Q (f : QuaternionGroup 2 →* G3) (hf : Function.Injective f) :
    Set.range f = ↑Qset := by
  have ne1 : f (.a 2) ≠ 1 := fun h => by
    have := hf (h.trans (map_one f).symm)
    exact absurd this (by decide)
  have sq : ∀ q : QuaternionGroup 2, q * q = .a 2 → f q * f q = -1 := by
    intro q hq
    have e : f q * f q = f (.a 2) := by rw [← map_mul, hq]
    have h4 : f q * f q * (f q * f q) = 1 := by
      rw [e, ← map_mul, show (QuaternionGroup.a 2 * .a 2 : QuaternionGroup 2) = 1 by decide, map_one]
    apply Units.ext
    exact M3_order4 (f q).val (congrArg Units.val h4)
      (fun h => ne1 (e ▸ Units.ext (show (f q * f q).val = (1 : G3).val from h)))
  have neg : f (.a 2) = -1 := by
    rw [show (QuaternionGroup.a 2 : QuaternionGroup 2) = .a 1 * .a 1 by decide, map_mul]
    exact sq _ (by decide)
  have sub : Set.range f ⊆ ↑Qset := by
    rintro _ ⟨q, rfl⟩
    have cases : ∀ q : QuaternionGroup 2, q = 1 ∨ q = .a 2 ∨ q * q = .a 2 := by decide
    rcases cases q with rfl | rfl | h
    · simp [Qset]
    · rw [neg]; simp [Qset]
    · rcases M3_sqneg (f q).val (congrArg Units.val (sq q h)) with e | e | e | e | e | e
      · rw [show f q = ga from Units.ext e]; simp [Qset]
      · rw [show f q = -ga from Units.ext e]; simp [Qset]
      · rw [show f q = gb from Units.ext e]; simp [Qset]
      · rw [show f q = -gb from Units.ext e]; simp [Qset]
      · rw [show f q = gc from Units.ext e]; simp [Qset]
      · rw [show f q = -gc from Units.ext e]; simp [Qset]
  apply Set.eq_of_subset_of_ncard_le sub _ (Set.toFinite _)
  rw [← qh_range, ← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hf,
    Set.ncard_image_of_injective _ qh_injective]

lemma no_cube (f : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* G3) : ¬ Function.Injective f := by
  intro hf
  have key : ∀ x : M3, x * x = 1 → x ≠ 1 → x ≠ -1 → ∀ y : M3, y * y = 1 → x * y = y * x →
      y ∈ ({1, -1, x, -x} : Finset M3) := by
    set_option synthInstance.maxSize 2000 in decide +kernel
  have inv : ∀ v : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), v * v = 1 := by decide
  have sq : ∀ v, (f v).val * (f v).val = 1 := fun v => by
    have : f v * f v = 1 := by rw [← map_mul, inv, map_one]
    exact congrArg Units.val this
  have com : ∀ v w, (f v).val * (f w).val = (f w).val * (f v).val := fun v w => by
    have : f v * f w = f w * f v := by rw [← map_mul, ← map_mul, mul_comm]
    exact congrArg Units.val this
  have inj : Function.Injective (fun v => (f v).val) := fun v w h => hf (Units.ext h)
  have card8 : (Set.range fun v => (f v).val).ncard = 8 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    rfl
  have small : ∀ a b c d : M3, ¬ (Set.range fun v => (f v).val) ⊆ ↑({a, b, c, d} : Finset M3) := by
    intro a b c d h
    have := Set.ncard_le_ncard h (Set.toFinite _)
    rw [card8, Set.ncard_coe_finset] at this
    have := this.trans Finset.card_le_four
    omega
  have ex : ∃ v, (f v).val ≠ 1 ∧ (f v).val ≠ -1 := by
    by_contra h
    push Not at h
    apply small 1 (-1) 1 1
    rintro _ ⟨v, rfl⟩
    by_cases h1 : (f v).val = 1
    · simp [h1]
    · simp [h v h1]
  obtain ⟨v, h1, h2⟩ := ex
  apply small 1 (-1) (f v).val (-(f v).val)
  rintro _ ⟨w, rfl⟩
  simpa using key _ (sq v) h1 h2 _ (sq w) (com v w)

/-- x.grp.zoo.matrix-groups-over-small-fields.17.solution -/
theorem gl23_subgroups :
    (∃ f : DihedralGroup 4 →* G3, Function.Injective f ∧ Set.range f =
      {g : G3 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2}) ∧
    (Finset.univ.filter fun x : DihedralGroup 4 => orderOf x = 2).card = 5 ∧
    (Finset.univ.filter fun x : DihedralGroup 4 => orderOf x = 4).card = 2 ∧
    (∃ f : QuaternionGroup 2 →* G3, Function.Injective f ∧ Set.range f = ↑Qset) ∧
    (∀ f : QuaternionGroup 2 →* G3, Function.Injective f → Set.range f = ↑Qset) ∧
    (¬ ∃ f : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* G3, Function.Injective f) := by
  refine ⟨⟨dh, dh_injective, monomial⟩, ?_, ?_, ⟨qh, qh_injective, qh_range⟩, only_Q,
    fun ⟨f, hf⟩ => no_cube f hf⟩
  · simp only [orderOf_eq_prime_iff]
    decide
  · have h : ∀ x : DihedralGroup 4, orderOf x = 4 ↔ (x ^ 4 = 1 ∧ x ^ 2 ≠ 1) := by
      intro x
      constructor
      · intro h
        exact ⟨by have := pow_orderOf_eq_one x; rwa [h] at this,
          fun e => by have := orderOf_dvd_of_pow_eq_one e; rw [h] at this; norm_num at this⟩
      · rintro ⟨a, b⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using b) (by simpa using a)
    simp only [h]
    decide

/-! ### The quaternion group -/

/-- x.grp.zoo.quaternion-group.01.solution -/
theorem q8_table {G : Type*} [Group G] (z i j k : G)
    (central : ∀ g : G, z * g = g * z) (z2 : z * z = 1)
    (hi : i * i = z) (hj : j * j = z) (hk : k * k = z) (hijk : i * j * k = z) :
    i * j = k ∧ j * k = i ∧ k * i = j ∧ j * i = z * k ∧ k * j = z * i ∧ i * k = z * j ∧
    (let e : Fin 8 → G := ![1, z, i, z * i, j, z * j, k, z * k]
     let T : Fin 8 → Fin 8 → Fin 8 :=
       ![![0,1,2,3,4,5,6,7],
         ![1,0,3,2,5,4,7,6],
         ![2,3,1,0,6,7,5,4],
         ![3,2,0,1,7,6,4,5],
         ![4,5,7,6,1,0,2,3],
         ![5,4,6,7,0,1,3,2],
         ![6,7,4,5,3,2,1,0],
         ![7,6,5,4,2,3,0,1]]
     ∀ a b, e a * e b = e (T a b)) := by
  have zz : ∀ y : G, z * (z * y) = y := fun y => by rw [← mul_assoc, z2, one_mul]
  have cz : ∀ x : G, x * z = z * x := fun x => (central x).symm
  have inv : ∀ x : G, x * x = z → x * (z * x) = 1 := fun x h => by
    rw [← mul_assoc, cz, mul_assoc, h, z2]
  have ij : i * j = k := by
    have h := congrArg (· * (z * k)) hijk
    simp only [mul_assoc (i * j), inv k hk, mul_one, zz] at h
    exact h
  have jk : j * k = i := by
    have h := congrArg ((z * i) * ·) hijk
    have l : (z * i) * i = 1 := by rw [mul_assoc, hi, z2]
    have r : (z * i) * z = i := by rw [cz, zz]
    simp only [mul_assoc i] at h
    rw [← mul_assoc, l, one_mul, r] at h
    exact h
  have ik : i * k = z * j := by rw [← ij, ← mul_assoc, hi]
  have kj : k * j = z * i := by rw [← ij, mul_assoc, hj, cz]
  have ji : j * i = z * k := by
    rw [← jk, ← mul_assoc, hj]
  have ki : k * i = j := by
    calc k * i = k * (j * k) := by rw [jk]
      _ = (k * j) * k := (mul_assoc _ _ _).symm
      _ = z * (i * k) := by rw [kj, mul_assoc]
      _ = j := by rw [ik, zz]
  refine ⟨ij, jk, ki, ji, kj, ik, ?_⟩
  intro e T a b
  have lz : ∀ x y : G, x * (z * y) = z * (x * y) := fun x y => by
    rw [← mul_assoc, cz, mul_assoc]
  fin_cases a <;> fin_cases b <;>
    simp [e, T, mul_assoc, lz, cz i, cz j, cz k, z2, zz, hi, hj, hk, ij, jk, ki, ji, kj, ik]

/-- The rules of Exercise 1 can all hold, with eight distinct elements. -/
example : ∃ z i j k : QuaternionGroup 2, (∀ g, z * g = g * z) ∧ z * z = 1 ∧ i * i = z ∧
    j * j = z ∧ k * k = z ∧ i * j * k = z ∧
    Function.Injective ![1, z, i, z * i, j, z * j, k, z * k] :=
  ⟨.a 2, .a 1, .xa 0, .xa 3, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

open QuaternionGroup

def gA : Matrix (Fin 2) (Fin 2) GaussianInt := !![⟨0,1⟩,0;0,⟨0,-1⟩]
def gB : Matrix (Fin 2) (Fin 2) GaussianInt := !![0,1;-1,0]

def mfun : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) GaussianInt
  | .a i => gA ^ i.val
  | .xa i => gB * gA ^ i.val

def toC : Matrix (Fin 2) (Fin 2) GaussianInt →+* Matrix (Fin 2) (Fin 2) ℂ :=
  GaussianInt.toComplex.mapMatrix

def cA : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-Complex.I]
def cB : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
def cC : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I;Complex.I,0]

/-- x.grp.zoo.quaternion-group.02.solution -/
theorem q8_orders :
    (∃ φ : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective φ ∧
      φ 1 = 1 ∧ φ (a 2) = -1 ∧ φ (a 1) = cA ∧ φ (a 3) = -cA ∧ φ (xa 0) = cB ∧
      φ (xa 2) = -cB ∧ φ (xa 3) = cC ∧ φ (xa 1) = -cC) ∧
    (∀ x : QuaternionGroup 2, x ^ 2 = 1 ↔ x = 1 ∨ x = a 2) ∧
    (∀ x : QuaternionGroup 2, x ^ 2 = a 2 ↔
      x = a 1 ∨ x = a 3 ∨ x = xa 0 ∨ x = xa 2 ∨ x = xa 3 ∨ x = xa 1) ∧
    (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ 2 = 1).card = 2 ∧
    (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ 2 = a 2).card = 6 ∧
    (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ 4 = 1).card = 8 ∧
    (Finset.univ.filter fun x : QuaternionGroup 2 => orderOf x = 1).card = 1 ∧
    (Finset.univ.filter fun x : QuaternionGroup 2 => orderOf x = 2).card = 1 ∧
    (Finset.univ.filter fun x : QuaternionGroup 2 => orderOf x = 4).card = 6 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have mul : ∀ x y, mfun (x * y) = mfun x * mfun y := by decide +kernel
    have inj : ∀ x y, mfun x = mfun y → x = y := by decide +kernel
    have one : mfun 1 = 1 := by decide +kernel
    have tinj : Function.Injective toC := by
      intro M N h
      ext1 i j
      exact GaussianInt.toComplex_inj.mp (congrFun (congrFun h i) j)
    let ψ : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) GaussianInt :=
      { toFun := mfun, map_one' := one, map_mul' := mul }
    let φ := (toC.toMonoidHom).comp ψ
    have val : ∀ (q) (N : Matrix (Fin 2) (Fin 2) GaussianInt) (M : Matrix (Fin 2) (Fin 2) ℂ),
        mfun q = N → toC N = M → φ q = M := fun q N M h1 h2 => by
      change toC (mfun q) = M
      rw [h1, h2]
    have tA : toC gA = cA := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toC, gA, cA, GaussianInt.toComplex_def]
    have tB : toC gB = cB := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toC, gB, cB]
    have tC : toC (gA * gB) = cC := by
      rw [map_mul, tA, tB]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cA, cB, cC, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨φ, fun x y h => inj x y (tinj h), map_one φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact val _ (-1) _ (by decide +kernel) (by rw [map_neg, map_one])
    · exact val _ gA _ (by decide +kernel) tA
    · exact val _ (-gA) _ (by decide +kernel) (by rw [map_neg, tA])
    · exact val _ gB _ (by decide +kernel) tB
    · exact val _ (-gB) _ (by decide +kernel) (by rw [map_neg, tB])
    · exact val _ (gA * gB) _ (by decide +kernel) tC
    · exact val _ (-(gA * gB)) _ (by decide +kernel) (by rw [map_neg, tC])
  · simp only [orderOf_eq_one_iff]
    decide
  · simp only [orderOf_eq_prime_iff]
    decide
  · have h : ∀ x : QuaternionGroup 2, orderOf x = 4 ↔ (x ^ 4 = 1 ∧ x ^ 2 ≠ 1) := by
      intro x
      constructor
      · intro h
        exact ⟨by have := pow_orderOf_eq_one x; rwa [h] at this,
          fun e => by have := orderOf_dvd_of_pow_eq_one e; rw [h] at this; norm_num at this⟩
      · rintro ⟨u, v⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using v) (by simpa using u)
    simp only [h]
    decide

abbrev Q := QuaternionGroup 2
abbrev Z : Subgroup Q := zpowers (a 2)
abbrev Hi : Subgroup Q := zpowers (a 1)
abbrev Hj : Subgroup Q := zpowers (xa 0)
abbrev Hk : Subgroup Q := zpowers (xa 3)

lemma memz (g x : Q) : x ∈ zpowers g ↔ ∃ n : Fin 4, g ^ n.val = x := by
  have h4 : ∀ g : Q, g ^ 4 = 1 := by decide
  rw [← (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]
  · rintro ⟨n, h⟩
    exact ⟨n.val, h⟩

lemma memZ (x : Q) : x ∈ Z ↔ x = 1 ∨ x = a 2 := by
  rw [memz]; revert x; decide
lemma memHi (x : Q) : x ∈ Hi ↔ x = 1 ∨ x = a 2 ∨ x = a 1 ∨ x = a 3 := by
  rw [memz]; revert x; decide
lemma memHj (x : Q) : x ∈ Hj ↔ x = 1 ∨ x = a 2 ∨ x = xa 0 ∨ x = xa 2 := by
  rw [memz]; revert x; decide
lemma memHk (x : Q) : x ∈ Hk ↔ x = 1 ∨ x = a 2 ∨ x = xa 3 ∨ x = xa 1 := by
  rw [memz]; revert x; decide

lemma neg_mem (K : Subgroup Q) (hK : K ≠ ⊥) : a 2 ∈ K := by
  have h : ∀ g : Q, g ≠ 1 → g = a 2 ∨ g * g = a 2 := by decide
  obtain ⟨⟨g, hg⟩, hne⟩ := K.ne_bot_iff_exists_ne_one.1 hK
  have hg1 : g ≠ 1 := fun e => hne (Subtype.ext e)
  rcases h _ hg1 with e | e
  · exact e ▸ hg
  · exact e ▸ K.mul_mem hg hg

lemma sup_top (x y : Q) (h : ∀ g : Q, ∃ m : Fin 4, ∃ n : Fin 4, x ^ m.val * y ^ n.val = g) :
    zpowers x ⊔ zpowers y = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨m, n, rfl⟩ := h g
  exact mul_mem (Subgroup.mem_sup_left (Subgroup.npow_mem_zpowers _ _))
    (Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ _))

set_option linter.unusedSimpArgs false in
lemma all_subgroups (H : Subgroup Q) :
    H = ⊥ ∨ H = Z ∨ H = Hi ∨ H = Hj ∨ H = Hk ∨ H = ⊤ := by
  by_cases h0 : H = ⊥
  · exact .inl h0
  have n := neg_mem H h0
  have zle : Z ≤ H := zpowers_le.mpr n
  by_cases hz : H ≤ Z
  · exact .inr (.inl (le_antisymm hz zle))
  obtain ⟨x, hx, hxz⟩ := Set.not_subset.mp hz
  have cyc : ∀ x : Q, x ∈ Z ∨ (x ∈ Hi ∧ a 1 ∈ zpowers x) ∨ (x ∈ Hj ∧ xa 0 ∈ zpowers x) ∨
      (x ∈ Hk ∧ xa 3 ∈ zpowers x) := by
    simp only [memZ, memHi, memHj, memHk, memz]
    decide
  have step : ∀ g : Q, x ∈ zpowers g → g ∈ zpowers x → H = zpowers g ∨ H = ⊤ := by
    intro g h1 h2
    have gH : g ∈ H := (zpowers_le.mpr (show x ∈ H from hx)) h2
    by_cases hl : H ≤ zpowers g
    · exact .inl (le_antisymm hl (zpowers_le.mpr gH))
    obtain ⟨y, hy, hyg⟩ := Set.not_subset.mp hl
    have gen : ∀ g y : Q, orderOf g = 4 → y ∉ zpowers g →
        ∀ w : Q, ∃ m : Fin 4, ∃ n : Fin 4, g ^ m.val * y ^ n.val = w := by
      simp only [orderOf_eq_iff (show 0 < 4 by norm_num), memz]
      decide
    have go : orderOf g = 4 := by
      have zg : g ∉ Z := fun c => hxz ((zpowers_le.mpr c : zpowers g ≤ Z) h1)
      have o4 : ∀ g : Q, ¬ (g = 1 ∨ g = a 2) → g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by decide
      rw [memZ] at zg
      obtain ⟨u, v⟩ := o4 g zg
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using v) (by simpa using u)
    refine .inr (eq_top_iff.mpr ?_)
    rw [← sup_top g y (gen g y go hyg)]
    exact sup_le (zpowers_le.mpr gH) (zpowers_le.mpr hy)
  rcases cyc x with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (hxz h).elim
  · rcases step _ h h' with e | e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inr (.inr e))))
  · rcases step _ h h' with e | e
    · exact .inr (.inr (.inr (.inl e)))
    · exact .inr (.inr (.inr (.inr (.inr e))))
  · rcases step _ h h' with e | e
    · exact .inr (.inr (.inr (.inr (.inl e))))
    · exact .inr (.inr (.inr (.inr (.inr e))))

/-- x.grp.zoo.quaternion-group.03.solution -/
theorem q8_lattice :
    (∀ H : Subgroup Q, H = ⊥ ∨ H = Z ∨ H = Hi ∨ H = Hj ∨ H = Hk ∨ H = ⊤) ∧
    [(⊥ : Subgroup Q), Z, Hi, Hj, Hk, ⊤].Nodup ∧
    (⊥ ⋖ Z ∧ Z ⋖ Hi ∧ Z ⋖ Hj ∧ Z ⋖ Hk ∧ Hi ⋖ ⊤ ∧ Hj ⋖ ⊤ ∧ Hk ⋖ ⊤) ∧
    (¬ Hi ≤ Hj ∧ ¬ Hj ≤ Hi ∧ ¬ Hi ≤ Hk ∧ ¬ Hk ≤ Hi ∧ ¬ Hj ≤ Hk ∧ ¬ Hk ≤ Hj) ∧
    (Hi ⊓ Hj = Z ∧ Hi ⊓ Hk = Z ∧ Hj ⊓ Hk = Z) ∧
    (Hi ⊔ Hj = ⊤ ∧ Hi ⊔ Hk = ⊤ ∧ Hj ⊔ Hk = ⊤) ∧
    Hi ⊓ (Hj ⊔ Hk) ≠ (Hi ⊓ Hj) ⊔ (Hi ⊓ Hk) ∧
    (∀ H : Subgroup Q, H ≠ ⊥ → Z ≤ H) ∧
    (∃ _ : Z.Normal, IsKleinFour (Q ⧸ Z) ∧
      Nonempty (Subgroup (Q ⧸ Z) ≃o {H : Subgroup Q // Z ≤ H})) := by
  have nij : ¬ Hi ≤ Hj := fun h => by
    have := h (mem_zpowers (a 1 : Q)); rw [memHj] at this; exact absurd this (by decide)
  have nji : ¬ Hj ≤ Hi := fun h => by
    have := h (mem_zpowers (xa 0 : Q)); rw [memHi] at this; exact absurd this (by decide)
  have nik : ¬ Hi ≤ Hk := fun h => by
    have := h (mem_zpowers (a 1 : Q)); rw [memHk] at this; exact absurd this (by decide)
  have nki : ¬ Hk ≤ Hi := fun h => by
    have := h (mem_zpowers (xa 3 : Q)); rw [memHi] at this; exact absurd this (by decide)
  have njk : ¬ Hj ≤ Hk := fun h => by
    have := h (mem_zpowers (xa 0 : Q)); rw [memHk] at this; exact absurd this (by decide)
  have nkj : ¬ Hk ≤ Hj := fun h => by
    have := h (mem_zpowers (xa 3 : Q)); rw [memHj] at this; exact absurd this (by decide)
  have mij : Hi ⊓ Hj = Z := by
    ext x; rw [mem_inf, memHi, memHj, memZ]; revert x; decide
  have mik : Hi ⊓ Hk = Z := by
    ext x; rw [mem_inf, memHi, memHk, memZ]; revert x; decide
  have mjk : Hj ⊓ Hk = Z := by
    ext x; rw [mem_inf, memHj, memHk, memZ]; revert x; decide
  have sij : Hi ⊔ Hj = ⊤ := sup_top _ _ (by decide)
  have sik : Hi ⊔ Hk = ⊤ := sup_top _ _ (by decide)
  have sjk : Hj ⊔ Hk = ⊤ := sup_top _ _ (by decide)
  have Zb : ¬ Z ≤ ⊥ := fun h => by
    have := h (mem_zpowers (a 2 : Q)); rw [mem_bot] at this; exact absurd this (by decide)
  have zi : Z ≤ Hi := mij ▸ inf_le_left
  have zj : Z ≤ Hj := mij ▸ inf_le_right
  have zk : Z ≤ Hk := mik ▸ inf_le_right
  have iZ : ¬ Hi ≤ Z := fun h => nij (h.trans zj)
  have jZ : ¬ Hj ≤ Z := fun h => nji (h.trans zi)
  have kZ : ¬ Hk ≤ Z := fun h => nki (h.trans zi)
  have ti : ¬ (⊤ : Subgroup Q) ≤ Hi := fun h => nji (le_top.trans h)
  have tj : ¬ (⊤ : Subgroup Q) ≤ Hj := fun h => nij (le_top.trans h)
  have tk : ¬ (⊤ : Subgroup Q) ≤ Hk := fun h => nik (le_top.trans h)
  have tZ : ¬ (⊤ : Subgroup Q) ≤ Z := fun h => iZ (le_top.trans h)
  have tb : ¬ (⊤ : Subgroup Q) ≤ ⊥ := fun h => Zb (le_top.trans h)
  have ib : ¬ Hi ≤ ⊥ := fun h => Zb (zi.trans h)
  have jb : ¬ Hj ≤ ⊥ := fun h => Zb (zj.trans h)
  have kb : ¬ Hk ≤ ⊥ := fun h => Zb (zk.trans h)
  have ne : ∀ {A B : Subgroup Q}, ¬ B ≤ A → A ≠ B := fun h e => h (e ▸ le_rfl)
  have cov : ∀ {A B : Subgroup Q}, A ≤ B → ¬ B ≤ A →
      (∀ C : Subgroup Q, C = ⊥ ∨ C = Z ∨ C = Hi ∨ C = Hj ∨ C = Hk ∨ C = ⊤ →
        A ≤ C → C ≤ B → C = A ∨ C = B) → A ⋖ B := by
    intro A B h1 h2 h3
    refine ⟨lt_of_le_not_ge h1 h2, fun C c1 c2 => ?_⟩
    rcases h3 C (all_subgroups C) c1.le c2.le with e | e
    · exact c1.ne' e
    · exact c2.ne e
  refine ⟨all_subgroups, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨nij, nji, nik, nki, njk, nkj⟩,
    ⟨mij, mik, mjk⟩, ⟨sij, sik, sjk⟩, ?_, fun H h => zpowers_le.mpr (neg_mem H h), ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨ne Zb, ne ib, ne jb, ne kb, ne tb⟩, ⟨ne iZ, ne jZ, ne kZ, ne tZ⟩,
      ⟨ne nji, ne nki, ne ti⟩, ⟨ne nkj, ne tj⟩, ne tk⟩
  · refine cov bot_le Zb fun C hC _ c => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, (iZ c).elim, (jZ c).elim, (kZ c).elim, (tZ c).elim]
  · refine cov zi iZ fun C hC l c => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(Zb l).elim, .inl rfl, .inr rfl, (nji c).elim, (nki c).elim, (ti c).elim]
  · refine cov zj jZ fun C hC l c => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(Zb l).elim, .inl rfl, (nij c).elim, .inr rfl, (nkj c).elim, (tj c).elim]
  · refine cov zk kZ fun C hC l c => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(Zb l).elim, .inl rfl, (nik c).elim, (njk c).elim, .inr rfl, (tk c).elim]
  · refine cov le_top ti fun C hC l _ => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(ib l).elim, (iZ l).elim, .inl rfl, (nij l).elim, (nik l).elim, .inr rfl]
  · refine cov le_top tj fun C hC l _ => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(jb l).elim, (jZ l).elim, (nji l).elim, .inl rfl, (njk l).elim, .inr rfl]
  · refine cov le_top tk fun C hC l _ => ?_
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(kb l).elim, (kZ l).elim, (nki l).elim, (nkj l).elim, .inl rfl, .inr rfl]
  · rw [sjk, inf_top_eq, mij, mik, sup_idem]
    exact (ne iZ).symm
  · have nz : Z.Normal := ⟨fun x hx g => by
      rw [memZ] at hx ⊢
      have h : ∀ x g : Q, x = 1 ∨ x = a 2 → g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = a 2 := by decide
      exact h x g hx⟩
    refine ⟨nz, ?_, ⟨QuotientGroup.comapMk'OrderIso Z⟩⟩
    have c4 : Nat.card (Q ⧸ Z) = 4 := by
      have z2 : Nat.card Z = 2 := by
        rw [Nat.card_zpowers]
        exact orderOf_eq_prime (by decide) (by decide)
      have h := Z.card_eq_card_quotient_mul_card_subgroup
      rw [z2, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
      omega
    have e2 : ∀ x : Q ⧸ Z, x ^ 2 = 1 := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, memZ]
      revert g; decide
    have : Nontrivial (Q ⧸ Z) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact { card_four := c4
            exponent_two := (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun x hx =>
              orderOf_eq_prime (e2 x) hx }

lemma order8 {G : Type*} [Group G] (h8 : Nat.card G = 8) (nc : ¬ ∀ x y : G, x * y = y * x) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have h := Arche.Lessons.Astra.ClassificationOrder1.Largest.certificate (G := G) h8
  obtain ⟨_, _, _, _, _, c1, c2, c3, _, _, i, hi, _⟩ := h
  have tr : ∀ {H : Type} [Group H], (∀ x y : H, x * y = y * x) → Nonempty (G ≃* H) → False := by
    intro H _ c ⟨e⟩
    exact nc fun x y => e.injective (by rw [map_mul, map_mul, c])
  fin_cases i
  · exact (tr c1 hi).elim
  · exact (tr c2 hi).elim
  · exact (tr c3 hi).elim
  · exact .inl hi
  · exact .inr hi

lemma Q_normal (H : Subgroup Q) : H.Normal := by
  have h : ∀ g x : Q, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by decide
  refine ⟨fun x hx g => ?_⟩
  rcases h g x with e | e
  · rw [e]; exact hx
  · rw [e]; exact inv_mem hx

/-- x.grp.zoo.quaternion-group.04.solution -/
theorem q8_normal :
    (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
    (¬ ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 → (¬ ∀ x y : G, x * y = y * x) →
      (∀ H : Subgroup G, H.Normal) → Nonempty (G ≃* QuaternionGroup 2)) := by
  refine ⟨Q_normal, fun h => ?_, fun G _ h8 nc hn => ?_⟩
  · have := h (QuaternionGroup 2) Q_normal (a 1) (xa 0)
    exact absurd this (by decide)
  · rcases order8 h8 nc with ⟨⟨e⟩⟩ | h
    · exfalso
      have n := hn ((zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).comap e.toMonoidHom)
      have c := n.conj_mem (e.symm (.sr 0)) (by simp [mem_comap]) (e.symm (.r 1))
      rw [mem_comap] at c
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_inv,
        MulEquiv.apply_symm_apply] at c
      rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at c
      obtain ⟨k, hk⟩ := c
      have s2 : (DihedralGroup.sr 0 : DihedralGroup 4) ^ 2 = 1 := by decide
      rw [← Nat.div_add_mod k 2, pow_add, pow_mul, s2, one_pow, one_mul] at hk
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
    · exact h

end Arche.Lessons.Sol.L8.B25
