import Arche.Lessons.Next.N9Lost.DualTest

/-!
# Rings that are injective over themselves, and maps that see

Certificate for `x.mod.lost.extend.solution`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.Extend

open Injective DualTest

universe u v w

/-- Step 1. The group `ℤ` is not divisible, so it is not injective. -/
theorem integers : ¬ IsInjective.{0, 0, w} ℤ ℤ := fun h => by
  obtain ⟨y, hy⟩ := DivisibleInjective.divisible_injective.{0, 0, w}.1 ℤ ℤ h 2 two_ne_zero 1
  rw [smul_eq_mul] at hy
  omega

section One
open Polynomial
variable (K : Type u) [Field K]

/-- The ring `K[x]/(x²)`. -/
abbrev Dual := K[X] ⧸ Ideal.span {(X : K[X]) ^ 2}

variable {K}

/-- The element `a + b x`. -/
def el (a b : K) : Dual K := Ideal.Quotient.mk _ (C a + C b * X)

theorem x_sq : (el 0 1 : Dual K) * el 0 1 = 0 := by
  rw [el, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨1, by simp; ring⟩

theorem el_eq (a b : K) : el a b = el a 0 + el b 0 * el 0 1 := by
  simp only [el, ← map_mul, ← map_add]
  congr 1
  simp

theorem el_mul (a b c d : K) : el a b * el c d = el (a * c) (a * d + b * c) := by
  rw [el, el, el, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  exact ⟨C (b * d), by simp only [map_mul, map_add]; ring⟩

/-- Every element has the form `a + b x`. -/
theorem exists_el (r : Dual K) : ∃ a b, r = el a b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨p.coeff 0, p.coeff 1, ?_⟩
  rw [el, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro d hd
  interval_cases d <;> simp [coeff_X, coeff_C]

theorem el_eq_zero {a b : K} (h : el a b = 0) : a = 0 ∧ b = 0 := by
  rw [el, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  exact ⟨by simpa using h 0 (by norm_num), by simpa [coeff_C] using h 1 (by norm_num)⟩

theorem el_one : (el 1 0 : Dual K) = 1 := by simp [el]

/-- Step 1. The ideals of `K[x]/(x²)` are `0`, `(x)` and the ring. -/
theorem ideals (I : Ideal (Dual K)) : I = ⊥ ∨ I = Ideal.span {el 0 1} ∨ I = ⊤ := by
  by_cases h : ∃ a b : K, a ≠ 0 ∧ el a b ∈ I
  · -- `a + b x` with `a ≠ 0` has an inverse
    obtain ⟨a, b, ha, hab⟩ := h
    refine Or.inr (Or.inr ((Ideal.eq_top_iff_one I).2 ?_))
    have := I.mul_mem_left (el a⁻¹ (-(a⁻¹ * b * a⁻¹))) hab
    rwa [el_mul, inv_mul_cancel₀ ha, show a⁻¹ * b + -(a⁻¹ * b * a⁻¹) * a = 0 by field_simp; ring,
      el_one] at this
  · have zero {a b : K} (hab : el a b ∈ I) : a = 0 := by
      by_contra ha
      exact h ⟨a, b, ha, hab⟩
    have le : I ≤ Ideal.span {el 0 1} := fun r hr => by
      obtain ⟨a, b, rfl⟩ := exists_el r
      rw [zero hr]
      exact Ideal.mem_span_singleton'.2 ⟨el b 0, by rw [el_mul]; simp⟩
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · refine Or.inr (Or.inl (le_antisymm le ?_))
      obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨a, b, rfl⟩ := exists_el r
      have ha := zero hr
      subst ha
      have hb : b ≠ 0 := by rintro rfl; exact hr0 (by simp [el])
      rw [Ideal.span_singleton_le_iff_mem]
      have := I.mul_mem_left (el b⁻¹ 0) hr
      rwa [el_mul, mul_zero, zero_mul, add_zero, inv_mul_cancel₀ hb] at this

/-- Step 1. The ring `K[x]/(x²)` is injective over itself. -/
theorem dual_injective : IsInjective.{u, u, w} (Dual K) (Dual K) := by
  refine of_baer fun I h => ?_
  rcases ideals I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    have : (⟨x, hx⟩ : (⊥ : Ideal (Dual K))) = 0 := Subtype.ext ((Submodule.mem_bot _).1 hx)
    rw [this, map_zero, LinearMap.zero_apply]
  · have hx : (el 0 1 : Dual K) ∈ Ideal.span {(el 0 1 : Dual K)} := Ideal.mem_span_singleton_self _
    -- `x c = h(x²) = 0`
    have hc : el 0 1 * h ⟨el 0 1, hx⟩ = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      refine (congrArg h (Subtype.ext ?_)).trans (map_zero h)
      exact x_sq
    -- so `c = x d`
    obtain ⟨d, hd⟩ : ∃ d, h ⟨el 0 1, hx⟩ = el 0 1 * d := by
      obtain ⟨a, b, hab⟩ := exists_el (h ⟨el 0 1, hx⟩)
      rw [hab, el_mul] at hc
      have ha : a = 0 := by simpa using (el_eq_zero hc).2
      exact ⟨el b 0, by rw [hab, ha, el_mul]; simp⟩
    refine ⟨LinearMap.toSpanSingleton _ _ d, fun r hr => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    calc s * el 0 1 * d = s • h ⟨el 0 1, hx⟩ := by rw [hd, smul_eq_mul, mul_assoc]
      _ = h ⟨s * el 0 1, hr⟩ := (map_smul h s _).symm
  · exact ⟨h ∘ₗ Submodule.topEquiv.symm.toLinearMap, fun x _ => rfl⟩

end One

section Two
open MvPolynomial
variable (K : Type u) [Field K]

/-- The relations `x²`, `x y`, `y²`. -/
def rel : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}

/-- The ring `K[x, y]/(x², x y, y²)`. -/
abbrev Two := MvPolynomial (Fin 2) K ⧸ rel K

variable {K}

def x : Two K := Ideal.Quotient.mk _ (X 0)
def y : Two K := Ideal.Quotient.mk _ (X 1)

/-- The coordinates of `a + b x + c y`: the map to `K ⊕ K²`, where the elements of `K²` have the
product `0`. -/
def coord : Two K →ₐ[K] TrivSqZeroExt K (K × K) :=
  Ideal.Quotient.liftₐ (rel K)
    (aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]) fun p hp => by
      refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ h h' => by rw [map_add, h, h',
        add_zero]) (fun a _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hp
      rintro p (rfl | rfl | rfl) <;> simp [pow_two]

theorem coord_x : coord (x : Two K) = TrivSqZeroExt.inr (1, 0) := by
  change aeval _ (X 0) = _
  simp

theorem coord_y : coord (y : Two K) = TrivSqZeroExt.inr (0, 1) := by
  change aeval _ (X 1) = _
  simp

theorem xx : (x : Two K) * x = 0 := by
  rw [x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
  exact Ideal.subset_span (by simp)

theorem xy : (x : Two K) * y = 0 := by
  rw [x, y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

theorem yy : (y : Two K) * y = 0 := by
  rw [y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
  exact Ideal.subset_span (by simp)

/-- The multiples of `x` and of `y` are the multiples by elements of `K`. -/
theorem scalar (r : Two K) : ∃ k : K, r * x = k • x ∧ r * y = k • y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, (Algebra.smul_def a x).symm, (Algebra.smul_def a y).symm⟩
  | add p q hp hq =>
    obtain ⟨a, ha, ha'⟩ := hp
    obtain ⟨b, hb, hb'⟩ := hq
    exact ⟨a + b, by rw [map_add, add_mul, ha, hb, add_smul],
      by rw [map_add, add_mul, ha', hb', add_smul]⟩
  | mul_X p i _ =>
    refine ⟨0, ?_, ?_⟩ <;> rw [map_mul, mul_assoc, zero_smul]
    · fin_cases i
      · exact (congrArg _ xx).trans (mul_zero _)
      · exact (congrArg _ ((mul_comm _ _).trans xy)).trans (mul_zero _)
    · fin_cases i
      · exact (congrArg _ xy).trans (mul_zero _)
      · exact (congrArg _ yy).trans (mul_zero _)

/-- `x` and `y` are linearly independent over `K`. -/
theorem independent {a b : K} (h : a • (x : Two K) = b • y) : a = 0 ∧ b = 0 := by
  have := congrArg (fun z => (coord z).snd) h
  simpa [coord_x, coord_y, eq_comm] using this

/-- Step 1. The map `k x ↦ k y` on the ideal `(x)` is linear and cannot be extended. -/
theorem no_extension : ∃ h : Ideal.span {(x : Two K)} →ₗ[Two K] Two K,
    (∀ (k : K) (hk : k • x ∈ Ideal.span {(x : Two K)}), h ⟨k • x, hk⟩ = k • y) ∧
      ¬ ∃ g : Two K →ₗ[Two K] Two K, ∀ z : Ideal.span {(x : Two K)}, g z = h z := by
  let p : Two K →ₗ[Two K] Ideal.span {(x : Two K)} :=
    LinearMap.codRestrict _ (LinearMap.toSpanSingleton (Two K) (Two K) x) fun r =>
      Ideal.mem_span_singleton'.2 ⟨r, rfl⟩
  have hp : Function.Surjective p := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨r, rfl⟩
  obtain ⟨h, hh⟩ := descend p hp (LinearMap.toSpanSingleton (Two K) (Two K) y) fun r hr => by
    obtain ⟨k, hk, hk'⟩ := scalar r
    have h0 : r * x = 0 := congrArg Subtype.val hr
    have : k = 0 := (independent (b := 0) (by rw [← hk, h0, zero_smul])).1
    change r * y = 0
    rw [hk', this, zero_smul]
  have value (k : K) (hk : k • x ∈ Ideal.span {(x : Two K)}) : h ⟨k • x, hk⟩ = k • y := by
    have e : (⟨k • x, hk⟩ : Ideal.span {(x : Two K)}) = p (algebraMap K _ k) :=
      Subtype.ext (Algebra.smul_def k x)
    rw [e, hh]
    exact (Algebra.smul_def k y).symm
  refine ⟨h, value, fun ⟨g, hg⟩ => ?_⟩
  have hx : (1 : K) • (x : Two K) ∈ Ideal.span {(x : Two K)} := by
    rw [one_smul]; exact Ideal.mem_span_singleton_self _
  -- `r = g(1)` has `x r = y`
  have e : g 1 * x = y := by
    calc g 1 * x = x • g 1 := mul_comm _ _
      _ = g ((1 : K) • x) := by rw [← map_smul, smul_eq_mul, mul_one, one_smul]
      _ = (1 : K) • y := (hg ⟨_, hx⟩).trans (value 1 hx)
      _ = y := one_smul K y
  obtain ⟨k, hk, -⟩ := scalar (g 1)
  exact one_ne_zero (independent (a := k) (b := 1) (by rw [← hk, e, one_smul])).2

theorem two_not_injective : ¬ IsInjective.{u, u, max u w} (Two K) (Two K) := fun H => by
  obtain ⟨h, -, hn⟩ := no_extension (K := K)
  exact hn (H.all.{u, u, w, u} _ _ h)

end Two

section Count

/-- The elements of `ℚ/ℤ` that `n` kills are the classes of `k / n`; there are `n` of them. -/
def killed (n : ℕ) : Type := {t : QZ // n • t = 0}

theorem card_killed (n : ℕ) (hn : 0 < n) : Nat.card (killed n) = n := by
  have cls_kill (k : ℤ) : n • cls (k / n) = 0 := by
    rw [← natCast_zsmul, zsmul_cls, cls_eq_zero]
    exact ⟨k, by push_cast; field_simp⟩
  let f : Fin n → killed n := fun k => ⟨cls ((k : ℤ) / n), cls_kill _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h : cls ((a : ℤ) / n) = cls ((b : ℤ) / n) := congrArg Subtype.val hab
      have h' : cls (((a : ℤ) / n) - ((b : ℤ) / n)) = 0 := by
        rw [cls, QuotientAddGroup.mk_sub]; exact sub_eq_zero.2 h
      obtain ⟨z, hz⟩ := (cls_eq_zero _).1 h'
      have e : (n * z : ℤ) = a - b := by
        have : (n * z : ℚ) = a - b := by rw [hz]; push_cast; field_simp
        exact_mod_cast this
      have hz0 : z = 0 := by
        have ha := a.isLt
        have hb := b.isLt
        by_contra h0
        rcases lt_or_gt_of_ne h0 with h1 | h1 <;> nlinarith
      rw [hz0, mul_zero] at e
      exact Fin.ext (by omega)
    · rintro ⟨t, ht⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
      have ht' : cls ((n : ℤ) * r) = 0 := by rw [← zsmul_cls, natCast_zsmul]; exact ht
      obtain ⟨z, hz⟩ := (cls_eq_zero _).1 ht'
      have hn' : (n : ℤ) ≠ 0 := by omega
      have h0 := Int.emod_nonneg z hn'
      have h1 := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < n)
      refine ⟨⟨(z % n).toNat, by omega⟩, Subtype.ext ?_⟩
      change cls _ = cls r
      rw [← sub_eq_zero]
      change cls (_ - r) = 0
      refine (cls_eq_zero _).2 ⟨-(z / n), ?_⟩
      have e : ((z % n).toNat : ℤ) = z - n * (z / n) := by
        rw [Int.toNat_of_nonneg h0, Int.emod_def]
      have hr : r = z / n := by
        rw [hz]; push_cast; field_simp
      simp only [e]
      rw [hr]
      push_cast
      field_simp
      ring
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- A homomorphism from `ℤ/n` is given by an image of `1` that `n` kills. -/
def fromCyclic (n : ℕ) : (ZMod n →+ QZ) ≃ killed n :=
  (ZMod.lift n (A := QZ)).symm.trans
    { toFun := fun f => ⟨f.1 1, by
        rw [← map_nsmul, nsmul_one]; exact f.2⟩
      invFun := fun t => ⟨zmultiplesHom QZ t.1, (natCast_zsmul t.1 n).trans t.2⟩
      left_inv := fun f => Subtype.ext (AddMonoidHom.ext_int (one_zsmul _))
      right_inv := fun t => Subtype.ext (one_zsmul _) }

theorem fromCyclic_symm (n : ℕ) (t : killed n) (z : ℤ) :
    (fromCyclic n).symm t (z : ZMod n) = z • t.1 := by
  exact ZMod.lift_coe n (A := QZ) _ z

/-- A homomorphism from a direct sum is given by its values on the two parts. -/
def onPairs (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (A × B →+ QZ) ≃ (A →+ QZ) × (B →+ QZ) where
  toFun χ := (χ.comp (AddMonoidHom.inl A B), χ.comp (AddMonoidHom.inr A B))
  invFun p := p.1.coprod p.2
  left_inv χ := AddMonoidHom.coprod_unique χ
  right_inv _ := Prod.ext (AddMonoidHom.coprod_comp_inl _ _) (AddMonoidHom.coprod_comp_inr _ _)

/-- Step 2. There are `4 · 6 = 24` homomorphisms. -/
theorem count : Nat.card (ZMod 4 × ZMod 6 →+ QZ) = 24 := by
  rw [Nat.card_congr (onPairs (ZMod 4) (ZMod 6)), Nat.card_prod, Nat.card_congr (fromCyclic 4),
    Nat.card_congr (fromCyclic 6), card_killed 4 (by norm_num), card_killed 6 (by norm_num)]

/-- Step 2. The homomorphisms `(a, b) ↦ a/4` and `(a, b) ↦ b/6`. -/
theorem examples : ∃ χ ψ : ZMod 4 × ZMod 6 →+ QZ,
    (∀ a b : ℤ, χ (a, b) = cls (a / 4) ∧ ψ (a, b) = cls (b / 6)) ∧
      χ (2, 0) = cls (1 / 2) ∧ χ (2, 0) ≠ 0 ∧ ψ (0, 2) = cls (1 / 3) ∧ ψ (0, 2) ≠ 0 := by
  have k4 : 4 • cls (1 / 4) = 0 := by
    rw [← natCast_zsmul, zsmul_cls, cls_eq_zero]; exact ⟨1, by norm_num⟩
  have k6 : 6 • cls (1 / 6) = 0 := by
    rw [← natCast_zsmul, zsmul_cls, cls_eq_zero]; exact ⟨1, by norm_num⟩
  let χ := ((fromCyclic 4).symm ⟨_, k4⟩).comp (AddMonoidHom.fst (ZMod 4) (ZMod 6))
  let ψ := ((fromCyclic 6).symm ⟨_, k6⟩).comp (AddMonoidHom.snd (ZMod 4) (ZMod 6))
  have hχ (a : ℤ) (b : ZMod 6) : χ (a, b) = cls (a / 4) := by
    refine (fromCyclic_symm 4 ⟨_, k4⟩ a).trans ?_
    rw [zsmul_cls, mul_one_div]
  have hψ (a : ZMod 4) (b : ℤ) : ψ (a, b) = cls (b / 6) := by
    refine (fromCyclic_symm 6 ⟨_, k6⟩ b).trans ?_
    rw [zsmul_cls, mul_one_div]
  have v1 : χ (2, 0) = cls (1 / 2) := (hχ 2 0).trans (by norm_num)
  have v2 : ψ (0, 2) = cls (1 / 3) := (hψ 0 2).trans (by norm_num)
  refine ⟨χ, ψ, fun a b => ⟨hχ a b, hψ a b⟩, v1, ?_, v2, ?_⟩
  · rw [v1, Ne, cls_eq_zero]
    rintro ⟨z, hz⟩
    have : (2 * z : ℚ) = 1 := by rw [hz]; norm_num
    have : (2 * z : ℤ) = 1 := by exact_mod_cast this
    omega
  · rw [v2, Ne, cls_eq_zero]
    rintro ⟨z, hz⟩
    have : (3 * z : ℚ) = 1 := by rw [hz]; norm_num
    have : (3 * z : ℤ) = 1 := by exact_mod_cast this
    omega

end Count

/-- Step 3. The map `a ↦ (χ a)_χ` is injective. -/
theorem embed (A : Type u) [AddCommGroup A] :
    Function.Injective (AddMonoidHom.mk' (fun (a : A) (χ : A →+ QZ) => χ a)
      fun a b => funext fun χ => map_add χ a b) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra hne
  obtain ⟨χ, hχ⟩ := dual_test.{u, 0, 0}.1 A a hne
  exact hχ (congrFun ha χ)

/-- Step 3. In a product one divides in each component, so a product of copies of `ℚ/ℤ` is injective. -/
theorem product (ι : Type v) : IsInjective.{0, v, w} ℤ (ι → QZ) :=
  DivisibleInjective.divisible_injective.{0, v, w}.2.1 ℤ (ι → QZ) fun a ha f => by
    choose y hy using fun i => DivisibleInjective.circle_divisible a ha (f i)
    exact ⟨y, funext hy⟩

/-- `x.mod.lost.extend.solution`.  (a) Of the rings `ℤ`, `K[x]/(x²)` and `K[x, y]/(x², x y, y²)` only the
second one is injective over itself.  (b) There are `24` homomorphisms `ℤ/4 ⊕ ℤ/6 → ℚ/ℤ`, and
`(a, b) ↦ a/4` and `(a, b) ↦ b/6` are not `0` at `(2, 0)` and at `(0, 2)`.  (c) Every abelian group embeds
into a product of copies of `ℚ/ℤ`, and such a product is injective over `ℤ`. -/
theorem solution :
    (¬ IsInjective.{0, 0, w} ℤ ℤ ∧
      ∀ (K : Type u) [Field K],
        IsInjective.{u, u, w} (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2})
          (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2}) ∧
        ¬ IsInjective.{u, u, max u w} (Two K) (Two K)) ∧
    (Nat.card (ZMod 4 × ZMod 6 →+ QZ) = 24 ∧
      ∃ χ ψ : ZMod 4 × ZMod 6 →+ QZ,
        (∀ a b : ℤ, χ (a, b) = cls (a / 4) ∧ ψ (a, b) = cls (b / 6)) ∧
          χ (2, 0) = cls (1 / 2) ∧ χ (2, 0) ≠ 0 ∧ ψ (0, 2) = cls (1 / 3) ∧ ψ (0, 2) ≠ 0) ∧
    (∀ (A : Type u) [AddCommGroup A], ∃ (ι : Type u) (j : A →+ (ι → QZ)), Function.Injective j) ∧
    ∀ ι : Type v, IsInjective.{0, v, w} ℤ (ι → QZ) :=
  ⟨⟨integers, fun _ _ => ⟨dual_injective, two_not_injective.{u, w}⟩⟩, ⟨count, examples⟩,
    fun A _ => ⟨A →+ QZ, _, embed A⟩, product⟩

end Arche.Lessons.Next.N9Lost.Extend
