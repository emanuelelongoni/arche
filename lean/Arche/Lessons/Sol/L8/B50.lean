import Mathlib
import Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect

/-!
Certificates for worked solutions: Bezout on exponents 16, and building a semidirect product 1-7.
-/

namespace Arche.Lessons.Sol.L8.B50

open SemidirectProduct
open scoped SemidirectProduct

/-! ### Common tools -/

instance {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) [Fintype N] [Fintype H] :
    Fintype (N ⋊[φ] H) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

instance {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) [DecidableEq N] [DecidableEq H] :
    DecidableEq (N ⋊[φ] H) := SemidirectProduct.equivProd.decidableEq

lemma card_sd {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    Nat.card (N ⋊[φ] H) = Nat.card N * Nat.card H := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]

lemma noncomm_sd {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) (h : H) (x : N)
    (hx : φ h x ≠ x) : ∃ a b : N ⋊[φ] H, a * b ≠ b * a := by
  refine ⟨inr h, inl x, fun e => hx ?_⟩
  have := congrArg SemidirectProduct.left e
  simpa using this

abbrev Cyc (n : ℕ) := Multiplicative (ZMod n)

/-- The action of `C_m` on `N` in which the generator acts by `α`, where `α ^ m = 1`. -/
def act {N : Type*} [Group N] (m : ℕ) (α : MulAut N) (h : α ^ m = 1) : Cyc m →* MulAut N :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift m ⟨(zpowersHom (MulAut N) α).toAdditiveRight,
      by
        show Additive.ofMul (α ^ (m : ℤ)) = 0
        rw [zpow_natCast, h]; rfl⟩)

lemma act_int {N : Type*} [Group N] (m : ℕ) (α : MulAut N) (h : α ^ m = 1) (k : ℤ) :
    act m α h (Multiplicative.ofAdd (k : ZMod m)) = α ^ k := by
  show Additive.toMul (ZMod.lift m _ (k : ZMod m)) = α ^ k
  rw [ZMod.lift_coe]; rfl

lemma act_gen {N : Type*} [Group N] (m : ℕ) (α : MulAut N) (h : α ^ m = 1) :
    act m α h (Multiplicative.ofAdd 1) = α := by
  have := act_int m α h 1
  simpa using this

/-- Multiplication by a unit, as an automorphism of the cyclic group. -/
def mu {n : ℕ} (u : (ZMod n)ˣ) : MulAut (Cyc n) where
  toFun x := Multiplicative.ofAdd (u.val * x.toAdd)
  invFun x := Multiplicative.ofAdd (u.inv * x.toAdd)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    show u.inv * (u.val * x.toAdd) = x.toAdd
    rw [← mul_assoc, u.inv_val, one_mul]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    show u.val * (u.inv * x.toAdd) = x.toAdd
    rw [← mul_assoc, u.val_inv, one_mul]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    show u.val * (x.toAdd + y.toAdd) = u.val * x.toAdd + u.val * y.toAdd
    rw [mul_add]

lemma mu_apply {n : ℕ} (u : (ZMod n)ˣ) (x : Cyc n) :
    mu u x = Multiplicative.ofAdd (u.val * x.toAdd) := rfl

def muHom (n : ℕ) : (ZMod n)ˣ →* MulAut (Cyc n) where
  toFun := mu
  map_one' := by
    ext x; apply Multiplicative.toAdd.injective
    show (1 : ZMod n) * x.toAdd = x.toAdd
    rw [one_mul]
  map_mul' a b := by
    ext x; apply Multiplicative.toAdd.injective
    show (a.val * b.val) * x.toAdd = a.val * (b.val * x.toAdd)
    rw [mul_assoc]

lemma mu_pow {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) : mu u ^ k = mu (u ^ k) :=
  (map_pow (muHom n) u k).symm

lemma mu_one {n : ℕ} : mu (1 : (ZMod n)ˣ) = 1 := map_one (muHom n)

lemma mu_inj {n : ℕ} (u v : (ZMod n)ˣ) (h : mu u = mu v) : u = v := by
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  have := congrArg Multiplicative.toAdd this
  simp [mu_apply] at this
  exact Units.ext this

/-- Every automorphism of `ℤ/n` is some `mu u`. -/
lemma mu_surj {n : ℕ} (α : MulAut (Cyc n)) : ∃ u : (ZMod n)ˣ, α = mu u := by
  let e : (ZMod n)ˣ ≃* MulAut (Cyc n) :=
    ((MulAutMultiplicative (ZMod n)).trans (ZMod.AddAutEquivUnits n).toMultiplicative).symm
  have key : ∀ (β : MulAut (Cyc n)) (x : Cyc n),
      β x = Multiplicative.ofAdd ((β (Multiplicative.ofAdd 1)).toAdd * x.toAdd) := by
    intro β x
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ k := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow]; simp [hk]
    conv_lhs => rw [hx, map_zpow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hk, mul_comm]
  have h1 := key α (α.symm (Multiplicative.ofAdd 1))
  rw [MulEquiv.apply_symm_apply] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_ofAdd, toAdd_ofAdd] at h2
  refine ⟨Units.mkOfMulEqOne _ _ h2.symm, ?_⟩
  refine MulEquiv.ext fun x => ?_
  rw [mu_apply]; exact key α x

lemma card_aut (n : ℕ) [NeZero n] : Nat.card (MulAut (Cyc n)) = n.totient := by
  have e : (ZMod n)ˣ ≃ MulAut (Cyc n) :=
    Equiv.ofBijective mu ⟨fun a b => mu_inj a b, fun α => by
      obtain ⟨u, hu⟩ := mu_surj α; exact ⟨u, hu.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- A homomorphism into a group of order prime to the order of the source is trivial. -/
lemma hom_trivial {G K : Type*} [Group G] [Group K] [Finite G] [Finite K]
    (h : (Nat.card G).Coprime (Nat.card K)) (f : G →* K) : f = 1 := by
  ext g
  have h1 : orderOf (f g) ∣ Nat.card G := (orderOf_map_dvd f g).trans (orderOf_dvd_natCard g)
  have h2 : orderOf (f g) ∣ Nat.card K := orderOf_dvd_natCard _
  have := Nat.dvd_gcd h1 h2
  rw [h, Nat.dvd_one, orderOf_eq_one_iff] at this
  exact this

/-! ### Bezout on exponents 16 -/

theorem cube_comm {G : Type*} [Group G] [Finite G] (h3 : ¬ 3 ∣ Nat.card G)
    (hc : ∀ x y : G, (x * y) ^ 3 = x ^ 3 * y ^ 3) (x y : G) : x * y = y * x := by
  have star : ∀ x y : G, (y * x) ^ 2 = x ^ 2 * y ^ 2 := by
    intro x y
    have h := hc x y
    apply mul_left_cancel (a := x)
    apply mul_right_cancel (b := y)
    calc x * (y * x) ^ 2 * y = (x * y) ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = x ^ 3 * y ^ 3 := h
      _ = x * (x ^ 2 * y ^ 2) * y := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have sc : ∀ x y : G, y ^ 3 * x ^ 2 = x ^ 2 * y ^ 3 := by
    intro x y
    apply mul_right_cancel (b := x)
    calc y ^ 3 * x ^ 2 * x = y ^ 3 * x ^ 3 := by rw [mul_assoc, ← pow_succ]
      _ = (y * x) ^ 3 := (hc y x).symm
      _ = (y * x) ^ 2 * (y * x) := pow_succ _ _
      _ = x ^ 2 * y ^ 3 * x := by
        rw [star]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have cube : ∀ z : G, ∃ w : G, w ^ 3 = z := by
    have hco : (Nat.card G).Coprime 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
    intro z
    exact ⟨(powCoprime hco).symm z, (powCoprime hco).apply_symm_apply z⟩
  have sq : ∀ x z : G, z * x ^ 2 = x ^ 2 * z := by
    intro x z
    obtain ⟨w, rfl⟩ := cube z
    exact sc x w
  have h4 : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by
    rw [star y x]; exact sq x (y ^ 2)
  apply mul_left_cancel (a := x)
  apply mul_right_cancel (b := y)
  calc x * (x * y) * y = x ^ 2 * y ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (x * y) ^ 2 := h4.symm
    _ = x * (y * x) * y := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 3)

def um (a b c : ZMod 3) : M3 := !![1, a, c; 0, 1, b; 0, 0, 1]

lemma um_mul : ∀ a b c d e f : ZMod 3,
    um a b c * um d e f = um (a + d) (b + e) (c + f + a * e) := by
  intro a b c d e f
  ext i j
  fin_cases i <;> fin_cases j <;> simp [um, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma um_zero : um 0 0 0 = 1 := by decide

def uu (a b c : ZMod 3) : M3ˣ where
  val := um a b c
  inv := um (-a) (-b) (a * b - c)
  val_inv := by
    rw [um_mul, ← um_zero]; congr 1 <;> ring
  inv_val := by
    rw [um_mul, ← um_zero]; congr 1 <;> ring

/-- The upper unitriangular `3 × 3` matrices over `𝔽₃`. -/
def U : Subgroup M3ˣ where
  carrier := {g | ∃ a b c, (g : M3) = um a b c}
  one_mem' := ⟨0, 0, 0, um_zero.symm⟩
  mul_mem' := by
    rintro g h ⟨a, b, c, hg⟩ ⟨d, e, f, hh⟩
    exact ⟨_, _, _, by rw [Units.val_mul, hg, hh, um_mul]⟩
  inv_mem' := by
    rintro g ⟨a, b, c, hg⟩
    have : g = uu a b c := Units.ext hg
    subst this
    exact ⟨_, _, _, rfl⟩

lemma um_inj : ∀ a b c d e f : ZMod 3, um a b c = um d e f → a = d ∧ b = e ∧ c = f := by
  intro a b c d e f h
  exact ⟨congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 2, congrFun (congrFun h 0) 2⟩

lemma card_U : Nat.card U = 27 := by
  let f : ZMod 3 × ZMod 3 × ZMod 3 → U := fun t =>
    ⟨uu t.1 t.2.1 t.2.2, _, _, _, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, b, c⟩ ⟨d, e, g⟩ h
      have := congrArg (fun z : U => ((z : M3ˣ) : M3)) h
      obtain ⟨rfl, rfl, rfl⟩ := um_inj _ _ _ _ _ _ this
      rfl
    · rintro ⟨g, a, b, c, hg⟩
      exact ⟨(a, b, c), Subtype.ext (Units.ext hg.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

lemma um_cube : ∀ a b c : ZMod 3, um a b c ^ 3 = 1 := by decide

/-- x.tech.bezout-on-exponents.16.solution -/
theorem bezout16 :
    (∀ (G : Type*) [Group G] [Finite G], ¬ 3 ∣ Nat.card G →
      (∀ x y : G, (x * y) ^ 3 = x ^ 3 * y ^ 3) → ∀ x y : G, x * y = y * x) ∧
    (Nat.card U = 27 ∧ (∀ g : U, g ^ 3 = 1) ∧ (∀ x y : U, (x * y) ^ 3 = x ^ 3 * y ^ 3) ∧
      ∃ x y : U, (x : M3ˣ).val = um 1 0 0 ∧ (y : M3ˣ).val = um 0 1 0 ∧ x * y ≠ y * x) := by
  have cube : ∀ g : U, g ^ 3 = 1 := by
    rintro ⟨g, a, b, c, hg⟩
    apply Subtype.ext
    apply Units.ext
    show (g : M3) ^ 3 = 1
    rw [hg, um_cube]
  refine ⟨fun G _ _ h3 hc => cube_comm h3 hc, card_U, cube, fun x y => by simp [cube], ?_⟩
  refine ⟨⟨uu 1 0 0, _, _, _, rfl⟩, ⟨uu 0 1 0, _, _, _, rfl⟩, rfl, rfl, fun h => ?_⟩
  have := congrArg (fun z : U => ((z : M3ˣ) : M3)) h
  change um 1 0 0 * um 0 1 0 = um 0 1 0 * um 1 0 0 at this
  exact absurd this (by decide)

/-! ### Semidirect product 1 -/

lemma exists_3q (q t : ℕ) [NeZero q] (u : (ZMod q)ˣ) (_hu : u.val = (t : ZMod q))
    (h3 : u ^ 3 = 1) (h1 : u ≠ 1) :
    ∃ (G : Type) (_ : Group G), Nat.card G = 3 * q ∧ ∃ x y : G, x * y ≠ y * x := by
  have hα : mu u ^ 3 = 1 := by rw [mu_pow, h3, mu_one]
  refine ⟨Cyc q ⋊[act 3 (mu u) hα] Cyc 3, inferInstance, ?_, ?_⟩
  · have hc : ∀ n [NeZero n], Nat.card (Cyc n) = n := fun n _ => by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [card_sd, hc, hc, mul_comm]
  · refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ?_
    rw [act_gen]
    intro h
    have := congrArg Multiplicative.toAdd h
    simp [mu_apply] at this
    exact h1 (Units.ext (by simpa using this))

lemma exists_t (q t : ℕ) [NeZero q] (h3 : (t : ZMod q) ^ 3 = 1) (h1 : (t : ZMod q) ≠ 1) :
    ∃ (G : Type) (_ : Group G), Nat.card G = 3 * q ∧ ∃ x y : G, x * y ≠ y * x := by
  have h : (t : ZMod q) * (t : ZMod q) ^ 2 = 1 := by rw [← pow_succ']; exact h3
  refine exists_3q q t (Units.mkOfMulEqOne _ _ h) rfl (Units.ext ?_) (fun e => h1 ?_)
  · rw [Units.val_pow_eq_pow_val]; exact h3
  · exact congrArg Units.val e

/-- x.tech.build-a-semidirect-product.01.solution -/
theorem sd01 :
    (∀ q : ℕ, q.Prime → q < 50 →
      ((∃ (G : Type) (_ : Group G), Nat.card G = 3 * q ∧ ∃ x y : G, x * y ≠ y * x) ↔
        q = 2 ∨ q = 7 ∨ q = 13 ∨ q = 19 ∨ q = 31 ∨ q = 37 ∨ q = 43)) ∧
    (∀ (G : Type) [Group G], Nat.card G = 9 → ∀ x y : G, x * y = y * x) ∧
    (∀ q : ℕ, q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 41 ∨ q = 47 →
      ∀ (G : Type) [Group G], Nat.card G = 3 * q → IsCyclic G) ∧
    ((2 : ZMod 7) ^ 3 = 1 ∧ (3 : ZMod 13) ^ 3 = 1 ∧ (7 : ZMod 19) ^ 3 = 1 ∧
      (5 : ZMod 31) ^ 3 = 1 ∧ (10 : ZMod 37) ^ 3 = 1 ∧ (6 : ZMod 43) ^ 3 = 1) ∧
    (∃ α : MulAut (Cyc 3), ∃ h : α ^ 2 = 1, (∀ x, α x = x⁻¹) ∧
      Nonempty (Cyc 3 ⋊[act 2 α h] Cyc 2 ≃* Equiv.Perm (Fin 3))) := by
  have nine : ∀ (G : Type) [Group G], Nat.card G = 9 → ∀ x y : G, x * y = y * x := by
    intro G _ hG x y
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 3) (by rw [hG]; norm_num)).mul_comm x y
  have cyc : ∀ q : ℕ, q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 41 ∨ q = 47 →
      ∀ (G : Type) [Group G], Nat.card G = 3 * q → IsCyclic G := by
    intro q hq G _ hG
    have hp : q.Prime := by rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have : Fact q.Prime := ⟨hp⟩
    have h3 : 3 < q := by omega
    have hd : ¬ 3 ∣ q - 1 := by omega
    exact ((Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect.classification.{0}
      Nat.prime_three h3).2.1 hd G hG).1
  have neg : (-1 : (ZMod 3)ˣ) ^ 2 = 1 := by decide
  have hα : mu (-1 : (ZMod 3)ˣ) ^ 2 = 1 := by rw [mu_pow, neg, mu_one]
  have hinv : ∀ x : Cyc 3, mu (-1 : (ZMod 3)ˣ) x = x⁻¹ := by decide
  have s3 : Nonempty (Cyc 3 ⋊[act 2 _ hα] Cyc 2 ≃* Equiv.Perm (Fin 3)) := by
    let c : Equiv.Perm (Fin 3) := finRotate 3
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hc : c ^ 3 = 1 := by decide
    have hs : s ^ 2 = 1 := by decide
    let fn : Cyc 3 →* Equiv.Perm (Fin 3) :=
      { toFun := fun x => c ^ x.toAdd.val, map_one' := by decide, map_mul' := by decide }
    let fg : Cyc 2 →* Equiv.Perm (Fin 3) :=
      { toFun := fun x => s ^ x.toAdd.val, map_one' := by decide, map_mul' := by decide }
    let F : Cyc 3 ⋊[act 2 _ hα] Cyc 2 →* Equiv.Perm (Fin 3) :=
      SemidirectProduct.lift fn fg (by
        intro g
        have : g = Multiplicative.ofAdd ((g.toAdd.val : ℤ) : ZMod 2) := by
          apply Multiplicative.toAdd.injective; simp
        rw [this, act_int]
        generalize Multiplicative.toAdd g = k
        refine MonoidHom.ext fun x => ?_
        fin_cases k
        · change fn x = fg 1 * fn x * (fg 1)⁻¹
          simp
        · change fn (mu (-1) x) = fg (Multiplicative.ofAdd 1) * fn x * (fg (Multiplicative.ofAdd 1))⁻¹
          revert x; decide)
    have hinj : Function.Injective F := by
      have : ∀ g : Cyc 3 ⋊[act 2 _ hα] Cyc 2, fn g.left * fg g.right = 1 → g = 1 := by
        intro ⟨a, b⟩
        revert a b
        have : ∀ (a : Cyc 3) (b : Cyc 2), fn a * fg b = 1 → a = 1 ∧ b = 1 := by decide
        intro a b h
        obtain ⟨rfl, rfl⟩ := this a b h
        rfl
      exact (injective_iff_map_eq_one F).2 this
    have hcard : Fintype.card (Cyc 3 ⋊[act 2 _ hα] Cyc 2) = Fintype.card (Equiv.Perm (Fin 3)) := by
      rw [Fintype.card_congr SemidirectProduct.equivProd]
      simp [Fintype.card_perm, Nat.factorial]
    exact ⟨MulEquiv.ofBijective F
      ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩)⟩
  have t7 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have t13 : (3 : ZMod 13) ^ 3 = 1 := by decide
  have t19 : (7 : ZMod 19) ^ 3 = 1 := by decide
  have t31 : (5 : ZMod 31) ^ 3 = 1 := by decide
  have t37 : (10 : ZMod 37) ^ 3 = 1 := by decide
  have t43 : (6 : ZMod 43) ^ 3 = 1 := by decide
  refine ⟨fun q hq hlt => ⟨?_, ?_⟩, nine, cyc, ⟨t7, t13, t19, t31, t37, t43⟩,
    ⟨_, hα, hinv, s3⟩⟩
  · rintro ⟨G, _, hG, x, y, hxy⟩
    by_contra hn
    have h35 : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨ q = 41 ∨ q = 47 := by
      have h2 := hq.two_le
      interval_cases q <;> first | omega | (exact absurd hq (by norm_num))
    rcases h35 with h | h
    · subst h; exact hxy (nine G hG x y)
    · have := cyc q h G hG
      exact hxy (IsCyclic.commGroup.mul_comm x y)
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · obtain ⟨e⟩ := s3
      refine ⟨Equiv.Perm (Fin 3), inferInstance, ?_, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    · exact exists_t 7 2 t7 (by decide)
    · exact exists_t 13 3 t13 (by decide)
    · exact exists_t 19 7 t19 (by decide)
    · exact exists_t 31 5 t31 (by decide)
    · exact exists_t 37 10 t37 (by decide)
    · exact exists_t 43 6 t43 (by decide)

/-! ### Semidirect product 2 -/

lemma neg4 : (mu (-1 : (ZMod 3)ˣ)) ^ 4 = 1 := by
  have : (-1 : (ZMod 3)ˣ) ^ 4 = 1 := by decide
  rw [mu_pow, this, mu_one]

/-- `ℤ/3 ⋊ C₄`, the generator acting by inversion. -/
abbrev G12 := Cyc 3 ⋊[act 4 (mu (-1 : (ZMod 3)ˣ)) neg4] Cyc 4

lemma act4 (j : Cyc 4) (x : Cyc 3) :
    act 4 (mu (-1 : (ZMod 3)ˣ)) neg4 j x = if j.toAdd.val % 2 = 0 then x else x⁻¹ := by
  have : j = Multiplicative.ofAdd ((j.toAdd.val : ℤ) : ZMod 4) := by
    apply Multiplicative.toAdd.injective; simp
  conv_lhs => rw [this, act_int]
  generalize Multiplicative.toAdd j = k
  revert x
  fin_cases k
  · change ∀ x : Cyc 3, x = x
    exact fun _ => rfl
  · change ∀ x : Cyc 3, mu (-1) x = x⁻¹
    decide
  · change ∀ x : Cyc 3, mu (-1) (mu (-1) x) = x
    decide
  · change ∀ x : Cyc 3, mu (-1) (mu (-1) (mu (-1) x)) = x⁻¹
    decide

def mul12 (g h : Cyc 3 × Cyc 4) : Cyc 3 × Cyc 4 :=
  (g.1 * (if g.2.toAdd.val % 2 = 0 then h.1 else h.1⁻¹), g.2 * h.2)

lemma mul12_spec (g h : G12) : SemidirectProduct.equivProd (g * h) =
    mul12 (SemidirectProduct.equivProd g) (SemidirectProduct.equivProd h) := by
  refine Prod.ext ?_ rfl
  show g.left * act 4 _ neg4 g.right h.left = _
  rw [act4]; rfl

lemma sq12 (g : G12) : orderOf g = 2 ↔ g = ⟨1, Multiplicative.ofAdd 2⟩ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff, pow_two]
  have key : ∀ a : Cyc 3 × Cyc 4,
      (mul12 a a = (1, 1) ∧ a ≠ (1, 1)) ↔ a = (1, Multiplicative.ofAdd 2) := by
    unfold mul12; decide
  have := key (SemidirectProduct.equivProd g)
  rw [← mul12_spec] at this
  have h1 : ((1, 1) : Cyc 3 × Cyc 4) = SemidirectProduct.equivProd (1 : G12) := rfl
  have h2 : ((1, Multiplicative.ofAdd 2) : Cyc 3 × Cyc 4)
      = SemidirectProduct.equivProd (⟨1, Multiplicative.ofAdd 2⟩ : G12) := rfl
  rw [h2, h1] at this
  simpa only [ne_eq, EmbeddingLike.apply_eq_iff_eq] using this

lemma squares12 :
    (∀ x : Cyc 3, (⟨x, 1⟩ : G12) ^ 2 = ⟨x * x, 1⟩) ∧
    (∀ x : Cyc 3, (⟨x, Multiplicative.ofAdd 2⟩ : G12) ^ 2 = ⟨x * x, 1⟩) ∧
    (∀ (x : Cyc 3) (j : ZMod 4), j = 1 ∨ j = 3 →
      (⟨x, Multiplicative.ofAdd j⟩ : G12) ^ 2 = ⟨1, Multiplicative.ofAdd 2⟩) := by
  have key : ∀ (g : G12) (r : G12),
      mul12 (SemidirectProduct.equivProd g) (SemidirectProduct.equivProd g)
        = SemidirectProduct.equivProd r → g ^ 2 = r := by
    intro g r h
    rw [pow_two]
    apply SemidirectProduct.equivProd.injective
    rw [mul12_spec, h]
  refine ⟨fun x => key _ _ ?_, fun x => key _ _ ?_, fun x j hj => key _ _ ?_⟩
  · show mul12 (x, 1) (x, 1) = (x * x, 1)
    revert x; unfold mul12; decide
  · show mul12 (x, Multiplicative.ofAdd 2) (x, Multiplicative.ofAdd 2) = (x * x, 1)
    revert x; unfold mul12; decide
  · show mul12 (x, Multiplicative.ofAdd j) (x, Multiplicative.ofAdd j)
      = (1, Multiplicative.ofAdd 2)
    revert x j; unfold mul12; decide

/-- x.tech.build-a-semidirect-product.02.solution -/
theorem sd02 :
    (∃ α : MulAut (Cyc 3), ∃ h : α ^ 4 = 1, (∀ x, α x = x⁻¹) ∧
      IsEmpty (Cyc 3 ⋊[act 4 α h] Cyc 4 ≃* DihedralGroup 6) ∧
      (∀ g : Cyc 3 ⋊[act 4 α h] Cyc 4, orderOf g = 2 ↔ g = ⟨1, Multiplicative.ofAdd 2⟩) ∧
      (∀ x : Cyc 3, (⟨x, 1⟩ : Cyc 3 ⋊[act 4 α h] Cyc 4) ^ 2 = ⟨x * x, 1⟩) ∧
      (∀ x : Cyc 3, (⟨x, Multiplicative.ofAdd 2⟩ : Cyc 3 ⋊[act 4 α h] Cyc 4) ^ 2 = ⟨x * x, 1⟩) ∧
      (∀ (x : Cyc 3) (j : ZMod 4), j = 1 ∨ j = 3 →
        (⟨x, Multiplicative.ofAdd j⟩ : Cyc 3 ⋊[act 4 α h] Cyc 4) ^ 2
          = ⟨1, Multiplicative.ofAdd 2⟩)) ∧
    Nat.card {g : DihedralGroup 6 // orderOf g = 2} = 7 ∧
    (∀ g : DihedralGroup 6, orderOf g = 2 ↔
      g = DihedralGroup.r 3 ∨ ∃ k, g = DihedralGroup.sr k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have d6 : ∀ g : DihedralGroup 6, orderOf g = 2 ↔
      g = DihedralGroup.r 3 ∨ ∃ k, g = DihedralGroup.sr k := by
    intro g
    rw [orderOf_eq_prime_iff]
    revert g; decide
  have c7 : Nat.card {g : DihedralGroup 6 // orderOf g = 2} = 7 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight d6), Nat.card_eq_fintype_card]
    decide
  have hinv : ∀ x : Cyc 3, mu (-1 : (ZMod 3)ˣ) x = x⁻¹ := by decide
  refine ⟨⟨_, neg4, hinv, ⟨fun e => ?_⟩, sq12, squares12⟩, c7, d6⟩
  have c1 : Nat.card {g : G12 // orderOf g = 2} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight sq12)]
    simp
  have : Nat.card {g : G12 // orderOf g = 2} = Nat.card {g : DihedralGroup 6 // orderOf g = 2} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
      show _ ↔ orderOf (e g) = 2
      rw [MulEquiv.orderOf_eq])
  omega

/-! ### Semidirect product 3 -/

abbrev V5 := Multiplicative (Fin 2 → ZMod 5)

def A5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, -1; 1, -1]

def A5aut : MulAut V5 where
  toFun v := Multiplicative.ofAdd (A5.mulVec v.toAdd)
  invFun v := Multiplicative.ofAdd ((A5 * A5).mulVec v.toAdd)
  left_inv v := by
    have h : A5 * A5 * A5 = 1 := by decide
    apply Multiplicative.toAdd.injective
    show (A5 * A5).mulVec (A5.mulVec v.toAdd) = v.toAdd
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv v := by
    have h : A5 * (A5 * A5) = 1 := by decide
    apply Multiplicative.toAdd.injective
    show A5.mulVec ((A5 * A5).mulVec v.toAdd) = v.toAdd
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  map_mul' v w := by
    apply Multiplicative.toAdd.injective
    show A5.mulVec (v.toAdd + w.toAdd) = A5.mulVec v.toAdd + A5.mulVec w.toAdd
    rw [Matrix.mulVec_add]

lemma A5aut3 : A5aut ^ 3 = 1 := by
  have : ∀ v : V5, A5aut (A5aut (A5aut v)) = v := by decide
  exact MulEquiv.ext this

/-- `Aut((ℤ/5)²)` is `GL₂(𝔽₅)`. -/
lemma autV5 : Nonempty (MulAut V5 ≃* GL (Fin 2) (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let f : ((Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) →* MulAut V5 :=
    { toFun := fun e => e.toAddEquiv.toMultiplicative
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      refine LinearEquiv.ext fun x => ?_
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Multiplicative.ofAdd x))
    · intro α
      let a : (Fin 2 → ZMod 5) ≃+ (Fin 2 → ZMod 5) := MulEquiv.toAdditive α
      refine ⟨{ a with map_smul' := fun c x => ?_ }, MulEquiv.ext fun _ => rfl⟩
      exact ZMod.map_smul a.toAddMonoidHom c x
  exact ⟨(MulEquiv.ofBijective f hf).symm.trans
    ((Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 5) (Fin 2 → ZMod 5))).symm)⟩

/-- x.tech.build-a-semidirect-product.03.solution -/
theorem sd03 :
    (∃ h : A5aut ^ 3 = 1,
      (∀ v : V5, (A5aut v).toAdd = (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)).mulVec
        v.toAdd) ∧
      Nat.card (V5 ⋊[act 3 A5aut h] Cyc 3) = 75 ∧
      ∃ x y : V5 ⋊[act 3 A5aut h] Cyc 3, x * y ≠ y * x) ∧
    (A5 * A5 = !![-1, 1; -1, 0] ∧ A5 ^ 3 = 1) ∧
    (∀ x : ℤ, x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1)) ∧
    (Nat.card (MulAut (Cyc 25)) = 20 ∧ ∀ f : Cyc 3 →* MulAut (Cyc 25), f = 1) ∧
    (Nat.card (MulAut (Cyc 3)) = 2 ∧
      ∀ (P : Type) [Group P], Nat.card P = 25 → ∀ f : P →* MulAut (Cyc 3), f = 1) ∧
    (Nonempty (MulAut V5 ≃* GL (Fin 2) (ZMod 5)) ∧ Nat.card (GL (Fin 2) (ZMod 5)) = 480 ∧
      480 = (25 - 1) * (25 - 5) ∧ 480 = 3 * 160) := by
  have hc : ∀ n [NeZero n], Nat.card (Cyc n) = n := fun n _ => by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have a25 : Nat.card (MulAut (Cyc 25)) = 20 := by
    rw [card_aut]; decide
  have a3 : Nat.card (MulAut (Cyc 3)) = 2 := by
    rw [card_aut]; decide
  refine ⟨⟨A5aut3, fun v => rfl, ?_, ?_⟩, ⟨by decide, by decide⟩, fun x => by ring,
    ⟨a25, fun f => ?_⟩, ⟨a3, fun P _ hP f => ?_⟩, autV5, ?_, by norm_num, by norm_num⟩
  · rw [card_sd, hc, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  · refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd ![1, 0]) ?_
    rw [act_gen]; decide
  · exact hom_trivial (by rw [hc, a25]; norm_num) f
  · have : Finite P := Nat.finite_of_card_ne_zero (by omega)
    exact hom_trivial (by rw [hP, a3]; norm_num) f
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]

/-! ### Semidirect product 4 -/

open QuaternionGroup in
/-- x.tech.build-a-semidirect-product.04.solution -/
theorem sd04 :
    Nat.card (QuaternionGroup 2) = 8 ∧ (∃ x y : QuaternionGroup 2, x * y ≠ y * x) ∧
    (∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g = a 2) ∧
    (∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊥ → a 2 ∈ K) ∧
    (¬ ∃ N H : Subgroup (QuaternionGroup 2), N.Normal ∧ N ≠ ⊤ ∧ H ≠ ⊤ ∧ N.IsComplement' H) ∧
    ¬ (∀ (G : Type) [Group G], Nat.card G = 8 → (∃ x y : G, x * y ≠ y * x) →
      ∃ N H : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ H ≠ ⊤ ∧ N.IsComplement' H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have card8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have nc : ∃ x y : QuaternionGroup 2, x * y ≠ y * x := ⟨a 1, xa 0, by decide⟩
  have inv : ∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g = a 2 := by
    intro g
    rw [orderOf_eq_prime_iff]
    revert g; decide
  have mem : ∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊥ → a 2 ∈ K := by
    intro K hK
    obtain ⟨g, hg, h1⟩ := K.bot_or_exists_ne_one.resolve_left hK
    have : g = a 2 ∨ g ^ 2 = a 2 := by
      have key : ∀ g : QuaternionGroup 2, g ≠ 1 → g = a 2 ∨ g ^ 2 = a 2 := by decide
      exact key g h1
    rcases this with h | h
    · exact h ▸ hg
    · exact h ▸ K.pow_mem hg 2
  have no : ¬ ∃ N H : Subgroup (QuaternionGroup 2),
      N.Normal ∧ N ≠ ⊤ ∧ H ≠ ⊤ ∧ N.IsComplement' H := by
    rintro ⟨N, H, _, hN, hH, hc⟩
    have n1 : N ≠ ⊥ := by
      rintro rfl
      exact hH (Subgroup.isComplement'_bot_left.1 hc)
    have h1 : H ≠ ⊥ := by
      rintro rfl
      exact hN (Subgroup.isComplement'_bot_right.1 hc)
    have := Subgroup.disjoint_def.1 hc.disjoint (mem N n1) (mem H h1)
    exact absurd this (by decide)
  exact ⟨card8, nc, inv, mem, no, fun h => no (h _ card8 nc)⟩

/-! ### Semidirect product 5 -/

/-- The proposed action `e ↦ μ₁`, `b ↦ μ₂`, `b² ↦ μ₄`, as a map on `𝔽₅`. -/
def f5 (h : Cyc 3) (y : ZMod 5) : ZMod 5 := (2 : ZMod 5) ^ h.toAdd.val * y

def mul5 (g h : ZMod 5 × Cyc 3) : ZMod 5 × Cyc 3 := (g.1 + f5 g.2 h.1, g.2 * h.2)

/-- x.tech.build-a-semidirect-product.05.solution -/
theorem sd05 :
    -- step 1
    (∀ α : MulAut (Cyc 5), ∃ t : ZMod 5, (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) ∧
      ∀ x, (α x).toAdd = t * x.toAdd) ∧
    (∀ t : ZMod 5, t ≠ 0 → ∃ α : MulAut (Cyc 5), ∀ x, (α x).toAdd = t * x.toAdd) ∧
    Nat.card (MulAut (Cyc 5)) = 4 ∧
    -- step 2
    ((2 : ZMod 5) * 1 = 2 ∧ (2 : ZMod 5) * 1 ≠ 1) ∧
    -- step 4 is wrong
    ((2 : ZMod 5) ^ 3 = 3 ∧ (3 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) * 4 = 3 ∧
      (∀ b : Cyc 3, b ^ 3 = 1) ∧
      ¬ ∃ f : Cyc 3 →* MulAut (Cyc 5),
        ∀ x, (f (Multiplicative.ofAdd 1) x).toAdd = 2 * x.toAdd) ∧
    -- the "product" has 15 elements but is not associative
    (Nat.card (ZMod 5 × Cyc 3) = 15 ∧
      mul5 (mul5 (0, Multiplicative.ofAdd 1) (0, Multiplicative.ofAdd 2)) (1, 1) = (1, 1) ∧
      mul5 (0, Multiplicative.ofAdd 1) (mul5 (0, Multiplicative.ofAdd 2) (1, 1)) = (3, 1) ∧
      ¬ ∀ x y z, mul5 (mul5 x y) z = mul5 x (mul5 y z)) ∧
    -- no repair
    ((∀ t : ZMod 5, t ^ 3 = 1 ↔ t = 1) ∧ ∀ f : Cyc 3 →* MulAut (Cyc 5), f = 1) := by
  have a5 : Nat.card (MulAut (Cyc 5)) = 4 := by rw [card_aut]; decide
  have c3 : Nat.card (Cyc 3) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have triv : ∀ f : Cyc 3 →* MulAut (Cyc 5), f = 1 := fun f =>
    hom_trivial (by rw [c3, a5]; decide) f
  have l1 : mul5 (mul5 (0, Multiplicative.ofAdd 1) (0, Multiplicative.ofAdd 2)) (1, 1) = (1, 1) := by
    decide
  have l2 : mul5 (0, Multiplicative.ofAdd 1) (mul5 (0, Multiplicative.ofAdd 2) (1, 1)) = (3, 1) := by
    decide
  refine ⟨?_, ?_, a5, by decide, ⟨by decide, by decide, by decide, by decide, ?_⟩,
    ⟨?_, l1, l2, fun h => ?_⟩, by decide, triv⟩
  · intro α
    obtain ⟨u, rfl⟩ := mu_surj α
    refine ⟨u.val, ?_, fun x => rfl⟩
    have key : ∀ t : ZMod 5, t ≠ 0 → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact key _ u.ne_zero
  · intro t ht
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨mu (Units.mk0 t ht), fun x => rfl⟩
  · rintro ⟨f, hf⟩
    have := hf (Multiplicative.ofAdd 1)
    rw [triv f] at this
    exact absurd this (by decide)
  · rw [Nat.card_prod, Nat.card_zmod, c3]
  · have := h (0, Multiplicative.ofAdd 1) (0, Multiplicative.ofAdd 2) (1, 1)
    rw [l1, l2] at this
    exact absurd this (by decide)

/-! ### Semidirect product 6 -/

def u4 : (ZMod 9)ˣ := Units.mkOfMulEqOne 4 7 (by decide)
def u7 : (ZMod 9)ˣ := Units.mkOfMulEqOne 7 4 (by decide)

lemma h4 : mu u4 ^ 3 = 1 := by
  have : u4 ^ 3 = 1 := by decide
  rw [mu_pow, this, mu_one]

lemma h7 : mu u7 ^ 3 = 1 := by
  have : u7 ^ 3 = 1 := by decide
  rw [mu_pow, this, mu_one]

lemma act_pow {N : Type*} [Group N] (α : MulAut N) (h : α ^ 3 = 1) (j : Cyc 3) :
    act 3 α h j = α ^ (j.toAdd.val) := by
  have : j = Multiplicative.ofAdd (((j.toAdd.val : ℕ) : ℤ) : ZMod 3) := by
    apply Multiplicative.toAdd.injective; simp
  conv_lhs => rw [this, act_int]
  exact zpow_natCast _ _

/-- x.tech.build-a-semidirect-product.06.solution -/
theorem sd06 :
    (∀ α : MulAut (Cyc 9), ∃ t : ZMod 9, (t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8) ∧
      ∀ x, (α x).toAdd = t * x.toAdd) ∧
    (∀ t : ZMod 9, (t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8) →
      (∃ α : MulAut (Cyc 9), ∀ x, (α x).toAdd = t * x.toAdd) ∧
      (t ^ 3 = 1 ↔ t = 1 ∨ t = 4 ∨ t = 7)) ∧
    ∃ φ4 φ7 : Cyc 3 →* MulAut (Cyc 9),
      (∀ x, (φ4 (Multiplicative.ofAdd 1) x).toAdd = 4 * x.toAdd) ∧
      (∀ x, (φ7 (Multiplicative.ofAdd 1) x).toAdd = 7 * x.toAdd) ∧
      (∀ j, φ7 j = φ4 (j ^ 2)) ∧
      (∀ φ : Cyc 3 →* MulAut (Cyc 9), φ = 1 ∨ φ = φ4 ∨ φ = φ7) ∧
      Nonempty (Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3 ≃* Cyc 9 × Cyc 3) ∧
      (∀ x y : Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3, x * y = y * x) ∧
      (∃ x y : Cyc 9 ⋊[φ4] Cyc 3, x * y ≠ y * x) ∧
      (∃ x y : Cyc 9 ⋊[φ7] Cyc 3, x * y ≠ y * x) ∧
      Nonempty (Cyc 9 ⋊[φ7] Cyc 3 ≃* Cyc 9 ⋊[φ4] Cyc 3) ∧
      IsEmpty (Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3 ≃* Cyc 9 ⋊[φ4] Cyc 3) ∧
      (∀ φ : Cyc 3 →* MulAut (Cyc 9),
        Nonempty (Cyc 9 ⋊[φ] Cyc 3 ≃* Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3) ∨
        Nonempty (Cyc 9 ⋊[φ] Cyc 3 ≃* Cyc 9 ⋊[φ4] Cyc 3)) := by
  have units : ∀ t : (ZMod 9)ˣ, t.val = 1 ∨ t.val = 2 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 7 ∨
      t.val = 8 := by decide
  have gen : ∀ j : Cyc 3, j = (Multiplicative.ofAdd 1) ^ j.toAdd.val := by decide
  have rel : ∀ j : Cyc 3, act 3 (mu u7) h7 j = act 3 (mu u4) h4 (j ^ 2) := by
    intro j
    rw [act_pow, act_pow, mu_pow, mu_pow]
    have key : ∀ j : Cyc 3, u7 ^ j.toAdd.val = u4 ^ (j ^ 2).toAdd.val := by decide
    rw [key]
  have all : ∀ φ : Cyc 3 →* MulAut (Cyc 9),
      φ = 1 ∨ φ = act 3 (mu u4) h4 ∨ φ = act 3 (mu u7) h7 := by
    intro φ
    obtain ⟨u, hu⟩ := mu_surj (φ (Multiplicative.ofAdd 1))
    have h3 : u ^ 3 = 1 := by
      apply mu_inj
      have g3 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
      rw [← mu_pow, ← hu, ← map_pow, g3, map_one, mu_one]
    have ext : ∀ ψ : Cyc 3 →* MulAut (Cyc 9), ψ (Multiplicative.ofAdd 1) = mu u → φ = ψ := by
      intro ψ hψ
      refine MonoidHom.ext fun j => ?_
      rw [gen j, map_pow, map_pow, hu, hψ]
    have key : ∀ u : (ZMod 9)ˣ, u ^ 3 = 1 → u = 1 ∨ u = u4 ∨ u = u7 := by decide
    rcases key u h3 with rfl | rfl | rfl
    · exact Or.inl (ext 1 (by rw [mu_one]; rfl))
    · exact Or.inr (Or.inl (ext _ (act_gen _ _ _)))
    · exact Or.inr (Or.inr (ext _ (act_gen _ _ _)))
  have nc : ∀ (u : (ZMod 9)ˣ) (h : mu u ^ 3 = 1), u.val ≠ 1 →
      ∃ x y : Cyc 9 ⋊[act 3 (mu u) h] Cyc 3, x * y ≠ y * x := by
    intro u h hu
    refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ?_
    rw [act_gen]
    intro e
    have := congrArg Multiplicative.toAdd e
    simp [mu_apply] at this
    exact hu (by simpa using this)
  have nc4 := nc u4 h4 (by decide)
  have nc7 := nc u7 h7 (by decide)
  have dir : Nonempty (Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3 ≃* Cyc 9 × Cyc 3) :=
    ⟨SemidirectProduct.mulEquivProd⟩
  have comm : ∀ x y : Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3, x * y = y * x := by
    intro x y
    obtain ⟨e⟩ := dir
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have iso : Nonempty (Cyc 9 ⋊[act 3 (mu u7) h7] Cyc 3 ≃* Cyc 9 ⋊[act 3 (mu u4) h4] Cyc 3) := by
    let σ : MulAut (Cyc 3) :=
      { toFun := fun j => j ^ 2, invFun := fun j => j ^ 2, left_inv := by decide,
        right_inv := by decide, map_mul' := fun a b => mul_pow a b 2 }
    refine ⟨SemidirectProduct.congr (MulEquiv.refl _) σ (fun g => ?_)⟩
    refine MulEquiv.ext fun x => ?_
    exact DFunLike.congr_fun (rel g) x
  have niso : IsEmpty (Cyc 9 ⋊[(1 : Cyc 3 →* MulAut (Cyc 9))] Cyc 3 ≃*
      Cyc 9 ⋊[act 3 (mu u4) h4] Cyc 3) := by
    refine ⟨fun e => ?_⟩
    obtain ⟨x, y, hxy⟩ := nc4
    apply hxy
    apply e.symm.injective
    rw [map_mul, map_mul, comm]
  refine ⟨?_, ?_, act 3 (mu u4) h4, act 3 (mu u7) h7, ?_, ?_, rel, all, dir, comm, nc4, nc7,
    iso, niso, fun φ => ?_⟩
  · intro α
    obtain ⟨u, rfl⟩ := mu_surj α
    exact ⟨u.val, units u, fun x => rfl⟩
  · intro t ht
    have key : ∀ t : ZMod 9, (t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8) →
        (∃ s, t * s = 1) ∧ (t ^ 3 = 1 ↔ t = 1 ∨ t = 4 ∨ t = 7) := by decide
    obtain ⟨⟨s, hs⟩, h⟩ := key t ht
    exact ⟨⟨mu (Units.mkOfMulEqOne t s hs), fun x => rfl⟩, h⟩
  · intro x; rw [act_gen]; rfl
  · intro x; rw [act_gen]; rfl
  · rcases all φ with rfl | rfl | rfl
    · exact Or.inl ⟨MulEquiv.refl _⟩
    · exact Or.inr ⟨MulEquiv.refl _⟩
    · exact Or.inr iso

/-! ### Semidirect product 7 -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def al : MulAut V4 where
  toFun v := Multiplicative.ofAdd (v.toAdd.2, v.toAdd.1 + v.toAdd.2)
  invFun v := Multiplicative.ofAdd (v.toAdd.2 - v.toAdd.1, v.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

lemma al3 : al ^ 3 = 1 := by
  have : ∀ v : V4, al (al (al v)) = v := by decide
  exact MulEquiv.ext this

/-- x.tech.build-a-semidirect-product.07.solution -/
theorem sd07 :
    ∃ h : al ^ 3 = 1,
      (∀ v : V4, (al v).toAdd = (v.toAdd.2, v.toAdd.1 + v.toAdd.2)) ∧
      (al (Multiplicative.ofAdd (1, 0)) = Multiplicative.ofAdd (0, 1) ∧
        al (Multiplicative.ofAdd (0, 1)) = Multiplicative.ofAdd (1, 1) ∧
        al (Multiplicative.ofAdd (1, 1)) = Multiplicative.ofAdd (1, 0)) ∧
      Nat.card (V4 ⋊[act 3 al h] Cyc 3) = 12 ∧
      (∃ x y : V4 ⋊[act 3 al h] Cyc 3, x * y ≠ y * x) ∧
      (∀ v : V4, v ≠ 1 → orderOf (inl v : V4 ⋊[act 3 al h] Cyc 3) = 2) ∧
      (∀ (v : V4) (c : Cyc 3), c ≠ 1 → orderOf (⟨v, c⟩ : V4 ⋊[act 3 al h] Cyc 3) = 3) ∧
      (∀ g : V4 ⋊[act 3 al h] Cyc 3, orderOf g ≠ 6) ∧
      ∃ e : V4 ⋊[act 3 al h] Cyc 3 ≃* alternatingGroup (Fin 4),
        (∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ↔ ∃ v : V4, e (inl v) = g) ∧
        (e (inr (Multiplicative.ofAdd 1)) : Equiv.Perm (Fin 4))
          = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  have e2 : ∀ v : V4, v ≠ 1 → orderOf (inl v : V4 ⋊[act 3 al al3] Cyc 3) = 2 := by
    intro v hv
    have key : ∀ v : V4, v ^ 2 = 1 := by decide
    rw [orderOf_injective inl inl_injective, orderOf_eq_prime (key v) hv]
  have act1 : ∀ x : V4, act 3 al al3 (Multiplicative.ofAdd 1) x = al x := by
    intro x; rw [act_gen]
  have act2 : ∀ x : V4, act 3 al al3 (Multiplicative.ofAdd 2) x = al (al x) := by
    intro x
    have : (Multiplicative.ofAdd (2 : ZMod 3)) = (Multiplicative.ofAdd 1) ^ 2 := by decide
    rw [this, map_pow, act_gen]; rfl
  have c3 : ∀ c : Cyc 3, c ≠ 1 → c = Multiplicative.ofAdd 1 ∨ c = Multiplicative.ofAdd 2 := by
    decide
  have e3 : ∀ (v : V4) (c : Cyc 3), c ≠ 1 →
      orderOf (⟨v, c⟩ : V4 ⋊[act 3 al al3] Cyc 3) = 3 := by
    intro v c hc
    refine orderOf_eq_prime ?_ (fun e => hc (congrArg SemidirectProduct.right e))
    have cube : ∀ g : V4 ⋊[act 3 al al3] Cyc 3, g ^ 3 = g * g * g := fun g => by
      rw [pow_succ, pow_two]
    rw [cube]
    refine SemidirectProduct.ext ?_ ?_
    · show v * act 3 al al3 c v * act 3 al al3 (c * c) v = 1
      rcases c3 c hc with rfl | rfl
      · have : (Multiplicative.ofAdd (1 : ZMod 3)) * Multiplicative.ofAdd 1
            = Multiplicative.ofAdd 2 := by decide
        rw [this, act1, act2]; revert v; decide
      · have : (Multiplicative.ofAdd (2 : ZMod 3)) * Multiplicative.ofAdd 2
            = Multiplicative.ofAdd 1 := by decide
        rw [this, act1, act2]; revert v; decide
    · show c * c * c = 1
      revert c; decide
  have ord : ∀ g : V4 ⋊[act 3 al al3] Cyc 3, orderOf g ≠ 6 := by
    rintro ⟨v, c⟩
    by_cases hc : c = 1
    · subst hc
      by_cases hv : v = 1
      · subst hv
        have : (⟨1, 1⟩ : V4 ⋊[act 3 al al3] Cyc 3) = 1 := rfl
        rw [this, orderOf_one]; omega
      · have : (⟨v, 1⟩ : V4 ⋊[act 3 al al3] Cyc 3) = inl v := rfl
        rw [this, e2 v hv]; omega
    · rw [e3 v c hc]; omega
  have card12 : Nat.card (V4 ⋊[act 3 al al3] Cyc 3) = 12 := by
    rw [card_sd, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; rfl
  have iso : ∃ e : V4 ⋊[act 3 al al3] Cyc 3 ≃* alternatingGroup (Fin 4),
      (∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ↔ ∃ v : V4, e (inl v) = g) ∧
      (e (inr (Multiplicative.ofAdd 1)) : Equiv.Perm (Fin 4))
        = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    let A := alternatingGroup (Fin 4)
    let a : A := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
    let c : A := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
    let b : A := c * a * c⁻¹
    let fn : V4 →* A :=
      { toFun := fun v => a ^ v.toAdd.1.val * b ^ v.toAdd.2.val
        map_one' := by decide
        map_mul' := by decide }
    let fg : Cyc 3 →* A :=
      { toFun := fun x => c ^ x.toAdd.val, map_one' := by decide, map_mul' := by decide }
    let F : V4 ⋊[act 3 al al3] Cyc 3 →* A :=
      SemidirectProduct.lift fn fg (by
        intro g
        refine MonoidHom.ext fun x => ?_
        change fn (act 3 al al3 g x) = fg g * fn x * (fg g)⁻¹
        by_cases hg : g = 1
        · subst hg; simp
        rcases c3 g hg with rfl | rfl
        · rw [act1]; revert x; decide
        · rw [act2]; revert x; decide)
    have hinj : Function.Injective F := by
      have key : ∀ (x : V4) (y : Cyc 3), fn x * fg y = 1 → x = 1 ∧ y = 1 := by decide
      refine (injective_iff_map_eq_one F).2 ?_
      rintro ⟨x, y⟩ h
      obtain ⟨rfl, rfl⟩ := key x y h
      rfl
    have hcard : Fintype.card (V4 ⋊[act 3 al al3] Cyc 3) = Fintype.card A := by
      rw [← Nat.card_eq_fintype_card, card12]; rfl
    have klein : ∀ g : A, g ^ 2 = 1 ↔ ∃ v : V4, fn v = g := by decide
    have three : (fg (Multiplicative.ofAdd 1) : Equiv.Perm (Fin 4))
        = Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
    refine ⟨MulEquiv.ofBijective F
      ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩), fun g => ?_, ?_⟩
    · simpa [F] using klein g
    · simpa [F] using three
  refine ⟨al3, fun _ => rfl, by decide, card12, ?_, e2, e3, ord, iso⟩
  refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (1, 0)) ?_
  rw [act1]; decide

end Arche.Lessons.Sol.L8.B50
