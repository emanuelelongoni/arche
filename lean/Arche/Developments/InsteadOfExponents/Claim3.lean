import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Set.Function
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.free.monoid.instead-of-exponents`, stated in the section "Maps out".
`R[M]` is `MonoidAlgebra R M`, and `single m r` is the single term `r m`. Neither `R`, `M` nor `S` is assumed to be
commutative. A monoid whose operation is addition is written with `Multiplicative`. For `ℕ` and `ℤ`
the element `ofAdd 1` is `X`, and for pairs `ofAdd (1, 0)` is `X` and `ofAdd (0, 1)` is `Y`.
-/

open MonoidAlgebra Multiplicative

/-- A map that respects products and `1`. -/
def Respects {M S : Type*} [Monoid M] [Monoid S] (μ : M → S) : Prop :=
  (∀ m n, μ (m * n) = μ m * μ n) ∧ μ 1 = 1

/-- To describe the maps that respect products and `1`, describe the homomorphisms. -/
theorem describe {M S T : Type*} [Monoid M] [Monoid S] (key : (M → S) → T) (P : Set T)
    (h1 : ∀ μ : M →* S, key μ ∈ P) (h2 : ∀ μ ν : M →* S, key μ = key ν → μ = ν)
    (h3 : ∀ p ∈ P, ∃ μ : M →* S, key μ = p) : Set.BijOn key {μ | Respects μ} P := by
  refine ⟨fun μ hμ => h1 ⟨⟨μ, hμ.2⟩, hμ.1⟩, fun μ hμ ν hν h => ?_, fun p hp => ?_⟩
  · exact congrArg DFunLike.coe (h2 ⟨⟨μ, hμ.2⟩, hμ.1⟩ ⟨⟨ν, hν.2⟩, hν.1⟩ h)
  · obtain ⟨μ, h⟩ := h3 p hp
    exact ⟨μ, ⟨map_mul μ, map_one μ⟩, h⟩

/-- Sending `Φ` to `m ↦ Φ (1 m)` is a bijection from the ring homomorphisms from `R[M]` that are `φ` on `R` to the
maps `μ` that respect products and `1` and whose values commute with those of `φ`. -/
theorem maps_out {R M S : Type*} [Ring R] [Monoid M] [Ring S] (φ : R →+* S) :
    Set.BijOn (fun (Φ : MonoidAlgebra R M →+* S) (m : M) => Φ (single m 1))
      {Φ | ∀ r, Φ (single 1 r) = φ r} {μ | Respects μ ∧ ∀ r m, φ r * μ m = μ m * φ r} := by
  refine ⟨fun Φ hΦ => ⟨⟨fun m n => ?_, ?_⟩, fun r m => ?_⟩, fun Φ hΦ Ψ hΨ h => ?_, ?_⟩
  · simp only [← map_mul, single_mul_single, one_mul]
  · exact map_one Φ
  · simp only [← hΦ r, ← map_mul, single_mul_single, one_mul, mul_one]
  · refine RingHom.toAddMonoidHom_injective (addMonoidHom_ext fun m r => ?_)
    have e : (single m r : MonoidAlgebra R M) = single 1 r * single m 1 := by
      rw [single_mul_single, one_mul, mul_one]
    change Φ (single m r) = Ψ (single m r)
    rw [e, map_mul, map_mul, hΦ r, hΨ r]
    exact congrArg (φ r * ·) (congrFun h m)
  · rintro μ ⟨⟨hmul, hone⟩, hc⟩
    refine ⟨liftNCRingHom φ ⟨⟨μ, hone⟩, hmul⟩ hc, fun r => ?_, funext fun m => ?_⟩
    · exact (liftNCRingHom_single _ _ _ _ _).trans ((congrArg (φ r * ·) hone).trans (mul_one _))
    · exact (liftNCRingHom_single _ _ _ _ _).trans ((congrArg (· * μ m) (map_one φ)).trans (one_mul _))

/-- One variable: any element. -/
theorem one_variable (S : Type*) [Monoid S] :
    Set.BijOn (fun μ : Multiplicative ℕ → S => μ (ofAdd 1)) {μ | Respects μ} Set.univ :=
  describe _ _ (fun _ => trivial) (fun _ _ h => MonoidHom.ext_mnat h)
    fun s _ => ⟨powersHom S s, by simp⟩

/-- Two variables: two elements that commute. -/
theorem two_variables (S : Type*) [Monoid S] :
    Set.BijOn (fun μ : Multiplicative (ℕ × ℕ) → S => (μ (ofAdd (1, 0)), μ (ofAdd (0, 1)))) {μ | Respects μ}
      {p | p.1 * p.2 = p.2 * p.1} := by
  have key : ∀ (μ : Multiplicative (ℕ × ℕ) →* S) (m : Multiplicative (ℕ × ℕ)),
      μ m = μ (ofAdd (1, 0)) ^ m.toAdd.1 * μ (ofAdd (0, 1)) ^ m.toAdd.2 := fun μ m => by
    rw [← map_pow μ, ← map_pow μ, ← map_mul μ, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_) <;> simp
  refine describe _ _ (fun μ => ?_) (fun μ ν h => ?_) ?_
  · show μ _ * μ _ = μ _ * μ _
    rw [← map_mul μ, ← map_mul μ, mul_comm]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact MonoidHom.ext fun m => by rw [key μ, key ν, h1, h2]
  · rintro ⟨s, t⟩ (h : s * t = t * s)
    refine ⟨⟨⟨fun m => s ^ m.toAdd.1 * t ^ m.toAdd.2, by simp⟩, fun m n => ?_⟩, by simp⟩
    have hc : t ^ m.toAdd.2 * s ^ n.toAdd.1 = s ^ n.toAdd.1 * t ^ m.toAdd.2 :=
      Commute.pow_pow (show Commute t s from h.symm) _ _
    show s ^ (m.toAdd.1 + n.toAdd.1) * t ^ (m.toAdd.2 + n.toAdd.2) = _
    rw [pow_add, pow_add, mul_assoc, ← mul_assoc (s ^ n.toAdd.1), ← hc]
    simp only [mul_assoc]

/-- Negative powers too: an element that has an inverse. -/
theorem negative_powers (S : Type*) [Monoid S] :
    Set.BijOn (fun μ : Multiplicative ℤ → S => μ (ofAdd 1)) {μ | Respects μ} {s | IsUnit s} := by
  refine describe _ _ (fun μ => (Group.isUnit _).map μ) (fun _ _ h => MonoidHom.ext_mint h) ?_
  rintro s ⟨u, rfl⟩
  exact ⟨(Units.coeHom S).comp (zpowersHom Sˣ u), by simp⟩

/-- Words in two letters: any two elements. -/
theorem words (S : Type*) [Monoid S] :
    Set.BijOn (fun μ : FreeMonoid (Fin 2) → S => (μ (.of 0), μ (.of 1))) {μ | Respects μ} Set.univ := by
  refine describe _ _ (fun _ => trivial) (fun μ ν h => ?_) fun p _ =>
    ⟨FreeMonoid.lift ![p.1, p.2], by simp⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact FreeMonoid.hom_eq (Fin.forall_fin_two.2 ⟨h1, h2⟩)

/-- Even and odd: an element whose square is `1`. -/
theorem even_odd {G : Type*} [Group G] {g : G} (hg : g ≠ 1) (h2 : g ^ 2 = 1) (hG : ∀ x, x = 1 ∨ x = g)
    (S : Type*) [Monoid S] :
    Set.BijOn (fun μ : G → S => μ g) {μ | Respects μ} {s | s ^ 2 = 1} := by
  classical
  refine describe _ _ (fun μ => ?_) (fun μ ν h => MonoidHom.ext fun x => ?_) fun s hs => ?_
  · show μ g ^ 2 = 1
    rw [← map_pow, h2, map_one]
  · rcases hG x with rfl | rfl
    · rw [map_one, map_one]
    · exact h
  · have hs' : s * s = 1 := (pow_two s).symm.trans hs
    have h2' : g * g = 1 := (pow_two g).symm.trans h2
    refine ⟨⟨⟨fun x => if x = 1 then 1 else s, by simp⟩, fun x y => ?_⟩, by simp [hg]⟩
    rcases hG x with rfl | rfl <;> rcases hG y with rfl | rfl <;> simp [hg, hs', h2']

/-- The claim `m3`. -/
theorem certificate :
    (∀ (R M S : Type*) [Ring R] [Monoid M] [Ring S] (φ : R →+* S),
      Set.BijOn (fun (Φ : MonoidAlgebra R M →+* S) (m : M) => Φ (single m 1))
        {Φ | ∀ r, Φ (single 1 r) = φ r} {μ | Respects μ ∧ ∀ r m, φ r * μ m = μ m * φ r}) ∧
    -- what the maps `μ` are for the five kinds of results
    (∀ (S : Type*) [Ring S],
      Set.BijOn (fun μ : Multiplicative ℕ → S => μ (ofAdd 1)) {μ | Respects μ} Set.univ ∧
      Set.BijOn (fun μ : Multiplicative (ℕ × ℕ) → S => (μ (ofAdd (1, 0)), μ (ofAdd (0, 1))))
        {μ | Respects μ} {p | p.1 * p.2 = p.2 * p.1} ∧
      Set.BijOn (fun μ : Multiplicative ℤ → S => μ (ofAdd 1)) {μ | Respects μ} {s | IsUnit s} ∧
      Set.BijOn (fun μ : FreeMonoid (Fin 2) → S => (μ (.of 0), μ (.of 1))) {μ | Respects μ} Set.univ ∧
      ∀ (G : Type*) [Group G] (g : G), g ≠ 1 → g ^ 2 = 1 → (∀ x, x = 1 ∨ x = g) →
        Set.BijOn (fun μ : G → S => μ g) {μ | Respects μ} {s | s ^ 2 = 1}) ∧
    -- the die
    (∀ (S : Type*) [Ring S] (Φ : Polynomial ℤ →+* S),
      (Φ .X = 1 → Φ (∑ i ∈ Finset.Icc 1 6, .X ^ i) = 6) ∧
      (Φ .X = -1 → Φ (∑ i ∈ Finset.Icc 1 6, .X ^ i) = 0)) ∧
    ∀ (G : Type*) [Group G] (g : G), g ^ 2 = 1 → ∀ Φ : Polynomial ℤ →+* MonoidAlgebra ℤ G,
      Φ .X = single g 1 → Φ (∑ i ∈ Finset.Icc 1 6, .X ^ i) = 3 + 3 * single g 1 := by
  have e : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  refine ⟨fun R M S _ _ _ φ => maps_out φ, fun S _ => ⟨one_variable S, two_variables S, negative_powers S,
    words S, fun G _ g hg h2 hG => even_odd hg h2 hG S⟩, fun S _ Φ => ⟨fun h => ?_, fun h => ?_⟩,
    fun G _ g h2 Φ h => ?_⟩
  · simp [map_sum, h]
  · simp [e, h, pow_succ]
  · have s2 : (single g 1 : MonoidAlgebra ℤ G) ^ 2 = 1 := by rw [single_pow, h2, one_pow]; rfl
    generalize (single g 1 : MonoidAlgebra ℤ G) = s at h s2
    have s3 : s ^ 3 = s := by rw [pow_succ, s2, one_mul]
    have s4 : s ^ 4 = 1 := by rw [pow_succ, s3, ← pow_two, s2]
    have s5 : s ^ 5 = s := by rw [pow_succ, s4, one_mul]
    have s6 : s ^ 6 = 1 := by rw [pow_succ, s5, ← pow_two, s2]
    rw [map_sum, e]
    simp [h, s2, s3, s4, s5, s6]
    rw [show (3 : MonoidAlgebra ℤ G) = (3 : ℤ) • 1 by simp, smul_mul_assoc, one_mul]
    module

end Arche.Developments.InsteadOfExponents.Claim3
