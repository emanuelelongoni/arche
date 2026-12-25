import Arche.Developments.InsteadOfExponents.Claim4
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim8

/-!
Certificate for the claim `m8` of `dev.ring.free.monoid.instead-of-exponents`, stated in the problem "Zero as a map, and not zero in the ring".
`AddMonoid.End (ℤ × ℤ)` is the ring of additive maps from pairs of integers to pairs of integers, with composition as product.
-/

open MonoidAlgebra

/-- The map `T(x, y) = (-y, x - y)`. -/
def T : AddMonoid.End (ℤ × ℤ) :=
  AddMonoidHom.mk' (fun p => (-p.2, p.1 - p.2)) fun p q => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem T_apply (p : ℤ × ℤ) : T p = (-p.2, p.1 - p.2) := rfl

theorem T_sq (p : ℤ × ℤ) : (T ^ 2) p = (p.2 - p.1, -p.1) := by
  rw [pow_two]
  show T (T p) = _
  simp only [T_apply]
  ext <;> simp only <;> ring

theorem T_cube : T ^ 3 = 1 := by
  refine AddMonoidHom.ext fun p => ?_
  rw [pow_succ']
  show T ((T ^ 2) p) = p
  rw [T_sq, T_apply]
  ext <;> simp only <;> ring

theorem T_sum : 1 + T + T ^ 2 = 0 := by
  refine AddMonoidHom.ext fun p => ?_
  show p + T p + (T ^ 2) p = 0
  rw [T_sq, T_apply]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring

/-- The claim `m8`. -/
theorem certificate :
    (∀ x y : ℤ, T (x, y) = (-y, x - y)) ∧ T ^ 3 = 1 ∧ 1 + T + T ^ 2 = 0 ∧
    ∀ (G : Type*) [Group G] (g : G), g ^ 3 = 1 → 1 ≠ g → 1 ≠ g ^ 2 → g ≠ g ^ 2 →
      (∀ x, x = 1 ∨ x = g ∨ x = g ^ 2) →
      (1 + single g 1 + single (g ^ 2) 1 : MonoidAlgebra ℤ G) ≠ 0 ∧
      (∃! Φ : MonoidAlgebra ℤ G →+* AddMonoid.End (ℤ × ℤ), Φ (single g 1) = T) ∧
      ∀ Φ : MonoidAlgebra ℤ G →+* AddMonoid.End (ℤ × ℤ), Φ (single g 1) = T →
        ∀ u, Φ u = 0 ↔ ∃ a : ℤ, u = a • (1 + single g 1 + single (g ^ 2) 1) := by
  refine ⟨fun _ _ => rfl, T_cube, T_sum, fun G _ g h3 h01 h02 h12 hG => ?_⟩
  classical
  have sq : ∀ Φ : MonoidAlgebra ℤ G →+* AddMonoid.End (ℤ × ℤ), Φ (single g 1) = T →
      Φ (single (g ^ 2) 1) = T ^ 2 := fun Φ h => by
    rw [← h, ← map_pow, single_pow, one_pow]
  have hz : ∀ (Φ : MonoidAlgebra ℤ G →+* AddMonoid.End (ℤ × ℤ)) (x : G) (r : ℤ),
      Φ (single x r) = r • Φ (single x 1) := fun Φ x r => by rw [← map_zsmul]; simp
  have form : ∀ u : MonoidAlgebra ℤ G, ∃ a b c : ℤ, u = single 1 a + single g b + single (g ^ 2) c := by
    intro u
    induction u using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add u v hu hv =>
      obtain ⟨a, b, c, rfl⟩ := hu
      obtain ⟨a', b', c', rfl⟩ := hv
      exact ⟨a + a', b + b', c + c', by simp only [single_add]; abel⟩
    | single x r =>
      rcases hG x with rfl | rfl | rfl
      · exact ⟨r, 0, 0, by simp⟩
      · exact ⟨0, r, 0, by simp⟩
      · exact ⟨0, 0, r, by simp⟩
  refine ⟨fun h => ?_, ?_, fun Φ hΦ u => ⟨fun hu => ?_, ?_⟩⟩
  · have := congrArg (fun u : MonoidAlgebra ℤ G => u.coeff 1) h
    simp [one_def, coeff_single, h01.symm, h02.symm] at this
  · -- the map `g ^ k ↦ T ^ k` respects products
    have h3' : g * g ^ 2 = 1 := by rw [← pow_succ', h3]
    have h3'' : g ^ 2 * g = 1 := by rw [← pow_succ, h3]
    have h4 : g ^ 2 * g ^ 2 = g := by rw [← pow_add, pow_succ, h3, one_mul]
    have t3' : T * T ^ 2 = 1 := by rw [← pow_succ', T_cube]
    have t3'' : T ^ 2 * T = 1 := by rw [← pow_succ, T_cube]
    have t4 : T ^ 2 * T ^ 2 = T := by rw [← pow_add, pow_succ, T_cube, one_mul]
    let μ : G → AddMonoid.End (ℤ × ℤ) := fun x => if x = 1 then 1 else if x = g then T else T ^ 2
    have m1 : μ 1 = 1 := ite_eq_left rfl
    have mg : μ g = T := (ite_eq_right h01.symm).trans (ite_eq_left rfl)
    have mg2 : μ (g ^ 2) = T ^ 2 := (ite_eq_right h02.symm).trans (ite_eq_right h12.symm)
    have hμ : ∀ x y, μ (x * y) = μ x * μ y := fun x y => by
      rcases hG x with hx | hx | hx <;> rcases hG y with hy | hy | hy <;>
        simp only [hx, hy, one_mul, mul_one, h3', h3'', h4, (pow_two g).symm, (pow_two T).symm, m1, mg, mg2, t3', t3'', t4]
    obtain ⟨Φ, hΦ, -⟩ := (Claim4.certificate (ℤ × ℤ) G).1 (MonoidHom.toHomUnits ⟨⟨μ, m1⟩, hμ⟩)
    refine ⟨Φ, (hΦ g).trans mg, fun Ψ (hΨ : Ψ (single g 1) = T) => ?_⟩
    have hΦg : Φ (single g 1) = T := (hΦ g).trans mg
    refine RingHom.ext fun u => ?_
    obtain ⟨a, b, c, rfl⟩ := form u
    simp only [map_add, hz Φ _ a, hz Φ _ b, hz Φ _ c, hz Ψ _ a, hz Ψ _ b, hz Ψ _ c, sq Φ hΦg, sq Ψ hΨ, hΦg,
      hΨ, ← one_def, map_one]
  · obtain ⟨a, b, c, rfl⟩ := form u
    rw [map_add, map_add, hz Φ, hz Φ g, hz Φ (g ^ 2), sq Φ hΦ, hΦ, ← one_def, map_one] at hu
    have := DFunLike.congr_fun hu ((1, 0) : ℤ × ℤ)
    change a • ((1, 0) : ℤ × ℤ) + b • T (1, 0) + c • (T ^ 2) (1, 0) = 0 at this
    rw [T_sq, T_apply] at this
    have h1 := congrArg Prod.fst this
    have h2 := congrArg Prod.snd this
    simp at h1 h2
    obtain rfl : a = c := by omega
    obtain rfl : b = a := by omega
    exact ⟨b, by simp [one_def]⟩
  · rintro ⟨a, rfl⟩
    rw [map_zsmul, map_add, map_add, map_one, hΦ, sq Φ hΦ, T_sum]
    exact smul_zero a

end Arche.Developments.InsteadOfExponents.Claim8
