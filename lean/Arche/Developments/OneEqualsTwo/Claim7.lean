import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim7

/-!
Certificate for the claim `m7` of `dev.alg.laws.rank.one-equals-two`, the problem "Packing with
matrices". A sequence `(v_0, v_1, v_2, …)` of real numbers is a map `v : ℕ → ℝ`.
-/

open Module

/-- `l(v) = (v_0, v_2, v_4, …)`. -/
def l : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v n := v (2 * n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `r(v) = (v_1, v_3, v_5, …)`. -/
def r : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v n := v (2 * n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `m(v, w) = (v_0, w_0, v_1, w_1, …)`: at the place `n` stands `v_{n/2}` if `n` is even, and
`w_{(n-1)/2}` if `n` is odd. -/
def m (v w : ℕ → ℝ) : ℕ → ℝ := fun n => if n % 2 = 0 then v (n / 2) else w (n / 2)

theorem m_even (v w : ℕ → ℝ) (n : ℕ) : m v w (2 * n) = v n := by
  simp [m]

theorem m_odd (v w : ℕ → ℝ) (n : ℕ) : m v w (2 * n + 1) = w n := by
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [m, ite_eq_right h1, h2]

theorem l_m (v w : ℕ → ℝ) : l (m v w) = v := funext (m_even v w)

theorem r_m (v w : ℕ → ℝ) : r (m v w) = w := funext (m_odd v w)

/-- A sequence taken apart and put together again is the same sequence. -/
theorem m_l_r (v : ℕ → ℝ) : m (l v) (r v) = v := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact m_even _ _ k
  · exact m_odd _ _ k

/-- Packing is linear, and unpacking is its inverse. -/
def pack : ((ℕ → ℝ) × (ℕ → ℝ)) ≃ₗ[ℝ] (ℕ → ℝ) where
  toFun p := m p.1 p.2
  map_add' p q := by
    funext n
    simp only [m, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c p := by
    funext n
    simp only [m, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl
  invFun v := (l v, r v)
  left_inv p := Prod.ext (l_m _ _) (r_m _ _)
  right_inv := m_l_r

/-- The claim `m7`. -/
theorem certificate :
    -- the entries of `l(v)`, `r(v)` and `m(v, w)`; `l` and `r` are linear by their type
    (∀ (v : ℕ → ℝ) (n : ℕ), l v n = v (2 * n) ∧ r v n = v (2 * n + 1)) ∧
    (∀ (v w : ℕ → ℝ) (n : ℕ), m v w (2 * n) = v n ∧ m v w (2 * n + 1) = w n) ∧
    -- the three laws
    (∀ v w, l (m v w) = v) ∧ (∀ v w, r (m v w) = w) ∧ (∀ v, m (l v) (r v) = v) ∧
    -- `m` is a linear isomorphism from `V × V` to `V`, with the inverse `v ↦ (l(v), r(v))`
    (∃ e : ((ℕ → ℝ) × (ℕ → ℝ)) ≃ₗ[ℝ] (ℕ → ℝ), (∀ v w, e (v, w) = m v w) ∧
      ∀ v, e.symm v = (l v, r v)) ∧
    -- a space with a basis of `n` elements: `V × V` has a basis of `2n` elements, and for `n ≥ 1`
    -- the two are not isomorphic
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) (_ : Basis (Fin n) K V),
      Nonempty (Basis (Fin (2 * n)) K (V × V)) ∧ (1 ≤ n → IsEmpty (V ≃ₗ[K] V × V)) := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun v w n => ⟨m_even v w n, m_odd v w n⟩, l_m, r_m, m_l_r,
    ⟨pack, fun _ _ => rfl, fun _ => rfl⟩, fun K V _ _ _ n b => ?_⟩
  have c : Basis (Fin (2 * n)) K (V × V) :=
    (b.prod b).reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
  refine ⟨⟨c⟩, fun hn => ⟨fun e => ?_⟩⟩
  have h := mk_eq_mk_of_basis (b.map e) c
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_inj] at h
  omega

end Arche.Developments.OneEqualsTwo.Claim7
