import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic

/-!
Extensions of a group `N` by a cyclic group of order `n`. Such an extension is determined by the
action of a chosen element `g` on `N` and by the element `g ^ n` of `N`.
-/

noncomputable section

namespace Arche.Lessons.Crystals.Models

variable {N : Type*} [Group N] {G H : Type*} [Group G] [Group H]

/-- `G` is an extension of `N` by a cyclic group of order `n`: every element is `a(v) g^j`, the
element `g` acts on `N` as `θ`, and `g^n = a(e)`. -/
structure Model (G : Type*) [Group G] (θ : MulAut N) (n : ℕ) (e : N) where
  a : N →* G
  inj : Function.Injective a
  g : G
  conj : ∀ v, g * a v * g⁻¹ = a (θ v)
  pow : g ^ n = a e
  cover : ∀ x, ∃ (v : N) (j : ℤ), x = a v * g ^ j
  dvd : ∀ j : ℤ, g ^ j ∈ a.range → (n : ℤ) ∣ j

variable {θ : MulAut N} {n : ℕ} {e : N}

/-- If `g` acts as `θ`, then `g ^ j` acts as `θ ^ j`. -/
lemma conj_zpow {a : N →* G} {g : G} (h : ∀ v, g * a v * g⁻¹ = a (θ v)) (j : ℤ) (v : N) :
    g ^ j * a v * (g ^ j)⁻¹ = a ((θ ^ j) v) := by
  induction j generalizing v with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ← ih, ← h]; group
  | pred i ih =>
    have h' : g⁻¹ * a v * g = a (θ⁻¹ v) := by
      have := h (θ⁻¹ v)
      rw [MulAut.apply_inv_self] at this
      rw [← this]; group
    rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ← ih, ← h']; group

/-- The homomorphism from `N ⋊ ℤ` that is given by `a` and `g`. -/
def big (a : N →* G) (g : G) (h : ∀ v, g * a v * g⁻¹ = a (θ v)) :
    N ⋊[zpowersHom (MulAut N) θ] Multiplicative ℤ →* G :=
  SemidirectProduct.lift a (zpowersHom G g) fun j => by
    ext v
    exact (conj_zpow h j.toAdd v).symm

lemma big_apply (a : N →* G) (g : G) (h : ∀ v, g * a v * g⁻¹ = a (θ v))
    (x : N ⋊[zpowersHom (MulAut N) θ] Multiplicative ℤ) :
    big a g h x = a x.left * g ^ x.right.toAdd := rfl

namespace Model

lemma big_surjective (M : Model G θ n e) : Function.Surjective (big M.a M.g M.conj) := by
  intro x
  obtain ⟨v, j, rfl⟩ := M.cover x
  exact ⟨⟨v, .ofAdd j⟩, rfl⟩

/-- The relations between the elements `a(v) g^j` depend only on `n` and `e`. -/
lemma mem_ker (M : Model G θ n e) (x : N ⋊[zpowersHom (MulAut N) θ] Multiplicative ℤ) :
    x ∈ (big M.a M.g M.conj).ker ↔ ∃ k : ℤ, x.right.toAdd = n * k ∧ x.left * e ^ k = 1 := by
  rw [MonoidHom.mem_ker, big_apply]
  have hp (k : ℤ) : M.g ^ ((n : ℤ) * k) = M.a (e ^ k) := by
    rw [zpow_mul, zpow_natCast, M.pow, map_zpow]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := M.dvd x.right.toAdd ⟨x.left⁻¹, by rw [map_inv]; exact inv_eq_of_mul_eq_one_right h⟩
    refine ⟨k, hk, M.inj ?_⟩
    rw [hk, hp] at h
    rw [map_mul, h, map_one]
  · rintro ⟨k, hk, h⟩
    rw [hk, hp, ← map_mul, h, map_one]

/-- Two extensions with the same action and the same `g ^ n` are isomorphic. -/
def iso (M : Model G θ n e) (M' : Model H θ n e) : G ≃* H :=
  (QuotientGroup.quotientKerEquivOfSurjective _ M.big_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (by
      ext x; rw [M.mem_ker, M'.mem_ker])).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ M'.big_surjective))

/-- If `g ^ n = 1`, the extension is a semidirect product. -/
lemma semidirect [NeZero n] (M : Model G θ n 1) : ∃ φ : Multiplicative (ZMod n) →* MulAut N,
    Nonempty (G ≃* N ⋊[φ] Multiplicative (ZMod n)) := by
  have hnorm : M.a.range.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨v, rfl⟩ x
    obtain ⟨w, j, rfl⟩ := M.cover x
    refine ⟨w * (θ ^ j) v * w⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, ← conj_zpow M.conj]; group
  have hpow : M.g ^ n = 1 := by rw [M.pow, map_one]
  have hz (j : ℤ) (h : (n : ℤ) ∣ j) : M.g ^ j = 1 := by
    obtain ⟨k, rfl⟩ := h
    rw [zpow_mul, zpow_natCast, hpow, one_zpow]
  have hord : orderOf M.g = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) ?_
    have := M.dvd (orderOf M.g) (by rw [zpow_natCast, pow_orderOf_eq_one]; exact one_mem _)
    exact_mod_cast this
  have hc : M.a.range.IsComplement' (Subgroup.zpowers M.g) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      rintro _ h ⟨j, rfl⟩
      exact hz j (M.dvd j h)
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨v, j, rfl⟩ := M.cover x
      exact Set.mul_mem_mul ⟨v, rfl⟩ ⟨j, rfl⟩
  let e₁ : M.a.range ≃* N := (M.a.ofInjective M.inj).symm
  have hcard : Nat.card (Subgroup.zpowers M.g) = n := by rw [Nat.card_zpowers, hord]
  let e₂ : Subgroup.zpowers M.g ≃* Multiplicative (ZMod n) :=
    mulEquivOfCyclicCardEq (by rw [hcard]; simp)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hc).symm.trans
    (SemidirectProduct.congr' e₁ e₂)⟩⟩

end Model

end Arche.Lessons.Crystals.Models
