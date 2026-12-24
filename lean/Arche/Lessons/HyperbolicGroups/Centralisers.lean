import Arche.Lessons.HyperbolicGroups.InfiniteOrder
import Arche.Lessons.HyperbolicGroups.QuasiGeodesics
import Mathlib.GroupTheory.Index

namespace Arche.Lessons.HyperbolicGroups.Centralisers

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Shared

/-- Step 1: the elements that carry some power of `g` to a power of `g`. -/
def E {G : Type*} [Group G] (g : G) : Subgroup G where
  carrier := {x | ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ x * g ^ i * x⁻¹ = g ^ j}
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro x ⟨i, j, hi, hj, h⟩
    refine ⟨j, i, hj, hi, ?_⟩
    rw [← h]; group
  mul_mem' := by
    rintro y x ⟨k, l, hk, hl, hy⟩ ⟨i, j, hi, hj, hx⟩
    refine ⟨i * k, j * l, mul_ne_zero hi hk, mul_ne_zero hj hl, ?_⟩
    calc y * x * g ^ (i * k) * (y * x)⁻¹ = y * (x * g ^ i * x⁻¹) ^ k * y⁻¹ := by
          rw [conj_zpow, zpow_mul]; group
      _ = (y * g ^ k * y⁻¹) ^ j := by
          rw [hx, conj_zpow, ← zpow_mul, ← zpow_mul, mul_comm j]
      _ = _ := by rw [hy, ← zpow_mul, mul_comm l]

lemma centralizer_le {G : Type*} [Group G] (g : G) : Subgroup.centralizer {g} ≤ E g := by
  intro x hx
  refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
  rw [zpow_one, (Subgroup.mem_centralizer_singleton_iff.mp hx).eq, mul_inv_cancel_right]

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ}

/-- The powers of `g` between two exponents and a geodesic between the end points are near
each other. -/
lemma morse (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ∃ R, 0 ≤ R ∧ ∀ (a b : ℤ) (T : Set ℝ) (γ : ℝ → G), Geodesic T γ (g ^ a) (g ^ b) →
      (∀ t ∈ T, ∃ k : ℤ, dist (γ t) (g ^ k) ≤ R) ∧
      ∀ k : ℤ, k ∈ Set.uIcc a b → ∃ t ∈ T, dist (g ^ k) (γ t) ≤ R := by
  obtain ⟨l, c, hl, hc, len⟩ := InfiniteOrder.powers W hG hg
  obtain ⟨R, hR, near⟩ := QuasiGeodesics.certificate δ l c hl hc
  refine ⟨R, hR, fun a b T γ h => ?_⟩
  obtain ⟨ε, hε, n, rfl⟩ : ∃ ε : ℤ, |ε| = 1 ∧ ∃ n : ℕ, b = a + ε * n := by
    rcases le_total a b with le | le
    · exact ⟨1, by simp, (b - a).toNat, by omega⟩
    · exact ⟨-1, by simp, (a - b).toNat, by omega⟩
  have quasi : QuasiGeodesics.QuasiGeodesic l c n (fun i => g ^ (a + ε * i)) := by
    intro i _ j _
    have e : dist (g ^ (a + ε * i)) (g ^ (a + ε * j)) = dist 1 (g ^ (ε * (j - i))) := by
      rw [dist_eq_one W, ← zpow_neg, ← zpow_add]
      congr 2; ring
    have := len (ε * (j - i))
    have abs : |((ε * ((j : ℤ) - i) : ℤ) : ℝ)| = |(i : ℝ) - j| := by
      rw [← Int.cast_abs, abs_mul, hε, one_mul, abs_sub_comm]
      push_cast; rfl
    rw [abs, ← e] at this
    exact ⟨this.1, by linarith [this.2]⟩
  obtain ⟨u, v⟩ := near hG n _ quasi T γ (by simpa using h)
  refine ⟨fun t ht => (u t ht).imp' (fun i : ℕ => a + ε * i) fun i hi => hi.2, fun k hk => ?_⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i ≤ n, k = a + ε * (i : ℕ) := by
    rcases (abs_eq zero_le_one).mp hε with rfl | rfl
    · rw [Set.uIcc_of_le (by omega)] at hk
      exact ⟨(k - a).toNat, by have := hk.1; have := hk.2; omega, by have := hk.1; omega⟩
    · rw [Set.uIcc_of_ge (by omega)] at hk
      exact ⟨(a - k).toNat, by have := hk.1; have := hk.2; omega, by have := hk.2; omega⟩
  exact v i hi

/-- Step 2: every element of `E g` is a power of `g` times a short element. -/
lemma short (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ∃ ρ : ℝ, ∀ x ∈ E g, ∃ (k : ℤ) (b : G), x = g ^ k * b ∧ dist 1 b ≤ ρ := by
  obtain ⟨R, hR, near⟩ := morse W hG hg
  refine ⟨2 * R + 6 * δ + 1, fun x hx => ?_⟩
  obtain ⟨i, j, hi, hj, h⟩ : ∃ i j : ℤ, 0 < i ∧ j ≠ 0 ∧ x * g ^ i * x⁻¹ = g ^ j := by
    obtain ⟨i, j, hi, hj, h⟩ := hx
    rcases lt_or_gt_of_ne hi with lt | gt
    · exact ⟨-i, -j, by omega, by omega, by rw [zpow_neg, zpow_neg, ← h]; group⟩
    · exact ⟨i, j, gt, hj, h⟩
  -- `m` is so large that the ends are far away
  obtain ⟨m, far⟩ : ∃ m : ℕ, dist 1 x + 2 * δ + R < dist 1 (g ^ (i * m)) := by
    have fin := (finite_powers W hg (dist 1 x + 2 * δ + R)).preimage
      (f := fun m : ℕ => i * m) fun a _ b _ e =>
        Int.ofNat_inj.mp (mul_left_cancel₀ hi.ne' e)
    obtain ⟨m, hm⟩ := fin.exists_notMem
    exact ⟨m, not_le.mp hm⟩
  have carry (s : ℤ) : x * g ^ (i * s) = g ^ (j * s) * x := by
    rw [zpow_mul, zpow_mul, ← h, conj_zpow]; group
  obtain ⟨T, γ, geo⟩ := geodesic W (g ^ (i * -(m : ℤ))) (g ^ (i * m))
  obtain ⟨t, ht, hp⟩ := (near _ _ T γ geo).2 0 (by
    rw [Set.uIcc_of_le (by nlinarith [mul_nonneg hi.le m.cast_nonneg])]
    constructor <;> nlinarith [mul_nonneg hi.le (Int.natCast_nonneg m)])
  rw [zpow_zero] at hp
  set z := x * γ t with hz
  have zx : dist z x ≤ R := by
    have := W.inv x (γ t) 1
    rw [mul_one, dist_comm _ (1 : G)] at this
    exact this.trans_le hp
  -- `z` lies on the translated geodesic
  have zero : gp (g ^ (j * -(m : ℤ)) * x) (g ^ (j * m) * x) z ≤ 0 := by
    rw [← carry, ← carry, ← Chains.gp_on geo ht]
    unfold gp
    rw [hz, W.inv, W.inv, W.inv]
  have ends (s : ℤ) (hs : dist 1 (g ^ (i * s)) = dist 1 (g ^ (i * m))) :
      0 + 2 * δ < dist z (g ^ (j * s) * x) - dist (g ^ (j * s) * x) (g ^ (j * s)) := by
    have a : dist (g ^ (j * s) * x) (g ^ (j * s)) = dist 1 x := by
      have := W.inv (g ^ (j * s)) x 1
      rwa [mul_one, dist_comm x] at this
    have b : dist x (g ^ (j * s) * x) = dist 1 (g ^ (i * s)) := by
      rw [← carry]; simpa using W.inv x 1 (g ^ (i * s))
    linarith [dist_triangle_left x (g ^ (j * s) * x) z]
  have mv := Chains.move hG zero
    (ends _ (by rw [mul_neg, zpow_neg, dist_one_inv W])) (ends _ rfl)
  obtain ⟨S, σ, k⟩ := geodesic W (g ^ (j * -(m : ℤ))) (g ^ (j * m))
  obtain ⟨s, hs, h1⟩ := Chains.near_point hG k mv
  obtain ⟨n, h2⟩ := (near _ _ S σ k).1 s hs
  refine ⟨n, (g ^ n)⁻¹ * x, by group, ?_⟩
  rw [← dist_eq_one W]
  linarith [dist_triangle4 (g ^ n) (σ s) z x, dist_comm (g ^ n) (σ s), dist_comm z (σ s)]

/-- Step 2: so the powers of `g` have finite index in `E g`. -/
lemma finite_index (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ((Subgroup.zpowers g).subgroupOf (E g)).FiniteIndex := by
  obtain ⟨ρ, h⟩ := short W hG hg
  have fin : {b : E g | dist 1 (b : G) ≤ ρ}.Finite :=
    (W.ball 1 ρ).preimage Subtype.val_injective.injOn
  have : Finite (E g ⧸ (Subgroup.zpowers g).subgroupOf (E g)) := by
    refine Set.finite_univ_iff.mp ((fin.image fun b => ((b⁻¹ : E g) :
      E g ⧸ (Subgroup.zpowers g).subgroupOf (E g))).subset fun q _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, b, e, hb⟩ := h _ (x⁻¹).2
    have gE : g ∈ E g := centralizer_le g (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have bE : b ∈ E g := by
      rw [show b = (g ^ k)⁻¹ * (x⁻¹ : E g) by rw [e]; group]
      exact (E g).mul_mem ((E g).inv_mem ((E g).zpow_mem gE k)) (x⁻¹).2
    refine ⟨⟨b, bE⟩, hb, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf]
    refine ⟨-k, ?_⟩
    have : (x : G) = b⁻¹ * (g ^ k)⁻¹ := by
      rw [← mul_inv_rev, ← e]; simp
    simp [this]
  exact Subgroup.finiteIndex_of_finite_quotient

lemma finite_index_centralizer (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ((Subgroup.zpowers g).subgroupOf (Subgroup.centralizer {g})).FiniteIndex :=
  ⟨fun h => (finite_index W hG hg).index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right (centralizer_le g) h)⟩

/-- Step 3. -/
lemma no_plane (W : WordLike G) (hG : Hyp G δ) :
    ¬∃ U : Subgroup G, Nonempty (Multiplicative (ℤ × ℤ) ≃* U) := by
  rintro ⟨U, ⟨φ⟩⟩
  let f : Multiplicative (ℤ × ℤ) →* G := U.subtype.comp φ.toMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp φ.injective
  let u (a b : ℤ) : G := f (Multiplicative.ofAdd (a, b))
  have pow (n : ℤ) : u 1 0 ^ n = u n 0 := by
    simp only [u]
    rw [← map_zpow, ← ofAdd_zsmul]
    simp
  have uinj {a b c d : ℤ} (h : u a b = u c d) : a = c ∧ b = d := by
    simpa using Multiplicative.ofAdd.injective (inj h)
  have hg : ¬IsOfFinOrder (u 1 0) := by
    rw [← injective_zpow_iff_not_isOfFinOrder]
    intro a b h
    simp only [pow] at h
    exact (uinj h).1
  have cen (k : ℤ) : u 0 k ∈ Subgroup.centralizer {u 1 0} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (Commute.all _ _).map f
  have := finite_index_centralizer W hG hg
  have fin : Finite (Subgroup.centralizer {u 1 0} ⧸
    (Subgroup.zpowers (u 1 0)).subgroupOf (Subgroup.centralizer {u 1 0})) := inferInstance
  -- the elements that belong to `(0,k)` lie in different cosets
  refine Infinite.not_finite (α := ℤ) ?_
  refine Finite.of_injective (fun k : ℤ => ((⟨u 0 k, cen k⟩ : Subgroup.centralizer {u 1 0}) :
    Subgroup.centralizer {u 1 0} ⧸
      (Subgroup.zpowers (u 1 0)).subgroupOf (Subgroup.centralizer {u 1 0}))) fun k l h => ?_
  have h := QuotientGroup.eq.mp h
  rw [Subgroup.mem_subgroupOf] at h
  obtain ⟨n, hn⟩ := h
  have e : u 0 k * u n 0 = u n k := by
    simp only [u]; rw [← map_mul, ← ofAdd_add]; simp
  have : u 0 l = u n k := by
    rw [← e, ← pow]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hn
    rw [hn, mul_inv_cancel_left]
  exact (uinj this).2.symm
end

/-- `grp.hyperbolic.centralisers.proof` -/
theorem certificate {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (hG : Hyp (WordSpace S) δ) :
    (∀ g : G, ¬IsOfFinOrder g → ∃ E : Subgroup G,
      (∀ x, x ∈ E ↔ ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ x * g ^ i * x⁻¹ = g ^ j) ∧
      Subgroup.zpowers g ≤ E ∧ ((Subgroup.zpowers g).subgroupOf E).FiniteIndex ∧
      Subgroup.centralizer {g} ≤ E ∧
      ((Subgroup.zpowers g).subgroupOf (Subgroup.centralizer {g})).FiniteIndex) ∧
    ¬∃ U : Subgroup G, Nonempty (Multiplicative (ℤ × ℤ) ≃* U) := by
  let := wordMetric S
  have W := onGroup S
  have hG : Hyp G δ := hG
  refine ⟨fun g hg => ⟨E g, fun x => Iff.rfl, ?_, finite_index W hG hg, centralizer_le g,
    finite_index_centralizer W hG hg⟩, no_plane W hG⟩
  rw [Subgroup.zpowers_le]
  exact centralizer_le g (Subgroup.mem_centralizer_singleton_iff.mpr rfl)

end Arche.Lessons.HyperbolicGroups.Centralisers
