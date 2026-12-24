import Arche.Lessons.HyperbolicGroups.FixedPoints
import Arche.Lessons.HyperbolicGroups.FreeSubgroups

/-! The second proof of `grp.hyperbolic.free-subgroups`: ping-pong on the boundary. From
`FreeSubgroups.lean` only the ping-pong lemma for two sets is used. -/

namespace Arche.Lessons.HyperbolicGroups.FreeByBoundary

open Arche.Lessons.HyperbolicGroups Shared Boundary BoundaryTopology NorthSouth
open _root_.Arche.Lessons.HyperbolicGroups.FixedPoints

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ} [IsIsometricSMul G G]

/-- Step 2: high powers of `g` move the points far from both limits of `g` near one of them. -/
lemma throw (W : WordLike G) {hG : Hyp G δ} {g : G} (hg : ¬IsOfFinOrder g)
    {p q : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n)
    {r : ℝ} (hr : 0 ≤ r) : ∃ N : ℕ, ∀ m ≥ N, ∀ k : ℤ, k ≠ 0 → ∀ ζ : Bdry hG (1 : G),
      gpInf 1 ζ p ≤ r → gpInf 1 ζ q ≤ r →
      (r : EReal) < gpInf 1 ((g ^ m) ^ k • ζ) p ∨ (r : EReal) < gpInf 1 ((g ^ m) ^ k • ζ) q := by
  obtain ⟨N₁, h1⟩ := uniform W hg hp hq (r := r + 1) (by linarith)
  obtain ⟨N₂, h2⟩ := uniform W (infinite_inv hg) hq (by simpa only [inv_inv] using hp)
    (r := r + 1) (by linarith)
  have up : (r : EReal) < (r + 1 : ℝ) := EReal.coe_lt_coe_iff.mpr (lt_add_one r)
  refine ⟨max N₁ N₂, fun m hm k hk ζ zp zq => ?_⟩
  obtain ⟨l, rfl | rfl⟩ := k.eq_nat_or_neg
  · have : m ≤ m * l := Nat.le_mul_of_pos_right m (by omega)
    left
    rw [zpow_natCast, ← pow_mul]
    exact up.trans_le (h1 _ (by omega) ζ (zq.trans up.le))
  · have : m ≤ m * l := Nat.le_mul_of_pos_right m (by omega)
    right
    rw [zpow_neg, zpow_natCast, ← pow_mul, ← inv_pow]
    exact up.trans_le (h2 _ (by omega) ζ (zp.trans up.le))

/-- Steps 1 and 2, part (a). -/
lemma free (W : WordLike G) (hG : Hyp G δ) {g h : G} (hg : ¬IsOfFinOrder g)
    (hh : ¬IsOfFinOrder h) (ind : ∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Function.Injective (FreeGroup.lift ![g ^ m, h ^ n]) := by
  let p : Bdry hG (1 : G) := point hG 1 _ (toInfinity W hG hg)
  let q : Bdry hG (1 : G) := point hG 1 _ (toInfinity W hG (infinite_inv hg))
  let p' : Bdry hG (1 : G) := point hG 1 _ (toInfinity W hG hh)
  let q' : Bdry hG (1 : G) := point hG 1 _ (toInfinity W hG (infinite_inv hh))
  have hp : Rep p fun n : ℕ => g ^ n := ⟨_, rfl⟩
  have hq : Rep q fun n : ℕ => g⁻¹ ^ n := ⟨_, rfl⟩
  have hp' : Rep p' fun n : ℕ => h ^ n := ⟨_, rfl⟩
  have hq' : Rep q' fun n : ℕ => h⁻¹ ^ n := ⟨_, rfl⟩
  -- Step 1: the four points are different
  have none : ¬(({p, q} : Set (Bdry hG (1 : G))) ∩ {p', q'}).Nonempty := fun k => by
    obtain ⟨i, j, hi, -, e⟩ := of_common W hg hh hp hq hp' hq' k
    exact hi (ind i j e).1
  have n1 : p ≠ p' := fun e => none ⟨p, Or.inl rfl, Or.inl e⟩
  have n2 : p ≠ q' := fun e => none ⟨p, Or.inl rfl, Or.inr e⟩
  have n3 : q ≠ p' := fun e => none ⟨q, Or.inr rfl, Or.inl e⟩
  have n4 : q ≠ q' := fun e => none ⟨q, Or.inr rfl, Or.inr e⟩
  -- Step 2: the number `r` and the two sets
  obtain ⟨r₁, r0, e1⟩ := gpInf_real (v := 1) n1
  obtain ⟨r₂, -, e2⟩ := gpInf_real (v := 1) n2
  obtain ⟨r₃, -, e3⟩ := gpInf_real (v := 1) n3
  obtain ⟨r₄, -, e4⟩ := gpInf_real (v := 1) n4
  let M := max (max r₁ r₂) (max r₃ r₄)
  let r := M + δ
  have hr : 0 ≤ r := add_nonneg (r0.trans ((le_max_left _ _).trans (le_max_left _ _))) hG.1
  let A : Set (Bdry hG (1 : G)) := {ζ | (r : EReal) < gpInf 1 ζ p ∨ (r : EReal) < gpInf 1 ζ q}
  let B : Set (Bdry hG (1 : G)) := {ζ | (r : EReal) < gpInf 1 ζ p' ∨ (r : EReal) < gpInf 1 ζ q'}
  have self (ξ : Bdry hG (1 : G)) : (r : EReal) < gpInf 1 ξ ξ := by
    rw [gpInf_top.mpr rfl]; exact EReal.coe_lt_top r
  have dis : Disjoint A B := by
    have no {ξ η ζ : Bdry hG (1 : G)} {s : ℝ} (e : gpInf 1 ξ η = s) (le : s ≤ M)
        (a : (r : EReal) < gpInf 1 ζ ξ) (b : (r : EReal) < gpInf 1 ζ η) : False := by
      have := gpInf_lt (by rw [gpInf_comm]; exact a) b
      rw [e, EReal.coe_lt_coe_iff] at this
      linarith [show r = M + δ from rfl]
    refine Set.disjoint_left.mpr fun ζ a b => ?_
    rcases a with a | a <;> rcases b with b | b
    · exact no e1 ((le_max_left _ _).trans (le_max_left _ _)) a b
    · exact no e2 ((le_max_right _ _).trans (le_max_left _ _)) a b
    · exact no e3 ((le_max_left _ _).trans (le_max_right _ _)) a b
    · exact no e4 ((le_max_right _ _).trans (le_max_right _ _)) a b
  have out {ζ ξ η : Bdry hG (1 : G)}
      (k : ¬((r : EReal) < gpInf 1 ζ ξ ∨ (r : EReal) < gpInf 1 ζ η)) :
      gpInf 1 ζ ξ ≤ r ∧ gpInf 1 ζ η ≤ r := by
    rwa [not_or, not_lt, not_lt] at k
  obtain ⟨N₁, h1⟩ := throw W hg hp hq hr
  obtain ⟨N₂, h2⟩ := throw W hh hp' hq' hr
  refine ⟨max N₁ N₂, fun m hm n hn => FreeSubgroups.pingpong (g ^ m) (h ^ n) A B
    ⟨p, Or.inl (self p)⟩ ⟨p', Or.inl (self p')⟩ dis (fun k hk ζ hζ => ?_) fun k hk ζ hζ => ?_⟩
  · obtain ⟨a, b⟩ := out (Set.disjoint_right.mp dis hζ)
    exact h1 m ((le_max_left _ _).trans hm) k hk ζ a b
  · obtain ⟨a, b⟩ := out (Set.disjoint_left.mp dis hζ)
    exact h2 n ((le_max_right _ _).trans hn) k hk ζ a b

/-- Step 3: a conjugate by an element outside `E g` has no common power with `g`. -/
lemma conjugate (W : WordLike G) (hG : Hyp G δ) {g x : G} (hg : ¬IsOfFinOrder g)
    (hx : x ∉ Centralisers.E g) : ¬IsOfFinOrder (x * g * x⁻¹) ∧
      ∀ i j : ℤ, g ^ i = (x * g * x⁻¹) ^ j → i = 0 ∧ j = 0 := by
  let p : Bdry hG (1 : G) := point hG 1 _ (toInfinity W hG hg)
  let q : Bdry hG (1 : G) := point hG 1 _ (toInfinity W hG (infinite_inv hg))
  have hp : Rep p fun n : ℕ => g ^ n := ⟨_, rfl⟩
  have hq : Rep q fun n : ℕ => g⁻¹ ^ n := ⟨_, rfl⟩
  obtain ⟨hh, hp', hq'⟩ := conj_limits W hg hp hq x
  have far := fun k => hx ((stabiliser W hg hp hq x).1.mpr k)
  refine ⟨hh, fun i j e => ?_⟩
  have zero {u : G} (hu : ¬IsOfFinOrder u) {a : ℤ} (k : u ^ a = 1) : a = 0 :=
    injective_zpow_iff_not_isOfFinOrder.mpr hu (by simpa using k)
  by_cases hi : i = 0
  · exact ⟨hi, zero hh (by rw [← e, hi, zpow_zero])⟩
  by_cases hj : j = 0
  · exact ⟨zero hg (by rw [e, hj, zpow_zero]), hj⟩
  exact (far (by rw [sets_eq hp hq hp' hq' hi hj e]; exact Or.inl rfl)).elim
end

/-- `grp.hyperbolic.free-subgroups.proof-by-the-boundary` -/
theorem certificate {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (hG : Hyp (WordSpace S) δ) :
    (∀ g h : G, ¬IsOfFinOrder g → ¬IsOfFinOrder h →
      (∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Function.Injective (FreeGroup.lift ![g ^ m, h ^ n])) ∧
    (Finite G ∨
      (∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (Multiplicative ℤ ≃* H)) ∨
      ∃ H : Subgroup G, Nonempty (FreeGroup (Fin 2) ≃* H)) := by
  have cone (_ : Infinite G) : ∃ u : G, ¬IsOfFinOrder u := ConeTypes.infinite_order S hG
  let := wordMetric S
  have W := onGroup S
  have hG' : Hyp G δ := hG
  have : IsIsometricSMul G G := ⟨fun a => Isometry.of_dist_eq fun g h => W.inv a g h⟩
  refine ⟨fun g h hg hh ind => free W hG' hg hh ind, ?_⟩
  -- Step 3
  rcases finite_or_infinite G with fin | inf
  · exact Or.inl fin
  right
  obtain ⟨g, hg⟩ := cone inf
  by_cases all : Centralisers.E g = ⊤
  · refine Or.inl ⟨Subgroup.zpowers g, ?_, ⟨MonoidHom.ofInjective (f := zpowersHom G g)
      fun a b e => injective_zpow_iff_not_isOfFinOrder.mpr hg e⟩⟩
    have := (Centralisers.finite_index W hG' hg).index_ne_zero
    rw [all] at this
    exact ⟨by rwa [← Subgroup.relIndex_top_right]⟩
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ Centralisers.E g := by
      by_contra! h
      exact all (Subgroup.eq_top_iff' _ |>.mpr h)
    obtain ⟨hh, ind⟩ := conjugate W hG' hg hx
    obtain ⟨N, hN⟩ := free W hG' hg hh ind
    exact Or.inr ⟨_, ⟨MonoidHom.ofInjective (hN N le_rfl N le_rfl)⟩⟩

end Arche.Lessons.HyperbolicGroups.FreeByBoundary
