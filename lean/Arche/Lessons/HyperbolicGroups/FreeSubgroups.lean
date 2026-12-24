import Arche.Lessons.HyperbolicGroups.Centralisers
import Arche.Lessons.HyperbolicGroups.ConeTypes
import Mathlib.GroupTheory.CoprodI

namespace Arche.Lessons.HyperbolicGroups.FreeSubgroups

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Shared

/-- The first part of `grp.free.ping-pong`: two elements and two sets. -/
lemma pingpong {G Ω : Type*} [Group G] [MulAction G Ω] (a b : G) (A B : Set Ω)
    (hA : A.Nonempty) (hB : B.Nonempty) (dis : Disjoint A B)
    (ha : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B, a ^ n • x ∈ A)
    (hb : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ A, b ^ n • x ∈ B) :
    Function.Injective (FreeGroup.lift ![a, b]) := by
  let f (i : Fin 2) : FreeGroup Unit →* G := FreeGroup.lift fun _ => ![a, b] i
  have e : FreeGroup.lift ![a, b] =
      (Monoid.CoprodI.lift f).comp (freeGroupEquivCoprodI (ι := Fin 2)).toMonoidHom := by
    ext i
    simp [f]
  rw [e, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  have power (h : FreeGroup Unit) (h1 : h ≠ 1) : ∃ n : ℤ, n ≠ 0 ∧ ∀ i, f i h = ![a, b] i ^ n := by
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, h = FreeGroup.of () ^ n :=
      ⟨_, (FreeGroup.freeGroupUnitEquivInt.symm_apply_apply h).symm⟩
    refine ⟨n, fun z => h1 (by rw [z, zpow_zero]), fun i => by simp [f]⟩
  refine Monoid.CoprodI.lift_injective_of_ping_pong f
    (Or.inr ⟨0, (Cardinal.natCast_le_aleph0 (n := 3)).trans
      (Cardinal.infinite_iff.mp
        (Infinite.of_injective _ FreeGroup.freeGroupUnitEquivInt.symm.injective))⟩) ![A, B] ?_ ?_ ?_
  · intro i; fin_cases i <;> assumption
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact dis | exact dis.symm
  · intro i j ij h h1
    obtain ⟨n, hn, e⟩ := power h h1
    rw [e]
    rintro _ ⟨x, hx, rfl⟩
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl ij | exact ha n hn x hx | exact hb n hn x hx

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ}

/-- Step 1 for exponents that are not negative. -/
lemma apart_nat (W : WordLike G) (hG : Hyp G δ) {g h : G} (hg : ¬IsOfFinOrder g)
    (hh : ¬IsOfFinOrder h) (ind : ∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) :
    ∃ β : ℝ, ∀ m n : ℕ, gp (g ^ m) (h ^ n) 1 ≤ β := by
  obtain ⟨R₁, h1, mg⟩ := Centralisers.morse W hG hg
  obtain ⟨R₂, h2, mh⟩ := Centralisers.morse W hG hh
  set R := max R₁ R₂
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR₂ : R₂ ≤ R := le_max_right _ _
  let B := {k : G | dist 1 k ≤ 2 * R + 4 * δ}
  have fin : B.Finite := W.ball 1 _
  let I := B.ncard
  have ne : (Finset.range (I + 1)).Nonempty := ⟨0, by simp⟩
  let A := (Finset.range (I + 1)).sup' ne fun i => dist 1 (g ^ i)
  have hA (i : ℕ) (hi : i ≤ I) : dist 1 (g ^ i) ≤ A :=
    Finset.le_sup' (fun i => dist 1 (g ^ i)) (Finset.mem_range.mpr (by omega))
  refine ⟨R + A, fun m n => ?_⟩
  by_contra! big
  have hm : I < m := by
    by_contra! le
    linarith [gp_le_left (g ^ m) (h ^ n) 1, hA m le, dist_comm (g ^ m) 1]
  obtain ⟨K, p, hK, p0, pK, isop⟩ := W.geo 1 (g ^ m)
  obtain ⟨L, q, hL, q0, qL, isoq⟩ := W.geo 1 (h ^ n)
  have geoq := geodesic_of_nat hL q0 qL isoq
  have geop := geodesic_of_nat hK p0 pK isop
  have close (i : ℕ) (hi : i ≤ I) : ∃ j : ℤ, (g ^ i)⁻¹ * h ^ j ∈ B := by
    obtain ⟨_, ⟨s, hs, rfl⟩, hp⟩ := (mg 0 m _ _ (by simpa using geop)).2 i (by
      rw [Set.uIcc_of_le (by omega)]; constructor <;> omega)
    simp only [Nat.floor_natCast, zpow_natCast] at hp
    have ps : dist 1 (p s) = s := by rw [← p0, isop 0 (Nat.zero_le _) s hs]; simp
    have pend : dist (p s) (g ^ m) = K - s := by
      have : (s : ℝ) ≤ K := by exact_mod_cast hs
      rw [← pK, isop s hs K le_rfl, abs_sub_comm, abs_of_nonneg (by linarith)]
    have sβ : (s : ℝ) ≤ R + A := by
      linarith [dist_triangle 1 (g ^ i) (p s), hA i hi]
    have sL : s ≤ L := by
      have : (s : ℝ) < L := by
        rw [← hL]; linarith [gp_le_right (g ^ m) (h ^ n) 1, dist_comm (h ^ n) 1]
      exact_mod_cast this.le
    have qs : dist 1 (q s) = s := by rw [← q0, isoq 0 (Nat.zero_le _) s sL]; simp
    have qend : dist (q s) (h ^ n) = L - s := by
      have : (s : ℝ) ≤ L := by exact_mod_cast sL
      rw [← qL, isoq s sL L le_rfl, abs_sub_comm, abs_of_nonneg (by linarith)]
    have links := Chains.three hG (m := s) (a := p s) (b := g ^ m) (c := h ^ n) (d := q s)
      (w := 1)
      (by unfold gp; linarith [dist_comm (p s) 1, dist_comm (g ^ m) 1]) (by linarith)
      (by unfold gp; linarith [dist_comm (q s) 1, dist_comm (h ^ n) 1, dist_comm (h ^ n) (q s)])
    have pq : dist (p s) (q s) ≤ 4 * δ := by
      unfold gp at links; linarith [dist_comm (q s) 1, dist_comm (p s) 1]
    obtain ⟨j, hj⟩ := (mh 0 n _ _ (by simpa using geoq)).1 s (show (s : ℝ) ∈ steps L from ⟨s, sL, rfl⟩)
    simp only [Nat.floor_natCast] at hj
    refine ⟨j, ?_⟩
    change dist 1 _ ≤ _
    rw [← dist_eq_one W]
    linarith [dist_triangle4 (g ^ i) (p s) (q s) (h ^ j)]
  -- two of the `I + 1` elements are equal
  choose! j hj using close
  obtain ⟨i, hi, i', hi', nei, same⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to
    (s := (Finset.range (I + 1) : Set ℕ)) (t := B) (f := fun i => (g ^ i)⁻¹ * h ^ j i)
    (by rw [Set.ncard_coe_finset, Finset.card_range]; exact Nat.lt_succ_self _)
    (fun i hi => hj i (by have := Finset.mem_range.mp (Finset.mem_coe.mp hi); omega)) fin
  have : g ^ ((i' : ℤ) - i) = h ^ (j i' - j i) := by
    have e : g ^ i' * (g ^ i)⁻¹ = h ^ j i' * (h ^ j i)⁻¹ := by
      have same : (g ^ i)⁻¹ * h ^ j i = (g ^ i')⁻¹ * h ^ j i' := same
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, same, mul_inv_cancel_left]
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, e]
  have := (ind _ _ this).1
  omega

/-- Step 1: the powers of `g` and of `h` go in different directions. -/
lemma apart (W : WordLike G) (hG : Hyp G δ) {g h : G} (hg : ¬IsOfFinOrder g)
    (hh : ¬IsOfFinOrder h) (ind : ∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) :
    ∃ β : ℝ, ∀ m n : ℤ, gp (g ^ m) (h ^ n) 1 ≤ β := by
  have hg' : ¬IsOfFinOrder g⁻¹ := by rwa [isOfFinOrder_inv_iff]
  have hh' : ¬IsOfFinOrder h⁻¹ := by rwa [isOfFinOrder_inv_iff]
  obtain ⟨a, ha⟩ := apart_nat W hG hg hh ind
  obtain ⟨b, hb⟩ := apart_nat W hG hg' hh fun i j e => by
    have := ind (-i) j (by rw [← e, zpow_neg, inv_zpow]); omega
  obtain ⟨c, hc⟩ := apart_nat W hG hg hh' fun i j e => by
    have := ind i (-j) (by rw [e, zpow_neg, inv_zpow]); omega
  obtain ⟨d, hd⟩ := apart_nat W hG hg' hh' fun i j e => by
    have := ind (-i) (-j) (by rw [zpow_neg, zpow_neg, ← inv_zpow, e, inv_zpow]); omega
  refine ⟨max (max a b) (max c d), fun m n => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using Or.inl (Or.inl (ha m n))
  · simpa using Or.inr (Or.inl (hc m n))
  · simpa using Or.inl (Or.inr (hb m n))
  · simpa using Or.inr (Or.inr (hd m n))

/-- Step 2. -/
lemma free (W : WordLike G) (hG : Hyp G δ) {g h : G} (hg : ¬IsOfFinOrder g)
    (hh : ¬IsOfFinOrder h) (ind : ∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Function.Injective (FreeGroup.lift ![g ^ m, h ^ n]) := by
  have hδ := hG.1
  obtain ⟨β, hβ⟩ := apart W hG hg hh ind
  have β0 : 0 ≤ β := by simpa [gp] using hβ 0 0
  let M := β + δ + 1
  have away {g : G} (hg : ¬IsOfFinOrder g) :
      ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → M + β + δ ≤ dist 1 (g ^ k) := by
    obtain ⟨b, hb⟩ := ((finite_powers W hg (M + β + δ)).image fun k => |k|).bddAbove
    refine ⟨b.toNat + 1, fun k hk => ?_⟩
    by_contra! lt
    have := hb ⟨k, lt.le, rfl⟩
    simp only at this
    omega
  obtain ⟨N₁, h1⟩ := away hg
  obtain ⟨N₂, h2⟩ := away hh
  refine ⟨max (max N₁ N₂) 1, fun m hm n hn => ?_⟩
  have multiple (N m : ℕ) (h : N ≤ m) (k : ℤ) (hk : k ≠ 0) : (N : ℤ) ≤ |(m : ℤ) * k| := by
    rw [abs_mul, Nat.abs_cast]
    have := Int.one_le_abs hk
    nlinarith
  have la (k : ℤ) (hk : k ≠ 0) : M + β + δ ≤ dist 1 ((g ^ m) ^ k) := by
    rw [← zpow_natCast, ← zpow_mul]; exact h1 _ (multiple _ _ (by omega) k hk)
  have lb (k : ℤ) (hk : k ≠ 0) : M + β + δ ≤ dist 1 ((h ^ n) ^ k) := by
    rw [← zpow_natCast, ← zpow_mul]; exact h2 _ (multiple _ _ (by omega) k hk)
  have small (k l : ℤ) : gp ((g ^ m) ^ k) ((h ^ n) ^ l) 1 ≤ β := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; exact hβ _ _
  -- a power of `a` moves the points in the direction of the powers of `b`
  have throw {a b : G} (la : ∀ k : ℤ, k ≠ 0 → M + β + δ ≤ dist 1 (a ^ k))
      (small : ∀ k l : ℤ, gp (a ^ k) (b ^ l) 1 ≤ β) (k : ℤ) (hk : k ≠ 0) (x : G)
      (hx : ∃ l : ℤ, l ≠ 0 ∧ M ≤ gp x (b ^ l) 1) :
      ∃ l : ℤ, l ≠ 0 ∧ M ≤ gp (a ^ k * x) (a ^ l) 1 := by
    obtain ⟨l, _, hl⟩ := hx
    have four := hG.2 (a ^ (-k)) (b ^ l) x 1
    have bound : gp (a ^ (-k)) x 1 ≤ β + δ := by
      rcases min_le_iff.mp (show min (gp (a ^ (-k)) x 1) (gp x (b ^ l) 1) ≤ β + δ by
        linarith [small (-k) l]) with h | h
      · exact h
      · linarith
    refine ⟨k, hk, ?_⟩
    have far := la (-k) (neg_ne_zero.mpr hk)
    have e1 : dist (a ^ k * x) 1 = dist x (a ^ (-k)) := by
      rw [← W.inv (a ^ k) x, ← zpow_add, add_neg_cancel, zpow_zero]
    have e2 : dist (a ^ k * x) (a ^ k) = dist x 1 := by simpa using W.inv (a ^ k) x 1
    have e3 : dist (a ^ k) 1 = dist 1 (a ^ (-k)) := by
      rw [zpow_neg, dist_one_inv W, dist_comm]
    unfold gp at bound ⊢
    rw [e1, e2, e3]
    linarith [dist_comm (a ^ (-k)) x, dist_comm (a ^ (-k)) 1]
  have self (a : G) (la : ∀ k : ℤ, k ≠ 0 → M + β + δ ≤ dist 1 (a ^ k)) :
      ∃ l : ℤ, l ≠ 0 ∧ M ≤ gp a (a ^ l) 1 := by
    refine ⟨1, one_ne_zero, ?_⟩
    have := la 1 one_ne_zero
    rw [zpow_one] at this ⊢
    unfold gp
    linarith [dist_self a, dist_comm a 1]
  refine pingpong (Ω := G) (g ^ m) (h ^ n) {x | ∃ k : ℤ, k ≠ 0 ∧ M ≤ gp x ((g ^ m) ^ k) 1}
    {x | ∃ k : ℤ, k ≠ 0 ∧ M ≤ gp x ((h ^ n) ^ k) 1} ⟨_, self _ la⟩ ⟨_, self _ lb⟩ ?_
    (throw la small) (throw lb fun k l => by rw [gp_comm]; exact small l k)
  rw [Set.disjoint_left]
  rintro x ⟨k, _, hk⟩ ⟨l, _, hl⟩
  have := hG.2 ((g ^ m) ^ k) ((h ^ n) ^ l) x 1
  rw [gp_comm _ x] at this
  linarith [le_min hk hl, small k l]
end

/-- `grp.hyperbolic.free-subgroups.proof` -/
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
  refine ⟨fun g h hg hh ind => free W hG' hg hh ind, ?_⟩
  -- Step 3
  rcases finite_or_infinite G with fin | inf
  · exact Or.inl fin
  right
  obtain ⟨g, hg⟩ := cone inf
  by_cases all : Centralisers.E g = ⊤
  · left
    refine ⟨Subgroup.zpowers g, ?_, ?_⟩
    · have := (Centralisers.finite_index W hG' hg).index_ne_zero
      rw [all] at this
      exact ⟨by rwa [← Subgroup.relIndex_top_right]⟩
    · exact ⟨MonoidHom.ofInjective (f := zpowersHom G g)
        fun a b e => injective_zpow_iff_not_isOfFinOrder.mpr hg e⟩
  · right
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Centralisers.E g := by
      by_contra! h
      exact all (Subgroup.eq_top_iff' _ |>.mpr h)
    have inj := injective_zpow_iff_not_isOfFinOrder.mpr hg
    have hh : ¬IsOfFinOrder (x * g * x⁻¹) := by
      rw [← injective_zpow_iff_not_isOfFinOrder]
      intro a b e
      simp only [conj_zpow] at e
      exact inj (mul_left_cancel (mul_right_cancel e))
    obtain ⟨N, hN⟩ := free W hG' hg hh fun j i e => by
      rw [conj_zpow] at e
      by_cases hi : i = 0
      · rw [hi, zpow_zero, mul_one, mul_inv_cancel] at e
        exact ⟨inj (by simpa using e), hi⟩
      · by_cases hj : j = 0
        · rw [hj, zpow_zero, eq_comm, mul_inv_eq_one, mul_eq_left] at e
          exact ⟨hj, inj (by simpa using e)⟩
        · exact absurd ⟨i, j, hi, hj, e.symm⟩ hx
    exact ⟨_, ⟨MonoidHom.ofInjective (hN N le_rfl N le_rfl)⟩⟩

end Arche.Lessons.HyperbolicGroups.FreeSubgroups
