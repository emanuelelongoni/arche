import Arche.Lessons.LieRings.MaximalClass
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-!
# The sharp bound for the class of a group of order `p ^ n`

Two counts of indices: up the upper central series, whose last step has order at least `p²`, and
down the lower central series, whose first step has order at least `p²`.
-/

namespace Arche.Lessons.Nilpotent.SharpClassBound

open Subgroup

variable {G : Type*} [Group G] {p n : ℕ} [hp : Fact p.Prime]

omit [Group G] in
theorem finite_of_card (hG : Nat.card G = p ^ n) : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero n hp.out.ne_zero)

/-- A proper inclusion of subgroups of a finite `p`-group has index at least `p`. -/
theorem le_relIndex [Finite G] (hG : IsPGroup p G) {H K : Subgroup G} (h : H < K) :
    p ≤ H.relIndex K := by
  obtain ⟨k, hk⟩ := (hG.to_subgroup K).index (H.subgroupOf K)
  change H.relIndex K = p ^ k at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, relIndex_eq_one] at hk
    exact absurd hk h.not_ge
  rw [hk]
  exact Nat.le_self_pow hk0 p

/-! ### Up the upper central series -/

/-- Below the class the upper series increases strictly: the centre of a non-trivial finite
`p`-group is not trivial. -/
theorem upper_strict [Finite G] (hG : IsPGroup p G) (i : ℕ) (hi : upperCentralSeries G i ≠ ⊤) :
    upperCentralSeries G i < upperCentralSeries G (i + 1) := by
  refine lt_of_le_of_ne (upperCentralSeries_mono G i.le_succ) fun heq => ?_
  have : Nontrivial (G ⧸ upperCentralSeries G i) := QuotientGroup.nontrivial_iff.2 hi
  have hc := (hG.to_quotient (upperCentralSeries G i)).center_nontrivial
  obtain ⟨⟨z, hz⟩, hne⟩ := exists_ne (1 : center (G ⧸ upperCentralSeries G i))
  induction z using QuotientGroup.induction_on with | H x =>
  have hx : x ∈ upperCentralSeries G (i + 1) := by
    change x ∈ upperCentralSeriesStep (upperCentralSeries G i)
    rw [upperCentralSeriesStep_eq_comap_center]
    exact hz
  rw [← heq] at hx
  exact hne (Subtype.ext ((QuotientGroup.eq_one_iff x).2 hx))

/-- Hence `p ^ i ≤ |Z_i|` for `i` up to the class. -/
theorem pow_le_card_upper [Finite G] (hG : IsPGroup p G) [Group.IsNilpotent G] (i : ℕ)
    (hi : i ≤ Group.nilpotencyClass G) : p ^ i ≤ Nat.card (upperCentralSeries G i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hne : upperCentralSeries G i ≠ ⊤ := fun h => by
      have := upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h
      omega
    have hlt := upper_strict hG i hne
    rw [← relIndex_bot_left, ← relIndex_mul_relIndex _ _ _ bot_le hlt.le, relIndex_bot_left, pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (le_relIndex hG hlt)

/-- The top factor of the upper series is the quotient of the non-abelian group `G/Z_k` by its
centre, `k + 2` being the class; so it is not cyclic and has order at least `p²`. -/
theorem sq_le_index_upper [Finite G] (hG : IsPGroup p G) [Group.IsNilpotent G] (k : ℕ)
    (hk : Group.nilpotencyClass G = k + 2) : p ^ 2 ≤ (upperCentralSeries G (k + 1)).index := by
  let H := G ⧸ upperCentralSeries G k
  have hZ : upperCentralSeries G (k + 1) =
      (center H).comap (QuotientGroup.mk' (upperCentralSeries G k)) :=
    upperCentralSeriesStep_eq_comap_center (upperCentralSeries G k)
  -- `|H/Z(H)| = [G : Z_{k+1}]`
  have hindex : (upperCentralSeries G (k + 1)).index = Nat.card (H ⧸ center H) := by
    rw [hZ, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]; rfl
  -- `H` is not abelian
  have hH : ¬ ∀ a b : H, a * b = b * a := fun hab => by
    have htop : center H = ⊤ := eq_top_iff.2 fun a _ => mem_center_iff.2 fun b => hab b a
    rw [htop, comap_top] at hZ
    have := upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 hZ
    omega
  -- so `H/Z(H)` is not cyclic
  have hcyc : ¬ IsCyclic (H ⧸ center H) := fun hc =>
    hH (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (center H))
      (QuotientGroup.ker_mk' _).le).mul_comm
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 ((hG.to_quotient (upperCentralSeries G k)).to_quotient
    (center H))
  rw [hindex, hm]
  refine Nat.pow_le_pow_right hp.out.pos ?_
  by_contra hlt
  refine hcyc (isCyclic_of_card_dvd_prime (p := p) ?_)
  rw [hm]
  exact (pow_dvd_pow p (by omega : m ≤ 1)).trans (by rw [pow_one])

/-- Certifies `grp.nilpotent.class-bound-for-p-groups.proof-top-factor-is-not-cyclic`, with the
remarks on `n = 1` and `n = 0`. -/
theorem top_factor_is_not_cyclic (hG : Nat.card G = p ^ n) :
    Group.IsNilpotent G ∧
    (2 ≤ n → p ^ 2 ≤ (upperCentralSeries G (Group.nilpotencyClass G - 1)).index ∧
      Group.nilpotencyClass G ≤ n - 1) ∧
    (n = 1 → IsCyclic G ∧ Group.nilpotencyClass G = 1) ∧
    (n = 0 → Group.nilpotencyClass G = 0) := by
  have := finite_of_card hG
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have hnil : Group.IsNilpotent G := hP.isNilpotent
  -- a non-trivial group has class at least one
  have pos (hn : n ≠ 0) : 1 ≤ Group.nilpotencyClass G := by
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    have := Group.nilpotencyClass_zero_iff_subsingleton.1 h
    rw [Nat.card_unique] at hG
    exact absurd hG.symm (Nat.one_lt_pow hn hp.out.one_lt).ne'
  refine ⟨hnil, fun hn => ?_, ?_, ?_⟩
  · have hc := pos (by omega)
    have hsq : p ^ 2 ≤ (upperCentralSeries G (Group.nilpotencyClass G - 1)).index := by
      rcases Nat.lt_or_ge (Group.nilpotencyClass G) 2 with h1 | h2
      · obtain h : Group.nilpotencyClass G - 1 = 0 := by omega
        rw [h, upperCentralSeries_zero, index_bot, hG]
        exact Nat.pow_le_pow_right hp.out.pos hn
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
        rw [hk]
        exact sq_le_index_upper hP k hk
    refine ⟨hsq, ?_⟩
    have hle := Nat.mul_le_mul
      (pow_le_card_upper hP (Group.nilpotencyClass G - 1) (Nat.sub_le _ _)) hsq
    rw [card_mul_index, hG, ← pow_add] at hle
    have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle
    omega
  · rintro rfl
    rw [pow_one] at hG
    have hcyc : IsCyclic G := isCyclic_of_prime_card hG
    refine ⟨hcyc, le_antisymm ?_ (pos one_ne_zero)⟩
    exact lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1
      (lowerCentralSeries_one_eq_bot_iff.2 IsCyclic.isMulCommutative)
  · rintro rfl
    rw [pow_zero] at hG
    exact Group.nilpotencyClass_zero_iff_subsingleton.2 (Nat.card_eq_one_iff_unique.1 hG).1

/-! ### Down the lower central series -/

/-- If two consecutive terms agree, all later terms agree with them. -/
theorem lower_stalls (i : ℕ)
    (h : (⊤ : Subgroup G).lowerCentralSeries i = (⊤ : Subgroup G).lowerCentralSeries (i + 1))
    (j : ℕ) : (⊤ : Subgroup G).lowerCentralSeries (i + j) =
      (⊤ : Subgroup G).lowerCentralSeries i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, ← h]

/-- The lower series decreases strictly until it reaches `1`. -/
theorem lower_strict [Group.IsNilpotent G] (i : ℕ) (hi : i < Group.nilpotencyClass G) :
    (⊤ : Subgroup G).lowerCentralSeries (i + 1) < (⊤ : Subgroup G).lowerCentralSeries i := by
  refine lt_of_le_of_ne (lowerCentralSeries_antitone _ i.le_succ) fun heq => ?_
  have h := lower_stalls i heq.symm (Group.nilpotencyClass G - i)
  rw [Nat.add_sub_cancel' hi.le, lowerCentralSeries_nilpotencyClass] at h
  have := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h.symm
  omega

/-- Certifies `grp.nilpotent.class-bound-for-p-groups.proof-abelianisation-is-not-cyclic`. -/
theorem abelianisation_is_not_cyclic (hG : Nat.card G = p ^ n) (hn : 2 ≤ n) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n - 1 := by
  have := finite_of_card hG
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have hnil : Group.IsNilpotent G := hP.isNilpotent
  refine ⟨hnil, ?_⟩
  rcases Nat.lt_or_ge (Group.nilpotencyClass G) 2 with h1 | h2
  · omega
  -- the first step has index at least `p²`, each later step index at least `p`
  have first : p ^ 2 ≤ ((⊤ : Subgroup G).lowerCentralSeries 1).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (LieRings.MaximalClass.sq_dvd_index hP hnil h2)
  have count (i : ℕ) (hi : i + 1 ≤ Group.nilpotencyClass G) :
      p ^ (i + 2) ≤ ((⊤ : Subgroup G).lowerCentralSeries (i + 1)).index := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have hlt := lower_strict (G := G) (i + 1) (by omega)
      rw [← relIndex_mul_index hlt.le, show i + 1 + 2 = 1 + (i + 2) by omega, pow_add, pow_one]
      exact Nat.mul_le_mul (le_relIndex hP hlt) (ih (by omega))
  have last := count (Group.nilpotencyClass G - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), lowerCentralSeries_nilpotencyClass, index_bot, hG] at last
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 last
  omega

end Arche.Lessons.Nilpotent.SharpClassBound
