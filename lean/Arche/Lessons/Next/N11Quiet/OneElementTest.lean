import Arche.Lessons.Nilpotent.SchmidtMinimalNonNilpotent
import Mathlib.Tactic

/-!
# The nilpotency test with two elements (Zorn)

`[a, b] = a⁻¹ b⁻¹ a b`, as in the prose. It is written out, because Mathlib's `⁅a, b⁆` is
`a b a⁻¹ b⁻¹`.
-/

namespace Arche.Lessons.Next.N11Quiet.OneElementTest

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The commutator of the prose, `[a, b] = a⁻¹ b⁻¹ a b`. -/
def com (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- The sequence of the prose: `y₀ = y` and `yᵢ₊₁ = [yᵢ, x]`. -/
def seq (x y : G) : ℕ → G
  | 0 => y
  | i + 1 => com (seq x y i) x

/-- Step 1: `yᵢ` lies in `γᵢ₊₁(G)`; Mathlib counts the series from zero. -/
theorem seq_mem (x y : G) (i : ℕ) : seq x y i ∈ (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    have h := commutator_mem_commutator (inv_mem ih) (mem_top (x⁻¹ : G))
    simpa [seq, com, commutatorElement_def] using h

/-- Step 1: in a nilpotent group every such sequence reaches `e`. -/
theorem reaches [Group.IsNilpotent G] (x y : G) : ∃ i, seq x y i = 1 := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  exact ⟨n, by simpa [hn] using seq_mem x y n⟩

/-- The sequence of two elements of a subgroup is the same in the subgroup and in the group. -/
theorem coe_seq (H : Subgroup G) (x y : H) (i : ℕ) : ((seq x y i : H) : G) = seq (x : G) y i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [seq, com, ih]

/-- Step 3: if `c = [v, x]` commutes with `x`, then `x⁻ᵏ v xᵏ = v cᵏ`. -/
theorem conj_pow {v x : G} (hc : Commute (com v x) x) (k : ℕ) :
    (x ^ k)⁻¹ * v * x ^ k = v * com v x ^ k := by
  have one : x⁻¹ * v * x = v * com v x := by simp [com, mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    have two : x⁻¹ * com v x ^ k * x = com v x ^ k := by
      rw [mul_assoc, (hc.pow_left k).eq, inv_mul_cancel_left]
    calc (x ^ (k + 1))⁻¹ * v * x ^ (k + 1)
        = x⁻¹ * ((x ^ k)⁻¹ * v * x ^ k) * x := by rw [pow_succ]; group
      _ = (x⁻¹ * v * x) * (x⁻¹ * com v x ^ k * x) := by
          rw [ih]; group
      _ = v * com v x ^ (k + 1) := by rw [one, two, mul_assoc, ← pow_succ']

/-- Steps 2 and 3: the condition fails in a finite group that is not nilpotent and all of whose
proper subgroups are nilpotent. -/
theorem not_minimal [Finite G] (hnil : ¬ Group.IsNilpotent G)
    (proper : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H)
    (test : ∀ x y : G, ∃ i, seq x y i = 1) : False := by
  classical
  -- Step 2: Schmidt's theorem, `P = ⟨x⟩` and `Q`.
  obtain ⟨p, q, hp, hq, hpq, -, normalQ, cyclicP, product⟩ :=
    Nilpotent.SchmidtMinimalNonNilpotent.schmidt G hnil proper
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let P : Sylow p G := default
  let Q : Sylow q G := default
  have nQ : (Q : Subgroup G).Normal := normalQ Q
  obtain ⟨cyc, notNormal⟩ := cyclicP P
  obtain ⟨x, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (P : Subgroup G)).mp cyc
  have xP : x ∈ (P : Subgroup G) := hx ▸ mem_zpowers x
  -- `C ≠ Q`: otherwise `P` is normalised by `P` and by `Q`.
  have outside : ∃ y ∈ (Q : Subgroup G), ¬ Commute y x := by
    by_contra! all
    apply notNormal
    have byP : (P : Subgroup G) ≤ normalizer ((P : Subgroup G) : Set G) := le_normalizer
    have byQ : (Q : Subgroup G) ≤ normalizer ((P : Subgroup G) : Set G) := by
      refine le_trans (fun y hy => ?_) (centralizer_le_normalizer _)
      rw [mem_centralizer_iff]
      intro g hg
      rw [SetLike.mem_coe, ← hx, mem_zpowers_iff] at hg
      obtain ⟨n, rfl⟩ := hg
      exact ((all y hy).zpow_right n).symm.eq
    exact normalizer_eq_top_iff.mp (top_le_iff.mp ((product P Q).1 ▸ sup_le byP byQ))
  -- Step 3: `v` is the entry just before the first one in `C`.
  obtain ⟨y, yQ, hy⟩ := outside
  have inQ : ∀ i, seq x y i ∈ (Q : Subgroup G) := by
    intro i
    induction i with
    | zero => exact yQ
    | succ i ih =>
      have h := mul_mem (inv_mem ih) (nQ.conj_mem _ ih x⁻¹)
      simpa [seq, com, mul_assoc] using h
  have hits : ∃ i, Commute (seq x y i) x := by
    obtain ⟨i, hi⟩ := test x y
    exact ⟨i, hi ▸ Commute.one_left x⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hits = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hy (by simpa [h, seq] using Nat.find_spec hits)
  have vC : ¬ Commute (seq x y j) x := Nat.find_min hits (by omega)
  have cC : Commute (com (seq x y j) x) x := by
    have h := Nat.find_spec hits
    rwa [hj] at h
  have cQ : com (seq x y j) x ∈ (Q : Subgroup G) := inQ (j + 1)
  generalize seq x y j = v at vC cC cQ
  have cne : com v x ≠ 1 := by
    intro h
    apply vC
    have : v * x = x * v * com v x := by simp [com, mul_assoc]
    rwa [h, mul_one] at this
  -- `cᵏ = e` for `k = o(x)`, and the orders of `c` and `x` are coprime.
  have power : com v x ^ orderOf x = 1 := by
    have h := conj_pow cC (orderOf x)
    simpa [pow_orderOf_eq_one] using h
  obtain ⟨a, ha⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨x, xP⟩
  obtain ⟨b, hb⟩ := Q.isPGroup.exists_orderOf_eq_pow ⟨com v x, cQ⟩
  rw [← Subgroup.orderOf_coe] at ha hb
  have coprime : (orderOf (com v x)).Coprime (orderOf x) := by
    change orderOf x = _ at ha
    change orderOf (com v x) = _ at hb
    rw [ha, hb]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr hpq.symm)
  exact cne (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes coprime dvd_rfl (orderOf_dvd_of_pow_eq_one power)))

/-- Step 2: the group with as few elements as possible. -/
theorem nilpotent_of_test (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
    (∀ x y : G, ∃ i, seq x y i = 1) → Group.IsNilpotent G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn test
    by_contra hnil
    refine not_minimal hnil (fun H hH => ?_) test
    refine ih (Nat.card H) ?_ H rfl fun x y => ?_
    · exact hn ▸ lt_of_le_of_ne (card_le_card_group H) fun h => hH (card_eq_iff_eq_top H |>.mp h)
    · obtain ⟨i, hi⟩ := test x y
      exact ⟨i, Subtype.ext ((coe_seq H x y i).trans hi)⟩

/-- Certifies `grp.quiet.one-element-test` by `grp.quiet.one-element-test.proof`: a finite group is
nilpotent if and only if for all `x, y` the sequence `y₀ = y`, `yᵢ₊₁ = [yᵢ, x]` reaches `e`. -/
theorem nilpotent_iff_test (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ x y : G, ∃ i, seq x y i = 1 :=
  ⟨fun _ x y => reaches x y, nilpotent_of_test _ G rfl⟩

end Arche.Lessons.Next.N11Quiet.OneElementTest
