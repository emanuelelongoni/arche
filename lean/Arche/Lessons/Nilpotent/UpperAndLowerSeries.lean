import Arche.Lessons.Nilpotent.ClosureOfNilpotency
import Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms
import Mathlib.Tactic

/-!
# Every central series lies between the upper and the lower one

`Z_i` is `upperCentralSeries G i`, and `gamma G i` is the lower series numbered from `γ_1 = G`.
`CentralSeries G n S` says `1 = S 0 ≤ ⋯ ≤ S n = G` and `[S (i+1), G] ≤ S i` for `i < n`.
-/

namespace Arche.Lessons.Nilpotent.UpperAndLowerSeries

open Subgroup ClosureOfNilpotency CommutatorsOfSeriesTerms CommutatorSubgroupBasics

section Squeeze

variable {G : Type*} [Group G]

/-- Part 1, upwards. -/
theorem le_upper {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S) :
    ∀ i ≤ n, S i ≤ upperCentralSeries G i := by
  intro i hi
  induction i with
  | zero => rw [h.bottom]; exact bot_le
  | succ i ih =>
    intro x hx
    rw [mem_upperCentralSeries_succ_iff]
    exact fun g => ih (by omega) (h.central i hi (commutator_mem_commutator hx (mem_top g)))

/-- Part 1, downwards. -/
theorem lower_le {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S) :
    ∀ i ≤ n, gamma G (i + 1) ≤ S (n - i) := by
  intro i hi
  induction i with
  | zero => rw [Nat.sub_zero, h.top]; exact le_top
  | succ i ih =>
    rw [gamma_succ (by omega)]
    refine (mono (ih (by omega)) le_rfl).trans ?_
    have := h.central (n - (i + 1)) (by omega)
    rwa [show n - (i + 1) + 1 = n - i by omega] at this

/-- The upper series is a central series once it reaches `G`. -/
theorem upper_centralSeries {c : ℕ} (h : upperCentralSeries G c = ⊤) :
    CentralSeries G c (upperCentralSeries G) where
  bottom := rfl
  top := h
  mono i _ := upperCentralSeries_mono G i.le_succ
  central i _ := commutator_upperCentralSeries_top_le G i

/-- The lower series, read upwards, is a central series once it reaches `1`. -/
theorem lower_centralSeries {c : ℕ} (h : gamma G (c + 1) = ⊥) :
    CentralSeries G c (fun i => gamma G (c + 1 - i)) where
  bottom := h
  top := by rw [show c + 1 - c = 1 by omega, gamma_one]
  mono i hi := by
    rw [show c + 1 - i = c + 1 - (i + 1) + 1 by omega, gamma_succ (by omega)]
    exact commutator_le_left _ _
  central i hi := by
    rw [← gamma_succ (by omega), show c + 1 - (i + 1) + 1 = c + 1 - i by omega]

/-- Part 2, by feeding each of the two series to the other half of part 1. -/
theorem termination {c : ℕ} : upperCentralSeries G c = ⊤ ↔ gamma G (c + 1) = ⊥ := by
  constructor
  · intro h
    have := lower_le (upper_centralSeries h) c le_rfl
    rwa [Nat.sub_self, upperCentralSeries_zero, le_bot_iff] at this
  · intro h
    have H := lower_centralSeries h
    have := le_upper H c le_rfl
    rwa [H.top, top_le_iff] at this

/-- Certifies `grp.nilpotent.central-series.proof-squeeze-any-central-series`. -/
theorem squeeze_any_central_series (G : Type*) [Group G] :
    -- 1
    (∀ (n : ℕ) (S : ℕ → Subgroup G), CentralSeries G n S →
      (∀ i ≤ n, S i ≤ upperCentralSeries G i) ∧ ∀ i ≤ n, gamma G (i + 1) ≤ S (n - i)) ∧
    -- 2
    (∀ c, upperCentralSeries G c = ⊤ ↔ gamma G (c + 1) = ⊥) ∧
    -- 3
    ((∃ n S, CentralSeries G n S) ↔ ∃ c, upperCentralSeries G c = ⊤) ∧
    ((∃ c, upperCentralSeries G c = ⊤) ↔ ∃ c, gamma G (c + 1) = ⊥) ∧
    ((∃ n S, CentralSeries G n S) → ∃ c,
      IsLeast {c | upperCentralSeries G c = ⊤} c ∧
      IsLeast {c | gamma G (c + 1) = ⊥} c ∧
      IsLeast {n | ∃ S, CentralSeries G n S} c ∧
      CentralSeries G c (upperCentralSeries G) ∧
      CentralSeries G c (fun i => gamma G (c + 1 - i)) ∧
      ∀ S, CentralSeries G c S → ∀ i ≤ c,
        gamma G (c + 1 - i) ≤ S i ∧ S i ≤ upperCentralSeries G i) := by
  classical
  have reach {n : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G n S) :
      upperCentralSeries G n = ⊤ := by
    have := le_upper h n le_rfl
    rwa [h.top, top_le_iff] at this
  refine ⟨fun n S h => ⟨le_upper h, lower_le h⟩, fun c => termination,
    ⟨fun ⟨n, S, h⟩ => ⟨n, reach h⟩, fun ⟨c, h⟩ => ⟨c, _, upper_centralSeries h⟩⟩,
    exists_congr fun c => termination, ?_⟩
  rintro ⟨n, S, h⟩
  have ex : ∃ c, upperCentralSeries G c = ⊤ := ⟨n, reach h⟩
  have top := Nat.find_spec ex
  have least (m : ℕ) (hm : upperCentralSeries G m = ⊤) : Nat.find ex ≤ m := Nat.find_min' ex hm
  refine ⟨Nat.find ex, ⟨top, least⟩, ⟨termination.1 top, fun m hm => least m (termination.2 hm)⟩,
    ⟨⟨_, upper_centralSeries top⟩, fun m ⟨T, hT⟩ => least m (reach hT)⟩,
    upper_centralSeries top, lower_centralSeries (termination.1 top), fun T hT i hi => ⟨?_, ?_⟩⟩
  · have := lower_le hT (Nat.find ex - i) (by omega)
    rwa [show Nat.find ex - i + 1 = Nat.find ex + 1 - i by omega,
      show Nat.find ex - (Nat.find ex - i) = i by omega] at this
  · exact le_upper hT i hi

end Squeeze

/-! ### Pairing the terms of equal index -/

universe u

/-- The quotient map carries `γ_i(G)` onto `γ_i(G/N)`. -/
theorem map_gamma {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (i : ℕ) :
    (gamma G i).map (QuotientGroup.mk' N) = gamma (G ⧸ N) i :=
  lower_of_surjective _ (QuotientGroup.mk'_surjective N) _

/-- `Z_{i+1}(G)` is the preimage of `Z_i(G/Z(G))`. -/
theorem mem_upper_succ {G : Type*} [Group G] {i : ℕ} {x : G} :
    x ∈ upperCentralSeries G (i + 1) ↔
      (x : G ⧸ center G) ∈ upperCentralSeries (G ⧸ center G) i := by
  rw [← Nat.succ_eq_add_one, ← comap_upperCentralSeries_quotient_center]; rfl

/-- grp.nilpotent.lower-centralises-upper, first statement: `γ_i` and `Z_i` commute, for every group
and every `i ≥ 1`, by induction on `i` through the quotient by the centre. -/
theorem lower_centralises_upper (i : ℕ) (hi : 1 ≤ i) : ∀ (G : Type u) [Group G],
    ∀ a ∈ gamma G i, ∀ x ∈ upperCentralSeries G i, Commute a x := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro G _ a _ x hx
    rw [upperCentralSeries_one] at hx
    exact mem_center_iff.1 hx a
  | succ i hi ih =>
    intro G _ b hb x hx
    have key (a : G) (ha : a ∈ gamma G i) (g : G) : Commute (rcomm a g) x := by
      -- `w = [a, x]` is central
      have hw : rcomm a x ∈ center G := by
        have h1 : (a : G ⧸ center G) ∈ gamma (G ⧸ center G) i :=
          map_gamma (center G) i ▸ mem_map_of_mem (QuotientGroup.mk' (center G)) ha
        have h2 := (comm_eq_one_iff _ _).2 (ih (G ⧸ center G) _ h1 _ (mem_upper_succ.1 hx))
        rw [← QuotientGroup.eq_one_iff]
        exact (map_comm (QuotientGroup.mk' (center G)) a x).trans h2
      -- `d = [g, x]` lies in `Z_i`
      have hd : rcomm g x ∈ upperCentralSeries G i := by
        rw [← comm_inv]
        exact inv_mem (commutator_upperCentralSeries_top_le G i (comm_mem hx (mem_top g)))
      -- conjugate `[a, g]` by `x`
      have e : cj (rcomm a g) x = rcomm a g := by
        have hw' (y : G) : y * rcomm a x = rcomm a x * y := mem_center_iff.1 hw y
        have step : rcomm (a * rcomm a x) (g * rcomm g x) = rcomm a (g * rcomm g x) := by
          generalize rcomm a x = w at hw'
          generalize g * rcomm g x = k
          have h := hw' (a⁻¹ * k⁻¹ * a)
          calc rcomm (a * w) k = w⁻¹ * (a⁻¹ * k⁻¹ * a * w) * k := by simp [rcomm, mul_assoc]
            _ = rcomm a k := by rw [h]; simp [rcomm, mul_assoc]
        rw [cj_comm, cj_eq, cj_eq, step, comm_mul_right,
          (comm_eq_one_iff _ _).2 (ih G a ha _ hd), one_mul]
        have c : Commute (rcomm a g) (rcomm g x) := by
          refine ih G _ ?_ _ hd
          have : gamma G (i + 1) ≤ gamma G i := by
            rw [gamma_succ hi]; exact commutator_le_left _ _
          refine this ?_
          rw [gamma_succ hi]
          exact comm_mem ha (mem_top g)
        rw [cj_eq, (comm_eq_one_iff _ _).2 c, mul_one]
      rw [cj_eq, mul_eq_left] at e
      exact (comm_eq_one_iff _ _).1 e
    -- the elements commuting with `x` form a subgroup
    have : gamma G (i + 1) ≤ centralizer ({x} : Set G) := by
      rw [gamma_succ hi, commutator_le_iff]
      exact fun a ha g _ => mem_centralizer_singleton_iff.2 (key a ha g).eq
    exact mem_centralizer_singleton_iff.1 (this hb)

/-- Certifies `grp.nilpotent.central-series.proof-pair-the-two-series`. -/
theorem pair_the_two_series (c : ℕ) : ∀ (G : Type u) [Group G],
    upperCentralSeries G c = ⊤ ↔ gamma G (c + 1) = ⊥ := by
  intro G _
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact h.symm
    · rw [gamma_succ hc, eq_bot_iff_commute]
      exact fun a ha g _ => lower_centralises_upper c hc G a ha g (h ▸ mem_top g)
  · induction c generalizing G with
    | zero => exact fun h => h.symm
    | succ c ih =>
      intro h
      rw [gamma_succ (by omega), eq_bot_iff_commute] at h
      have hZ : gamma G (c + 1) ≤ center G := fun a ha =>
        mem_center_iff.2 fun g => (h a ha g (mem_top g)).eq.symm
      have hQ : gamma (G ⧸ center G) (c + 1) = ⊥ := by
        rw [← map_gamma, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
        exact hZ
      rw [← Nat.succ_eq_add_one, ← comap_upperCentralSeries_quotient_center,
        ih (G ⧸ center G) hQ, comap_top]

end Arche.Lessons.Nilpotent.UpperAndLowerSeries
