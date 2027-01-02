import Arche.Lessons.GroupSeries.Tools
import Arche.Lessons.Nilpotent.CentralSeriesFactors
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-!
# The chief factors of a nilpotent group are central

The first proof meets the centre with a minimal normal subgroup of `G/K`, the second commutes the
factor down the lower central series. Series descend here, as in `GroupSeries.Defs`, while a
`CentralSeries` ascends.
-/

namespace Arche.Lessons.Nilpotent.ChiefFactorsCentral

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
  CentralSeriesFactors ClosureOfNilpotency CommutatorSubgroupBasics

universe u

variable {G : Type u} [Group G]

theorem chief_eq_or {H K X : Subgroup G} (h : IsChiefFactor H K) (hX : X.Normal) (h1 : K ≤ X)
    (h2 : X ≤ H) : X = K ∨ X = H := by
  rcases h1.eq_or_lt with e | l
  · exact .inl e.symm
  · rcases h2.eq_or_lt with e | l'
    · exact .inr e
    · exact absurd ⟨l, l'⟩ (h.2.2.2 X hX)

/-! ### Chief series -/

/-- Consecutive terms of a chief series form a chief factor: a normal subgroup strictly between them
could be inserted. -/
theorem chiefFactor_of_isChief {S : Series G} (hS : S.IsChief) {i : ℕ} (hi : i < S.length) :
    IsChiefFactor (tm S i) (tm S (i + 1)) := by
  obtain ⟨hN, hs, hmax⟩ := hS
  have hN' := isNormal_iff.1 hN
  refine ⟨hN' i, hN' (i + 1), tm_lt_of_strict hs (Nat.lt_succ_self i) hi, fun X hX ⟨h1, h2⟩ => ?_⟩
  let f : ℕ → Subgroup G := fun k => if k ≤ i then tm S k else if k = i + 1 then X else tm S (k - 1)
  have flow {k : ℕ} (h : k ≤ i) : f k = tm S k := ite_eq_left h
  have fmid : f (i + 1) = X := by simp [f]
  have fhigh {k : ℕ} (h : i + 1 ≤ k) : f (k + 1) = tm S k := by
    simp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
  have step (k : ℕ) : f (k + 1) ≤ f k := by
    rcases lt_trichotomy k i with h | rfl | h
    · rw [flow h, flow h.le]; exact tm_antitone S k.le_succ
    · rw [fmid, flow le_rfl]; exact h2.le
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with e | h'
      · subst e; rw [Nat.succ_eq_add_one, fmid, fhigh le_rfl]; exact h1.le
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h'
        rw [fhigh (by omega), show i.succ + k + 1 = (i + 1 + k) + 1 by omega, fhigh (by omega)]
        exact tm_antitone S (by omega)
  let T : Series G := mkSeries (S.length + 1) f ((flow (Nat.zero_le i)).trans (tm_zero S))
    ((fhigh hi).trans (tm_length S)) fun k _ => step k
  have hT {k : ℕ} (h : k ≤ S.length + 1) : tm T k = f k := tm_mkSeries h
  refine hmax T (isNormal_iff.2 fun k => ?_) ⟨refines_iff.2 ?_, ⟨⟨i + 1, by
    change i + 1 < S.length + 1 + 1; omega⟩, fun k => ?_⟩⟩
  · rcases le_or_gt k (S.length + 1) with h | h
    · rw [hT h]
      simp only [f]
      split_ifs
      · exact hN' k
      · exact hX
      · exact hN' _
    · rw [tm_of_le T h.le]; infer_instance
  · refine ⟨fun k => if k ≤ i then k else k + 1, by simp, ?_, fun k _ => ?_, fun k hk => ?_⟩
    · change (if S.length ≤ i then S.length else S.length + 1) = S.length + 1
      rw [ite_eq_right (by omega)]
    · dsimp only; split_ifs <;> omega
    · dsimp only
      split_ifs with h
      · rw [hT (by omega), flow h]
      · rw [hT (by omega), fhigh (by omega)]
  · rw [← tm_val, ← tm_val, hT (show i + 1 ≤ S.length + 1 by omega), fmid]
    rcases le_or_gt (k : ℕ) i with h | h
    · exact (h2.trans_le (tm_antitone S h)).ne
    · exact ((tm_antitone S (Nat.succ_le_of_lt h)).trans_lt h1).ne'

/-- A finite group has a chief series: a normal series without repetition of greatest length. -/
theorem exists_isChief (G : Type u) [Group G] [Finite G] : ∃ S : Series G, S.IsChief := by
  classical
  have bound (S : Series G) (hS : S.Strict) : S.length ≤ Nat.card (Subgroup G) := by
    have inj : Function.Injective S.term := by
      intro a b e
      rcases lt_trichotomy a b with h | h | h
      · have := tm_lt_of_strict hS h (Nat.le_of_lt_succ b.2)
        rw [tm_val, tm_val, e] at this; exact absurd this (lt_irrefl _)
      · exact h
      · have := tm_lt_of_strict hS h (Nat.le_of_lt_succ a.2)
        rw [tm_val, tm_val, e] at this; exact absurd this (lt_irrefl _)
    have := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  let P : ℕ → Prop := fun n => ∃ S : Series G, S.IsNormal ∧ S.Strict ∧ S.length = n
  have hP : P (reduced (oneStep G)).length :=
    ⟨_, reduced_isNormal oneStep_isNormal, reduced_strict _, rfl⟩
  have hle : (reduced (oneStep G)).length ≤ Nat.card (Subgroup G) := bound _ (reduced_strict _)
  obtain ⟨S, hN, hs, hl⟩ := Nat.findGreatest_spec (P := P) hle hP
  refine ⟨S, hN, hs, fun T hT ⟨hr, k, hk⟩ => ?_⟩
  -- a proper refinement, without its repeated terms, is longer
  obtain ⟨j, hj, -, -, hjS⟩ := reduced_refines hs hr
  have h1 : (reduced T).length ≤ S.length := by
    rw [hl]
    exact Nat.le_findGreatest (bound _ (reduced_strict T))
      ⟨_, reduced_isNormal hT, reduced_strict T, rfl⟩
  have h2 : S.length + 1 ≤ (reduced T).length + 1 := by
    simpa using Fintype.card_le_of_injective j hj.injective
  have onto : Function.Surjective j :=
    ((Fintype.bijective_iff_injective_and_card j).2 ⟨hj.injective, by simp; omega⟩).2
  obtain ⟨i, hi⟩ := onto ⟨jumps T k, Nat.lt_succ_of_le (jumps_le T k)⟩
  refine hk i ?_
  rw [hjS i, hi, ← tm_val, ← tm_val]
  exact (tm_reduced_jumps T k).symm

/-- A chief series with central factors, read upwards, is a central series. -/
theorem centralSeries_of_central_factors {S : Series G} (hS : S.IsNormal)
    (h : ∀ i : Fin S.length, CentralFactor (S.term i.castSucc) (S.term i.succ)) :
    CentralSeries G S.length (fun i => tm S (S.length - i)) where
  bottom := tm_length S
  top := by rw [Nat.sub_self, tm_zero]
  mono i _ := tm_antitone S (by omega)
  central i hi := by
    have := h ⟨S.length - (i + 1), by omega⟩
    rw [term_castSucc, term_succ] at this
    dsimp only at this
    have := (centralFactor_iff (isNormal_iff.1 hS _) (tm_antitone S (Nat.le_succ _))).1 this
    rwa [Nat.succ_eq_add_one, show S.length - (i + 1) + 1 = S.length - i by omega] at this

/-! ### First proof -/

/-- (1) implies (2): in `G/K` the subgroup `H/K` meets the centre, and lies in it by minimality. -/
theorem central_of_nilpotent [Group.IsNilpotent G] {H K : Subgroup G} (h : IsChiefFactor H K) :
    CentralFactor H K := by
  have hH : H.Normal := h.1
  have hK : K.Normal := h.2.1
  let π := QuotientGroup.mk' K
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hKH : π.ker ≤ H := (QuotientGroup.ker_mk' K).le.trans h.2.2.1.le
  have nH : (H.map π).Normal := hH.map π hsurj
  have ne : H.map π ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h.2.2.1.not_ge
  have meets := Group.IsNilpotent.inf_center_ne_bot_of_normal ne
  let X := (H.map π ⊓ center (G ⧸ K)).comap π
  have back : X.map π = H.map π ⊓ center (G ⧸ K) := map_comap_eq_self_of_surjective hsurj _
  rcases chief_eq_or h (X := X) (Normal.comap inferInstance π)
    ((QuotientGroup.ker_mk' K).ge.trans (ker_le_comap π _))
    ((comap_mono inf_le_left).trans (comap_map_eq_self hKH).le) with e | e
  · refine absurd ?_ meets
    rw [← back, e, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  · refine ⟨hK, ?_⟩
    change H.map π ≤ _
    rw [← e, back]
    exact inf_le_right

/-- A central chief factor of a finite group is generated by any of its elements of prime order. -/
theorem exists_prime_order [Finite G] {H K : Subgroup G} (h : IsChiefFactor H K)
    (hc : CentralFactor H K) : ∃ _ : K.Normal, ∃ z : G ⧸ K, (orderOf z).Prime ∧
      K.relIndex H = orderOf z := by
  obtain ⟨hK, hc⟩ := hc
  refine ⟨hK, ?_⟩
  let π := QuotientGroup.mk' K
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hKH : π.ker ≤ H := (QuotientGroup.ker_mk' K).le.trans h.2.2.1.le
  obtain ⟨x, hxH, hxK⟩ := exists_mem_notMem_of_lt h.2.2.1
  have hx1 : π x ≠ 1 := fun e => hxK ((QuotientGroup.eq_one_iff x).1 e)
  -- a power `z` of prime order
  have hm : orderOf (π x) ≠ 1 := fun e => hx1 (orderOf_eq_one_iff.1 e)
  have hq := Nat.minFac_prime hm
  have hz : orderOf (π x ^ (orderOf (π x) / (orderOf (π x)).minFac)) = (orderOf (π x)).minFac :=
    orderOf_pow_orderOf_div (orderOf_pos _).ne' (Nat.minFac_dvd _)
  set z := π x ^ (orderOf (π x) / (orderOf (π x)).minFac) with hzdef
  refine ⟨z, hz ▸ hq, ?_⟩
  have hzH : zpowers z ≤ H.map π := by
    rw [zpowers_le]; exact pow_mem (mem_map_of_mem π hxH) _
  -- the subgroup it generates is central, hence normal
  have nz : (zpowers z).Normal := ⟨fun n hn g => by
    rwa [mem_center_iff.1 (hc (hzH hn)) g, mul_inv_cancel_right]⟩
  let X := (zpowers z).comap π
  have back : X.map π = zpowers z := map_comap_eq_self_of_surjective hsurj _
  have hX : X = H := by
    refine (chief_eq_or h (X := X) (Normal.comap nz π)
      ((QuotientGroup.ker_mk' K).ge.trans (ker_le_comap π _))
      ((comap_mono hzH).trans (comap_map_eq_self hKH).le)).resolve_left fun e => ?_
    have : zpowers z = ⊥ := by
      rw [← back, e, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [zpowers_eq_bot] at this
    rw [this, orderOf_one] at hz
    exact hq.one_lt.ne hz
  have := relIndex_ker H π
  rw [QuotientGroup.ker_mk'] at this
  rw [this, ← hX, back, Nat.card_zpowers]

/-- Certifies `grp.nilpotent.chief-factors-central.proof-minimal-normal-meets-centre`. -/
theorem minimal_normal_meets_centre (G : Type u) [Group G] [Finite G] :
    -- the two descriptions of a central chief factor
    (∀ H K : Subgroup G, IsChiefFactor H K →
      (CentralFactor H K ↔ ⁅H, (⊤ : Subgroup G)⁆ ≤ K)) ∧
    -- 1, 2 and 3 are equivalent
    (Group.IsNilpotent G ↔ ∀ H K : Subgroup G, IsChiefFactor H K → CentralFactor H K) ∧
    (Group.IsNilpotent G ↔ ∃ S : Series G, S.IsChief ∧
      ∀ i : Fin S.length, CentralFactor (S.term i.castSucc) (S.term i.succ)) ∧
    -- the order of a chief factor
    (Group.IsNilpotent G → ∀ H K : Subgroup G, IsChiefFactor H K → (K.relIndex H).Prime) ∧
    ∀ p : ℕ, p.Prime → IsPGroup p G → ∀ H K : Subgroup G, IsChiefFactor H K →
      CentralFactor H K ∧ K.relIndex H = p := by
  have two_three (h : ∀ H K : Subgroup G, IsChiefFactor H K → CentralFactor H K) :
      ∃ S : Series G, S.IsChief ∧
        ∀ i : Fin S.length, CentralFactor (S.term i.castSucc) (S.term i.succ) := by
    obtain ⟨S, hS⟩ := exists_isChief G
    refine ⟨S, hS, fun i => ?_⟩
    rw [term_castSucc, term_succ]
    exact h _ _ (chiefFactor_of_isChief hS i.2)
  have three_one : (∃ S : Series G, S.IsChief ∧
      ∀ i : Fin S.length, CentralFactor (S.term i.castSucc) (S.term i.succ)) →
      Group.IsNilpotent G :=
    fun ⟨_, hS, h⟩ => (centralSeries_of_central_factors hS.1 h).bound.1
  refine ⟨fun H K h => centralFactor_iff h.2.1 h.2.2.1.le,
    ⟨fun _ H K h => central_of_nilpotent h, fun h => three_one (two_three h)⟩,
    ⟨fun _ => two_three fun H K h => central_of_nilpotent h, three_one⟩, fun _ H K h => ?_,
    fun p hp hG H K h => ?_⟩
  · obtain ⟨_, z, hz, e⟩ := exists_prime_order h (central_of_nilpotent h)
    exact e ▸ hz
  · have : Fact p.Prime := ⟨hp⟩
    have := hG.isNilpotent
    have hc := central_of_nilpotent h
    refine ⟨hc, ?_⟩
    obtain ⟨_, z, hz, e⟩ := exists_prime_order h hc
    obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 (hG.to_quotient K) z
    rw [e]
    exact (Nat.prime_dvd_prime_iff_eq hz hp).1 (hz.dvd_of_dvd_pow hn.dvd)

/-! ### Second proof -/

/-- `[XK, G] ≤ [X, G] K` for normal `X` and `K`, by `[xk, g] = [x, g]^k [k, g]`. -/
theorem commutator_sup_le {X K : Subgroup G} (hX : X.Normal) (hK : K.Normal) :
    ⁅X ⊔ K, (⊤ : Subgroup G)⁆ ≤ ⁅X, (⊤ : Subgroup G)⁆ ⊔ K := by
  have : (⁅X, (⊤ : Subgroup G)⁆).Normal := commutator_normal X ⊤
  refine commutator_le_iff.2 fun a ha g _ => ?_
  obtain ⟨x, hx, k, hk, rfl⟩ := mem_sup_of_normal_right.1 ha
  rw [comm_mul_left]
  refine mul_mem (mem_sup_left ?_) (mem_sup_right ?_)
  · simpa [cj] using this.conj_mem _ (comm_mem hx (mem_top g)) k⁻¹
  · exact commutator_le_left K ⊤ (comm_mem hk (mem_top g))

/-- Certifies `grp.nilpotent.chief-factors-central.proof-commute-the-factor-down`. The group need not
be finite. -/
theorem commute_the_factor_down (G : Type u) [Group G] [Group.IsNilpotent G] (H K : Subgroup G)
    (h : IsChiefFactor H K) : CentralFactor H K ∧ ⁅H, (⊤ : Subgroup G)⁆ ≤ K := by
  have hH : H.Normal := h.1
  have hK : K.Normal := h.2.1
  suffices hc : ⁅H, (⊤ : Subgroup G)⁆ ≤ K from ⟨(centralFactor_iff hK h.2.2.1.le).2 hc, hc⟩
  have hM : (⁅H, (⊤ : Subgroup G)⁆ ⊔ K).Normal := inferInstance
  rcases chief_eq_or h hM le_sup_right (sup_le (commutator_le_left H ⊤) h.2.2.1.le) with e | e
  · exact le_sup_left.trans e.le
  · -- `C j = [H, G, …, G]` with `j` copies of `G`
    exfalso
    let C : ℕ → Subgroup G := fun j => Nat.rec H (fun _ X => ⁅X, (⊤ : Subgroup G)⁆) j
    have nC (j : ℕ) : (C j).Normal := by
      induction j with
      | zero => exact hH
      | succ j ih => exact @commutator_normal G _ (C j) ⊤ ih inferInstance
    have down (j : ℕ) : H ≤ C j ⊔ K := by
      induction j with
      | zero => exact le_sup_left
      | succ j ih =>
        calc H = ⁅H, (⊤ : Subgroup G)⁆ ⊔ K := e.symm
          _ ≤ ⁅C j ⊔ K, (⊤ : Subgroup G)⁆ ⊔ K := sup_le_sup_right (mono ih le_rfl) K
          _ ≤ C (j + 1) ⊔ K := sup_le (commutator_sup_le (nC j) hK) le_sup_right
    have low (j : ℕ) : C j ≤ (⊤ : Subgroup G).lowerCentralSeries j := by
      induction j with
      | zero => exact le_top
      | succ j ih => exact mono ih le_rfl
    have last : C (Group.nilpotencyClass G) = ⊥ :=
      le_bot_iff.1 ((low _).trans lowerCentralSeries_nilpotencyClass.le)
    have := down (Group.nilpotencyClass G)
    rw [last, bot_sup_eq] at this
    exact h.2.2.1.not_ge this

end Arche.Lessons.Nilpotent.ChiefFactorsCentral
