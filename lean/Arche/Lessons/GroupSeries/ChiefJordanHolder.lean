import Arche.Lessons.GroupSeries.ChiefSeriesExist
import Arche.Lessons.GroupSeries.OperatorJordanHolder

/-!
The Jordan–Hölder theorem for chief series, with three proofs: `G` as a group with operators acting on
itself by conjugation; the grid of two normal series, all of whose terms are normal in `G`; and, for
finite groups, induction on the order with two minimal normal subgroups.
-/

namespace Arche.Lessons.GroupSeries.ChiefJordanHolder

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.ChiefByFactors Arche.Lessons.GroupSeries.ChiefSeriesExist
open Arche.Lessons.GroupSeries.SchreierRefinement Arche.Lessons.GroupSeries.OperatorIsomorphisms

universe u

section Statements

variable {G : Type u} [Group G]

/-- grp.series.chief-series: `H / K ≅_G H' / K'`, for normal subgroups `H, K, H', K'` of `G`: an
isomorphism that commutes with conjugation by every element of `G`. -/
def GIso (H K H' K' : Subgroup G) : Prop :=
  ∃ (_ : H.Normal) (_ : K.Normal) (_ : H'.Normal) (_ : K'.Normal), ChiefIso H K H' K'

/-- grp.series.chief-series: two normal series are `G`-equivalent. -/
def GEquivalent (S T : Series G) : Prop :=
  ∃ σ : Fin S.length ≃ Fin T.length, ∀ i,
    GIso (S.term i.castSucc) (S.term i.succ) (T.term (σ i).castSucc) (T.term (σ i).succ)

end Statements

section Common

variable {G : Type u} [Group G]

/-- `G` acting on itself by conjugation. -/
abbrev conj (G : Type u) [Group G] : G → G →* G := fun g => (MulAut.conj g).toMonoidHom

/-- A `G`-isomorphism is an isomorphism for `G` as a group of operators. -/
theorem gIso_iff {H K H' K' : Subgroup G} (hK : K.Normal) (hK' : K'.Normal) :
    GIso H K H' K' ↔ OpFactorIso (conj G) (conj G) H K H' K' := by
  constructor
  · rintro ⟨a, b, c, d, φ, h⟩
    exact ⟨inferInstance, inferInstance, admissible_conj_iff.2 a, admissible_conj_iff.2 c, φ, h⟩
  · rintro ⟨_, _, a, c, φ, h⟩
    exact ⟨admissible_conj_iff.1 a, hK, admissible_conj_iff.1 c, hK', φ, h⟩

theorem gIso_refl {H K : Subgroup G} (hH : H.Normal) (hK : K.Normal) : GIso H K H K :=
  (gIso_iff hK hK).2 (opFactorIso_refl inferInstance (admissible_conj_iff.2 hH)
    (admissible_conj_iff.2 hK))

theorem gIso_symm {H K H' K' : Subgroup G} (h : GIso H K H' K') : GIso H' K' H K :=
  let ⟨_, b, _, d, _⟩ := h
  (gIso_iff d b).2 (opFactorIso_symm ((gIso_iff b d).1 h))

theorem gIso_trans {H K H' K' L M : Subgroup G} (h : GIso H K H' K') (h' : GIso H' K' L M) :
    GIso H K L M :=
  let ⟨_, b, _, d, _⟩ := h
  let ⟨_, _, _, f, _⟩ := h'
  (gIso_iff b f).2 (opFactorIso_trans ((gIso_iff b d).1 h) ((gIso_iff d f).1 h'))

/-- `G`-isomorphic factors are trivial together. -/
theorem gIso_le_iff {H K H' K' : Subgroup G} (h : GIso H K H' K') : H ≤ K ↔ H' ≤ K' :=
  let ⟨_, b, _, d, _⟩ := h
  factorIso_le_iff (factorIso_of_op ((gIso_iff b d).1 h))

theorem gEquivalent_iff {S T : Series G} : GEquivalent S T ↔
    ∃ σ : Fin S.length ≃ Fin T.length, ∀ i : Fin S.length,
      GIso (tm S i) (tm S (i + 1)) (tm T (σ i)) (tm T (σ i + 1)) := by
  simp only [GEquivalent, term_succ, term_castSucc]

theorem gEquivalent_of_param {ι : Type*} {S T : Series G} (e : ι ≃ Fin S.length)
    (e' : ι ≃ Fin T.length) (h : ∀ x : ι, GIso (tm S (e x)) (tm S (e x + 1)) (tm T (e' x))
      (tm T (e' x + 1))) : GEquivalent S T :=
  gEquivalent_iff.2 ⟨e.symm.trans e', fun i : Fin S.length => by
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using h (e.symm i)⟩

theorem gEquivalent_symm {S T : Series G} (h : GEquivalent S T) : GEquivalent T S :=
  let ⟨σ, h⟩ := h
  ⟨σ.symm, fun i => by simpa only [Equiv.apply_symm_apply] using gIso_symm (h (σ.symm i))⟩

theorem gEquivalent_trans {S T U : Series G} (h : GEquivalent S T) (h' : GEquivalent T U) :
    GEquivalent S U :=
  let ⟨σ, h⟩ := h; let ⟨τ, h'⟩ := h'; ⟨σ.trans τ, fun i => gIso_trans (h i) (h' (σ i))⟩

theorem length_eq {S T : Series G} (h : GEquivalent S T) : S.length = T.length :=
  let ⟨σ, _⟩ := h; by simpa using Fintype.card_congr σ

/-- Step 1 of Proof B: for normal subgroups `B`, `C` of `G` the isomorphism `cD ↦ cB` from `C / D`
to `A / B`, where `A = BC` and `D = B ∩ C`, commutes with conjugation by `G`. -/
theorem gIso_of_perspective {A B C D : Subgroup G} (hB : B.Normal) (hC : C.Normal)
    (hA : A = B ⊔ C) (hD : D = B ⊓ C) : GIso C D A B := by
  have hCA : C ≤ A := hA ▸ le_sup_right
  have nA : A.Normal := hA ▸ inferInstance
  have nD : D.Normal := hD ▸ inferInstance
  have hle : D.subgroupOf C ≤ (B.subgroupOf A).comap (Subgroup.inclusion hCA) := fun x hx => by
    have : (x : G) ∈ D := hx
    rw [hD] at this
    exact this.1
  let f : Factor C D →* Factor A B := QuotientGroup.map _ _ (Subgroup.inclusion hCA) hle
  have hf (c : C) : f (QuotientGroup.mk c) = QuotientGroup.mk (Subgroup.inclusion hCA c) := rfl
  have inj : Function.Injective f := (injective_iff_map_eq_one f).2 fun x hx => by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hf, QuotientGroup.eq_one_iff] at hx
    refine (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_subgroupOf.2 ?_)
    rw [hD]
    exact ⟨hx, c.2⟩
  have sur : Function.Surjective f := fun y => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective y
    have ha' := ha
    rw [hA] at ha'
    obtain ⟨c, hc, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (sup_comm B C ▸ ha')
    refine ⟨QuotientGroup.mk ⟨c, hc⟩, ?_⟩
    rw [hf]
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    change c⁻¹ * (c * b) ∈ B
    rwa [inv_mul_cancel_left]
  refine ⟨hC, nD, nA, hB, MulEquiv.ofBijective f ⟨inj, sur⟩, fun g c a h => ?_⟩
  have h' : (QuotientGroup.mk (Subgroup.inclusion hCA c) : Factor A B) = QuotientGroup.mk a := h
  change (QuotientGroup.mk (Subgroup.inclusion hCA ⟨g * c * g⁻¹, _⟩) : Factor A B) = _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h' ⊢
  change (c : G)⁻¹ * a ∈ B at h'
  change (g * c * g⁻¹)⁻¹ * (g * a * g⁻¹) ∈ B
  have := hB.conj_mem _ h' g
  convert this using 1
  group

end Common

section ProofA

variable {G : Type u} [Group G]

/-- Condition (iv) of grp.series.chief-iff-minimal-normal-factors. -/
theorem isOpComposition_of_isChief {S : Series G} (h : S.IsChief) :
    IsOpComposition (conj G) S :=
  (((chief_by_factors G).2 S h.1 h.2.1).out 1 5).1 h

theorem equivalent_by_operators {S T : Series G} (hS : S.IsChief) (hT : T.IsChief) :
    GEquivalent S T :=
  let ⟨σ, h⟩ := ((OperatorJordanHolder.by_butterflies (conj G)).jordan_holder S T
    (isOpComposition_of_isChief hS) (isOpComposition_of_isChief hT)).1
  ⟨σ, fun i => (gIso_iff (hS.1 _) (hT.1 _)).2 (h i)⟩

/-- A normal series without repeated terms has only non-trivial factors, so it is not longer than a
chief series. -/
theorem length_le {C S : Series G} (hC : C.IsChief) (hS : S.IsNormal) (hs : S.Strict) :
    S.length ≤ C.length := by
  have h := (OperatorJordanHolder.by_butterflies (conj G)).bound C S (isOpComposition_of_isChief hC)
    ⟨isSubnormal_of_isNormal hS, fun i => admissible_conj_iff.2 (hS i)⟩
  rwa [Nat.card_congr (Equiv.subtypeUnivEquiv hs), Nat.card_fin] at h

/-- grp.series.chief-jordan-holder.proof-operator-groups-under-conjugation -/
theorem by_operators (G : Type u) [Group G] (hG : ∃ C : Series G, C.IsChief) :
    (∀ S T : Series G, S.IsChief → T.IsChief → S.length = T.length ∧ GEquivalent S T) ∧
    (∀ C : Series G, C.IsChief → ∀ S : Series G, S.IsNormal → S.Strict → S.length ≤ C.length) ∧
    (∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S) ∧
    (∀ N : Subgroup G, N.Normal → ∃ T : Series G, T.IsChief ∧ ∃ i, T.term i = N) ∧
    ∀ H K : Subgroup G, IsChiefFactor H K → ∀ T : Series G, T.IsChief →
      ∃ i : Fin T.length, GIso H K (T.term i.castSucc) (T.term i.succ) := by
  obtain ⟨C, hC⟩ := hG
  have h2 : ∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S :=
    fun S => exists_chief_refinement fun T hT ht => length_le hC hT ht
  refine ⟨fun S T hS hT => ?_, fun C hC S hS hs => length_le hC hS hs, h2,
    fun N hN => term_of_chief_series h2 hN, fun H K hc T hT => ?_⟩
  · have := equivalent_by_operators hS hT
    exact ⟨length_eq this, this⟩
  · obtain ⟨S, hS, i, rfl, rfl⟩ := factor_of_chief_series h2 hc
    obtain ⟨σ, h⟩ := equivalent_by_operators hS hT
    exact ⟨σ i, h i⟩

end ProofA

section ProofB

variable {G : Type u} [Group G] {S T : Series G}

theorem cell_normal (hS : S.IsNormal) (hT : T.IsNormal) (i j : ℕ) : (cell S T i j).Normal := by
  have := isNormal_iff.1 hS
  have := isNormal_iff.1 hT
  unfold cell
  infer_instance

/-- Step 2: the factor of the grid at `(i, j)` is perspective to `Xᵢⱼ / Yᵢⱼ`, by a `G`-isomorphism. -/
theorem cell_gIso (hS : S.IsNormal) (hT : T.IsNormal) (i j : ℕ) :
    GIso (tm S i ⊓ tm T j) (tm S (i + 1) ⊓ tm T j ⊔ tm S i ⊓ tm T (j + 1))
      (cell S T i j) (cell S T i (j + 1)) := by
  have nS := isNormal_iff.1 hS
  have nT := isNormal_iff.1 hT
  have hj := tm_antitone T j.le_succ
  refine gIso_of_perspective (cell_normal hS hT i (j + 1)) inferInstance ?_ ?_
  · refine le_antisymm (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le (cell_antitone S T i j.le_succ) le_sup_right)
  · rw [inf_comm (cell S T i (j + 1))]
    exact (wing (tm_antitone S i.le_succ) hj inferInstance inferInstance).2.symm

/-- `(∗)`: the transposed factors of the two grids are `G`-isomorphic. -/
theorem cell_swap_gIso (hS : S.IsNormal) (hT : T.IsNormal) (i j : ℕ) :
    GIso (cell S T i j) (cell S T i (j + 1)) (cell T S j i) (cell T S j (i + 1)) := by
  have h := cell_gIso hT hS j i
  rw [inf_comm (tm T j), inf_comm (tm T j), inf_comm (tm T (j + 1)), sup_comm] at h
  exact gIso_trans (gIso_symm (cell_gIso hS hT i j)) h

/-- Step 3: between two consecutive terms of a chief series the grid descends exactly once, and
there its factor is the whole factor of the series. -/
theorem exists_unique_step (hS : S.IsChief) (hT : T.IsNormal) {i : ℕ} (hi : i < S.length) :
    (∃! j : Fin T.length, ¬ cell S T i j ≤ cell S T i (j + 1)) ∧
    ∀ j : ℕ, ¬ cell S T i j ≤ cell S T i (j + 1) →
      cell S T i j = tm S i ∧ cell S T i (j + 1) = tm S (i + 1) := by
  obtain ⟨-, h2, h3⟩ := isChief_iff_tm.1 hS
  have hor (j : ℕ) : cell S T i j = tm S (i + 1) ∨ cell S T i j = tm S i := by
    have l1 : tm S (i + 1) ≤ cell S T i j := le_sup_left
    have l2 : cell S T i j ≤ tm S i := sup_le (h2 i hi).le inf_le_left
    rcases l1.eq_or_lt with e | l1
    · exact .inl e.symm
    · exact .inr (l2.eq_or_lt.resolve_right fun l2 =>
        h3 i hi _ (cell_normal hS.1 hT i j) ⟨l1, l2⟩)
  have hanti := cell_antitone S T i
  have hstep (j : ℕ) (h : ¬ cell S T i j ≤ cell S T i (j + 1)) :
      cell S T i j = tm S i ∧ cell S T i (j + 1) = tm S (i + 1) := by
    rcases hor j with e | e
    · exact absurd (e.trans_le le_sup_left) h
    · refine ⟨e, (hor (j + 1)).resolve_right fun e' => h (e.trans e'.symm).le⟩
  refine ⟨?_, hstep⟩
  obtain ⟨j, hj, hj'⟩ : ∃ j < T.length, ¬ cell S T i j ≤ cell S T i (j + 1) := by
    by_contra hc
    push Not at hc
    have : ∀ j ≤ T.length, tm S i ≤ cell S T i j := fun j => by
      induction j with
      | zero => exact fun _ => (cell_zero S T i).ge
      | succ j ih => exact fun hj => (ih (by omega)).trans (hc j hj)
    exact (h2 i hi).not_ge ((this _ le_rfl).trans_eq (cell_last S T i))
  have huniq (a b : ℕ) (ha : ¬ cell S T i a ≤ cell S T i (a + 1))
      (hb : ¬ cell S T i b ≤ cell S T i (b + 1)) : ¬ a < b := fun hab =>
    (h2 i hi).not_ge ((hstep b hb).1.symm.trans_le ((hanti hab).trans_eq (hstep a ha).2))
  exact ⟨⟨j, hj⟩, hj', fun k hk => Fin.ext
    (le_antisymm (not_lt.1 (huniq j k hj' hk)) (not_lt.1 (huniq k j hk hj')))⟩

/-- grp.series.chief-jordan-holder.proof-refinement-of-normal-series -/
theorem by_refinement_grid (G : Type u) [Group G] (S T : Series G) (hS : S.IsChief)
    (hT : T.IsChief) : S.length = T.length ∧ GEquivalent S T := by
  have h1 (i : Fin S.length) := exists_unique_step hS hT.1 i.2
  have h2 (j : Fin T.length) := exists_unique_step hT hS.1 j.2
  have hstar (i : Fin S.length) (j : Fin T.length) :=
    gIso_le_iff (cell_swap_gIso hS.1 hT.1 i j)
  choose τ hτ hτ' using fun i => (h1 i).1
  choose ρ hρ hρ' using fun j => (h2 j).1
  -- `j = τ i` if and only if `i = ρ j`
  let σ : Fin S.length ≃ Fin T.length :=
    ⟨τ, ρ, fun i => (hρ' _ _ ((not_congr (hstar i (τ i))).1 (hτ i))).symm,
      fun j => (hτ' _ _ ((not_congr (hstar (ρ j) j)).2 (hρ j))).symm⟩
  have h : GEquivalent S T := gEquivalent_iff.2 ⟨σ, fun i => by
    have h := cell_swap_gIso hS.1 hT.1 i (τ i)
    obtain ⟨e1, e2⟩ := (h1 i).2 _ (hτ i)
    obtain ⟨e3, e4⟩ := (h2 (τ i)).2 _ ((not_congr (hstar i (τ i))).1 (hτ i))
    rwa [e1, e2, e3, e4] at h⟩
  exact ⟨length_eq h, h⟩

end ProofB

section ProofC

variable {G : Type u} [Group G]

/-- Step 1: `(H / M) / (K / M) → H / K` carries the action of `gM` to the action of `g`. -/
theorem opFactorIso_mod (M : Subgroup G) [M.Normal] {H K : Subgroup G} (hH : H.Normal)
    (hK : K.Normal) (h : M ≤ K) :
    OpFactorIso (conj G) (fun g : G => conj (G ⧸ M) (QuotientGroup.mk g)) H K
      (inQuotient H M) (inQuotient K M) := by
  have hs := QuotientGroup.mk'_surjective M
  have nH : (inQuotient H M).Normal := hH.map _ hs
  have nK : (inQuotient K M).Normal := hK.map _ hs
  refine opFactorIso_of_hom inferInstance (admissible_conj_iff.2 hH)
    (fun g x hx => nH.conj_mem x hx _) (fun g x hx => nK.conj_mem x hx _)
    ((QuotientGroup.mk' M).subgroupMap H) (fun _ _ => rfl) (fun y => ?_) fun x => ?_
  · obtain ⟨x, rfl⟩ := (QuotientGroup.mk' M).subgroupMap_surjective H y
    exact ⟨x, by rw [inv_mul_cancel]; exact one_mem _⟩
  · change _ ↔ QuotientGroup.mk' M (x : G) ∈ inQuotient K M
    rw [← Subgroup.mem_comap, comap_inQuotient h]

theorem gIso_of_mod (M : Subgroup G) [M.Normal] {H K H' K' : Subgroup G} (hH : H.Normal)
    (hK : K.Normal) (hH' : H'.Normal) (hK' : K'.Normal) (h : M ≤ K) (h' : M ≤ K')
    (hi : GIso (inQuotient H M) (inQuotient K M) (inQuotient H' M) (inQuotient K' M)) :
    GIso H K H' K' := by
  have hs := QuotientGroup.mk'_surjective M
  obtain ⟨a, b, c, d, φ, hφ⟩ := (gIso_iff (hK.map _ hs) (hK'.map _ hs)).1 hi
  exact (gIso_iff hK hK').2 (opFactorIso_trans (opFactorIso_mod M hH hK h)
    (opFactorIso_trans ⟨a, b, fun _ => c _, fun _ => d _, φ, fun _ => hφ _⟩
      (opFactorIso_symm (opFactorIso_mod M hH' hK' h'))))

/-- `G/M = G₀/M ≥ ⋯ ≥ Gₙ₋₁/M = 1`, for a series with the last non-trivial term `M`. -/
def modBottom (S : Series G) (M : Subgroup G) [M.Normal] (h : tm S (S.length - 1) = M) :
    Series (G ⧸ M) :=
  mkSeries (S.length - 1) (fun i => inQuotient (tm S i) M)
    (by rw [tm_zero]; exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M))
    (by rw [h, inQuotient_self]) fun i _ => Subgroup.map_mono (tm_antitone S i.le_succ)

theorem modBottom_isChief {S : Series G} {M : Subgroup G} [M.Normal] (h : tm S (S.length - 1) = M)
    (hS : S.IsChief) : (modBottom S M h).IsChief := by
  have hs := QuotientGroup.mk'_surjective M
  obtain ⟨h1, h2, h3⟩ := isChief_iff_tm.1 hS
  have ht {i : ℕ} (hi : i ≤ S.length - 1) : tm (modBottom S M h) i = inQuotient (tm S i) M :=
    tm_mkSeries hi
  have hM {i : ℕ} (hi : i ≤ S.length - 1) : M ≤ tm S i := h ▸ tm_antitone S hi
  refine isChief_iff_tm.2 ⟨fun i => ?_, fun i hi => ?_, fun i hi X hX => ?_⟩
  · rcases le_or_gt i (S.length - 1) with hi | hi
    · rw [ht hi]; exact (h1 i).map _ hs
    · rw [tm_of_le _ (show (modBottom S M h).length ≤ i from hi.le)]; infer_instance
  all_goals
    replace hi : i < S.length - 1 := hi
    rw [ht hi.le, ht hi]
  · rw [← Subgroup.comap_lt_comap_of_surjective hs, comap_inQuotient (hM hi),
      comap_inQuotient (hM hi.le)]
    exact h2 i (by omega)
  · rw [← Subgroup.comap_lt_comap_of_surjective hs, ← Subgroup.comap_lt_comap_of_surjective hs,
      comap_inQuotient (hM hi), comap_inQuotient (hM hi.le)]
    exact h3 i (by omega) _ (hX.comap _)

/-- Step 2: two chief series with the same last non-trivial term `M`, by the theorem for `G / M`. -/
theorem equivalent_of_same_bottom {S T : Series G} (hS : S.IsChief) (hT : T.IsChief)
    (h0 : 0 < S.length) (h0' : 0 < T.length) (M : Subgroup G) [hM : M.Normal]
    (h : tm S (S.length - 1) = M) (h' : tm T (T.length - 1) = M)
    (ih : GEquivalent (modBottom S M h) (modBottom T M h')) : GEquivalent S T := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (S.length - 1) ≃ Fin (T.length - 1), ∀ i : Fin (S.length - 1),
      GIso (tm (modBottom S M h) i) (tm (modBottom S M h) (i + 1)) (tm (modBottom T M h') (σ i))
        (tm (modBottom T M h') (σ i + 1)) := gEquivalent_iff.1 ih
  have nS := isNormal_iff.1 hS.1
  have nT := isNormal_iff.1 hT.1
  have es : S.length - 1 + 1 = S.length := by omega
  have et : T.length - 1 + 1 = T.length := by omega
  have key (i : Fin (S.length - 1)) (j : Fin (T.length - 1)) (hij : σ i = j) :
      GIso (tm S i) (tm S (i + 1)) (tm T j) (tm T (j + 1)) := by
    have hi := i.2
    have hj := j.2
    refine gIso_of_mod M (nS _) (nS _) (nT _) (nT _) (h ▸ tm_antitone S (by omega))
      (h' ▸ tm_antitone T (by omega)) ?_
    have := hσ i
    rw [hij] at this
    have a1 : tm (modBottom S M h) i = _ := tm_mkSeries hi.le
    have a2 : tm (modBottom S M h) (i + 1) = _ := tm_mkSeries hi
    have a3 : tm (modBottom T M h') j = _ := tm_mkSeries hj.le
    have a4 : tm (modBottom T M h') (j + 1) = _ := tm_mkSeries hj
    rwa [a1, a2, a3, a4] at this
  refine gEquivalent_of_param (ι := Option (Fin (S.length - 1)))
    (finSuccEquivLast.symm.trans (finCongr es))
    ((Equiv.optionCongr σ).trans (finSuccEquivLast.symm.trans (finCongr et))) fun x => ?_
  rcases x with _ | i
  · -- the last factors are both `M / 1`
    change GIso (tm S (S.length - 1)) (tm S (S.length - 1 + 1)) (tm T (T.length - 1))
      (tm T (T.length - 1 + 1))
    rw [es, et, tm_length, tm_length, h, h']
    exact gIso_refl hM inferInstance
  · have e1 : ((finSuccEquivLast.symm.trans (finCongr es)) (some i) : ℕ) = i := by
      rw [Equiv.trans_apply, finSuccEquivLast_symm_some]; rfl
    have e2 : (((Equiv.optionCongr σ).trans (finSuccEquivLast.symm.trans (finCongr et))) (some i) :
        ℕ) = σ i := by
      change ((finCongr et) (finSuccEquivLast.symm (some (σ i))) : ℕ) = σ i
      rw [finSuccEquivLast_symm_some]; rfl
    rw [e1, e2]
    exact key i _ rfl

/-- `G = L₀ ≥ ⋯ ≥ L_k = P ≥ M ≥ 1`, from a series of `G / P`. -/
def twoUnder (P M : Subgroup G) [P.Normal] (h : M ≤ P) (Q : Series (G ⧸ P)) : Series G :=
  mkSeries (Q.length + 2) (fun i => if i ≤ Q.length then (tm Q i).comap (QuotientGroup.mk' P)
      else if i = Q.length + 1 then M else ⊥) (by simp) (by simp) fun i _ => by
    rcases lt_trichotomy i Q.length with hi | rfl | hi
    · rw [ite_eq_left (by omega), ite_eq_left hi.le]
      exact Subgroup.comap_mono (tm_antitone Q i.le_succ)
    · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl]
      exact h.trans (le_comap P _)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact bot_le

section TwoUnder

variable {P M : Subgroup G} [P.Normal] {h : M ≤ P} {Q : Series (G ⧸ P)}

theorem tm_twoUnder {i : ℕ} (hi : i ≤ Q.length) :
    tm (twoUnder P M h Q) i = (tm Q i).comap (QuotientGroup.mk' P) :=
  (tm_mkSeries (by omega)).trans (ite_eq_left hi)

theorem tm_twoUnder_mid : tm (twoUnder P M h Q) (Q.length + 1) = M :=
  (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))

theorem tm_twoUnder_last : tm (twoUnder P M h Q) (Q.length + 2) = ⊥ :=
  tm_length (twoUnder P M h Q)

theorem tm_twoUnder_top : tm (twoUnder P M h Q) Q.length = P := by
  rw [tm_twoUnder le_rfl, comap_tm_length]

theorem twoUnder_isChief (hQ : Q.IsChief) (hP : IsChiefFactor P M) (hM : MinimalNormal M) :
    (twoUnder P M h Q).IsChief := by
  have h1 := (isChief_iff_tm.1 hQ).1
  have hcases {i : ℕ} (hi : i < (twoUnder P M h Q).length) :
      i < Q.length ∨ i = Q.length ∨ i = Q.length + 1 := by
    have : i < Q.length + 2 := hi
    omega
  refine isChief_iff_tm.2 ⟨fun i => ?_, fun i hi => ?_, fun i hi X hX => ?_⟩
  · rcases le_or_gt (twoUnder P M h Q).length i with hi | hi
    · rw [tm_of_le _ hi]; infer_instance
    · rcases hcases hi with hi | rfl | rfl
      · rw [tm_twoUnder hi.le]; exact (h1 i).comap _
      · rw [tm_twoUnder_top]; infer_instance
      · rw [tm_twoUnder_mid]; exact hM.1
  · rcases hcases hi with hi | rfl | rfl
    · rw [tm_twoUnder hi.le, tm_twoUnder hi]; exact (comap_steps hQ hi).1
    · rw [tm_twoUnder_top, tm_twoUnder_mid]; exact hP.2.2.1
    · rw [tm_twoUnder_mid, tm_twoUnder_last]; exact bot_lt_iff_ne_bot.2 hM.2.1
  · rcases hcases hi with hi | rfl | rfl
    · rw [tm_twoUnder hi.le, tm_twoUnder hi]; exact (comap_steps hQ hi).2 X hX
    · rw [tm_twoUnder_top, tm_twoUnder_mid]; exact hP.2.2.2 X hX
    · rw [tm_twoUnder_mid, tm_twoUnder_last]; exact no_between_bot hM X hX

end TwoUnder

/-- For distinct minimal normal subgroups `M` and `N`: `MN / N` is a chief factor, and it is
`G`-isomorphic to `M`. -/
theorem product_of_minimal {M N : Subgroup G} (hM : MinimalNormal M) (hN : MinimalNormal N)
    (hne : M ≠ N) : IsChiefFactor (M ⊔ N) N ∧ GIso M ⊥ (M ⊔ N) N := by
  have nM := hM.1
  have nN := hN.1
  have hi : M ⊓ N = ⊥ := (hM.2.2 _ inferInstance inf_le_left).resolve_right fun e =>
    (hN.2.2 M nM (inf_eq_left.1 e)).elim hM.2.1 hne
  refine ⟨⟨inferInstance, nN, lt_of_le_of_ne le_sup_right fun e => ?_, fun X hX ⟨h1, h2⟩ => ?_⟩,
    gIso_of_perspective nN nM (sup_comm _ _) (by rw [inf_comm, hi])⟩
  · exact hM.2.1 (by rw [← hi, eq_comm, inf_eq_left, e]; exact le_sup_left)
  · -- `X ∩ M` is trivial or `M`, and `X = (X ∩ M)N`
    have e : X = X ⊓ M ⊔ N := by
      refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left h1.le)
      obtain ⟨m, hm, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h2.le hx)
      exact mul_mem (Subgroup.mem_sup_left ⟨(X.mul_mem_cancel_right (h1.le hn)).1 hx, hm⟩)
        (Subgroup.mem_sup_right hn)
    rcases hM.2.2 (X ⊓ M) inferInstance inf_le_right with e' | e'
    · rw [e', bot_sup_eq] at e; exact h1.ne' e
    · rw [e'] at e; exact h2.ne e

/-- Step 3: `G > ⋯ > P > M > 1` and `G > ⋯ > P > N > 1` are `G`-equivalent, by a swap of the last two
places. -/
theorem twoUnder_equivalent {P M N : Subgroup G} [P.Normal] {hMP : M ≤ P} {hNP : N ≤ P}
    {Q : Series (G ⧸ P)} (hQ : Q.IsNormal) (h1 : GIso P M N ⊥) (h2 : GIso M ⊥ P N) :
    GEquivalent (twoUnder P M hMP Q) (twoUnder P N hNP Q) := by
  let a : Fin (Q.length + 2) := ⟨Q.length, by omega⟩
  let b : Fin (Q.length + 2) := ⟨Q.length + 1, by omega⟩
  have key (i j : Fin (Q.length + 2)) (hij : Equiv.swap a b i = j) :
      GIso (tm (twoUnder P M hMP Q) i) (tm (twoUnder P M hMP Q) (i + 1))
        (tm (twoUnder P N hNP Q) j) (tm (twoUnder P N hNP Q) (j + 1)) := by
    by_cases ha : i = a
    · subst ha
      rw [Equiv.swap_apply_left] at hij
      subst hij
      change GIso (tm _ Q.length) (tm _ (Q.length + 1)) (tm _ (Q.length + 1)) (tm _ (Q.length + 2))
      rwa [tm_twoUnder_top, tm_twoUnder_mid, tm_twoUnder_mid, tm_twoUnder_last]
    by_cases hb : i = b
    · subst hb
      rw [Equiv.swap_apply_right] at hij
      subst hij
      change GIso (tm _ (Q.length + 1)) (tm _ (Q.length + 2)) (tm _ Q.length) (tm _ (Q.length + 1))
      rwa [tm_twoUnder_top, tm_twoUnder_mid, tm_twoUnder_mid, tm_twoUnder_last]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb] at hij
    subst hij
    have h1 : (i : ℕ) ≠ Q.length := fun e => ha (Fin.ext e)
    have h2 : (i : ℕ) ≠ Q.length + 1 := fun e => hb (Fin.ext e)
    have hi : (i : ℕ) < Q.length := by omega
    rw [tm_twoUnder hi.le, tm_twoUnder hi, tm_twoUnder hi.le, tm_twoUnder hi]
    exact gIso_refl ((isNormal_iff.1 hQ _).comap _) ((isNormal_iff.1 hQ _).comap _)
  exact gEquivalent_iff.2 ⟨Equiv.swap a b, fun i => key i _ rfl⟩

/-- The last non-trivial term of a chief series is a minimal normal subgroup. -/
theorem bottom_minimal {S : Series G} (hS : S.IsChief) (h0 : 0 < S.length) :
    MinimalNormal (tm S (S.length - 1)) := by
  obtain ⟨h1, h2, h3⟩ := isChief_iff_tm.1 hS
  have a := h2 (S.length - 1) (by omega)
  have b := h3 (S.length - 1) (by omega)
  rw [show S.length - 1 + 1 = S.length by omega, tm_length] at a b
  refine ⟨h1 _, a.ne', fun X hX hle => or_iff_not_imp_left.2 fun hb => ?_⟩
  exact hle.eq_or_lt.resolve_right fun hl => b X hX ⟨bot_lt_iff_ne_bot.2 hb, hl⟩

theorem equivalent_by_induction (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
    ∀ S T : Series G, S.IsChief → T.IsChief → GEquivalent S T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro G _ _ rfl S T hS hT
    rcases subsingleton_or_nontrivial G with hG | hG
    · have h1 := OperatorJordanHolder.length_of_subsingleton hS.2.1
      have h2 := OperatorJordanHolder.length_of_subsingleton hT.2.1
      exact ⟨finCongr (h1.trans h2.symm), fun i => absurd i.2 (by omega)⟩
    -- Step 2, with the induction hypothesis
    have step2 (S T : Series G) (hS : S.IsChief) (hT : T.IsChief) (M : Subgroup G)
        (h : tm S (S.length - 1) = M) (h' : tm T (T.length - 1) = M) : GEquivalent S T := by
      have hM : MinimalNormal M := h ▸ bottom_minimal hS (one_le_length S)
      have := hM.1
      exact equivalent_of_same_bottom hS hT (one_le_length S) (one_le_length T) M h h'
        (ih _ (card_quotient_lt hM.2.1) (G ⧸ M) rfl _ _ (modBottom_isChief h hS) (modBottom_isChief h' hT))
    have hM := bottom_minimal hS (one_le_length S)
    have hN := bottom_minimal hT (one_le_length T)
    generalize eM : tm S (S.length - 1) = M at hM
    generalize eN : tm T (T.length - 1) = N at hN
    by_cases hne : M = N
    · exact step2 S T hS hT M eM (eN.trans hne.symm)
    -- Step 3
    have := hM.1
    have := hN.1
    obtain ⟨c1, g1⟩ := product_of_minimal hM hN hne
    obtain ⟨c2, g2⟩ := product_of_minimal hN hM (Ne.symm hne)
    rw [sup_comm] at c2 g2
    obtain ⟨Q, hQ⟩ := (by_minimal_normal_subgroup (G ⧸ (M ⊔ N))).2
    have k1 : (twoUnder (M ⊔ N) M le_sup_left Q).IsChief := twoUnder_isChief hQ c2 hM
    have k2 : (twoUnder (M ⊔ N) N le_sup_right Q).IsChief := twoUnder_isChief hQ c1 hN
    exact gEquivalent_trans (step2 _ _ hS k1 M eM tm_twoUnder_mid)
      (gEquivalent_trans (twoUnder_equivalent hQ.1 (gIso_symm g2) g1)
        (step2 _ _ k2 hT N tm_twoUnder_mid eN))

/-- grp.series.chief-jordan-holder.proof-two-minimal-normal-subgroups -/
theorem by_two_minimal_normal_subgroups (G : Type u) [Group G] [Finite G] (S T : Series G)
    (hS : S.IsChief) (hT : T.IsChief) : S.length = T.length ∧ GEquivalent S T :=
  have h := equivalent_by_induction _ G rfl S T hS hT
  ⟨length_eq h, h⟩

end ProofC

end Arche.Lessons.GroupSeries.ChiefJordanHolder
