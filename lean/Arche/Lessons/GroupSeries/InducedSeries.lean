import Arche.Lessons.GroupSeries.Tools

/-!
A subnormal series induces subnormal series on subgroups and quotients, with two proofs: by the
second and third isomorphism theorems, and by one homomorphism for each step.
-/

namespace Arche.Lessons.GroupSeries.InducedSeries

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools Pointwise

universe u v

variable {G : Type u} [Group G]

/-- For `K ≤ M ≤ H` with `K ⊴ H`, the subgroup `M / K` of the factor `H / K`. -/
def subFactor (H K M : Subgroup G) [(K.subgroupOf H).Normal] : Subgroup (Factor H K) :=
  (M.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H))

/-- grp.series.series-on-subgroups-and-quotients: the claim of the theorem, for a series `S` with
terms `Gᵢ = tm S i`. Here `restrict S H` is the series of `H` with the terms `H ∩ Gᵢ`, and
`image S π` is the series of `G / N` with the terms `π(Gᵢ) = GᵢN / N`. -/
structure Claim (S : Series G) : Prop where
  /-- Part 1: the chain `H ∩ Gᵢ` is a subnormal series of the same length. -/
  subgroup_series : ∀ H : Subgroup G,
    (restrict S H).IsSubnormal ∧ (restrict S H).length = S.length ∧
      ∀ i, tm (restrict S H) i = (tm S i).subgroupOf H
  /-- Part 1: `(H ∩ Gᵢ)Gᵢ₊₁` is a subgroup between `Gᵢ₊₁` and `Gᵢ`, and the factor is isomorphic to
  `(H ∩ Gᵢ)Gᵢ₊₁ / Gᵢ₊₁`, also as a subgroup of `Gᵢ / Gᵢ₊₁`. -/
  subgroup_factor : ∀ (H : Subgroup G), ∀ i < S.length,
    ((tm S i ⊓ H ⊔ tm S (i + 1) : Subgroup G) : Set G) = (tm S i ⊓ H : Subgroup G) * tm S (i + 1) ∧
    tm S i ⊓ H ⊔ tm S (i + 1) ≤ tm S i ∧
    FactorIso (tm (restrict S H) i) (tm (restrict S H) (i + 1))
      (tm S i ⊓ H ⊔ tm S (i + 1)) (tm S (i + 1)) ∧
    ∃ (_ : ((tm (restrict S H) (i + 1)).subgroupOf (tm (restrict S H) i)).Normal)
      (_ : ((tm S (i + 1)).subgroupOf (tm S i)).Normal),
      Nonempty (Factor (tm (restrict S H) i) (tm (restrict S H) (i + 1)) ≃*
        subFactor (tm S i) (tm S (i + 1)) (tm S i ⊓ H ⊔ tm S (i + 1)))
  /-- Part 2: `GᵢN` is a subgroup that contains `N`, and the chain `GᵢN / N` is a subnormal series of
  the same length. -/
  quotient_series : ∀ (N : Subgroup G) [N.Normal],
    (∀ i, ((tm S i ⊔ N : Subgroup G) : Set G) = tm S i * N ∧ N ≤ tm S i ⊔ N) ∧
    (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).IsSubnormal ∧
    (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).length = S.length ∧
    ∀ i, tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i =
      (tm S i ⊔ N).map (QuotientGroup.mk' N)
  /-- Part 2: the factor is `GᵢN / Gᵢ₊₁N`, and `Gᵢ / Lᵢ`, and `(Gᵢ / Gᵢ₊₁) / (Lᵢ / Gᵢ₊₁)`, where
  `Lᵢ = Gᵢ₊₁(Gᵢ ∩ N)`. -/
  quotient_factor : ∀ (N : Subgroup G) [N.Normal], ∀ i < S.length,
    FactorIso (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
      (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1))
      (tm S i ⊔ N) (tm S (i + 1) ⊔ N) ∧
    FactorIso (tm S i ⊔ N) (tm S (i + 1) ⊔ N) (tm S i) (tm S (i + 1) ⊔ tm S i ⊓ N) ∧
    ((tm S (i + 1) ⊔ tm S i ⊓ N : Subgroup G) : Set G) = tm S (i + 1) * (tm S i ⊓ N : Subgroup G) ∧
    ∃ (_ : ((tm S (i + 1)).subgroupOf (tm S i)).Normal)
      (_ : ((tm S (i + 1) ⊔ tm S i ⊓ N).subgroupOf (tm S i)).Normal)
      (_ : (subFactor (tm S i) (tm S (i + 1)) (tm S (i + 1) ⊔ tm S i ⊓ N)).Normal),
      Nonempty (Factor (tm S i) (tm S (i + 1) ⊔ tm S i ⊓ N) ≃*
        Factor (tm S i) (tm S (i + 1)) ⧸
          subFactor (tm S i) (tm S (i + 1)) (tm S (i + 1) ⊔ tm S i ⊓ N))
  /-- Part 3: a normal series induces normal series. -/
  normal_series : S.IsNormal → (∀ H : Subgroup G, (restrict S H).IsNormal) ∧
    ∀ (N : Subgroup G) [N.Normal],
      (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).IsNormal

/-- Dedekind's law, for a normal subgroup `N`. -/
theorem dedekind {A C N : Subgroup G} [N.Normal] (h : A ≤ C) : C ⊓ (A ⊔ N) = A ⊔ C ⊓ N := by
  refine le_antisymm ?_ (sup_le (le_inf h le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hx, hx'⟩
  replace hx' : x ∈ ((A ⊔ N : Subgroup G) : Set G) := hx'
  rw [Subgroup.mul_normal] at hx'
  obtain ⟨a, ha, n, hn, rfl⟩ := hx'
  exact mul_mem (Subgroup.mem_sup_left ha)
    (Subgroup.mem_sup_right ⟨(mul_mem_cancel_left (h ha)).1 hx, hn⟩)

/-- For `K ≤ M ≤ H`, the factor `M / K` is the subgroup `M / K` of `H / K`. -/
theorem subFactor_equiv {H K M : Subgroup G} [hn : (K.subgroupOf H).Normal] (hM : M ≤ H) :
    ∃ _ : (K.subgroupOf M).Normal, Nonempty (Factor M K ≃* subFactor H K M) := by
  let f : M →* Factor H K := (QuotientGroup.mk' _).comp (Subgroup.inclusion hM)
  have hk : f.ker = K.subgroupOf M := by
    ext x
    exact QuotientGroup.eq_one_iff (N := K.subgroupOf H) (Subgroup.inclusion hM x)
  have hr : f.range = subFactor H K M := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Subgroup.inclusion hM x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have := normal_mono hn hM
  exact ⟨this, ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))⟩⟩

theorem mul_coe {H K L : Subgroup G} (hn : (K.subgroupOf H).Normal) (hK : K ≤ H) (hL : L ≤ H) :
    ((L ⊔ K : Subgroup G) : Set G) = L * K :=
  Subgroup.coe_mul_of_left_le_normalizer_right L K
    (hL.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hK).1 hn))

/-- The four assertions of part 1 on one factor, from the isomorphism with `(H ∩ Gᵢ)Gᵢ₊₁ / Gᵢ₊₁`. -/
theorem subgroup_factor_of_iso {S : Series G} (hS : S.IsSubnormal) (H : Subgroup G) {i : ℕ}
    (hi : i < S.length) (h : FactorIso (tm (restrict S H) i) (tm (restrict S H) (i + 1))
      (tm S i ⊓ H ⊔ tm S (i + 1)) (tm S (i + 1))) :
    ∃ (_ : ((tm (restrict S H) (i + 1)).subgroupOf (tm (restrict S H) i)).Normal)
      (_ : ((tm S (i + 1)).subgroupOf (tm S i)).Normal),
      Nonempty (Factor (tm (restrict S H) i) (tm (restrict S H) (i + 1)) ≃*
        subFactor (tm S i) (tm S (i + 1)) (tm S i ⊓ H ⊔ tm S (i + 1))) := by
  have hn := isSubnormal_iff.1 hS i hi
  obtain ⟨a, b, ⟨e⟩⟩ := h
  obtain ⟨_, ⟨e'⟩⟩ := subFactor_equiv (H := tm S i) (K := tm S (i + 1))
    (M := tm S i ⊓ H ⊔ tm S (i + 1)) (sup_le inf_le_left (tm_antitone S i.le_succ))
  exact ⟨a, hn, ⟨e.trans e'⟩⟩

theorem image_term (S : Series G) (N : Subgroup G) [N.Normal] (i : ℕ) :
    tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i =
      (tm S i ⊔ N).map (QuotientGroup.mk' N) := by
  rw [tm_image, Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]

section ProofA

/-- Part 1 of Proof A: the second isomorphism theorem inside `Gᵢ`. -/
theorem restrict_factor_second {S : Series G} (hS : S.IsSubnormal) (H : Subgroup G) {i : ℕ}
    (hi : i < S.length) : FactorIso (tm (restrict S H) i) (tm (restrict S H) (i + 1))
      (tm S i ⊓ H ⊔ tm S (i + 1)) (tm S (i + 1)) := by
  have hn := isSubnormal_iff.1 hS i hi
  have hle := tm_antitone S i.le_succ
  have h := factorIso_second (H := tm S i ⊓ H ⊔ tm S (i + 1)) (K := tm S (i + 1))
    (L := tm S i ⊓ H) (normal_mono hn (sup_le inf_le_left hle)) le_sup_right le_sup_left
    (sup_comm _ _).le
  have e : tm S i ⊓ H ⊓ tm S (i + 1) = tm S (i + 1) ⊓ H := by
    rw [inf_right_comm, inf_eq_right.2 hle]
  rw [e] at h
  have h' := factorIso_subgroupOf (A := H) inf_le_right h.1
  rw [Subgroup.inf_subgroupOf_right, Subgroup.inf_subgroupOf_right, ← tm_restrict,
    ← tm_restrict] at h'
  exact factorIso_trans h' h

/-- Part 2 of Proof A: `Gᵢ₊₁N ⊴ GᵢN`, because the normaliser of `Gᵢ₊₁N` contains `Gᵢ` and `N`. -/
theorem normal_sup {A B N : Subgroup G} [hN : N.Normal] (hn : (B.subgroupOf A).Normal)
    (hle : B ≤ A) : ((B ⊔ N).subgroupOf (A ⊔ N)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (sup_le_sup_right hle N)]
  refine sup_le (fun g hg => ?_) (le_sup_right.trans Subgroup.le_normalizer)
  have key : ∀ g ∈ A, ∀ x ∈ B ⊔ N, g * x * g⁻¹ ∈ B ⊔ N := by
    intro g hg x hx
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hx
    obtain ⟨b, hb, n, hn', rfl⟩ := hx
    have e : g * (b * n) * g⁻¹ = (g * b * g⁻¹) * (g * n * g⁻¹) := by group
    change g * (b * n) * g⁻¹ ∈ _
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left (normalIn_iff.1 hn g hg b hb (hle hb)))
      (Subgroup.mem_sup_right (hN.conj_mem n hn' g))
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨key g hg x, fun hx => ?_⟩
  simpa [mul_assoc] using key g⁻¹ (inv_mem hg) _ hx

/-- Part 2 of Proof A: the third isomorphism theorem, `(GᵢN/N)/(Gᵢ₊₁N/N) ≅ GᵢN/Gᵢ₊₁N`. -/
theorem image_factor_third {S : Series G} (hS : S.IsSubnormal) (N : Subgroup G) [N.Normal] {i : ℕ}
    (hi : i < S.length) :
    FactorIso (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
      (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1))
      (tm S i ⊔ N) (tm S (i + 1) ⊔ N) := by
  have hle := tm_antitone S i.le_succ
  rw [image_term, image_term]
  exact factorIso_symm (factorIso_map _ (normal_sup (isSubnormal_iff.1 hS i hi) hle)
    (fun x _ hx => Subgroup.mem_sup_right ((QuotientGroup.eq_one_iff x).1 hx))
    (sup_le_sup_right hle N))

/-- grp.series.series-on-subgroups-and-quotients.proof-second-and-third-isomorphism-theorems -/
theorem induced_by_isomorphism_theorems (S : Series G) (hS : S.IsSubnormal) : Claim S where
  subgroup_series H := ⟨isSubnormal_iff.2 fun _ hi => (restrict_factor_second hS H hi).1, rfl,
    tm_restrict S H⟩
  subgroup_factor H i hi := ⟨mul_coe (isSubnormal_iff.1 hS i hi) (tm_antitone S i.le_succ)
    inf_le_left, sup_le inf_le_left (tm_antitone S i.le_succ), restrict_factor_second hS H hi,
    subgroup_factor_of_iso hS H hi (restrict_factor_second hS H hi)⟩
  quotient_series N _ := ⟨fun i => ⟨Subgroup.mul_normal _ N, le_sup_right⟩,
    isSubnormal_iff.2 fun _ hi => (image_factor_third hS N hi).1, rfl, image_term S N⟩
  quotient_factor N _ i hi := by
    have hn := isSubnormal_iff.1 hS i hi
    have hle := tm_antitone S i.le_succ
    -- the second isomorphism theorem in `GᵢN`, for the subgroup `Gᵢ` and the normal `Gᵢ₊₁N`
    have h2 := factorIso_second (L := tm S i) (normal_sup (N := N) hn hle)
      (sup_le_sup_right hle N) le_sup_left
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
    rw [dedekind hle] at h2
    have hL := h2.1
    refine ⟨image_factor_third hS N hi, factorIso_symm h2, ?_, hn, hL,
      hL.map _ (QuotientGroup.mk'_surjective _), ?_⟩
    · rw [sup_comm, mul_coe hn hle inf_le_left]
      exact Subgroup.set_mul_normalizer_comm _ _
        (inf_le_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hle).1 hn))
    · exact ⟨(QuotientGroup.quotientQuotientEquivQuotient ((tm S (i + 1)).subgroupOf (tm S i))
        ((tm S (i + 1) ⊔ tm S i ⊓ N).subgroupOf (tm S i)) (Subgroup.comap_mono le_sup_left)).symm⟩
  normal_series h := by
    refine ⟨fun H => isNormal_iff.2 fun i => ⟨fun x hx g => ?_⟩, fun N _ => isNormal_iff.2 fun i => ?_⟩
    · rw [tm_restrict] at hx ⊢
      exact (isNormal_iff.1 h i).conj_mem x hx g
    · have := isNormal_iff.1 h i
      have hc : (tm S i ⊔ N).Normal := by
        refine ⟨fun x hx g => ?_⟩
        rw [← SetLike.mem_coe, Subgroup.mul_normal] at hx
        obtain ⟨b, hb, n, hn', rfl⟩ := hx
        have e : g * (b * n) * g⁻¹ = (g * b * g⁻¹) * (g * n * g⁻¹) := by group
        change g * (b * n) * g⁻¹ ∈ _
        rw [e]
        exact mul_mem (Subgroup.mem_sup_left (this.conj_mem b hb g))
          (Subgroup.mem_sup_right (‹N.Normal›.conj_mem n hn' g))
      rw [image_term]
      exact hc.map _ (QuotientGroup.mk'_surjective N)

end ProofA

section ProofB

/-- Part 1 of Proof B: the restriction of `qᵢ : Gᵢ → Gᵢ/Gᵢ₊₁` to `H ∩ Gᵢ` has kernel `H ∩ Gᵢ₊₁` and
image `(H ∩ Gᵢ)Gᵢ₊₁/Gᵢ₊₁`. -/
theorem restrict_factor_kernel (H : Subgroup G) {A B : Subgroup G} [hn : (B.subgroupOf A).Normal]
    (hle : B ≤ A) : ∃ _ : ((B.subgroupOf H).subgroupOf (A.subgroupOf H)).Normal,
      Nonempty (Factor (A.subgroupOf H) (B.subgroupOf H) ≃* subFactor A B (A ⊓ H ⊔ B)) := by
  let j : A.subgroupOf H →* A := ((H.subtype).comp (A.subgroupOf H).subtype).codRestrict A
    fun x => x.2
  let q : A.subgroupOf H →* Factor A B := (QuotientGroup.mk' _).comp j
  have hk : q.ker = (B.subgroupOf H).subgroupOf (A.subgroupOf H) := by
    ext x
    exact QuotientGroup.eq_one_iff (N := B.subgroupOf A) (j x)
  have hr : q.range = subFactor A B (A ⊓ H ⊔ B) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨j x, Subgroup.mem_sup_left ⟨x.2, x.1.2⟩, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      have hg' : (g : G) ∈ B ⊔ A ⊓ H := sup_comm (A ⊓ H) B ▸ hg
      obtain ⟨b, hb, x, hx, e⟩ := (mem_sup_of_normal hn hle inf_le_left).1 hg'
      refine ⟨⟨⟨x, hx.2⟩, hx.1⟩, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)⟩
      have := normalIn_iff.1 hn x⁻¹ (inv_mem hx.1) b hb (hle hb)
      change x⁻¹ * (g : G) ∈ B
      rw [← e]
      simpa [mul_assoc] using this
  have hK : ((B.subgroupOf H).subgroupOf (A.subgroupOf H)).Normal := hk ▸ q.normal_ker
  exact ⟨hK, ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange q).trans (MulEquiv.subgroupCongr hr))⟩⟩

/-- Part 2 of Proof B, for an arbitrary homomorphism `φ : G → K`: with `Pᵢ = φ(Gᵢ)`, `Pᵢ₊₁ ⊴ Pᵢ`, and
`g Gᵢ₊₁ ↦ φ(g) Pᵢ₊₁` is a homomorphism of `Gᵢ/Gᵢ₊₁` onto `Pᵢ/Pᵢ₊₁`. -/
theorem image_factor_general {K : Type v} [Group K] (φ : G →* K) {A B : Subgroup G}
    [hn : (B.subgroupOf A).Normal] (hle : B ≤ A) :
    ∃ (_ : ((B.map φ).subgroupOf (A.map φ)).Normal) (ψ : Factor A B →* Factor (A.map φ) (B.map φ)),
      Function.Surjective ψ ∧ ∀ g : A, ψ (QuotientGroup.mk g) =
        QuotientGroup.mk ⟨φ g, Subgroup.mem_map_of_mem φ g.2⟩ := by
  have hP : ((B.map φ).subgroupOf (A.map φ)).Normal := by
    rw [normalIn_iff]
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ _
    exact ⟨g * h * g⁻¹, normalIn_iff.1 hn g hg h hh (hle hh), by simp⟩
  refine ⟨hP, QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (φ.subgroupMap A)) ?_, ?_,
    fun _ => rfl⟩
  · exact fun x hx => (QuotientGroup.eq_one_iff _).2 ⟨x, hx, rfl⟩
  · intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := φ.subgroupMap_surjective A y
    exact ⟨QuotientGroup.mk x, rfl⟩

/-- `GᵢN` is the preimage of `π(Gᵢ)`. -/
theorem comap_image (A N : Subgroup G) [N.Normal] :
    (A.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = A ⊔ N := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

/-- Part 2 of Proof B: the kernel of `ψᵢ : Gᵢ → Pᵢ/Pᵢ₊₁` is `Lᵢ = Gᵢ₊₁(Gᵢ ∩ N)`. -/
theorem mem_kernel_iff {A B N : Subgroup G} [N.Normal] (hle : B ≤ A) (g : A) :
    QuotientGroup.mk' N g ∈ B.map (QuotientGroup.mk' N) ↔ (g : G) ∈ B ⊔ A ⊓ N := by
  rw [← Subgroup.mem_comap, comap_image, ← dedekind hle, Subgroup.mem_inf]
  exact ⟨fun h => ⟨g.2, h⟩, fun h => h.2⟩

/-- grp.series.series-on-subgroups-and-quotients.proof-restrict-and-compose-quotient-maps -/
theorem induced_by_homomorphisms (S : Series G) (hS : S.IsSubnormal) : Claim S := by
  have hle : ∀ i, tm S (i + 1) ≤ tm S i := fun i => tm_antitone S i.le_succ
  have part1 : ∀ (H : Subgroup G), ∀ i < S.length,
      ∃ (_ : ((tm (restrict S H) (i + 1)).subgroupOf (tm (restrict S H) i)).Normal)
        (_ : ((tm S (i + 1)).subgroupOf (tm S i)).Normal),
        Nonempty (Factor (tm (restrict S H) i) (tm (restrict S H) (i + 1)) ≃*
          subFactor (tm S i) (tm S (i + 1)) (tm S i ⊓ H ⊔ tm S (i + 1))) := fun H i hi => by
    have hn := isSubnormal_iff.1 hS i hi
    rw [tm_restrict, tm_restrict]
    obtain ⟨a, e⟩ := restrict_factor_kernel H (hle i)
    exact ⟨a, hn, e⟩
  have part2 : ∀ (N : Subgroup G) [N.Normal],
      (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).IsSubnormal := fun N _ =>
    isSubnormal_iff.2 fun i hi => by
      have hn := isSubnormal_iff.1 hS i hi
      rw [tm_image, tm_image]
      exact (image_factor_general _ (hle i)).1
  refine ⟨fun H => ⟨isSubnormal_iff.2 fun i hi => (part1 H i hi).1, rfl, tm_restrict S H⟩,
    fun H i hi => ⟨mul_coe (isSubnormal_iff.1 hS i hi) (hle i) inf_le_left,
      sup_le inf_le_left (hle i), ?_, part1 H i hi⟩,
    fun N _ => ⟨fun i => ⟨Subgroup.mul_normal _ N, ?_⟩, part2 N, rfl, image_term S N⟩,
    fun N _ i hi => ?_, fun h => ⟨fun H => isNormal_iff.2 fun i => ?_,
      fun N _ => isNormal_iff.2 fun i => ?_⟩⟩
  · obtain ⟨a, _, ⟨e⟩⟩ := part1 H i hi
    obtain ⟨b, ⟨e'⟩⟩ := subFactor_equiv (H := tm S i) (K := tm S (i + 1))
      (M := tm S i ⊓ H ⊔ tm S (i + 1)) (sup_le inf_le_left (hle i))
    exact ⟨a, b, ⟨e.trans e'.symm⟩⟩
  · rw [← comap_image]
    intro x hx
    have e : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    rw [Subgroup.mem_comap, e]
    exact one_mem _
  · have hn := isSubnormal_iff.1 hS i hi
    have hP := isSubnormal_iff.1 (part2 N) i hi
    rw [tm_image, tm_image] at hP ⊢
    -- `χᵢ : GᵢN → Pᵢ/Pᵢ₊₁`
    have hχ := factorIso_comap (f := QuotientGroup.mk' N) (by simp) hP
    rw [comap_image, comap_image] at hχ
    -- `ψᵢ : Gᵢ → Pᵢ/Pᵢ₊₁`
    have hψ : FactorIso (tm S i) (tm S (i + 1) ⊔ tm S i ⊓ N) _ _ :=
      factorIso_of_hom hP ((QuotientGroup.mk' N).subgroupMap (tm S i)) (fun y => by
        obtain ⟨x, rfl⟩ := (QuotientGroup.mk' N).subgroupMap_surjective _ y
        exact ⟨x, by rw [inv_mul_cancel]; exact one_mem _⟩)
        fun x => (mem_kernel_iff (hle i) x).symm
    refine ⟨factorIso_symm hχ, factorIso_trans hχ (factorIso_symm hψ), ?_, hn, hψ.1,
      hψ.1.map _ (QuotientGroup.mk'_surjective _), ?_⟩
    · rw [sup_comm, mul_coe hn (hle i) inf_le_left]
      exact Subgroup.set_mul_normalizer_comm _ _
        (inf_le_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer (hle i)).1 hn))
    · -- the induced map `Gᵢ/Gᵢ₊₁ → Pᵢ/Pᵢ₊₁` and its kernel `Lᵢ/Gᵢ₊₁`
      obtain ⟨_, ψ, hs, hv⟩ := image_factor_general (QuotientGroup.mk' N) (hle i)
      have hk : ψ.ker = subFactor (tm S i) (tm S (i + 1)) (tm S (i + 1) ⊔ tm S i ⊓ N) := by
        have key : ∀ g : tm S i, ψ (QuotientGroup.mk g) = 1 ↔
            (g : G) ∈ tm S (i + 1) ⊔ tm S i ⊓ N := fun g => by
          rw [hv, ← mem_kernel_iff (hle i)]
          exact QuotientGroup.eq_one_iff _
        ext y
        constructor
        · intro hy
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
          exact ⟨g, (key g).1 hy, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          exact (key g).2 hg
      have := hψ.1.map _ (QuotientGroup.mk'_surjective ((tm S (i + 1)).subgroupOf (tm S i)))
      have hnk : (subFactor (tm S i) (tm S (i + 1)) (tm S (i + 1) ⊔ tm S i ⊓ N)).Normal := this
      obtain ⟨_, _, ⟨e⟩⟩ := hψ
      exact ⟨e.trans ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hs)).symm⟩
  · have := isNormal_iff.1 h i
    have hk : ((QuotientGroup.mk' (tm S i)).comp H.subtype).ker = tm (restrict S H) i := by
      rw [tm_restrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']; rfl
    exact hk ▸ MonoidHom.normal_ker _
  · have := isNormal_iff.1 h i
    rw [tm_image]
    refine ⟨?_⟩
    rintro _ ⟨x, hx, rfl⟩ y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨g * x * g⁻¹, this.conj_mem x hx g, by simp⟩

end ProofB

end Arche.Lessons.GroupSeries.InducedSeries
