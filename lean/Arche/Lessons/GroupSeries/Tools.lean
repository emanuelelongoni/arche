import Arche.Lessons.GroupSeries.ReducedTools

/-!
Common tools for proofs about the series of `GroupSeries/Defs.lean`. Import this file and write
`open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools`. Everything is in the
namespace `Tools`, also what stands in the imported files `FactorTools`, `SeriesTools`
and `ReducedTools`. There is no dot notation: write `factorIso_symm h`, not `h.symm`.

`tm S i` is the `i`-th term of `S` for `i : ℕ` (trivial beyond the length). Turn statements over
`Fin` into statements about `tm` with the `_iff` lemmas and build new series with `mkSeries`.
`P` is a property of groups; "`P` invariant" is the hypothesis
`∀ Q R [Group Q] [Group R], Nonempty (Q ≃* R) → P Q → P R`.

**Factors** (`FactorTools.lean`; "`K ⊴ H`" is `(K.subgroupOf H).Normal`, `K ≤ H` not assumed)
* `normalIn_iff` (also `normal_iff`, a name that clashes with Mathlib's when the namespace is only
  opened): `K ⊴ H` as `∀ g ∈ H, ∀ k ∈ K, k ∈ H → g * k * g⁻¹ ∈ K`.
* `normal_mono`: `K ⊴ H` gives `K ⊴ L` for `L ≤ H`; `normal_of_normal`: from `K.Normal`.
* `factorIso_of_hom`: the first isomorphism theorem, for `φ : H →* H'` onto modulo `K'`.
* `factorIso_refl`, `factorIso_symm`, `factorIso_trans`.
* `factorIso_congr`: replace the four subgroups by equal ones.
* `factorIso_map`: `H/K ≅ f(H)/f(K)` when `H ⊓ ker f ≤ K ≤ H`; `factorIso_map_injective`.
* `factorIso_comap`: `f⁻¹(H')/f⁻¹(K') ≅ H'/K'` for `H' ≤ f.range` (correspondence theorem).
* `factorIso_subgroupOf`: a factor seen inside a subgroup `A ≥ H`.
* `mem_sup_of_normal`: elements of `K ⊔ L` are products `k * l`, for `K ⊴ H`, `K, L ≤ H`.
* `factorIso_second`: `L/(L ⊓ K) ≅ H/K` if `H = KL` (second isomorphism theorem).
* `factorHas_of_iso`: `FactorHas P` passes along a `FactorIso`, for `P` invariant.
* `subsingleton_factor_iff`: `H/K` is trivial iff `H ≤ K`; `factorIso_le_iff`: so an isomorphism
  matches trivial factors; `factorIso_of_le`: two trivial factors are isomorphic.
* `factorHas_isSimpleGroup_iff`: `H/K` is simple, in terms of subgroups `X` with `K ≤ X ≤ H`.
* `factor_top_equiv`: `⊤/N ≃* G ⧸ N`; `factor_bot_equiv`: `H/⊥ ≃* H`.

**Terms, refinement, equivalence** (`SeriesTools.lean`)
* `tm_val`, `term_castSucc`, `term_succ`: between `S.term` and `tm S`.
* `tm_zero`, `tm_length`, `tm_of_le`: the ends; `tm_antitone`, `term_antitone`.
* `mkSeries n f h0 hn hs`, `length_mkSeries`, `tm_mkSeries`; `series_ext`.
* `isSubnormal_iff`, `isNormal_iff`, `strict_iff`, `factorsHave_iff`, `refines_iff`: the
  definitions in terms of `tm` and natural numbers.
* `isSubnormal_of_factorsHave`, `isSubnormal_of_isNormal`; `tm_lt_of_strict`.
* `refines_refl`, `refines_trans`; `refines_of_strict`: for strict `S`, `T` it is enough that each
  term of `S` is a term of `T`.
* `equivalent_of_param`: equivalence from bijections of both sets of positions with a type `ι`.
* `equivalent_refl` (subnormal series), `equivalent_symm`, `equivalent_trans`,
  `length_eq_of_equivalent`.
* `prod_relIndex`: the order of `G` is the product of the orders of the factors.

**Constructions** (this file)
* `trivialSeries G` (length `0`, for trivial `G`); `oneStep G`, `tm_oneStep_one`,
  `oneStep_isNormal`: the series `G ≥ 1`.
* `addTop T`: `G ≥ N = T₀ ≥ T₁ ≥ ⋯` for a series `T` of `N`; `tm_addTop_succ`,
  `addTop_factor_zero` (`≅ G/N`), `addTop_factor_succ`, `addTop_isSubnormal`.
* `tail S`: `S₁ ≥ S₂ ≥ ⋯` as a series of `tm S 1`; `tm_tail`, `tail_isSubnormal`, `tail_factor`.
* `splice Q T`: from series of `G ⧸ N` and of `N`; `tm_splice_left`, `tm_splice_right`,
  `splice_factor_left`, `splice_factor_right`, `splice_forall` (check all positions),
  `splice_isSubnormal`, `splice_factorsHave`.
* `restrict S H`: the terms `Sᵢ ⊓ H`; `tm_restrict`, `restrict_factor`, `restrict_isSubnormal`,
  `restrict_isNormal`.
* `image S f hf`: the images under a surjective `f`; `tm_image`, `image_isSubnormal`,
  `image_isNormal`, `image_quotient_factor` (for `G → G ⧸ N`: the factor is `SᵢN/Sᵢ₊₁N`).
* `transport S e`: along `e : G ≃* G'`; `tm_transport`, `transport_factor`,
  `transport_equivalent`, `transport_factorsHave`.

**Deleting repeated terms** (`ReducedTools.lean`)
* `reduced S`: repeated terms deleted; `exists_reduced_pos` (its steps are the steps of `S` that
  descend, in order), `reduced_strict`, `reduced_factorsHave`, `reduced_isSubnormal`,
  `reduced_isNormal`, `reduced_refines` (of a refinement of a strict series),
  `reduced_equivalent`, `tm_reduced_jumps` (each term of `S` is kept).
-/

namespace Arche.Lessons.GroupSeries.Tools

open Arche.Lessons.GroupSeries.Defs

universe u v w

section Constructions

open Series

variable {G : Type u} [Group G] {G' : Type v} [Group G']

/-- The series of length `0` of a trivial group. -/
def trivialSeries (G : Type u) [Group G] [Subsingleton G] : Series G :=
  mkSeries 0 (fun _ => ⊤) rfl (Subsingleton.elim _ _) (by simp)

/-- The series `G ≥ 1`. -/
def oneStep (G : Type u) [Group G] : Series G :=
  mkSeries 1 (fun i => if i = 0 then (⊤ : Subgroup G) else ⊥) rfl rfl (fun i _ => by simp)

@[simp] theorem tm_oneStep_one : tm (oneStep G) 1 = ⊥ := tm_length (oneStep G)

theorem oneStep_isNormal : (oneStep G).IsNormal := fun i => by
  change (ite ((i : ℕ) = 0) (⊤ : Subgroup G) ⊥).Normal
  split_ifs <;> infer_instance

/-- `G` put on top of a series of the subgroup `N`. -/
def addTop {N : Subgroup G} (T : Series N) : Series G :=
  mkSeries (T.length + 1) (fun i => if i = 0 then ⊤ else (tm T (i - 1)).map N.subtype) rfl
    (by simp) (by
      rintro (_ | i) _
      · simp
      · change (tm T (i + 1)).map N.subtype ≤ (tm T i).map N.subtype
        exact Subgroup.map_mono (tm_antitone T i.le_succ))

theorem tm_addTop_succ {N : Subgroup G} (T : Series N) (i : ℕ) :
    tm (addTop T) (i + 1) = (tm T i).map N.subtype := by
  rcases le_or_gt i T.length with h | h
  · exact tm_mkSeries (Nat.succ_le_succ h)
  · rw [tm_of_le _ (by simp [addTop]; omega), tm_of_le T h.le, Subgroup.map_bot]

theorem addTop_factor_zero {N : Subgroup G} [N.Normal] (T : Series N) :
    FactorIso (tm (addTop T) 0) (tm (addTop T) 1) (⊤ : Subgroup (G ⧸ N)) ⊥ := by
  rw [tm_zero, tm_addTop_succ, tm_zero, ← MonoidHom.range_eq_map, N.range_subtype]
  exact factorIso_congr (factorIso_comap (f := QuotientGroup.mk' N) (H' := ⊤) (K' := ⊥)
    (by simp) (normal_of_normal inferInstance)) (Subgroup.comap_top _)
    (by rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']) rfl rfl

theorem addTop_factor_succ {N : Subgroup G} {T : Series N} (hT : T.IsSubnormal) {i : ℕ}
    (h : i < T.length) : FactorIso (tm (addTop T) (i + 1)) (tm (addTop T) (i + 2))
      (tm T i) (tm T (i + 1)) := by
  rw [tm_addTop_succ, tm_addTop_succ]
  exact factorIso_symm (factorIso_map_injective N.subtype_injective (isSubnormal_iff.1 hT i h))

theorem addTop_isSubnormal {N : Subgroup G} [N.Normal] {T : Series N} (hT : T.IsSubnormal) :
    (addTop T).IsSubnormal := isSubnormal_iff.2 fun
  | 0, _ => (addTop_factor_zero T).1
  | _ + 1, h => (addTop_factor_succ hT (Nat.lt_of_succ_lt_succ h)).1

/-- The series below the first step. -/
def tail (S : Series G) : Series (tm S 1) :=
  mkSeries (S.length - 1) (fun i => (tm S (i + 1)).subgroupOf (tm S 1)) (by simp)
    (by rw [tm_of_le S (show S.length ≤ S.length - 1 + 1 by omega)]; simp)
    fun i _ => Subgroup.comap_mono (tm_antitone S (by omega))

theorem tm_tail (S : Series G) (i : ℕ) :
    tm (tail S) i = (tm S (i + 1)).subgroupOf (tm S 1) := by
  rcases le_or_gt i (S.length - 1) with h | h
  · exact tm_mkSeries h
  · rw [tm_of_le (tail S) h.le, tm_of_le S (show S.length ≤ i + 1 by omega)]; simp

theorem tail_isSubnormal {S : Series G} (hS : S.IsSubnormal) : (tail S).IsSubnormal :=
  isSubnormal_iff.2 fun i h => by
    have h' : i + 1 < S.length := Nat.add_lt_of_lt_sub h
    rw [tm_tail, tm_tail, normal_iff]
    exact fun g hg k hk hk' => normal_iff.1 (isSubnormal_iff.1 hS _ h') g hg k hk hk'

theorem tail_factor {S : Series G} (hS : S.IsSubnormal) {i : ℕ} (h : i + 1 < S.length) :
    FactorIso (tm (tail S) i) (tm (tail S) (i + 1)) (tm S (i + 1)) (tm S (i + 2)) := by
  rw [tm_tail, tm_tail]
  exact factorIso_subgroupOf (tm_antitone S (by omega)) (isSubnormal_iff.1 hS _ h)

/-- The series of `G` spliced from series of `G ⧸ N` and of `N`. -/
def splice {N : Subgroup G} [N.Normal] (Q : Series (G ⧸ N)) (T : Series N) : Series G :=
  mkSeries (Q.length + T.length) (fun i => if i ≤ Q.length then (tm Q i).comap (QuotientGroup.mk' N)
    else (tm T (i - Q.length)).map N.subtype) (by simp)
    (by
      split_ifs with h
      · have h0 : T.length = 0 := by omega
        have : (⊤ : Subgroup N) = ⊥ := by rw [← tm_zero T, tm_of_le T h0.le]
        rw [h0, add_zero, tm_length, MonoidHom.comap_bot, QuotientGroup.ker_mk']
        rw [← N.range_subtype, MonoidHom.range_eq_map, this, Subgroup.map_bot]
      · simp)
    (fun i _ => by
      by_cases h : i + 1 ≤ Q.length
      · rw [ite_eq_left h, ite_eq_left (by omega)]; exact Subgroup.comap_mono (tm_antitone Q i.le_succ)
      · rw [ite_eq_right h]
        split_ifs with h'
        · refine (Subgroup.map_subtype_le _).trans fun x hx => ?_
          rw [show i = Q.length by omega, tm_length]
          exact (QuotientGroup.eq_one_iff x).2 hx
        · exact Subgroup.map_mono (tm_antitone T (by omega)))

theorem tm_splice_left {N : Subgroup G} [N.Normal] (Q : Series (G ⧸ N)) (T : Series N) {i : ℕ}
    (h : i ≤ Q.length) : tm (splice Q T) i = (tm Q i).comap (QuotientGroup.mk' N) :=
  (tm_mkSeries (by omega)).trans (ite_eq_left h)

theorem tm_splice_right {N : Subgroup G} [N.Normal] (Q : Series (G ⧸ N)) (T : Series N) (j : ℕ) :
    tm (splice Q T) (Q.length + j) = (tm T j).map N.subtype := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [add_zero, tm_splice_left Q T le_rfl, tm_length, MonoidHom.comap_bot,
      QuotientGroup.ker_mk', tm_zero, ← MonoidHom.range_eq_map, N.range_subtype]
  · rcases le_or_gt j T.length with h | h
    · refine (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans ?_)
      rw [Nat.add_sub_cancel_left]
    · rw [tm_of_le _ (show (splice Q T).length ≤ _ from Nat.add_le_add_left h.le _),
        tm_of_le T h.le, Subgroup.map_bot]

theorem splice_factor_left {N : Subgroup G} [N.Normal] {Q : Series (G ⧸ N)} (hQ : Q.IsSubnormal)
    (T : Series N) {i : ℕ} (h : i < Q.length) :
    FactorIso (tm (splice Q T) i) (tm (splice Q T) (i + 1)) (tm Q i) (tm Q (i + 1)) := by
  rw [tm_splice_left Q T h.le, tm_splice_left Q T h]
  exact factorIso_comap (by simp) (isSubnormal_iff.1 hQ i h)

theorem splice_factor_right {N : Subgroup G} [N.Normal] (Q : Series (G ⧸ N)) {T : Series N}
    (hT : T.IsSubnormal) {j : ℕ} (h : j < T.length) :
    FactorIso (tm (splice Q T) (Q.length + j)) (tm (splice Q T) (Q.length + j + 1))
      (tm T j) (tm T (j + 1)) := by
  rw [add_assoc, tm_splice_right, tm_splice_right]
  exact factorIso_symm (factorIso_map_injective N.subtype_injective (isSubnormal_iff.1 hT j h))

theorem splice_forall {N : Subgroup G} [N.Normal] {Q : Series (G ⧸ N)} {T : Series N}
    {p : ℕ → Prop} (h : ∀ i < Q.length, p i) (h' : ∀ j < T.length, p (Q.length + j)) :
    ∀ i < (splice Q T).length, p i := fun i hi => by
  rcases lt_or_ge i Q.length with hq | hq
  · exact h i hq
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
    exact h' j (Nat.lt_of_add_lt_add_left hi)

theorem splice_isSubnormal {N : Subgroup G} [N.Normal] {Q : Series (G ⧸ N)} {T : Series N}
    (hQ : Q.IsSubnormal) (hT : T.IsSubnormal) : (splice Q T).IsSubnormal :=
  isSubnormal_iff.2 (splice_forall (fun _ h => (splice_factor_left hQ T h).1)
    fun _ h => (splice_factor_right Q hT h).1)

theorem splice_factorsHave {P : ∀ (Q : Type u) [Group Q], Prop}
    (hP : ∀ (Q R : Type u) [Group Q] [Group R], Nonempty (Q ≃* R) → P Q → P R)
    {N : Subgroup G} [N.Normal] {Q : Series (G ⧸ N)} {T : Series N}
    (hQ : Q.FactorsHave P) (hT : T.FactorsHave P) : (splice Q T).FactorsHave P :=
  factorsHave_iff.2 (splice_forall
    (fun i h => factorHas_of_iso hP (factorIso_symm
      (splice_factor_left (isSubnormal_of_factorsHave hQ) T h)) (factorsHave_iff.1 hQ i h))
    fun j h => factorHas_of_iso hP (factorIso_symm
      (splice_factor_right Q (isSubnormal_of_factorsHave hT) h)) (factorsHave_iff.1 hT j h))

/-- The series that `S` induces on `H`. -/
def restrict (S : Series G) (H : Subgroup G) : Series H :=
  mkSeries S.length (fun i => (tm S i).subgroupOf H) (by simp) (by simp)
    fun i _ => Subgroup.comap_mono (tm_antitone S i.le_succ)

theorem tm_restrict (S : Series G) (H : Subgroup G) (i : ℕ) :
    tm (restrict S H) i = (tm S i).subgroupOf H := by
  rcases le_or_gt i S.length with h | h
  · exact tm_mkSeries h
  · rw [tm_of_le _ (show (restrict S H).length ≤ i from h.le), tm_of_le S h.le]; simp

theorem restrict_factor {S : Series G} (hS : S.IsSubnormal) (H : Subgroup G) {i : ℕ}
    (h : i < S.length) : FactorIso (tm (restrict S H) i) (tm (restrict S H) (i + 1))
      (tm S i ⊓ H) (tm S (i + 1) ⊓ H) := by
  rw [tm_restrict, tm_restrict, ← Subgroup.subgroupOf_map_subtype, ← Subgroup.subgroupOf_map_subtype]
  exact factorIso_map_injective H.subtype_injective (normal_iff.2 fun g hg k hk hk' =>
    normal_iff.1 (isSubnormal_iff.1 hS i h) g hg k hk hk')

theorem restrict_isSubnormal {S : Series G} (hS : S.IsSubnormal) (H : Subgroup G) :
    (restrict S H).IsSubnormal := isSubnormal_iff.2 fun _ h => (restrict_factor hS H h).1

theorem restrict_isNormal {S : Series G} (hS : S.IsNormal) (H : Subgroup G) :
    (restrict S H).IsNormal := isNormal_iff.2 fun i => by
  rw [tm_restrict]; exact normal_of_normal (isNormal_iff.1 hS i)

/-- The image of `S` under a surjective homomorphism. -/
def image (S : Series G) (f : G →* G') (hf : Function.Surjective f) : Series G' :=
  mkSeries S.length (fun i => (tm S i).map f) (by simp [Subgroup.map_top_of_surjective f hf])
    (by simp) fun i _ => Subgroup.map_mono (tm_antitone S i.le_succ)

theorem tm_image (S : Series G) (f : G →* G') (hf : Function.Surjective f) (i : ℕ) :
    tm (image S f hf) i = (tm S i).map f := by
  rcases le_or_gt i S.length with h | h
  · exact tm_mkSeries h
  · rw [tm_of_le _ (show (image S f hf).length ≤ i from h.le), tm_of_le S h.le, Subgroup.map_bot]

theorem image_isSubnormal {S : Series G} (hS : S.IsSubnormal) {f : G →* G'}
    (hf : Function.Surjective f) : (image S f hf).IsSubnormal := isSubnormal_iff.2 fun i h => by
  rw [tm_image, tm_image, normal_iff]
  rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩ _
  exact ⟨g * k * g⁻¹, normal_iff.1 (isSubnormal_iff.1 hS i h) g hg k hk
    (tm_antitone S i.le_succ hk), by simp⟩

theorem image_isNormal {S : Series G} (hS : S.IsNormal) {f : G →* G'}
    (hf : Function.Surjective f) : (image S f hf).IsNormal := isNormal_iff.2 fun i => by
  rw [tm_image]; exact (isNormal_iff.1 hS i).map f hf

theorem image_quotient_factor {S : Series G} (hS : S.IsSubnormal) (N : Subgroup G) [N.Normal]
    {i : ℕ} (h : i < S.length) :
    FactorIso (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
      (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1))
      (tm S i ⊔ N) (tm S (i + 1) ⊔ N) := by
  have hn := isSubnormal_iff.1 (image_isSubnormal hS (QuotientGroup.mk'_surjective N)) i h
  refine factorIso_symm (factorIso_congr (factorIso_comap (f := QuotientGroup.mk' N) (by simp) hn)
    ?_ ?_ rfl rfl) <;> rw [tm_image, Subgroup.comap_map_eq, QuotientGroup.ker_mk']

/-- The series `S` carried along an isomorphism. -/
def transport (S : Series G) (e : G ≃* G') : Series G' :=
  image S e.toMonoidHom (show Function.Surjective e.toMonoidHom from e.surjective)

theorem tm_transport (S : Series G) (e : G ≃* G') (i : ℕ) :
    tm (transport S e) i = (tm S i).map e.toMonoidHom := tm_image S _ _ i

theorem transport_factor {S : Series G} (hS : S.IsSubnormal) (e : G ≃* G') {i : ℕ}
    (h : i < S.length) : FactorIso (tm S i) (tm S (i + 1)) (tm (transport S e) i)
      (tm (transport S e) (i + 1)) := by
  rw [tm_transport, tm_transport]
  exact factorIso_map_injective (show Function.Injective e.toMonoidHom from e.injective)
    (isSubnormal_iff.1 hS i h)

theorem transport_equivalent {S : Series G} (hS : S.IsSubnormal) (e : G ≃* G') :
    S.Equivalent (transport S e) :=
  equivalent_of_param (T := transport S e) (Equiv.refl _) (Equiv.refl (Fin S.length))
    fun i => transport_factor hS e i.2

theorem transport_factorsHave {P : ∀ (Q : Type u) [Group Q], Prop}
    (hP : ∀ (Q R : Type u) [Group Q] [Group R], Nonempty (Q ≃* R) → P Q → P R)
    {A : Type u} [Group A] {S : Series G} (hS : S.FactorsHave P) (e : G ≃* A) :
    (transport S e).FactorsHave P := factorsHave_iff.2 fun i h =>
  factorHas_of_iso hP (transport_factor (isSubnormal_of_factorsHave hS) e h)
    (factorsHave_iff.1 hS i h)

end Constructions

end Arche.Lessons.GroupSeries.Tools
