import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Affine.Meet

/-!
How two flats lie to each other (`geo.affine.meet.proof`), and two skew lines
(`geo.affine.false-disjoint-parallel.witness`).

An affine space `X` with the direction `V` over a field `K` is Mathlib's `AddTorsor V X`;
`v +ᵥ P` is the point `P + v` and `Q -ᵥ P` is the vector `Q - P`.
-/

open Module

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The flat `P + W`, the set of the points `P + w` with `w ∈ W`. -/
def flat (P : X) (W : Submodule K V) : Set X := {Q | ∃ w ∈ W, Q = w +ᵥ P}

/-- `F` is a flat: `F = P + W` for a point `P` and a subspace `W`. A flat is never empty. -/
def IsFlat (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (F : Set X) : Prop := ∃ (P : X) (W : Submodule K V), F = flat P W

/-- Two flats with the directions `U` and `W` are parallel if one of the directions contains the
other. By `direction_unique` the direction depends only on the flat as a set. -/
def Parallel (U W : Submodule K V) : Prop := U ≤ W ∨ W ≤ U

/-- The direction `U + W + K(Q - P)` of the join of `P + U` and `Q + W`. -/
def joinDir (P Q : X) (U W : Submodule K V) : Submodule K V := U ⊔ W ⊔ K ∙ (Q -ᵥ P)

theorem mem_flat {P Q : X} {W : Submodule K V} : Q ∈ flat P W ↔ Q -ᵥ P ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [vadd_vsub]
  · exact fun h => ⟨Q -ᵥ P, h, (vsub_vadd Q P).symm⟩

theorem self_mem_flat (P : X) (W : Submodule K V) : P ∈ flat P W :=
  ⟨0, W.zero_mem, (zero_vadd V P).symm⟩

/-- Differences of points of a flat lie in its direction. -/
theorem vsub_mem {P Q R : X} {W : Submodule K V} (hQ : Q ∈ flat P W) (hR : R ∈ flat P W) :
    R -ᵥ Q ∈ W := by
  rw [← vsub_sub_vsub_cancel_right R Q P]
  exact W.sub_mem (mem_flat.1 hR) (mem_flat.1 hQ)

/-- If `R ∈ P + W`, then `P + W = R + W`. -/
theorem flat_eq_of_mem {P R : X} {W : Submodule K V} (hR : R ∈ flat P W) :
    flat P W = flat R W := by
  ext S
  refine ⟨fun hS => mem_flat.2 (vsub_mem hR hS), fun hS => mem_flat.2 ?_⟩
  rw [← vsub_add_vsub_cancel S R P]
  exact W.add_mem (mem_flat.1 hS) (mem_flat.1 hR)

/-- The direction is determined by the flat as a set. -/
theorem direction_unique {P Q : X} {U W : Submodule K V} (h : flat P U = flat Q W) : U = W := by
  have key : ∀ {P Q : X} {U W : Submodule K V}, flat P U = flat Q W → U ≤ W := by
    intro P Q U W h u hu
    have h1 : u +ᵥ P ∈ flat Q W := h ▸ ⟨u, hu, rfl⟩
    have h2 : P ∈ flat Q W := h ▸ self_mem_flat P U
    simpa using vsub_mem h2 h1
  exact le_antisymm (key h) (key h.symm)

/-- Step 1, first half: `P + u = Q + w` says `u - w = Q - P`, and `-w` runs through `W`. -/
theorem common_point_iff (P Q : X) (U W : Submodule K V) :
    (flat P U ∩ flat Q W).Nonempty ↔ Q -ᵥ P ∈ U ⊔ W := by
  have eqn : ∀ u w : V, u +ᵥ P = w +ᵥ Q ↔ u - w = Q -ᵥ P := by
    intro u w
    rw [← vsub_eq_zero_iff_eq, vadd_vsub_vadd_comm, ← neg_vsub_eq_vsub_rev Q P, ← sub_eq_add_neg,
      sub_eq_zero]
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨R, ⟨u, hu, rfl⟩, ⟨w, hw, h⟩⟩
    exact ⟨u, hu, -w, W.neg_mem hw, by rw [← sub_eq_add_neg, (eqn u w).1 h]⟩
  · rintro ⟨u, hu, w, hw, h⟩
    exact ⟨u +ᵥ P, ⟨u, hu, rfl⟩, -w, W.neg_mem hw, (eqn u (-w)).2 (by rw [sub_neg_eq_add, h])⟩

/-- Step 1, second half: from a common point `R` the intersection is `R + (U ∩ W)`. -/
theorem inter_eq {P Q R : X} {U W : Submodule K V} (hF : R ∈ flat P U) (hG : R ∈ flat Q W) :
    flat P U ∩ flat Q W = flat R (U ⊓ W) := by
  rw [flat_eq_of_mem hF, flat_eq_of_mem hG]
  ext S
  simp only [Set.mem_inter_iff, mem_flat, Submodule.mem_inf]

/-- Step 2: `P + (U + W + K(Q - P))` is the smallest flat that contains `P + U` and `Q + W`. -/
theorem join_isLeast (P Q : X) (U W : Submodule K V) :
    IsLeast {H : Set X | IsFlat K H ∧ flat P U ⊆ H ∧ flat Q W ⊆ H}
      (flat P (joinDir P Q U W)) := by
  have hU : U ≤ joinDir P Q U W := le_sup_left.trans le_sup_left
  have hW : W ≤ joinDir P Q U W := le_sup_right.trans le_sup_left
  have hQ : Q -ᵥ P ∈ joinDir P Q U W :=
    (le_sup_right : K ∙ (Q -ᵥ P) ≤ _) (Submodule.mem_span_singleton_self _)
  refine ⟨⟨⟨P, _, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hU hu, rfl⟩
  · -- `Q + w = P + ((Q - P) + w)`
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w + (Q -ᵥ P), add_mem (hW hw) hQ, ?_⟩
    rw [add_vadd, vsub_vadd]
  · rintro H ⟨⟨S, D, rfl⟩, hF, hG⟩
    have hP : P ∈ flat S D := hF (self_mem_flat P U)
    -- the direction of `H` contains all differences of its points
    have h1 : U ≤ D := fun u hu => by simpa using vsub_mem hP (hF ⟨u, hu, rfl⟩)
    have h2 : W ≤ D := fun w hw => by
      simpa using vsub_mem (hG (self_mem_flat Q W)) (hG ⟨w, hw, rfl⟩)
    have h3 : Q -ᵥ P ∈ D := vsub_mem hP (hG (self_mem_flat Q W))
    have hT : joinDir P Q U W ≤ D :=
      sup_le (sup_le h1 h2) ((Submodule.span_singleton_le_iff_mem _ _).2 h3)
    rw [flat_eq_of_mem hP]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hT hv, rfl⟩

/-- The linear map `U × W → V`, `(u, w) ↦ u - w`. -/
def diffMap (U W : Submodule K V) : (U × W) →ₗ[K] V :=
  U.subtype ∘ₗ LinearMap.fst K U W - W.subtype ∘ₗ LinearMap.snd K U W

theorem diffMap_apply (U W : Submodule K V) (x : U × W) : diffMap U W x = (x.1 : V) - x.2 := rfl

/-- Step 3, first half: rank and nullity for `(u, w) ↦ u - w`, whose image is `U + W` and whose
kernel consists of the pairs `(u, u)` with `u ∈ U ∩ W`. -/
theorem finrank_sum (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    finrank K ↥(U ⊔ W) + finrank K ↥(U ⊓ W) = finrank K U + finrank K W := by
  have image : LinearMap.range (diffMap U W) = U ⊔ W := by
    ext v
    rw [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.1.2, -x.2, W.neg_mem x.2.2, by rw [diffMap_apply, sub_eq_add_neg]⟩
    · rintro ⟨u, hu, w, hw, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨-w, W.neg_mem hw⟩), by simp [diffMap_apply]⟩
  let e : ↥(U ⊓ W) ≃ₗ[K] LinearMap.ker (diffMap U W) :=
    { toFun := fun u => ⟨(⟨u, u.2.1⟩, ⟨u, u.2.2⟩), by simp [LinearMap.mem_ker, diffMap_apply]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x.1.1, x.1.1.2, by
        have h : (x.1.1 : V) = x.1.2 := sub_eq_zero.1 (LinearMap.mem_ker.1 x.2)
        rw [h]; exact x.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by
        have h : (x.1.1 : V) = x.1.2 := sub_eq_zero.1 (LinearMap.mem_ker.1 x.2)
        exact Subtype.ext (Prod.ext rfl (Subtype.ext h)) }
  rw [← image, e.finrank_eq, LinearMap.finrank_range_add_finrank_ker, finrank_prod]

/-- Step 3, second half: a basis of `S` together with a vector `x ∉ S` is a basis of `S + Kx`. -/
theorem finrank_add_line (S : Submodule K V) [FiniteDimensional K S] {x : V} (hx : x ∉ S) :
    finrank K ↥(S ⊔ K ∙ x) = finrank K S + 1 := by
  let b := finBasis K S
  let c : Fin (finrank K S) → V := fun i => b i
  have hspan : Submodule.span K (Set.range c) = S := by
    have h : Set.range c = S.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
    rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hc : LinearIndependent K c := b.linearIndependent.map' S.subtype S.ker_subtype
  have hli : LinearIndependent K (Fin.cons x c : Fin (finrank K S + 1) → V) :=
    linearIndependent_finCons.2 ⟨hc, by rwa [hspan]⟩
  have h := finrank_span_eq_card hli
  rwa [Fin.range_cons, Submodule.span_insert, hspan, sup_comm, Fintype.card_fin] at h

theorem finite_joinDir (P Q : X) (U W : Submodule K V) [FiniteDimensional K U]
    [FiniteDimensional K W] : FiniteDimensional K (joinDir P Q U W) := by
  unfold joinDir; infer_instance

/-- Step 3, flats with a common point: `T = U + W`. -/
theorem finrank_join_of_meet {P Q : X} {U W : Submodule K V} [FiniteDimensional K U]
    [FiniteDimensional K W] (h : (flat P U ∩ flat Q W).Nonempty) :
    finrank K (joinDir P Q U W) + finrank K ↥(U ⊓ W) = finrank K U + finrank K W := by
  have hT : joinDir P Q U W = U ⊔ W := sup_eq_left.2
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((common_point_iff P Q U W).1 h))
  rw [hT, finrank_sum]

/-- Step 3, flats without a common point. -/
theorem finrank_join_of_not_meet {P Q : X} {U W : Submodule K V} [FiniteDimensional K U]
    [FiniteDimensional K W] (h : ¬ (flat P U ∩ flat Q W).Nonempty) :
    finrank K (joinDir P Q U W) + finrank K ↥(U ⊓ W) = finrank K U + finrank K W + 1 := by
  have hT := finrank_add_line (U ⊔ W) (fun hx => h ((common_point_iff P Q U W).2 hx))
  have := finrank_sum U W
  unfold joinDir
  omega

/-- Step 4, first half: if `U + W = V`, the flats meet. -/
theorem meet_of_sup_eq_top (P Q : X) {U W : Submodule K V} (h : U ⊔ W = ⊤) :
    (flat P U ∩ flat Q W).Nonempty :=
  (common_point_iff P Q U W).2 (h ▸ Submodule.mem_top)

/-- Step 4, second half: a line and a hyperplane that are not parallel meet in one point. -/
theorem line_hyperplane [FiniteDimensional K V] (P Q : X) {U W : Submodule K V}
    (hU : finrank K U = 1) (hW : finrank K W + 1 = finrank K V) :
    Parallel U W ∨ ∃! R, R ∈ flat P U ∩ flat Q W := by
  refine or_iff_not_imp_left.2 fun hpar => ?_
  have hUW : ¬ U ≤ W := fun h => hpar (Or.inl h)
  -- `U ∩ W` is a proper subspace of the line `U`
  have hinf : U ⊓ W = ⊥ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 hUW)
    exact Submodule.finrank_eq_zero.1 (by omega)
  -- `U + W` is larger than the hyperplane `W`
  have hsup : U ⊔ W = ⊤ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 hUW)
    have hle := Submodule.finrank_le (U ⊔ W)
    exact Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨R, hR⟩ := meet_of_sup_eq_top P Q hsup
  refine ⟨R, hR, fun S hS => ?_⟩
  have hS' : S ∈ flat P U ∩ flat Q W := hS
  rw [inter_eq hR.1 hR.2, hinf, mem_flat, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hS'
  exact hS'

end

/-- `geo.affine.meet.proof`: all four parts for the flats `F = P + U` and `G = Q + W`. Dimensions
are written with sums, so that no subtraction of natural numbers occurs. -/
theorem meet {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (P Q : X) (U W : Submodule K V) :
    -- (a)
    (((flat P U ∩ flat Q W).Nonempty ↔ Q -ᵥ P ∈ U ⊔ W) ∧
      ((flat P U ∩ flat Q W).Nonempty → ∃ R, flat P U ∩ flat Q W = flat R (U ⊓ W))) ∧
    -- (b)
    IsLeast {H : Set X | IsFlat K H ∧ flat P U ⊆ H ∧ flat Q W ⊆ H}
      (flat P (U ⊔ W ⊔ K ∙ (Q -ᵥ P))) ∧
    -- (c)
    (FiniteDimensional K U → FiniteDimensional K W →
      FiniteDimensional K ↥(U ⊔ W ⊔ K ∙ (Q -ᵥ P)) ∧
      ((flat P U ∩ flat Q W).Nonempty →
        finrank K ↥(U ⊔ W ⊔ K ∙ (Q -ᵥ P)) + finrank K ↥(U ⊓ W) = finrank K U + finrank K W) ∧
      (¬ (flat P U ∩ flat Q W).Nonempty →
        finrank K ↥(U ⊔ W ⊔ K ∙ (Q -ᵥ P)) + finrank K ↥(U ⊓ W) =
          finrank K U + finrank K W + 1)) ∧
    -- (d)
    ((U ⊔ W = ⊤ → (flat P U ∩ flat Q W).Nonempty) ∧
      (FiniteDimensional K V → finrank K U = 1 → finrank K W + 1 = finrank K V →
        (U ≤ W ∨ W ≤ U) ∨ ∃! R, R ∈ flat P U ∩ flat Q W)) :=
  ⟨⟨common_point_iff P Q U W, fun ⟨R, hR⟩ => ⟨R, inter_eq hR.1 hR.2⟩⟩, join_isLeast P Q U W,
    fun _ _ => ⟨finite_joinDir P Q U W, finrank_join_of_meet, finrank_join_of_not_meet⟩,
    meet_of_sup_eq_top P Q, fun _ => line_hyperplane P Q⟩

/-! ### Two skew lines -/

/-- `geo.affine.false-disjoint-parallel.witness`, first part: over any field `K`, the lines
`F = Ke₁` and `G = e₃ + Ke₂` of `K³` have no common point and are not parallel; in the language of
`meet`, the vector `e₃` is not in `Ke₁ + Ke₂`. So the claim that disjoint flats are parallel is
false in `K³`. -/
theorem skew_lines (K : Type*) [Field K] :
    let e : Fin 3 → (Fin 3 → K) := fun i => Pi.single i 1
    let F : Set (Fin 3 → K) := flat 0 (K ∙ e 0)
    let G : Set (Fin 3 → K) := flat (e 2) (K ∙ e 1)
    (∀ x ∈ F, x 2 = 0) ∧ (∀ x ∈ G, x 2 = 1) ∧ F ∩ G = ∅ ∧
    finrank K (K ∙ e 0) = 1 ∧ finrank K (K ∙ e 1) = 1 ∧ K ∙ e 0 ≠ K ∙ e 1 ∧
    ¬ Parallel (K ∙ e 0) (K ∙ e 1) ∧
    e 2 ∉ (K ∙ e 0) ⊔ (K ∙ e 1) ∧
    ¬ ∀ (P Q : Fin 3 → K) (U W : Submodule K (Fin 3 → K)),
      flat P U ∩ flat Q W = ∅ → Parallel U W := by
  intro e F G
  have hF : ∀ x ∈ F, x 2 = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [e]
  have hG : ∀ x ∈ G, x 2 = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [e]
  have hFG : F ∩ G = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    zero_ne_one ((hF x hx.1).symm.trans (hG x hx.2))
  have h0 : e 0 ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have h1 : e 1 ≠ 0 := fun h => by simpa [e] using congrFun h 1
  have d0 := finrank_span_singleton (K := K) h0
  have d1 := finrank_span_singleton (K := K) h1
  have hne : K ∙ e 0 ≠ K ∙ e 1 := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self (e 0))
    simpa [e] using congrFun hc 0
  -- different subspaces of dimension 1: neither contains the other
  have hpar : ¬ Parallel (K ∙ e 0) (K ∙ e 1) := by
    rintro (h | h)
    · exact hne (Submodule.eq_of_le_of_finrank_eq h (d0.trans d1.symm))
    · exact hne (Submodule.eq_of_le_of_finrank_eq h (d1.trans d0.symm)).symm
  refine ⟨hF, hG, hFG, d0, d1, hne, hpar, fun h => ?_, fun h => hpar (h _ _ _ _ hFG)⟩
  have := (common_point_iff (0 : Fin 3 → K) (e 2) (K ∙ e 0) (K ∙ e 1)).2 (by simpa using h)
  exact this.ne_empty hFG

/-- `geo.affine.false-disjoint-parallel.witness`, "What is true": flats whose directions span the
space have a common point; two lines in a plane without a common point are parallel, that is, they
have the same direction; a line that does not meet a hyperplane is parallel to it. -/
theorem what_is_true {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (P Q : X) (U W : Submodule K V) :
    (U ⊔ W = ⊤ → flat P U ∩ flat Q W ≠ ∅) ∧
    (finrank K V = 2 → finrank K U = 1 → finrank K W = 1 → flat P U ∩ flat Q W = ∅ → U = W) ∧
    (FiniteDimensional K V → finrank K U = 1 → finrank K W + 1 = finrank K V →
      flat P U ∩ flat Q W = ∅ → Parallel U W) := by
  refine ⟨fun h => (meet_of_sup_eq_top P Q h).ne_empty, fun hV hU hW hd => ?_,
    fun _ hU hW hd => ?_⟩
  · have : FiniteDimensional K V := .of_finrank_pos (by omega)
    by_contra hne
    -- different directions span the plane
    have hlt : W < U ⊔ W := right_lt_sup.2 fun h =>
      hne (Submodule.eq_of_le_of_finrank_eq h (hU.trans hW.symm))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_le (U ⊔ W)
    exact (meet_of_sup_eq_top P Q (Submodule.eq_top_of_finrank_eq (by omega))).ne_empty hd
  · refine (line_hyperplane P Q hU hW).resolve_right ?_
    rintro ⟨R, hR, -⟩
    exact Set.notMem_empty R (hd ▸ hR)

end Arche.Lessons.First.G1Affine.Meet
