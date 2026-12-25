import Arche.Lessons.First.G1Infinity.Height
import Mathlib.LinearAlgebra.Ray
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
The plane with two ends for each line (`geo.infinity.false-two-ends.witness`).

The plane is `ℝ × ℝ`, as an affine space over itself: `v +ᵥ P` is `v + P`. A direction in which one
can run along a line is a vector `v ≠ 0` up to a positive factor. This is Mathlib's `Module.Ray`:
`rayOfNeZero ℝ v hv = rayOfNeZero ℝ w hw` says that `r v = s w` for numbers `r, s > 0`.
-/

namespace Arche.Lessons.First.G1Infinity.TwoEnds

open Module LinearAlgebra.Projectivization Dimension Height
open G1Affine.Meet (flat mem_flat self_mem_flat flat_eq_of_mem direction_unique vsub_mem
  finrank_add_line)

/-- `F` is a line: `F = P + Kv` with `v ≠ 0`. -/
def IsLine (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (F : Set X) : Prop := ∃ (P : X) (v : V), v ≠ 0 ∧ F = flat P (K ∙ v)

/-- The plane `ℝ²`. -/
abbrev Plane := ℝ × ℝ

/-- The plane together with the new points: a new point for each direction of running. -/
abbrev Extended := Plane ⊕ Module.Ray ℝ Plane

/-- The directions in which one can run along `F`: those of the vectors `v ≠ 0` such that the point
`P + tv` stays on `F` for each point `P` of `F` and each time `t ≥ 0`. -/
def ends (F : Set Plane) : Set (Module.Ray ℝ Plane) :=
  {r | ∃ (v : Plane) (hv : v ≠ 0), (∀ P ∈ F, ∀ t : ℝ, 0 ≤ t → (t • v) +ᵥ P ∈ F) ∧
    r = rayOfNeZero ℝ v hv}

/-- The line `F` with its new points. -/
def extend (F : Set Plane) : Set Extended := Sum.inl '' F ∪ Sum.inr '' ends F

/-- The refuted claim: any two different lines, with their new points, have exactly one common
point. -/
def Claim : Prop :=
  ∀ F G : Set Plane, IsLine ℝ F → IsLine ℝ G → F ≠ G → ∃! p, p ∈ extend F ∩ extend G

/-- One can run along `P + ℝv` exactly in the directions of the vectors `w ≠ 0` in `ℝv`. -/
theorem run_iff (P : Plane) (v w : Plane) :
    (∀ Q ∈ flat P (ℝ ∙ v), ∀ t : ℝ, 0 ≤ t → (t • w) +ᵥ Q ∈ flat P (ℝ ∙ v)) ↔ w ∈ ℝ ∙ v := by
  constructor
  · intro h
    simpa using mem_flat.1 (h P (self_mem_flat P _) 1 zero_le_one)
  · intro h Q hQ t _
    rw [flat_eq_of_mem hQ]
    exact ⟨t • w, Submodule.smul_mem _ t h, rfl⟩

/-- The directions of `v` and `-v` are different. -/
theorem ray_ne_neg {v : Plane} (hv : v ≠ 0) :
    rayOfNeZero ℝ v hv ≠ rayOfNeZero ℝ (-v) (neg_ne_zero.2 hv) := by
  intro h
  obtain ⟨r, s, hr, hs, e⟩ := ((ray_eq_iff hv _).1 h).exists_pos hv (neg_ne_zero.2 hv)
  have e' : (r + s) • v = 0 := by rw [add_smul, e, smul_neg, neg_add_cancel]
  exact (smul_ne_zero (add_pos hr hs).ne' hv) e'

/-- The line `P + ℝv` gets two new points, the directions of `v` and of `-v`. -/
theorem ends_line (P : Plane) {v : Plane} (hv : v ≠ 0) :
    ends (flat P (ℝ ∙ v)) = {rayOfNeZero ℝ v hv, rayOfNeZero ℝ (-v) (neg_ne_zero.2 hv)} := by
  ext r
  constructor
  · rintro ⟨w, hw, h, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ((run_iff P v w).1 h)
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · right
      refine (ray_eq_iff hw _).2 (Or.inr (Or.inr ⟨1, -a, one_pos, neg_pos.2 ha, ?_⟩))
      rw [one_smul, neg_smul_neg]
    · exact absurd (zero_smul ℝ v) hw
    · left
      exact ray_pos_smul hv ha hw
  · rintro (rfl | rfl)
    · exact ⟨v, hv, (run_iff P v v).2 (Submodule.mem_span_singleton_self v), rfl⟩
    · exact ⟨-v, neg_ne_zero.2 hv,
        (run_iff P v (-v)).2 (neg_mem (Submodule.mem_span_singleton_self v)), rfl⟩

/-- The common points of two extended lines are the old common points and the common ends. -/
theorem extend_inter (F G : Set Plane) :
    extend F ∩ extend G = Sum.inl '' (F ∩ G) ∪ Sum.inr '' (ends F ∩ ends G) := by
  ext p
  rcases p with p | r <;> simp [extend]

/-- The line `y = c` is `(0, c) + ℝ(1, 0)`. -/
theorem horizontal (c : ℝ) :
    {p : Plane | p.2 = c} = flat ((0, c) : Plane) (ℝ ∙ ((1, 0) : Plane)) := by
  ext ⟨x, y⟩
  rw [mem_flat, Submodule.mem_span_singleton]
  constructor
  · rintro (rfl : y = c)
    exact ⟨x, by ext <;> simp⟩
  · rintro ⟨a, ha⟩
    have h : a * 0 = y - c := congrArg Prod.snd ha
    rw [mul_zero] at h
    exact (sub_eq_zero.1 h.symm)

theorem e_ne_zero : ((1, 0) : Plane) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

/-- **geo.infinity.false-two-ends.witness**. The lines `y = 0` and `y = 1` have no common point in
`ℝ²`. With the new points they have exactly two common points, the directions of `(1, 0)` and of
`-(1, 0) = (-1, 0)`. So the claim is false, and there are two points that lie on two different
lines. -/
theorem two_ends :
    IsLine ℝ {p : Plane | p.2 = 0} ∧ IsLine ℝ {p : Plane | p.2 = 1} ∧
    {p : Plane | p.2 = 0} ∩ {p : Plane | p.2 = 1} = ∅ ∧
    extend {p | p.2 = 0} ∩ extend {p | p.2 = 1} =
      {Sum.inr (rayOfNeZero ℝ (1, 0) e_ne_zero),
        Sum.inr (rayOfNeZero ℝ (-(1, 0)) (neg_ne_zero.2 e_ne_zero))} ∧
    rayOfNeZero ℝ ((1, 0) : Plane) e_ne_zero ≠
      rayOfNeZero ℝ (-(1, 0)) (neg_ne_zero.2 e_ne_zero) ∧
    ¬ Claim := by
  have l0 : IsLine ℝ {p : Plane | p.2 = 0} := ⟨_, _, e_ne_zero, horizontal 0⟩
  have l1 : IsLine ℝ {p : Plane | p.2 = 1} := ⟨_, _, e_ne_zero, horizontal 1⟩
  have disjoint : {p : Plane | p.2 = 0} ∩ {p : Plane | p.2 = 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro p ⟨h0 : p.2 = 0, h1 : p.2 = 1⟩
    exact zero_ne_one (h0.symm.trans h1)
  have common : extend {p | p.2 = 0} ∩ extend {p | p.2 = 1} =
      {Sum.inr (rayOfNeZero ℝ (1, 0) e_ne_zero),
        Sum.inr (rayOfNeZero ℝ (-(1, 0)) (neg_ne_zero.2 e_ne_zero))} := by
    have e : ∀ c : ℝ, ends {p | p.2 = c} =
        {rayOfNeZero ℝ (1, 0) e_ne_zero, rayOfNeZero ℝ (-(1, 0)) (neg_ne_zero.2 e_ne_zero)} := by
      intro c
      rw [horizontal c]
      exact ends_line _ e_ne_zero
    rw [extend_inter, disjoint, e, e, Set.inter_self, Set.image_empty, Set.empty_union,
      Set.image_pair]
  have different := ray_ne_neg e_ne_zero
  refine ⟨l0, l1, disjoint, common, different, fun claim => ?_⟩
  have hne : {p : Plane | p.2 = 0} ≠ {p : Plane | p.2 = 1} := by
    intro h
    have h1 : ((0, 0) : Plane) ∈ {p : Plane | p.2 = 1} := h ▸ (rfl : ((0, 0) : Plane).2 = 0)
    exact zero_ne_one (α := ℝ) h1
  have single := claim _ _ l0 l1 hne
  rw [common] at single
  exact different (Sum.inr_injective (single.unique (Or.inl rfl) (Or.inr rfl)))

/-- The gist of the witness: different lines that are parallel share both new points, and lines that
are not parallel have exactly one common point, which is a point of `ℝ²`. -/
theorem parallel_twice_others_once (P Q : Plane) {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) :
    (ℝ ∙ v = ℝ ∙ w → flat P (ℝ ∙ v) ≠ flat Q (ℝ ∙ w) →
      extend (flat P (ℝ ∙ v)) ∩ extend (flat Q (ℝ ∙ w)) =
        {Sum.inr (rayOfNeZero ℝ v hv), Sum.inr (rayOfNeZero ℝ (-v) (neg_ne_zero.2 hv))}) ∧
    (ℝ ∙ v ≠ ℝ ∙ w → ∃ R : Plane,
      extend (flat P (ℝ ∙ v)) ∩ extend (flat Q (ℝ ∙ w)) = {Sum.inl R}) := by
  constructor
  · intro h hne
    have disjoint : flat P (ℝ ∙ v) ∩ flat Q (ℝ ∙ w) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun R hR => hne ?_
      rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, h]
    rw [extend_inter, disjoint, ← h, ends_line P hv, ends_line Q hv, Set.inter_self,
      Set.image_empty, Set.empty_union, Set.image_pair]
  · intro h
    have hdim : finrank ℝ Plane = 2 := by rw [finrank_prod, finrank_self]
    have meets : (flat P (ℝ ∙ v) ∩ flat Q (ℝ ∙ w)).Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h0 => h ((G1Affine.Meet.what_is_true P Q _ _).2.1 hdim
        (finrank_span_singleton hv) (finrank_span_singleton hw) h0)
    obtain ⟨R, hR⟩ := meets
    -- a vector `u ≠ 0` in both directions would make them equal
    have zero : ∀ u, u ∈ ℝ ∙ v → u ∈ ℝ ∙ w → u = 0 := by
      intro u hu hu'
      by_contra h0
      have span : ∀ {x : Plane}, x ≠ 0 → u ∈ ℝ ∙ x → ℝ ∙ u = ℝ ∙ x := by
        intro x _ hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        exact Submodule.span_singleton_smul_eq
          (IsUnit.mk0 a fun ha => h0 (by rw [ha, zero_smul])) x
      exact h ((span hv hu).symm.trans (span hw hu'))
    have noEnds : ends (flat P (ℝ ∙ v)) ∩ ends (flat Q (ℝ ∙ w)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨a, ha, haF, rfl⟩, ⟨b, hb, hbG, hab⟩⟩
      obtain ⟨r, s, hr, hs, e⟩ := ((ray_eq_iff ha hb).1 hab).exists_pos ha hb
      refine smul_ne_zero hr.ne' ha (zero _ (Submodule.smul_mem _ r ((run_iff P v a).1 haF)) ?_)
      rw [e]
      exact Submodule.smul_mem _ s ((run_iff Q w b).1 hbG)
    refine ⟨R, ?_⟩
    have one : flat P (ℝ ∙ v) ∩ flat Q (ℝ ∙ w) = {R} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hR, fun S hS => ?_⟩
      exact vsub_eq_zero_iff_eq.1 (zero _ (vsub_mem hR.1 hS.1) (vsub_mem hR.2 hS.2))
    rw [extend_inter, one, noEnds, Set.image_empty, Set.union_empty, Set.image_singleton]

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The completed line `F̂` has the dimension 1. -/
theorem hatFlat_line (O P : X) {v : V} (hv : v ≠ 0) : HasDim (hatFlat K O (flat P (K ∙ v))) 1 := by
  have hl : level (K ∙ v) = K ∙ ((0, v) : K × V) := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_level.2 ⟨rfl, Submodule.mem_span_singleton_self v⟩))
    rintro ⟨t, u⟩ h
    obtain ⟨rfl, hu⟩ := mem_level.1 h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact Submodule.mem_span_singleton.2 ⟨a, by simp⟩
  have hP : lift K O P ∉ K ∙ ((0, v) : K × V) := by
    rw [← hl]
    exact fun h => one_ne_zero (mem_level.1 h).1
  rw [hatFlat_eq, hasDim_projFlat, cone, hl, sup_comm]
  have h := finrank_add_line _ hP
  rw [finrank_span_singleton (inf_ne_zero hv)] at h
  exact ⟨inferInstance, by rw [h]; norm_num⟩

/-- "What is true": let `X` be a plane over any field. If the two ends of each line are taken as one
point, that is, in the projective completion of `X`, any two different lines have exactly one common
point. The vectors `v` and `-v` give the same point at infinity. -/
theorem what_is_true (hV : finrank K V = 2) (O : X) :
    (∀ F G : Set X, IsLine K F → IsLine K G → F ≠ G →
      ∃! p, p ∈ hatFlat K O F ∩ hatFlat K O G) ∧
    ∀ (v : V) (hv : v ≠ 0), atInfinity K v hv = atInfinity K (-v) (neg_ne_zero.2 hv) := by
  constructor
  · rintro _ _ ⟨P, v, hv, rfl⟩ ⟨Q, w, hw, rfl⟩ hne
    have : FiniteDimensional K V := .of_finrank_pos (by omega)
    have hW : (finrank K (K × V) : ℤ) = 2 + 1 := by
      rw [finrank_prod, finrank_self, hV]; norm_num
    have hF := hatFlat_line (K := K) O P hv
    have hG := hatFlat_line (K := K) O Q hw
    have hne' : hatFlat K O (flat P (K ∙ v)) ≠ hatFlat K O (flat Q (K ∙ w)) :=
      fun h => hne (hatFlat_injOn O ⟨P, _, rfl⟩ ⟨Q, _, rfl⟩ h)
    generalize hatFlat K O (flat P (K ∙ v)) = A at *
    generalize hatFlat K O (flat Q (K ∙ w)) = B at *
    -- the two lines meet, and their intersection is smaller than both
    have meets := meet_of_le hW hF hG (by norm_num)
    obtain ⟨U, rfl, _, hU⟩ := hF
    obtain ⟨U', rfl, _, hU'⟩ := hG
    have hlt : finrank K ↥(U ⊓ U') < finrank K U := by
      refine Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun hle => hne' ?_)
      exact congrArg projFlat (Submodule.eq_of_le_of_finrank_eq hle (by omega))
    have hs : HasDim (projFlat U ∩ projFlat U') 0 := by
      rw [inter_eq] at meets ⊢
      obtain ⟨_, x, hx, hxU, -⟩ := meets
      have : 0 < finrank K ↥(U ⊓ U') :=
        (Module.finrank_pos_iff_exists_ne_zero (R := K)).2
          ⟨⟨x, hxU⟩, fun h => hx (congrArg Subtype.val h)⟩
      exact hasDim_projFlat.2 ⟨inferInstance, by omega⟩
    obtain ⟨p, hp⟩ := hasDim_zero_iff.1 hs
    rw [hp]
    exact ⟨p, rfl, fun _ h => h⟩
  · intro v hv
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨-1, ?_⟩
    ext <;> simp

end

end Arche.Lessons.First.G1Infinity.TwoEnds
