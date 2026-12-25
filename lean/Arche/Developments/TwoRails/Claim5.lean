import Arche.Lessons.First.G1Infinity.TwoEnds

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim5

/-!
Certificate for the claim `m5` of `dev.geo.infinity.height.two-rails`, stated in the section "A
formula without exceptions".

From the certificates of the atoms: `flat P U` is the flat `P + U` of the affine space `X`,
`IsLine K F` says that `F = P + Kv` with `v ≠ 0`, `hatFlat K O F` is the completion of the flat `F` in
`ℙ(K × V)`, `hInf K V` is the set of the points at infinity, `HasDim S d` says that `S` is a flat of
the projective space with the dimension `d`, and `IsJoin A B J` that `J` is the smallest flat that
contains `A` and `B`.
-/

open Module LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Meet (flat self_mem_flat flat_eq_of_mem vsub_mem meet)
open Arche.Lessons.First.G1Infinity.Dimension
open Arche.Lessons.First.G1Infinity.Height
open Arche.Lessons.First.G1Infinity.TwoEnds (IsLine hatFlat_line)

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- Two lines are parallel: they have the same direction `U`. -/
def ParallelLines (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (F G : Set X) : Prop := ∃ (P Q : X) (U : Submodule K V), F = flat P U ∧ G = flat Q U

/-- Two sets lie in one plane `S + D` with `dim D = 2`. -/
def InOnePlane (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (F G : Set X) : Prop :=
  ∃ (S : X) (D : Submodule K V), finrank K D = 2 ∧ F ⊆ flat S D ∧ G ⊆ flat S D

theorem parallel_iff {P Q : X} {v w : V} :
    ParallelLines K (flat P (K ∙ v)) (flat Q (K ∙ w)) ↔ K ∙ v = K ∙ w := by
  constructor
  · rintro ⟨P', Q', U, h, h'⟩
    rw [Arche.Lessons.First.G1Affine.Meet.direction_unique h,
      Arche.Lessons.First.G1Affine.Meet.direction_unique h']
  · exact fun h => ⟨P, Q, K ∙ v, rfl, by rw [h]⟩

/-- Different lines with the same direction have no common point. -/
theorem not_meet_of_parallel {F G : Set X} (hne : F ≠ G) (h : ParallelLines K F G) :
    ¬ (F ∩ G).Nonempty := by
  obtain ⟨P, Q, U, rfl, rfl⟩ := h
  rintro ⟨R, hR⟩
  exact hne (by rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2])

/-- Different lines that meet have only one common point. -/
theorem single_of_meet {F G : Set X} (hF : IsLine K F) (hG : IsLine K G) (hne : F ≠ G) {R : X}
    (hR : R ∈ F ∩ G) : F ∩ G = {R} := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hR, fun S hS => by_contra fun h0 => hne ?_⟩
  have hu : S -ᵥ R ≠ (0 : V) := fun h => h0 (vsub_eq_zero_iff_eq.1 h)
  have span : ∀ {x : V}, S -ᵥ R ∈ K ∙ x → K ∙ (S -ᵥ R) = K ∙ x := by
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
    rw [← ha]
    exact Submodule.span_singleton_smul_eq
      (IsUnit.mk0 a fun h => hu (by rw [← ha, h, zero_smul])) x
  rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, ← span (vsub_mem hR.1 hS.1),
    ← span (vsub_mem hR.2 hS.2)]

/-- Two different lines lie in one plane exactly if they meet or are parallel. -/
theorem inOnePlane_iff {F G : Set X} (hF : IsLine K F) (hG : IsLine K G) (hne : F ≠ G) :
    InOnePlane K F G ↔ (F ∩ G).Nonempty ∨ ParallelLines K F G := by
  have hF' := hF
  have hG' := hG
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  obtain ⟨-, hJ, hdim, -⟩ := meet P Q (K ∙ v) (K ∙ w)
  obtain ⟨-, hmeet, hnot⟩ := hdim inferInstance inferInstance
  have dv := finrank_span_singleton (K := K) hv
  have dw := finrank_span_singleton (K := K) hw
  -- the intersection of two different directions is `0`
  have zero : K ∙ v ≠ K ∙ w → finrank K ↥((K ∙ v) ⊓ (K ∙ w)) = 0 := by
    intro hs
    have hlt : (K ∙ v) ⊓ (K ∙ w) < K ∙ v := inf_lt_left.2 fun hle =>
      hs (Submodule.eq_of_le_of_finrank_eq hle (by omega))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  constructor
  · rintro ⟨S, D, hD, h1, h2⟩
    by_contra! hcon
    rw [parallel_iff] at hcon
    have h3 := hnot (Set.not_nonempty_iff_eq_empty.2 hcon.1)
    have h4 := zero hcon.2
    -- the join would be contained in the plane
    have h5 := hJ.2 ⟨⟨S, D, rfl⟩, h1, h2⟩
    have hP := h5 (self_mem_flat P _)
    have : FiniteDimensional K D := .of_finrank_pos (by omega)
    have h6 : (K ∙ v) ⊔ (K ∙ w) ⊔ K ∙ (Q -ᵥ P) ≤ D := fun u hu => by
      simpa using vsub_mem hP (h5 ⟨u, hu, rfl⟩)
    have h7 := Submodule.finrank_mono h6
    omega
  · intro h
    refine ⟨P, _, ?_, hJ.1.2.1, hJ.1.2.2⟩
    by_cases hm : (flat P (K ∙ v) ∩ flat Q (K ∙ w)).Nonempty
    · have h1 := hmeet hm
      have h2 := zero fun e => not_meet_of_parallel hne (parallel_iff.2 e) hm
      omega
    · have h1 := hnot hm
      have h2 := parallel_iff.1 (h.resolve_left hm)
      rw [← h2, inf_idem] at h1
      rw [← h2]
      omega

/-- The completions have a common point at infinity exactly if the lines are parallel. -/
theorem common_infinity_iff (O : X) {F G : Set X} (hF : IsLine K F) (hG : IsLine K G) :
    (∃ p ∈ hatFlat K O F ∩ hatFlat K O G, p ∈ hInf K V) ↔ ParallelLines K F G := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  have hP := line_infinity (K := K) O P hv
  have hQ := line_infinity (K := K) O Q hw
  rw [parallel_iff, ← atInfinity_eq_iff hv hw]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, h3⟩
    have e1 : p ∈ ({atInfinity K v hv} : Set _) := hP ▸ ⟨h1, h3⟩
    have e2 : p ∈ ({atInfinity K w hw} : Set _) := hQ ▸ ⟨h2, h3⟩
    exact e1.symm.trans e2
  · intro h
    have e1 : atInfinity K v hv ∈ hatFlat K O (flat P (K ∙ v)) ∩ hInf K V := hP ▸ rfl
    have e2 : atInfinity K v hv ∈ hatFlat K O (flat Q (K ∙ w)) ∩ hInf K V := hQ ▸ h
    exact ⟨_, ⟨e1.1, e2.1⟩, e1.2⟩

/-- The completions have a common point outside infinity exactly if the lines meet. -/
theorem common_finite_iff (O : X) {F G : Set X} (hF : IsLine K F) (hG : IsLine K G) :
    (∃ p ∈ hatFlat K O F ∩ hatFlat K O G, p ∉ hInf K V) ↔ (F ∩ G).Nonempty := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, h3⟩
    obtain ⟨R, -, rfl⟩ := (hat_bijOn O).surjOn h3
    exact ⟨R, hat_mem_hatFlat.1 h1, hat_mem_hatFlat.1 h2⟩
  · rintro ⟨R, h1, h2⟩
    exact ⟨hat K O R, ⟨hat_mem_hatFlat.2 h1, hat_mem_hatFlat.2 h2⟩, hat_not_mem_hInf O R⟩

/-- For two different projective lines: a common point is the only one, and then the join is a plane;
without a common point the join has the dimension 3. -/
theorem projective_lines {W : Type*} [AddCommGroup W] [Module K W] {A B J : Set (ℙ K W)}
    (hA : HasDim A 1) (hB : HasDim B 1) (hne : A ≠ B) (hJ : IsJoin A B J) :
    ((A ∩ B).Nonempty → HasDim (A ∩ B) 0 ∧ HasDim J 2) ∧
    (A ∩ B = ∅ → HasDim (A ∩ B) (-1) ∧ HasDim J 3) := by
  obtain ⟨s, j, hs, hj, h⟩ := dimension_formula hA hB hJ
  have hempty : HasDim (∅ : Set (ℙ K W)) (-1) := by
    refine ⟨⊥, ?_, inferInstance, by simp⟩
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨w, hw, h0, -⟩
    exact hw ((Submodule.mem_bot K).1 h0)
  constructor
  · intro hmeet
    -- the intersection is not empty and smaller than the line `A`
    obtain ⟨U, rfl, _, hU⟩ := hA
    obtain ⟨U', rfl, _, hU'⟩ := hB
    have hs' := hs
    rw [inter_eq, hasDim_projFlat] at hs'
    have hlt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun hle => hne
      (congrArg projFlat (Submodule.eq_of_le_of_finrank_eq hle (by omega))) : U ⊓ U' < U)
    have h0 : s ≠ -1 := by
      rintro rfl
      obtain ⟨T, hT, _, hT'⟩ := hs
      obtain rfl : T = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
      rw [hT] at hmeet
      obtain ⟨_, w, hw, h0, -⟩ := hmeet
      exact hw ((Submodule.mem_bot K).1 h0)
    obtain rfl : s = 0 := by omega
    obtain rfl : j = 2 := by omega
    exact ⟨hs, hj⟩
  · intro h0
    rw [h0] at hs ⊢
    obtain rfl := hs.unique hempty
    obtain rfl : j = 3 := by omega
    exact ⟨hempty, hj⟩

/-- The claim `m5`: `F` and `G` are two different lines in an affine space `X` of dimension 3, and
`J` is the join of their completions. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (hV : finrank K V = 3) (O : X) (F G : Set X) (hF : IsLine K F) (hG : IsLine K G) (hne : F ≠ G) :
    -- the completions have a join, and it is unique
    (∃! J, IsJoin (hatFlat K O F) (hatFlat K O G) J) ∧
    ∀ J, IsJoin (hatFlat K O F) (hatFlat K O G) J →
      -- if the lines cross in a point or are parallel, the completions have exactly one common point
      -- (`s = 0`), the join is a plane (`j = 2`), and the common point is at infinity exactly if the
      -- lines are parallel
      ((∃ R, F ∩ G = {R}) ∨ ParallelLines K F G →
        ∃ p, hatFlat K O F ∩ hatFlat K O G = {p} ∧ HasDim (hatFlat K O F ∩ hatFlat K O G) 0 ∧
          HasDim J 2 ∧ (p ∈ hInf K V ↔ ParallelLines K F G)) ∧
      -- if they are not in one plane, the completions have no common point (`s = -1`), and the join
      -- is the whole space (`j = 3`)
      (¬ InOnePlane K F G →
        hatFlat K O F ∩ hatFlat K O G = ∅ ∧ HasDim (hatFlat K O F ∩ hatFlat K O G) (-1) ∧
          J = Set.univ ∧ HasDim J 3) ∧
      -- and one of these cases occurs: the lines are in one plane exactly if they cross or are parallel
      (InOnePlane K F G ↔ (∃ R, F ∩ G = {R}) ∨ ParallelLines K F G) := by
  have hA : HasDim (hatFlat K O F) 1 := by
    obtain ⟨P, v, hv, rfl⟩ := hF
    exact hatFlat_line O P hv
  have hB : HasDim (hatFlat K O G) 1 := by
    obtain ⟨P, v, hv, rfl⟩ := hG
    exact hatFlat_line O P hv
  have hAB : hatFlat K O F ≠ hatFlat K O G := by
    intro h
    obtain ⟨P, v, hv, rfl⟩ := hF
    obtain ⟨Q, w, hw, rfl⟩ := hG
    exact hne (hatFlat_injOn O ⟨P, _, rfl⟩ ⟨Q, _, rfl⟩ h)
  have hcross : (∃ R, F ∩ G = {R}) ↔ (F ∩ G).Nonempty :=
    ⟨fun ⟨R, h⟩ => h ▸ Set.singleton_nonempty R, fun ⟨R, h⟩ => ⟨R, single_of_meet hF hG hne h⟩⟩
  have hplane := inOnePlane_iff hF hG hne
  have hinf := common_infinity_iff O hF hG
  have hfin := common_finite_iff O hF hG
  rw [hcross]
  refine ⟨?_, fun J hJ => ⟨fun h => ?_, fun h => ?_, hplane⟩⟩
  · obtain ⟨U, hU, -⟩ := hA
    obtain ⟨U', hU', -⟩ := hB
    rw [hU, hU']
    exact ⟨_, join_eq U U', fun J hJ => hJ.unique (join_eq U U')⟩
  · have hm : (hatFlat K O F ∩ hatFlat K O G).Nonempty := by
      rcases h with h | h
      · obtain ⟨p, hp, -⟩ := hfin.2 h
        exact ⟨p, hp⟩
      · obtain ⟨p, hp, -⟩ := hinf.2 h
        exact ⟨p, hp⟩
    obtain ⟨h0, h2⟩ := (projective_lines hA hB hAB hJ).1 hm
    obtain ⟨p, hp⟩ := hasDim_zero_iff.1 h0
    refine ⟨p, hp, h0, h2, ?_⟩
    rw [← hinf, hp]
    simp
  · have h0 : hatFlat K O F ∩ hatFlat K O G = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => h (hplane.2 ?_)
      by_cases hp' : p ∈ hInf K V
      · exact Or.inr (hinf.1 ⟨p, hp, hp'⟩)
      · exact Or.inl (hfin.1 ⟨p, hp, hp'⟩)
    obtain ⟨h1, h3⟩ := (projective_lines hA hB hAB hJ).2 h0
    refine ⟨h0, h1, ?_, h3⟩
    -- the space `K × V` has the dimension 4
    have : FiniteDimensional K V := .of_finrank_pos (by omega)
    have hW : finrank K (K × V) = 4 := by rw [finrank_prod, finrank_self, hV]
    obtain ⟨T, rfl, _, hT⟩ := h3
    obtain rfl : T = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    refine Set.eq_univ_of_forall fun p => ?_
    induction p using Projectivization.ind with
    | h w hw => exact (mk_mem hw).2 Submodule.mem_top

end Arche.Developments.TwoRails.Claim5
