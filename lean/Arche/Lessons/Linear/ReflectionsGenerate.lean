import Mathlib

namespace Arche.Lessons.Linear.ReflectionsGenerate

open Module Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Source: grp.linear.reflections-generate-orthogonal-groups. The fixed space is ker(I - A). -/
abbrev fixed (A : E ≃ₗᵢ[ℝ] E) := (ContinuousLinearMap.id ℝ E - A).ker

/-- Source: grp.linear.reflections-generate-orthogonal-groups. The proposed minimum length. -/
noncomputable def codim (A : E ≃ₗᵢ[ℝ] E) := finrank ℝ E - finrank ℝ (fixed A)

/-- Source: grp.linear.reflection-in-a-hyperplane. Use with nonzero normals.
Mathlib extends the operation to the zero normal by the identity. -/
noncomputable abbrev mirror (a : E) := (ℝ ∙ a)ᗮ.reflection

/-- Source: grp.linear.reflections-generate-orthogonal-groups. Ordered product, empty allowed. -/
noncomputable def mirrors (l : List E) := (l.map mirror).prod

omit [FiniteDimensional ℝ E] in
/-- Source: grp.linear.reflections-generate-orthogonal-groups. Delete any zero normals
allowed by Mathlib without changing the map. -/
private theorem clean (l : List E) :
    ∃ t : List E, 0 ∉ t ∧ t.length ≤ l.length ∧ mirrors l = mirrors t := by
  induction l with
  | nil => exact ⟨[], by simp, le_rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨t, ht, hlen, he⟩ := ih
    change ∃ t : List E, 0 ∉ t ∧ t.length ≤ (a :: l).length ∧ mirror a * mirrors l = mirrors t
    rw [he]
    by_cases ha : a = 0
    · have h : mirror a = 1 := by
        ext x
        apply reflection_mem_subspace_eq_self
        simp [ha]
      exact ⟨t, ht, hlen.trans (Nat.le_succ _), by rw [h, one_mul]⟩
    · exact ⟨a :: t, by simp [ht, Ne.symm ha], Nat.succ_le_succ hlen, rfl⟩

/-- Source: grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
Use the codimension induction in reflections_generate_dim_aux, which chooses a moved
vector perpendicular to the fixed space and uses the opposite sign for the normal. -/
theorem upper (A : E ≃ₗᵢ[ℝ] E) :
    ∃ l : List E, 0 ∉ l ∧ l.length ≤ codim A ∧ A = mirrors l := by
  have bound : finrank ℝ (fixed A)ᗮ ≤ codim A := by
    unfold codim
    have := (fixed A).finrank_add_finrank_orthogonal
    omega
  obtain ⟨l, hl, hA⟩ := A.reflections_generate_dim_aux bound
  obtain ⟨t, ht, hlen, he⟩ := clean l
  exact ⟨t, ht, hlen.trans hl, hA.trans he⟩

/-- Source: grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
Intersect one hyperplane at a time using the dimension formula instead of rank-nullity
for the simultaneous equations. -/
theorem lower (l : List E) (hl : 0 ∉ l) : codim (mirrors l) ≤ l.length := by
  induction l with
  | nil =>
    have h : fixed (mirrors ([] : List E)) = ⊤ := by
      apply top_unique
      intro x _
      exact sub_self x
    rw [codim, h, finrank_top, Nat.sub_self]
    exact le_rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hl
    specialize ih hl.2
    let W := fixed (mirrors l)
    let H := (ℝ ∙ a)ᗮ
    have inc : W ⊓ H ≤ fixed (mirrors (a :: l)) := by
      intro x hx
      have hw : mirrors l x = x := (sub_eq_zero.mp hx.1).symm
      change x - mirror a (mirrors l x) = 0
      rw [hw, H.reflection_mem_subspace_eq_self hx.2, sub_self]
    have dimH : 1 + finrank ℝ H = finrank ℝ E := by
      simpa only [finrank_span_singleton (Ne.symm hl.1)] using
        (ℝ ∙ a).finrank_add_finrank_orthogonal
    have h₁ := Submodule.finrank_mono inc
    have h₂ := W.finrank_sup_add_finrank_inf_eq H
    have h₃ := (W ⊔ H).finrank_le
    change finrank ℝ E - finrank ℝ W ≤ l.length at ih
    unfold codim
    rw [List.length_cons]
    omega

/-- Source: grp.linear.reflections-generate-orthogonal-groups. The exact length is attained. -/
theorem exactLength (A : E ≃ₗᵢ[ℝ] E) :
    ∃ l : List E, 0 ∉ l ∧ l.length = codim A ∧ A = mirrors l := by
  obtain ⟨l, hl, h, rfl⟩ := upper A
  exact ⟨l, hl, le_antisymm h (lower l hl), rfl⟩

/-- Source: grp.linear.reflections-generate-orthogonal-groups. Determinant of any word. -/
theorem detProduct (l : List E) (hl : 0 ∉ l) :
    LinearMap.det (mirrors l).toLinearMap = (-1 : ℝ) ^ l.length := by
  induction l with
  | nil => change LinearMap.det (1 : Module.End ℝ E) = (-1 : ℝ) ^ 0
           rw [map_one, pow_zero]
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hl
    change LinearMap.det ((mirror a).toLinearMap * (mirrors l).toLinearMap) = _
    rw [map_mul, ih hl.2, List.length_cons, pow_succ']
    rw [mirror, det_reflection, orthogonal_orthogonal, finrank_span_singleton (Ne.symm hl.1),
      pow_one]

/-- Source: grp.linear.reflections-generate-orthogonal-groups. Shortest factorization,
minimality, ambient bound and determinant parity. -/
theorem reflectionLength (A : E ≃ₗᵢ[ℝ] E) :
    (∃ l : List E, 0 ∉ l ∧ l.length = codim A ∧ A = mirrors l) ∧
    (∀ l : List E, 0 ∉ l → A = mirrors l → codim A ≤ l.length) ∧
    codim A ≤ finrank ℝ E ∧ (LinearMap.det A.toLinearMap = 1 ↔ Even (codim A)) := by
  refine ⟨exactLength A, ?_, Nat.sub_le _ _, ?_⟩
  · rintro l hl rfl
    exact lower l hl
  · obtain ⟨l, hl, hlen, he⟩ := exactLength A
    rw [← hlen, he, detProduct l hl, neg_one_pow_eq_one_iff_even (by norm_num)]

omit [FiniteDimensional ℝ E] in
/-- Source: grp.linear.reflections-generate-orthogonal-groups. The bound is sharp at -I. -/
theorem negIdentity : codim (LinearIsometryEquiv.neg ℝ (E := E)) = finrank ℝ E := by
  have h : fixed (LinearIsometryEquiv.neg ℝ (E := E)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x - -x = 0 at hx
    rw [sub_neg_eq_add, ← two_smul ℝ] at hx
    exact (smul_eq_zero.mp hx).resolve_left (by norm_num)
  rw [codim, h, finrank_bot, Nat.sub_zero]

/-- Source: grp.linear.reflections-generate-orthogonal-groups. In SO(3) even the
identity has a two-factor expression, using a repeated mirror. -/
theorem twoReflections (A : E ≃ₗᵢ[ℝ] E) (hd : finrank ℝ E = 3)
    (hA : LinearMap.det A.toLinearMap = 1) :
    ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ A = mirror a * mirror b := by
  obtain ⟨⟨l, hl, hlen, he⟩, _, hb, hp⟩ := reflectionLength A
  have ev := hp.mp hA
  rw [Nat.even_iff] at ev
  have cases : l.length = 0 ∨ l.length = 2 := by omega
  rcases cases with h | h
  · have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
    obtain ⟨a, ha⟩ := exists_ne (0 : E)
    rw [List.length_eq_zero_iff.mp h] at he
    exact ⟨a, a, ha, ha, he.trans (reflection_mul_reflection _).symm⟩
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    exact ⟨a, b, Ne.symm hl.1, Ne.symm hl.2, by simpa [mirrors] using he⟩

/-- Source: grp.linear.reflections-generate-orthogonal-groups. The other component
of O(3) has minimum length one or three. -/
theorem negativeLengths (A : E ≃ₗᵢ[ℝ] E) (hd : finrank ℝ E = 3)
    (hA : LinearMap.det A.toLinearMap = -1) : codim A = 1 ∨ codim A = 3 := by
  obtain ⟨_, _, hb, hp⟩ := reflectionLength A
  rw [hA, Nat.even_iff] at hp
  norm_num at hp
  omega

omit [FiniteDimensional ℝ E] in
/-- Source: grp.linear.reflection-in-a-hyperplane. Identify Mathlib's geometric
reflection with the displayed formula using projection onto the normal line. -/
theorem formula (a x : E) (_ha : a ≠ 0) :
    mirror a x = x - (2 * (⟪x, a⟫ / ⟪a, a⟫)) • a := by
  rw [mirror, reflection_orthogonal_apply, reflection_singleton_apply, neg_sub,
    real_inner_comm x a, real_inner_self_eq_norm_sq, mul_smul, two_smul, two_smul]
  simp

omit [FiniteDimensional ℝ E] in
/-- Source: grp.linear.reflection-in-a-hyperplane. Normal, fixed space and involution. -/
theorem mirrorFacts (a : E) (_ha : a ≠ 0) :
    mirror a a = -a ∧ (∀ x, mirror a x = x ↔ ⟪x, a⟫ = 0) ∧ mirror a * mirror a = 1 := by
  refine ⟨reflection_orthogonalComplement_singleton_eq_neg a, fun x => ?_,
    reflection_mul_reflection _⟩
  rw [mirror, reflection_eq_self_iff, mem_orthogonal_singleton_iff_inner_left]

omit [FiniteDimensional ℝ E] in
/-- Source: grp.linear.reflection-in-a-hyperplane. Scaling preserves the normal line. -/
theorem scale (a : E) (_ha : a ≠ 0) (c : ℝ) (hc : c ≠ 0) : mirror (c • a) = mirror a := by
  simp only [mirror, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

omit [FiniteDimensional ℝ E] in
/-- Source: grp.linear.reflection-in-a-hyperplane. Exchange distinct equal-length vectors. -/
theorem swap (x y : E) (h : ‖x‖ = ‖y‖) (_hne : x ≠ y) :
    mirror (x - y) x = y ∧ mirror (x - y) y = x := by
  have he : mirror (x - y) x = y := reflection_sub h
  exact ⟨he, (congrArg (mirror (x - y)) he.symm).trans (reflection_reflection _ _)⟩

omit [FiniteDimensional ℝ E] in
/-- grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
Coordinates of the simultaneous perpendicularity test. -/
noncomputable def tests {k : ℕ} (a : Fin k → E) : E →ₗ[ℝ] (Fin k → ℝ) where
  toFun x i := ⟪x, a i⟫
  map_add' x y := by ext i; simp [inner_add_left]
  map_smul' c x := by ext i; simp [real_inner_smul_left]

/-- grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
lower-bound via the one map with all normals as rows. -/
theorem simultaneousBound (l : List E) (hl : 0 ∉ l) : codim (mirrors l) ≤ l.length := by
  let T := tests l.get
  have inc : LinearMap.ker T ≤ fixed (mirrors l) := by
    intro x hx
    have perp (a : E) (ha : a ∈ l) : ⟪x, a⟫ = 0 := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      exact congrFun (LinearMap.mem_ker.mp hx) i
    have all (t : List E) (ht : t ⊆ l) : mirrors t x = x := by
      induction t with
      | nil => rfl
      | cons a t ih =>
        have ha := ht List.mem_cons_self
        have hn : a ≠ 0 := fun h => hl (h ▸ ha)
        change mirror a (mirrors t x) = x
        rw [ih (fun _ h => ht (List.mem_cons_of_mem _ h))]
        exact ((mirrorFacts a hn).2.1 x).mpr (perp a ha)
    exact sub_eq_zero.mpr (all l (fun _ h => h)).symm
  have hr : finrank ℝ (LinearMap.range T) ≤ l.length := by
    simpa using (LinearMap.range T).finrank_le
  have := T.finrank_range_add_finrank_ker
  have h := Submodule.finrank_mono inc
  unfold codim
  omega

/-- grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
reflect-back (core), with no restriction on the moved vector. -/
theorem reflectBack (A : E ≃ₗᵢ[ℝ] E) (x : E) (hx : A x ≠ x) :
    codim (mirror (A x - x) * A) < codim A := by
  let a := A x - x
  let s := mirror a
  have ha : a ≠ 0 := sub_ne_zero.mpr hx
  have hit : s (A x) = x := (swap _ _ (A.norm_map x) hx).1
  have inc : fixed A ≤ fixed (s * A) := by
    intro w hw
    have he : A w = w := (sub_eq_zero.mp hw).symm
    have perp : ⟪w, a⟫ = 0 := by
      have eq := A.inner_map_map w x
      rw [he] at eq
      rw [show a = A x - x from rfl, inner_sub_right, eq, sub_self]
    have hs : s w = w := ((mirrorFacts a ha).2.1 w).mpr perp
    change w - s (A w) = 0
    rw [he, hs, sub_self]
  have strict : fixed A < fixed (s * A) :=
    lt_of_le_not_ge inc fun back =>
      hx (sub_eq_zero.mp (back (show x ∈ fixed (s * A) from sub_eq_zero.mpr hit.symm))).symm
  have dim := Submodule.finrank_lt_finrank_of_lt strict
  have bound := (fixed (s * A)).finrank_le
  change finrank ℝ E - finrank ℝ (fixed (s * A)) < finrank ℝ E - finrank ℝ (fixed A)
  omega

/-- grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
induct on the codimension itself and then apply the lower bound. -/
theorem inductLength (A : E ≃ₗᵢ[ℝ] E) :
    ∃ l : List E, 0 ∉ l ∧ l.length = codim A ∧ A = mirrors l := by
  have upperBound (d : ℕ) (B : E ≃ₗᵢ[ℝ] E) (hd : codim B = d) :
      ∃ l : List E, 0 ∉ l ∧ l.length ≤ d ∧ B = mirrors l := by
    induction d using Nat.strong_induction_on generalizing B with
    | ind d ih =>
      by_cases hz : d = 0
      · have full : fixed B = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have := (fixed B).finrank_le
          unfold codim at hd
          omega
        have idB : B = 1 := by
          ext x
          have hx : x ∈ fixed B := by rw [full]; trivial
          exact (sub_eq_zero.mp hx).symm
        exact ⟨[], by simp, Nat.zero_le _, idB⟩
      have moved : ∃ x, B x ≠ x := by
        by_contra! h
        have full : fixed B = ⊤ := top_unique fun x _ => sub_eq_zero.mpr (h x).symm
        rw [codim, full, finrank_top, Nat.sub_self] at hd
        exact hz hd.symm
      obtain ⟨x, hx⟩ := moved
      let a := B x - x
      have ha : a ≠ 0 := sub_ne_zero.mpr hx
      have lt : codim (mirror a * B) < d := (reflectBack B x hx).trans_eq hd
      obtain ⟨l, hl, len, he⟩ := ih _ lt (mirror a * B) rfl
      refine ⟨a :: l, by simp [hl, Ne.symm ha], by rw [List.length_cons]; omega, ?_⟩
      change B = mirror a * mirrors l
      rw [← he, ← mul_assoc, (mirrorFacts a ha).2.2, one_mul]
  obtain ⟨l, hl, len, he⟩ := upperBound _ A rfl
  exact ⟨l, hl, le_antisymm len (he.symm ▸ simultaneousBound l hl), he⟩

/-- grp.linear.reflections-generate-orthogonal-groups.proof-reflect-a-vector-back-and-induct.
Exact length, generation, sharpness, determinant and dimension-three consequences. -/
theorem reflectBackAndInduct (A : E ≃ₗᵢ[ℝ] E) :
    (∃ l : List E, 0 ∉ l ∧ l.length = codim A ∧ A = mirrors l) ∧
    (∀ l : List E, 0 ∉ l → A = mirrors l → codim A ≤ l.length) ∧
    codim A ≤ finrank ℝ E ∧
    Subgroup.closure {s : E ≃ₗᵢ[ℝ] E | ∃ a : E, a ≠ 0 ∧ s = mirror a} = ⊤ ∧
    codim (LinearIsometryEquiv.neg ℝ (E := E)) = finrank ℝ E ∧
    (∀ l : List E, 0 ∉ l → LinearMap.det (mirrors l).toLinearMap = (-1 : ℝ)^l.length) ∧
    LinearMap.det A.toLinearMap = (-1 : ℝ)^codim A ∧
    (LinearMap.det A.toLinearMap = 1 ↔ Even (codim A)) ∧
    (finrank ℝ E = 3 → LinearMap.det A.toLinearMap = 1 →
      (∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ A = mirror a * mirror b) ∧ (A ≠ 1 → codim A = 2)) ∧
    (finrank ℝ E = 3 → LinearMap.det A.toLinearMap = -1 → codim A = 1 ∨ codim A = 3) := by
  -- lower-bound
  have minimal : ∀ l : List E, 0 ∉ l → A = mirrors l → codim A ≤ l.length := by
    rintro l hl rfl
    exact simultaneousBound l hl
  -- reflect-back and induct: inductLength applies reflectBack at each descent.
  obtain ⟨l, hl, len, he⟩ := inductLength A
  -- at-most-n
  have bound : codim A ≤ finrank ℝ E := Nat.sub_le _ _
  let S := {s : E ≃ₗᵢ[ℝ] E | ∃ a : E, a ≠ 0 ∧ s = mirror a}
  have generate : Subgroup.closure S = ⊤ := by
    have words (t : List E) (ht : 0 ∉ t) : mirrors t ∈ Subgroup.closure S := by
      induction t with
      | nil => exact (Subgroup.closure S).one_mem
      | cons a t ih =>
        simp only [List.mem_cons, not_or] at ht
        exact (Subgroup.closure S).mul_mem
          (Subgroup.subset_closure (show mirror a ∈ S from ⟨a, Ne.symm ht.1, rfl⟩)) (ih ht.2)
    apply top_unique
    intro B _
    obtain ⟨t, ht, _, rfl⟩ := inductLength B
    exact words t ht
  -- parity: detProduct multiplies determinants one factor at a time.
  have sign : LinearMap.det A.toLinearMap = (-1 : ℝ)^codim A := by
    rw [← len, he, detProduct l hl]
  have parity : LinearMap.det A.toLinearMap = 1 ↔ Even (codim A) := by
    rw [sign, neg_one_pow_eq_one_iff_even (by norm_num)]
  refine ⟨⟨l, hl, len, he⟩, minimal, bound, generate, negIdentity, detProduct, sign, parity, ?_, ?_⟩
  · intro hd hA
    have ev := parity.mp hA
    rw [Nat.even_iff] at ev
    rcases (show l.length = 0 ∨ l.length = 2 by omega) with h | h
    · have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
      obtain ⟨a, ha⟩ := exists_ne (0 : E)
      rw [List.length_eq_zero_iff.mp h] at he
      change A = 1 at he
      exact ⟨⟨a, a, ha, ha, he.trans (mirrorFacts a ha).2.2.symm⟩, fun hn => (hn he).elim⟩
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
      exact ⟨⟨a, b, Ne.symm hl.1, Ne.symm hl.2, by simpa [mirrors] using he⟩, fun _ => len.symm⟩
  · intro hd hA
    rw [hA, Nat.even_iff] at parity
    norm_num at parity
    omega

end Arche.Lessons.Linear.ReflectionsGenerate
