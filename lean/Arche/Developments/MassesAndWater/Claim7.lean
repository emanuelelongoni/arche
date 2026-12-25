import Arche.Developments.PointsWithoutOrigin.Claim4
import Arche.Lessons.First.G1Affine.Meet
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.affine.ceva.masses-and-water`: the theorem of Desargues,
proved by lifting the figure out of the plane, as in the problem "Out of the plane".

An affine space `X` over `K` with the shifts `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point
`P + v` and `Q -ᵥ P` is the shift `Q - P`. Its dimension is that of `V`. From earlier certificates:
`flat P U = P + U`, `line K P Q` is the set of the points `P + t (Q - P)`, and `OnOneLine K A B C`.
-/

namespace Arche.Developments.MassesAndWater.Claim7

open Module
open PointsWithoutOrigin.Claim4 (OnOneLine line)
open Lessons.First.G1Affine.Meet (flat mem_flat self_mem_flat vsub_mem flat_eq_of_mem inter_eq
  finrank_sum direction_unique)

section
variable (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `F` is a line: `F = P + Kv` with `v ≠ 0`. -/
def IsLine (F : Set X) : Prop := ∃ (P : X) (v : V), v ≠ 0 ∧ F = flat P (K ∙ v)

/-- `F` is a plane: `F = P + U` with `dim U = 2`. -/
def IsPlane (F : Set X) : Prop := ∃ (P : X) (U : Submodule K V), finrank K U = 2 ∧ F = flat P U

/-- The plane through three points `A`, `B`, `C` that are not on one line. -/
def plane (A B C : X) : Set X := flat A (Submodule.span K {(B -ᵥ A : V), C -ᵥ A})

/-- `S` is the shadow of `Z` on `E`, when the sun shines in the direction of `n`: `S` is in `E`, and
`Z = S + s n` for some number `s`. -/
def IsShadow (n : V) (E : Set X) (Z S : X) : Prop := S ∈ E ∧ ∃ s : K, Z = (s • n) +ᵥ S

variable {K}

theorem left_mem (A B : X) : A ∈ line K A B := ⟨0, by simp⟩

theorem right_mem (A B : X) : B ∈ line K A B := ⟨1, by simp⟩

theorem line_comm (A B : X) : line K A B = line K B A := by
  have h : ∀ A B : X, line K A B ⊆ line K B A := by
    rintro A B _ ⟨t, rfl⟩
    refine ⟨1 - t, ?_⟩
    rw [← vsub_eq_zero_iff_eq, vadd_vsub_vadd_comm, ← neg_vsub_eq_vsub_rev A B]
    module
  exact (h A B).antisymm (h B A)

theorem line_subset {A B P : X} {U : Submodule K V} (hA : A ∈ flat P U) (hB : B ∈ flat P U) :
    line K A B ⊆ flat P U := by
  rintro _ ⟨t, rfl⟩
  rw [flat_eq_of_mem hA]
  exact ⟨_, U.smul_mem t (vsub_mem hA hB), rfl⟩

theorem onOneLine_of_isLine {F : Set X} (hF : IsLine K F) {A B C : X} (hA : A ∈ F) (hB : B ∈ F)
    (hC : C ∈ F) : OnOneLine K A B C := by
  obtain ⟨P, v, -, rfl⟩ := hF
  have h : ∀ R ∈ flat P (K ∙ v), ∃ t : K, R = (t • v) +ᵥ P := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨t, rfl⟩
  exact ⟨P, v, h A hA, h B hB, h C hC⟩

/-- A vector `u ≠ 0` of `U` and a vector outside `U` are independent. -/
theorem indep_of_notMem {U : Submodule K V} {u v : V} (hu : u ∈ U) (h0 : u ≠ 0) (hv : v ∉ U) :
    LinearIndependent K ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have ht : t = 0 := by
    by_contra ht
    refine hv ((U.smul_mem_iff ht).1 ?_)
    rw [eq_neg_of_add_eq_zero_right h]
    exact U.neg_mem (U.smul_mem s hu)
  rw [ht, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right h0, ht⟩

theorem finrank_pair {u v : V} (h : LinearIndependent K ![u, v]) :
    finrank K (Submodule.span K {u, v}) = 2 := by
  have h1 := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at h1

/-- A plane is spanned by any two independent vectors in it. -/
theorem span_pair_eq {U : Submodule K V} (hU : finrank K U = 2) {u v : V}
    (h : LinearIndependent K ![u, v]) (hu : u ∈ U) (hv : v ∈ U) :
    Submodule.span K {u, v} = U := by
  have : FiniteDimensional K U := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.pair_subset hu hv))
    ((finrank_pair h).trans hU.symm)

theorem plane_isPlane {A B C : X} {S : X} {U : Submodule K V} (hA : A ∈ flat S U)
    (hB : B ∈ flat S U) (hAB : A ≠ B) (hC : C ∉ flat S U) : IsPlane K (plane K A B C) := by
  refine ⟨A, _, finrank_pair (indep_of_notMem (U := U) (vsub_mem hA hB)
    (fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm) fun h => hC ?_), rfl⟩
  rw [flat_eq_of_mem hA]
  exact mem_flat.2 h

theorem mem_plane (A B C : X) : A ∈ plane K A B C ∧ B ∈ plane K A B C ∧ C ∈ plane K A B C :=
  ⟨self_mem_flat _ _, mem_flat.2 (Submodule.subset_span (by simp)),
    mem_flat.2 (Submodule.subset_span (by simp))⟩

theorem side_subset (A B C : X) : line K B C ⊆ plane K A B C :=
  line_subset (mem_plane A B C).2.1 (mem_plane A B C).2.2

/-- A flat that contains two different points of a line contains the line. -/
theorem line_subset_of_two {L : Set X} (hL : IsLine K L) {A A' P : X} {U : Submodule K V}
    (hA : A ∈ L) (hA' : A' ∈ L) (hne : A ≠ A') (h : A ∈ flat P U) (h' : A' ∈ flat P U) :
    L ⊆ flat P U := by
  obtain ⟨Q, v, hv, rfl⟩ := hL
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (vsub_mem hA hA')
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hne (vsub_eq_zero_iff_eq.1 ht.symm).symm
  have hvU : v ∈ U := (U.smul_mem_iff ht0).1 (ht ▸ vsub_mem h h')
  rw [flat_eq_of_mem hA, flat_eq_of_mem h]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, (Submodule.span_singleton_le_iff_mem v U).2 hvU hw, rfl⟩

/-- There is only one line through two different points. -/
theorem line_unique {L M : Set X} (hL : IsLine K L) (hM : IsLine K M) {A B : X} (hAB : A ≠ B)
    (h1 : A ∈ L) (h2 : B ∈ L) (h3 : A ∈ M) (h4 : B ∈ M) : L = M := by
  have key : ∀ {L M : Set X}, IsLine K L → IsLine K M → A ∈ L → B ∈ L → A ∈ M → B ∈ M → L ⊆ M := by
    rintro L _ hL ⟨Q, v, -, rfl⟩ h1 h2 h3 h4
    exact line_subset_of_two hL h1 h2 hAB h3 h4
  exact (key hL hM h1 h2 h3 h4).antisymm (key hM hL h3 h4 h1 h2)

theorem line_isLine {A B : X} (hAB : A ≠ B) : IsLine K (line K A B) := by
  refine ⟨A, B -ᵥ A, fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm, ?_⟩
  ext R
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨t, rfl⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact ⟨t, rfl⟩

/-- Points on two different lines through `O`, different from `O`: the shifts from `O` are
independent. -/
theorem indep_of_lines {L M : Set X} (hL : IsLine K L) (hM : IsLine K M) (hLM : L ≠ M) {O A B : X}
    (hOL : O ∈ L) (hOM : O ∈ M) (hA : A ∈ L) (hB : B ∈ M) (hAO : A ≠ O) (hBO : B ≠ O) :
    LinearIndependent K ![(A -ᵥ O : V), B -ᵥ O] := by
  have hA0 : (A -ᵥ O : V) ≠ 0 := fun h => hAO (vsub_eq_zero_iff_eq.1 h)
  refine indep_of_notMem (Submodule.mem_span_singleton_self _) hA0 fun h => hLM ?_
  have hN : IsLine K (flat O (K ∙ (A -ᵥ O : V))) := ⟨O, _, hA0, rfl⟩
  have h1 := line_unique hL hN hAO.symm hOL hA (self_mem_flat _ _)
    (mem_flat.2 (Submodule.mem_span_singleton_self _))
  exact h1.trans (line_unique hM hN hBO.symm hOM hB (self_mem_flat _ _) (mem_flat.2 h)).symm

/-- Two different planes of a space of dimension 3 with a common point meet in a line. -/
theorem planes_meet (hV : finrank K V = 3) {F G : Set X} (hF : IsPlane K F) (hG : IsPlane K G)
    (hne : F ≠ G) {P : X} (hPF : P ∈ F) (hPG : P ∈ G) : IsLine K (F ∩ G) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Q, U, hU, rfl⟩ := hF
  obtain ⟨R, W, hW, rfl⟩ := hG
  rw [inter_eq hPF hPG]
  have h1 := finrank_sum U W
  have h2 := Submodule.finrank_le (U ⊔ W)
  have h3 := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
  have h4 : finrank K ↥(U ⊓ W) ≠ 2 := by
    intro h
    have e1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : U ⊓ W ≤ U) (by omega)
    have e2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : U ⊓ W ≤ W) (by omega)
    exact hne (by rw [flat_eq_of_mem hPF, flat_eq_of_mem hPG, ← e1.symm.trans e2])
  obtain ⟨v, hv, e⟩ := finrank_eq_one_iff'.1 (show finrank K ↥(U ⊓ W) = 1 by omega)
  refine ⟨P, v, fun h => hv (Subtype.ext h), ?_⟩
  congr 1
  refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 v.2)
  obtain ⟨c, hc⟩ := e ⟨w, hw⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- A plane `S + U` and a shift `n` outside `U`: every shift is `u + s n` with `u` in `U`. -/
theorem split (hV : finrank K V = 3) {U : Submodule K V} (hU : finrank K U = 2) {n : V}
    (hn : n ∉ U) (v : V) : ∃ u ∈ U, ∃ s : K, v = u + s • n := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h := Lessons.First.G1Affine.Meet.finrank_add_line U hn
  have h1 : U ⊔ K ∙ n = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 (h1 ▸ Submodule.mem_top : v ∈ U ⊔ K ∙ n)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact ⟨u, hu, s, e.symm⟩

/-- Every point has exactly one shadow on a plane that does not contain the direction `n`. -/
theorem shadow_unique (hV : finrank K V = 3) {U : Submodule K V} (hU : finrank K U = 2) {n : V}
    (hn : n ∉ U) (S Z : X) : ∃! T, IsShadow K n (flat S U) Z T := by
  obtain ⟨u, hu, s, e⟩ := split hV hU hn (Z -ᵥ S)
  refine ⟨u +ᵥ S, ⟨⟨u, hu, rfl⟩, s, ?_⟩, ?_⟩
  · rw [vadd_vadd, add_comm, ← e, vsub_vadd]
  · rintro _ ⟨⟨u', hu', rfl⟩, s', rfl⟩
    rw [vadd_vadd, vadd_vsub] at e
    have h1 : (s' - s) • n ∈ U := by
      rw [show (s' - s) • n = u - u' by rw [sub_smul, sub_eq_sub_iff_add_eq_add, e]]
      exact U.sub_mem hu hu'
    have h2 : s' - s = 0 := by
      by_contra h
      exact hn ((U.smul_mem_iff h).1 h1)
    rw [sub_eq_zero.1 h2, add_comm] at e
    rw [add_right_cancel e]

/-- The shadow of a line is a line or a point. -/
theorem shadow_line (hV : finrank K V = 3) {U : Submodule K V} (hU : finrank K U = 2) {n : V}
    (hn : n ∉ U) (S : X) {L : Set X} (hL : IsLine K L) :
    IsLine K {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} ∨
      ∃ T₀, {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} = {T₀} := by
  obtain ⟨Z₀, w, -, rfl⟩ := hL
  obtain ⟨T₀, ⟨hT₀, s₀, h₀⟩, -⟩ := shadow_unique hV hU hn S Z₀
  obtain ⟨u, hu, s, rfl⟩ := split hV hU hn w
  have e : {T | ∃ Z ∈ flat Z₀ (K ∙ (u + s • n)), IsShadow K n (flat S U) Z T} =
      flat T₀ (K ∙ u) := by
    have h1 : ∀ t : K, IsShadow K n (flat S U) ((t • (u + s • n)) +ᵥ Z₀) ((t • u) +ᵥ T₀) := by
      intro t
      refine ⟨?_, t * s + s₀, ?_⟩
      · rw [flat_eq_of_mem hT₀]
        exact ⟨_, U.smul_mem t hu, rfl⟩
      · rw [h₀, vadd_vadd, vadd_vadd]
        congr 1
        module
    ext T
    constructor
    · rintro ⟨_, ⟨_, hw, rfl⟩, hT⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨t, rfl⟩,
        (shadow_unique hV hU hn S _).unique hT (h1 t)⟩
    · rintro ⟨_, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨t, rfl⟩, rfl⟩, h1 t⟩
  rw [e]
  by_cases h : u = 0
  · refine Or.inr ⟨T₀, ?_⟩
    ext T
    rw [h, mem_flat, Submodule.span_zero_singleton, Submodule.mem_bot, vsub_eq_zero_iff_eq]
    rfl
  · exact Or.inl ⟨T₀, u, h, rfl⟩

/-- Three points whose shadows lie above points of one line. -/
theorem onOneLine_shadow (hV : finrank K V = 3) {U : Submodule K V} (hU : finrank K U = 2) {n : V}
    (hn : n ∉ U) (S : X) {L : Set X} (hL : IsLine K L) {P Q R P₁ Q₁ R₁ : X} (hP₁ : P₁ ∈ L)
    (hQ₁ : Q₁ ∈ L) (hR₁ : R₁ ∈ L) (hP : IsShadow K n (flat S U) P₁ P)
    (hQ : IsShadow K n (flat S U) Q₁ Q) (hR : IsShadow K n (flat S U) R₁ R) :
    OnOneLine K P Q R := by
  have mP : P ∈ {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} := ⟨P₁, hP₁, hP⟩
  have mQ : Q ∈ {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} := ⟨Q₁, hQ₁, hQ⟩
  have mR : R ∈ {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} := ⟨R₁, hR₁, hR⟩
  rcases shadow_line hV hU hn S hL with h | ⟨T, h⟩
  · exact onOneLine_of_isLine h mP mQ mR
  · rw [h] at mP mQ mR
    obtain rfl : P = T := mP
    obtain rfl : Q = P := mQ
    obtain rfl : R = Q := mR
    exact ⟨R, 0, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- Step 3 of the page for the plane `G` through `O`, `B` and `C₁ = C + n`: it contains `C₁'` and
`B'`, it does not contain the direction `n`, it meets the old plane in the line `OB`, and every
point `Q` of the old plane is the shadow of exactly one of its points. If `Q` is on `BC` and `B'C'`,
this point is on `BC₁` and `B'C₁'`. -/
theorem above {U : Submodule K V} (hU : finrank K U = 2) {n : V} (hn : n ∉ U) {S O B B' C C' : X}
    (hO : O ∈ flat S U) (hB : B ∈ flat S U) (hC : C ∈ flat S U)
    (hBC : LinearIndependent K ![(B -ᵥ O : V), C -ᵥ O]) {s t : K} (hB' : B' = (s • (B -ᵥ O)) +ᵥ O)
    (hC' : C' = (t • (C -ᵥ O)) +ᵥ O) :
    (B' ∈ plane K O B (n +ᵥ C) ∧ (t • n) +ᵥ C' ∈ plane K O B (n +ᵥ C)) ∧
    n ∉ Submodule.span K {(B -ᵥ O : V), (n +ᵥ C) -ᵥ O} ∧
    plane K O B (n +ᵥ C) ∩ flat S U = line K O B ∧
    (∀ Q ∈ flat S U, ∃! Q₁, Q₁ ∈ plane K O B (n +ᵥ C) ∧ IsShadow K n (flat S U) Q₁ Q) ∧
    ∀ Q, Q ∈ line K B C → Q ∈ line K B' C' →
      ∀ Q₁ ∈ plane K O B (n +ᵥ C), IsShadow K n (flat S U) Q₁ Q →
        Q₁ ∈ line K B (n +ᵥ C) ∧ Q₁ ∈ line K B' ((t • n) +ᵥ C') := by
  have hbU : (B -ᵥ O : V) ∈ U := vsub_mem hO hB
  have hcU : (C -ᵥ O : V) ∈ U := vsub_mem hO hC
  set b : V := B -ᵥ O with hb
  set c : V := C -ᵥ O with hc
  have hB2 : B = b +ᵥ O := (vsub_vadd B O).symm
  have hC2 : C = c +ᵥ O := (vsub_vadd C O).symm
  have hd : ((n +ᵥ C) -ᵥ O : V) = c + n := by rw [vadd_vsub_assoc, add_comm]
  -- the points of `G` are `O + x b + y (c + n)`
  have hG : ∀ Z : X, Z ∈ plane K O B (n +ᵥ C) ↔ ∃ x y : K, Z = (x • b + y • (c + n)) +ᵥ O := by
    intro Z
    rw [plane, mem_flat, hd, Submodule.mem_span_pair]
    refine exists_congr fun x => exists_congr fun y => ?_
    rw [← hb, eq_comm, ← eq_vadd_iff_vsub_eq]
  have hLI := LinearIndependent.pair_iff.1 hBC
  -- `G` does not contain the direction `n`
  have hnG : ∀ x y : K, x • b + y • (c + n) ≠ n := by
    intro x y h
    have h1 : (1 - y) • n = x • b + y • c := by
      rw [sub_smul, one_smul]
      nth_rewrite 1 [← h]
      module
    have h2 : 1 - y = 0 := by
      by_contra h2
      exact hn ((U.smul_mem_iff h2).1 (h1 ▸ U.add_mem (U.smul_mem x hbU) (U.smul_mem y hcU)))
    rw [h2, zero_smul] at h1
    have h3 := (hLI x y h1.symm).2
    rw [h3, sub_zero] at h2
    exact one_ne_zero h2
  -- so different points of `G` have different shadows
  have uniq : ∀ {Q Q₁ Q₂ : X}, Q₁ ∈ plane K O B (n +ᵥ C) → Q₂ ∈ plane K O B (n +ᵥ C) →
      IsShadow K n (flat S U) Q₁ Q → IsShadow K n (flat S U) Q₂ Q → Q₁ = Q₂ := by
    rintro Q Q₁ Q₂ h1 h2 ⟨-, s₁, e1⟩ ⟨-, s₂, e2⟩
    have h3 : (s₁ - s₂) • n ∈ Submodule.span K {(B -ᵥ O : V), (n +ᵥ C) -ᵥ O} := by
      have h := vsub_mem h2 h1
      rwa [e1, e2, vadd_vsub_vadd_cancel_right, ← sub_smul] at h
    have h4 : s₁ - s₂ = 0 := by
      by_contra h4
      have h5 := (Submodule.smul_mem_iff _ h4).1 h3
      rw [hd, Submodule.mem_span_pair] at h5
      obtain ⟨x, y, h⟩ := h5
      exact hnG x y h
    rw [e1, e2, sub_eq_zero.1 h4]
  have hC₁' : (t • n) +ᵥ C' = (t • (c + n)) +ᵥ O := by
    rw [hC', vadd_vadd, smul_add, add_comm]
  have mB : B ∈ plane K O B (n +ᵥ C) := (mem_plane O B _).2.1
  have mC : n +ᵥ C ∈ plane K O B (n +ᵥ C) := (mem_plane O B _).2.2
  have mB' : B' ∈ plane K O B (n +ᵥ C) := (hG _).2 ⟨s, 0, by rw [hB', zero_smul, add_zero]⟩
  have mC' : (t • n) +ᵥ C' ∈ plane K O B (n +ᵥ C) :=
    (hG _).2 ⟨0, t, by rw [hC₁', zero_smul, zero_add]⟩
  refine ⟨⟨mB', mC'⟩, ?_, ?_, ?_, ?_⟩
  · rw [hd, Submodule.mem_span_pair]
    rintro ⟨x, y, h⟩
    exact hnG x y h
  · ext Z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, y, rfl⟩ := (hG Z).1 h1
      have h3 := vsub_mem hO h2
      rw [vadd_vsub] at h3
      have h4 : y • n ∈ U := by
        have e : y • n = x • b + y • (c + n) - (x • b + y • c) := by module
        rw [e]
        exact U.sub_mem h3 (U.add_mem (U.smul_mem x hbU) (U.smul_mem y hcU))
      have h5 : y = 0 := by
        by_contra h5
        exact hn ((U.smul_mem_iff h5).1 h4)
      exact ⟨x, by rw [h5, zero_smul, add_zero]⟩
    · intro h
      exact ⟨line_subset (mem_plane O B _).1 mB h, line_subset hO hB h⟩
  · intro Q hQ
    have h1 := vsub_mem hO hQ
    rw [← span_pair_eq hU hBC hbU hcU, Submodule.mem_span_pair] at h1
    obtain ⟨x, y, h1⟩ := h1
    have h2 : (x • b + y • (c + n)) +ᵥ O = (y • n) +ᵥ Q := by
      rw [← vsub_vadd Q O, ← h1, vadd_vadd]
      congr 1
      module
    have h3 : (y • n) +ᵥ Q ∈ plane K O B (n +ᵥ C) := (hG _).2 ⟨x, y, h2.symm⟩
    exact ⟨_, ⟨h3, hQ, y, rfl⟩, fun Z hZ => uniq hZ.1 h3 hZ.2 ⟨hQ, y, rfl⟩⟩
  · rintro Q ⟨x, hx⟩ ⟨y, hy⟩ Q₁ hQ₁ hS
    -- the point of `BC₁` above `Q`, and the point of `B'C₁'` above `Q`
    have h1 : (x • ((n +ᵥ C) -ᵥ B : V)) +ᵥ B = (x • n) +ᵥ Q := by
      rw [hx, vadd_vadd, vadd_vsub_assoc, smul_add]
    have h2 : (y • (((t • n) +ᵥ C') -ᵥ B' : V)) +ᵥ B' = ((y * t) • n) +ᵥ Q := by
      rw [hy, vadd_vadd, vadd_vsub_assoc, smul_add, smul_smul]
    have m1 : (x • ((n +ᵥ C) -ᵥ B : V)) +ᵥ B ∈ line K B (n +ᵥ C) := ⟨x, rfl⟩
    have m2 : (y • (((t • n) +ᵥ C') -ᵥ B' : V)) +ᵥ B' ∈ line K B' ((t • n) +ᵥ C') := ⟨y, rfl⟩
    rw [uniq hQ₁ (line_subset mB mC m1) hS ⟨hS.1, x, h1⟩]
    refine ⟨m1, ?_⟩
    rw [uniq (line_subset mB mC m1) (line_subset mB' mC' m2) ⟨hS.1, x, h1⟩ ⟨hS.1, y * t, h2⟩]
    exact m2

/-- A point of the line through `O` and `A` is `O + s (A - O)`. -/
theorem exists_factor {L : Set X} (hL : IsLine K L) {O A A' : X} (hO : O ∈ L) (hA : A ∈ L)
    (hA' : A' ∈ L) (hAO : A ≠ O) : ∃ s : K, A' = (s • (A -ᵥ O)) +ᵥ O := by
  rw [line_unique hL (line_isLine hAO.symm) hAO.symm hO hA (left_mem O A) (right_mem O A)] at hA'
  exact hA'

/-- The lines `AB` and `A'B'` are different. -/
theorem sides_ne {L M : Set X} (hL : IsLine K L) (hM : IsLine K M) (hLM : L ≠ M) {O A A' B B' : X}
    (hOL : O ∈ L) (hOM : O ∈ M) (hA : A ∈ L) (hA' : A' ∈ L) (hB : B ∈ M) (hBO : B ≠ O)
    (hAA' : A ≠ A') : line K A B ≠ line K A' B' := by
  intro h
  have hAB : A ≠ B := by
    rintro rfl
    exact hLM (line_unique hL hM hBO hA hOL hB hOM)
  have h1 := line_unique (line_isLine hAB) hL hAA' (left_mem A B) (h ▸ left_mem A' B') hA hA'
  exact hLM (line_unique hL hM hBO (h1 ▸ right_mem A B) hOL hB hOM)

end

/-- The hypotheses of the theorem of Desargues as stated on the page, for a figure in the plane `E`:
three different lines `l₁`, `l₂`, `l₃` of `E` through `O` contain `A` and `A'`, `B` and `B'`, `C`
and `C'`; the six points are different from `O`, and `A ≠ A'`, `B ≠ B'`, `C ≠ C'`; neither `A`, `B`,
`C` nor `A'`, `B'`, `C'` are on one line; `P` is on `AB` and `A'B'`, `Q` on `BC` and `B'C'`, and `R`
on `CA` and `C'A'`. -/
def Figure (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (E l₁ l₂ l₃ : Set X) (O A B C A' B' C' P Q R : X) : Prop :=
  (IsLine K l₁ ∧ IsLine K l₂ ∧ IsLine K l₃) ∧ (l₁ ⊆ E ∧ l₂ ⊆ E ∧ l₃ ⊆ E) ∧
  (l₁ ≠ l₂ ∧ l₂ ≠ l₃ ∧ l₃ ≠ l₁) ∧ (O ∈ l₁ ∧ O ∈ l₂ ∧ O ∈ l₃) ∧
  (A ∈ l₁ ∧ A' ∈ l₁) ∧ (B ∈ l₂ ∧ B' ∈ l₂) ∧ (C ∈ l₃ ∧ C' ∈ l₃) ∧
  (A ≠ O ∧ B ≠ O ∧ C ≠ O ∧ A' ≠ O ∧ B' ≠ O ∧ C' ≠ O) ∧ (A ≠ A' ∧ B ≠ B' ∧ C ≠ C') ∧
  ¬ OnOneLine K A B C ∧ ¬ OnOneLine K A' B' C' ∧
  (P ∈ line K A B ∧ P ∈ line K A' B') ∧ (Q ∈ line K B C ∧ Q ∈ line K B' C') ∧
  (R ∈ line K C A ∧ R ∈ line K C' A')

/-- The steps of the page. `E = S + U` is the old plane, `C₁` is `C` raised by `n`, and `C₁'` is
`C'` raised by `t n`, where `C' = O + t (C - O)`; `l₁` and `l₂` are the lines `OA` and `OB`. -/
def Lifted {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (S : X) (U : Submodule K V) (l₁ l₂ : Set X) (O A B C A' B' C' P Q R : X) (n : V) (t : K)
    (C₁ C₁' : X) : Prop :=
  -- then `C₁' = O + t (C₁ - O)`, so `O`, `C₁`, `C₁'` are on one line; the old points are the
  -- shadows of the new ones, which are outside the old plane
  (C₁' = (t • (C₁ -ᵥ O)) +ᵥ O ∧ OnOneLine K O C₁ C₁' ∧ IsShadow K n (flat S U) C₁ C ∧
    IsShadow K n (flat S U) C₁' C' ∧ C₁ ∉ flat S U ∧ C₁' ∉ flat S U) ∧
  -- 2. the only plane that contains the lines `OA` and `OB` is the old one, so no plane
  -- contains `OA`, `OB` and `OC₁`
  (∀ F : Set X, IsPlane K F → l₁ ⊆ F → l₂ ⊆ F → F = flat S U) ∧
  (¬ ∃ F : Set X, IsPlane K F ∧ l₁ ⊆ F ∧ l₂ ⊆ F ∧ line K O C₁ ⊆ F) ∧
  -- `ABC₁` and `A'B'C₁'` are planes, they are different, and they meet in a line
  IsPlane K (plane K A B C₁) ∧ IsPlane K (plane K A' B' C₁') ∧
  plane K A B C₁ ≠ plane K A' B' C₁' ∧
  IsLine K (plane K A B C₁ ∩ plane K A' B' C₁') ∧
  -- 3. `P` lies on both
  P ∈ plane K A B C₁ ∩ plane K A' B' C₁' ∧
  -- the lines `BC₁` and `B'C₁'` lie in the plane through `O`, `B` and `C₁`, which meets the old
  -- plane in the line `OB` and does not contain the direction `n`; each point of the old plane
  -- is the shadow of exactly one of its points
  (IsPlane K (plane K O B C₁) ∧ line K B C₁ ⊆ plane K O B C₁ ∧
    line K B' C₁' ⊆ plane K O B C₁ ∧ plane K O B C₁ ∩ flat S U = line K O B ∧
    n ∉ Submodule.span K {(B -ᵥ O : V), C₁ -ᵥ O} ∧
    ∀ Z ∈ flat S U, ∃! Z₁, Z₁ ∈ plane K O B C₁ ∧ IsShadow K n (flat S U) Z₁ Z) ∧
  -- the same for `R`, with the plane through `O`, `A` and `C₁`
  (IsPlane K (plane K O A C₁) ∧ line K C₁ A ⊆ plane K O A C₁ ∧
    line K C₁' A' ⊆ plane K O A C₁ ∧ plane K O A C₁ ∩ flat S U = line K O A ∧
    n ∉ Submodule.span K {(A -ᵥ O : V), C₁ -ᵥ O} ∧
    ∀ Z ∈ flat S U, ∃! Z₁, Z₁ ∈ plane K O A C₁ ∧ IsShadow K n (flat S U) Z₁ Z) ∧
  -- so there are points `Q₁` above `Q` and `R₁` above `R` that lie on both planes `ABC₁` and
  -- `A'B'C₁'`, and `P`, `Q₁`, `R₁` are on one line
  (∃ Q₁ R₁ : X, IsShadow K n (flat S U) Q₁ Q ∧ IsShadow K n (flat S U) R₁ R ∧
    Q₁ ∈ line K B C₁ ∧ Q₁ ∈ line K B' C₁' ∧ R₁ ∈ line K C₁ A ∧ R₁ ∈ line K C₁' A' ∧
    Q₁ ∈ plane K A B C₁ ∩ plane K A' B' C₁' ∧ R₁ ∈ plane K A B C₁ ∩ plane K A' B' C₁' ∧
    OnOneLine K P Q₁ R₁) ∧
  -- the shadow of a line is a line or a point, and so `P`, `Q`, `R` are on one line
  (∀ L : Set X, IsLine K L → IsLine K {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} ∨
    ∃ T₀, {T | ∃ Z ∈ L, IsShadow K n (flat S U) Z T} = {T₀}) ∧
  OnOneLine K P Q R

/-- The lifting of the page, for a figure in the plane `S + U` of a space of dimension 3. -/
theorem lifting {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (hV : finrank K V = 3) (S : X) (U : Submodule K V) (hU : finrank K U = 2)
    {l₁ l₂ l₃ : Set X} {O A B C A' B' C' P Q R : X}
    (h : Figure K (flat S U) l₁ l₂ l₃ O A B C A' B' C' P Q R) :
    (line K A B ≠ line K A' B' ∧ line K B C ≠ line K B' C' ∧ line K C A ≠ line K C' A') ∧
    (∃ n : V, n ∉ U) ∧ (∃ t : K, C' = (t • (C -ᵥ O)) +ᵥ O) ∧
    ∀ (n : V) (t : K), n ∉ U → C' = (t • (C -ᵥ O)) +ᵥ O →
      Lifted S U l₁ l₂ O A B C A' B' C' P Q R n t (n +ᵥ C) ((t • n) +ᵥ C') := by
  obtain ⟨⟨hl1, hl2, hl3⟩, ⟨s1, s2, s3⟩, ⟨n12, n23, n31⟩, ⟨o1, o2, o3⟩, ⟨a1, a1'⟩, ⟨b2, b2'⟩,
    ⟨c3, c3'⟩, ⟨aO, bO, cO, aO', bO', cO'⟩, ⟨aa, bb, cc⟩, -, -, ⟨hP, hP'⟩, ⟨hQ, hQ'⟩,
    ⟨hR, hR'⟩⟩ := h
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  refine ⟨⟨sides_ne hl1 hl2 n12 o1 o2 a1 a1' b2 bO aa, sides_ne hl2 hl3 n23 o2 o3 b2 b2' c3 cO bb,
    sides_ne hl3 hl1 n31 o3 o1 c3 c3' a1 aO cc⟩, ?_, exists_factor hl3 o3 c3 c3' cO, ?_⟩
  · by_contra! hn
    have h1 : U = ⊤ := (Submodule.eq_top_iff').2 hn
    rw [h1, finrank_top] at hU
    omega
  rintro n t hn hC'
  obtain ⟨α, hA'⟩ := exists_factor hl1 o1 a1 a1' aO
  obtain ⟨β, hB'⟩ := exists_factor hl2 o2 b2 b2' bO
  have hab := indep_of_lines hl1 hl2 n12 o1 o2 a1 b2 aO bO
  have hO := s1 o1
  have ht : t ≠ 0 := by
    rintro rfl
    exact cO' (by rw [hC', zero_smul, zero_vadd])
  have e1 : (t • n) +ᵥ C' = (t • ((n +ᵥ C) -ᵥ O : V)) +ᵥ O := by
    rw [hC', vadd_vadd, vadd_vsub_assoc, smul_add]
  have out : ∀ {Z : X} {v : V}, Z ∈ flat S U → v ∉ U → v +ᵥ Z ∉ flat S U := fun hZ hv h =>
    hv (by simpa using vsub_mem hZ h)
  have htn : t • n ∉ U := fun h => hn ((U.smul_mem_iff ht).1 h)
  have hC₁ := out (s3 c3) hn
  have hC₁' := out (s3 c3') htn
  -- the only plane with the lines `OA` and `OB`
  have only : ∀ F : Set X, IsPlane K F → l₁ ⊆ F → l₂ ⊆ F → F = flat S U := by
    rintro _ ⟨T, W, hW, rfl⟩ h1 h2
    rw [flat_eq_of_mem (h1 o1), flat_eq_of_mem hO,
      ← span_pair_eq hW hab (vsub_mem (h1 o1) (h1 a1)) (vsub_mem (h1 o1) (h2 b2)),
      ← span_pair_eq hU hab (vsub_mem hO (s1 a1)) (vsub_mem hO (s2 b2))]
  have none : ¬ ∃ F : Set X, IsPlane K F ∧ l₁ ⊆ F ∧ l₂ ⊆ F ∧ line K O (n +ᵥ C) ⊆ F := by
    rintro ⟨F, hF, h1, h2, h3⟩
    exact hC₁ (only F hF h1 h2 ▸ h3 (right_mem _ _))
  have hAB : A ≠ B := by
    rintro rfl
    exact n12 (line_unique hl1 hl2 aO a1 o1 b2 o2)
  have hAB' : A' ≠ B' := by
    rintro rfl
    exact n12 (line_unique hl1 hl2 aO' a1' o1 b2' o2)
  have p1 := plane_isPlane (s1 a1) (s2 b2) hAB hC₁
  have p2 := plane_isPlane (s1 a1') (s2 b2') hAB' hC₁'
  obtain ⟨mA, mB, mC⟩ := mem_plane (K := K) A B (n +ᵥ C)
  obtain ⟨mA', mB', mC'⟩ := mem_plane (K := K) A' B' ((t • n) +ᵥ C')
  -- the two planes are different
  have ne : plane K A B (n +ᵥ C) ≠ plane K A' B' ((t • n) +ᵥ C') := by
    intro e
    have h1 : l₁ ⊆ plane K A B (n +ᵥ C) := line_subset_of_two hl1 a1 a1' aa mA (e.symm.subset mA')
    have h2 : l₂ ⊆ plane K A B (n +ᵥ C) := line_subset_of_two hl2 b2 b2' bb mB (e.symm.subset mB')
    exact none ⟨_, p1, h1, h2, line_subset (h1 o1) mC⟩
  have mP : P ∈ plane K A B (n +ᵥ C) ∩ plane K A' B' ((t • n) +ᵥ C') :=
    ⟨line_subset mA mB hP, line_subset mA' mB' hP'⟩
  have meet := planes_meet hV p1 p2 ne mP.1 mP.2
  obtain ⟨⟨q1, q2⟩, q3, q4, q5, q6⟩ := above hU hn hO (s2 b2) (s3 c3)
    (indep_of_lines hl2 hl3 n23 o2 o3 b2 c3 bO cO) hB' hC'
  obtain ⟨⟨r1, r2⟩, r3, r4, r5, r6⟩ := above hU hn hO (s1 a1) (s3 c3)
    (indep_of_lines hl1 hl3 n31.symm o1 o3 a1 c3 aO cO) hA' hC'
  have hQE : Q ∈ flat S U := line_subset (s2 b2) (s3 c3) hQ
  have hRE : R ∈ flat S U := line_subset (s3 c3) (s1 a1) hR
  obtain ⟨Q₁, ⟨hQ₁, sQ⟩, -⟩ := q5 Q hQE
  obtain ⟨R₁, ⟨hR₁, sR⟩, -⟩ := r5 R hRE
  obtain ⟨k1, k2⟩ := q6 Q hQ hQ' Q₁ hQ₁ sQ
  obtain ⟨k3, k4⟩ := r6 R (line_comm (K := K) C A ▸ hR) (line_comm (K := K) C' A' ▸ hR') R₁ hR₁ sR
  have mQ : Q₁ ∈ plane K A B (n +ᵥ C) ∩ plane K A' B' ((t • n) +ᵥ C') :=
    ⟨line_subset mB mC k1, line_subset mB' mC' k2⟩
  have mR : R₁ ∈ plane K A B (n +ᵥ C) ∩ plane K A' B' ((t • n) +ᵥ C') :=
    ⟨line_subset mA mC k3, line_subset mA' mC' k4⟩
  rw [Lifted, line_comm (K := K) (n +ᵥ C) A, line_comm (K := K) ((t • n) +ᵥ C') A']
  refine ⟨⟨e1, ⟨O, (n +ᵥ C) -ᵥ O, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨t, e1⟩⟩,
    ⟨s3 c3, 1, by rw [one_smul]⟩, ⟨s3 c3', t, rfl⟩, hC₁, hC₁'⟩, only, none, p1, p2, ne, meet, mP,
    ⟨plane_isPlane hO (s2 b2) bO.symm hC₁, side_subset O B _,
      line_subset q1 q2, q4, q3, q5⟩,
    ⟨plane_isPlane hO (s1 a1) aO.symm hC₁, side_subset O A _,
      line_subset r1 r2, r4, r3, r5⟩,
    ⟨Q₁, R₁, sQ, sR, k1, k2, k3, k4, mQ, mR, onOneLine_of_isLine meet mP mQ mR⟩,
    fun L hL => shadow_line hV hU hn S hL,
    onOneLine_shadow hV hU hn S meet mP mQ mR ⟨line_subset (s1 a1) (s2 b2) hP, 0, by simp⟩ sQ sR⟩

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The line through `(A, 0)` and `(B, 0)` in `X × K`. -/
theorem lift_line {A B P : X} (h : P ∈ line K A B) :
    ((P, 0) : X × K) ∈ line K ((A, 0) : X × K) (B, 0) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, by ext <;> simp⟩

/-- `(A, 0)`, `(B, 0)`, `(C, 0)` are on one line in `X × K` iff `A`, `B`, `C` are in `X`. -/
theorem lift_onOneLine {A B C : X} :
    OnOneLine K ((A, 0) : X × K) (B, 0) (C, 0) ↔ OnOneLine K A B C := by
  constructor
  · rintro ⟨P, v, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    exact ⟨P.1, v.1, ⟨a, congrArg Prod.fst ha⟩, ⟨b, congrArg Prod.fst hb⟩,
      ⟨c, congrArg Prod.fst hc⟩⟩
  · rintro ⟨P, v, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    exact ⟨(P, 0), (v, 0), ⟨a, by ext <;> simp⟩, ⟨b, by ext <;> simp⟩, ⟨c, by ext <;> simp⟩⟩

theorem lift_isLine {L : Set X} (hL : IsLine K L) :
    IsLine K ((fun x : X => ((x, 0) : X × K)) '' L) := by
  obtain ⟨P, v, hv, rfl⟩ := hL
  refine ⟨(P, 0), (v, 0), fun h => hv (congrArg Prod.fst h), ?_⟩
  ext Z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨t, rfl⟩, by ext <;> simp⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨t, rfl⟩, rfl⟩, by ext <;> simp⟩

/-- Every plane `X` is the plane `X × 0` of the space `X × K`, and so the theorem holds in it. -/
theorem in_a_plane (hV : finrank K V = 2) {l₁ l₂ l₃ : Set X} {O A B C A' B' C' P Q R : X}
    (h : Figure K Set.univ l₁ l₂ l₃ O A B C A' B' C' P Q R) : OnOneLine K P Q R := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let U : Submodule K (V × K) := LinearMap.range (LinearMap.inl K V K)
  have hU : finrank K U = 2 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, hV]
  have hE : ∀ x : X, ((x, 0) : X × K) ∈ flat ((O, 0) : X × K) U := fun x =>
    ⟨(x -ᵥ O, 0), ⟨x -ᵥ O, rfl⟩, by ext <;> simp⟩
  have inj : Function.Injective fun x : X => ((x, 0) : X × K) := fun x y e => congrArg Prod.fst e
  have sub : ∀ L : Set X, (fun x : X => ((x, 0) : X × K)) '' L ⊆ flat ((O, 0) : X × K) U := by
    rintro L _ ⟨x, -, rfl⟩
    exact hE x
  obtain ⟨⟨hl1, hl2, hl3⟩, -, ⟨n12, n23, n31⟩, ⟨o1, o2, o3⟩, ⟨a1, a1'⟩, ⟨b2, b2'⟩,
    ⟨c3, c3'⟩, ⟨aO, bO, cO, aO', bO', cO'⟩, ⟨aa, bb, cc⟩, t1, t2, ⟨hP, hP'⟩, ⟨hQ, hQ'⟩,
    ⟨hR, hR'⟩⟩ := h
  obtain ⟨-, ⟨n, hn⟩, ⟨t, ht⟩, h⟩ := lifting (K := K) (V := V × K) (X := X × K)
    (by rw [finrank_prod, hV, finrank_self]) (O, 0) U hU
    (l₁ := (fun x : X => ((x, 0) : X × K)) '' l₁) (l₂ := (fun x : X => ((x, 0) : X × K)) '' l₂)
    (l₃ := (fun x : X => ((x, 0) : X × K)) '' l₃) (O := (O, 0)) (A := (A, 0)) (B := (B, 0))
    (C := (C, 0)) (A' := (A', 0)) (B' := (B', 0)) (C' := (C', 0)) (P := (P, 0)) (Q := (Q, 0))
    (R := (R, 0))
    ⟨⟨lift_isLine hl1, lift_isLine hl2, lift_isLine hl3⟩, ⟨sub _, sub _, sub _⟩,
      ⟨inj.image_injective.ne n12, inj.image_injective.ne n23, inj.image_injective.ne n31⟩,
      ⟨⟨O, o1, rfl⟩, ⟨O, o2, rfl⟩, ⟨O, o3, rfl⟩⟩, ⟨⟨A, a1, rfl⟩, ⟨A', a1', rfl⟩⟩,
      ⟨⟨B, b2, rfl⟩, ⟨B', b2', rfl⟩⟩, ⟨⟨C, c3, rfl⟩, ⟨C', c3', rfl⟩⟩,
      ⟨inj.ne aO, inj.ne bO, inj.ne cO, inj.ne aO', inj.ne bO', inj.ne cO'⟩,
      ⟨inj.ne aa, inj.ne bb, inj.ne cc⟩, fun h => t1 (lift_onOneLine.1 h),
      fun h => t2 (lift_onOneLine.1 h), ⟨lift_line hP, lift_line hP'⟩,
      ⟨lift_line hQ, lift_line hQ'⟩, ⟨lift_line hR, lift_line hR'⟩⟩
  exact lift_onOneLine.1 (h n t hn ht).2.2.2.2.2.2.2.2.2.2.2.2

end

/-- The claim `m7`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- in a space of dimension 3 let the figure of the theorem of Desargues lie in a plane `S + U`
    (finrank K V = 3 → ∀ (S : X) (U : Submodule K V), finrank K U = 2 →
      ∀ (l₁ l₂ l₃ : Set X) (O A B C A' B' C' P Q R : X),
      Figure K (flat S U) l₁ l₂ l₃ O A B C A' B' C' P Q R →
      -- the sides that meet in `P`, `Q`, `R` are on different lines
      (line K A B ≠ line K A' B' ∧ line K B C ≠ line K B' C' ∧ line K C A ≠ line K C' A') ∧
      -- there is a shift `n` that is not in the direction of the plane, and `C' = O + t (C - O)`
      (∃ n : V, n ∉ U) ∧ (∃ t : K, C' = (t • (C -ᵥ O)) +ᵥ O) ∧
      -- for all such `n` and `t` the points `C₁ = C + n` and `C₁' = C' + t n` lift the figure, with
      -- all the steps of the page
      (∀ (n : V) (t : K), n ∉ U → C' = (t • (C -ᵥ O)) +ᵥ O →
        Lifted S U l₁ l₂ O A B C A' B' C' P Q R n t (n +ᵥ C) ((t • n) +ᵥ C')) ∧
      -- so `P`, `Q`, `R` are on one line
      OnOneLine K P Q R) ∧
    -- the same in every space of dimension 2, because it is a plane of a space of dimension 3
    (finrank K V = 2 → ∀ (l₁ l₂ l₃ : Set X) (O A B C A' B' C' P Q R : X),
      Figure K Set.univ l₁ l₂ l₃ O A B C A' B' C' P Q R → OnOneLine K P Q R) := by
  refine ⟨fun hV S U hU l₁ l₂ l₃ O A B C A' B' C' P Q R h => ?_,
    fun hV l₁ l₂ l₃ O A B C A' B' C' P Q R h => in_a_plane hV h⟩
  obtain ⟨h1, ⟨n, hn⟩, ⟨t, ht⟩, h2⟩ := lifting hV S U hU h
  exact ⟨h1, ⟨n, hn⟩, ⟨t, ht⟩, h2, (h2 n t hn ht).2.2.2.2.2.2.2.2.2.2.2.2⟩

end Arche.Developments.MassesAndWater.Claim7
