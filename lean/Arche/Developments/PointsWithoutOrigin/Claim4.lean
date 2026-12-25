import Arche.Developments.PointsWithoutOrigin.Claim2
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.actions.torsor.points-without-origin`, stated in the
section "Three points instead of a zero".

An affine space `X` for `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point `P + v` and `Q -ᵥ P`
is the shift `Q - P`. Its dimension is that of `V`. From the certificate of `m2`:
`average l P O = O + l_1 (P_1 - O) + ... + l_n (P_n - O)`.
-/

open Claim2 (average exists_shift)

section
variable (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `A`, `B` and `C` lie on one line: they are all of the form `P + t v` with one point `P` and one
shift `v`. -/
def OnOneLine (A B C : X) : Prop :=
  ∃ (P : X) (v : V), (∃ t : K, A = (t • v) +ᵥ P) ∧ (∃ t : K, B = (t • v) +ᵥ P) ∧
    ∃ t : K, C = (t • v) +ᵥ P

/-- The line through `P` and `Q` (for `P ≠ Q`): the points `P + t (Q - P)` with `t` in `K`. -/
def line (P Q : X) : Set X := {R | ∃ t : K, R = (t • (Q -ᵥ P)) +ᵥ P}

variable {K}

/-- `P = aA + bB + cC` with `a + b + c = 1`, computed from any origin `O`. -/
def IsTriple (A B C P : X) (a b c : K) : Prop :=
  a + b + c = 1 ∧ ∀ O : X, P = average ![a, b, c] ![A, B, C] O

/-- The segment from `P` to `Q`: the points `P + t (Q - P)` with `0 ≤ t ≤ 1`. -/
def segment {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (P Q : X) : Set X :=
  {R | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ R = (t • (Q -ᵥ P)) +ᵥ P}

theorem triple_iff {A B C P : X} {a b c : K} :
    IsTriple A B C P a b c ↔
      a + b + c = 1 ∧ P -ᵥ A = b • (B -ᵥ A) + c • (C -ᵥ A) := by
  refine and_congr_right fun h => ?_
  have hs : ∑ i, (![a, b, c] : Fin 3 → K) i = 1 := by simpa [Fin.sum_univ_three] using h
  have hA : average ![a, b, c] ![A, B, C] A = (b • (B -ᵥ A) + c • (C -ᵥ A)) +ᵥ A := by
    simp [average, Fin.sum_univ_three]
  constructor
  · intro hP
    rw [hP A, hA, vadd_vsub]
  · intro hP O
    rw [Claim2.average_indep hs _ O A, hA, ← hP, vsub_vadd]

theorem indep {A B C : X} (h : ¬ OnOneLine K A B C) :
    LinearIndependent K ![(B -ᵥ A : V), C -ᵥ A] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hs : s = 0 := by
    by_contra hs
    refine h ⟨A, C -ᵥ A, ⟨0, by simp⟩, ⟨-t / s, ?_⟩, ⟨1, by simp⟩⟩
    rw [eq_vadd_iff_vsub_eq]
    have h1 : s • (B -ᵥ A : V) = s • ((-t / s) • (C -ᵥ A)) := by
      rw [smul_smul, mul_div_cancel₀ _ hs, neg_smul]
      exact eq_neg_of_add_eq_zero_left hst
    exact smul_right_injective V hs h1
  refine ⟨hs, ?_⟩
  by_contra ht
  rw [hs, zero_smul, zero_add] at hst
  have h1 := (smul_eq_zero.1 hst).resolve_left ht
  exact h ⟨A, B -ᵥ A, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp [vsub_eq_zero_iff_eq.1 h1]⟩⟩

theorem coords_unique {A B C : X} (h : ¬ OnOneLine K A B C) {b c b' c' : K}
    (e : b • (B -ᵥ A : V) + c • (C -ᵥ A) = b' • (B -ᵥ A) + c' • (C -ᵥ A)) : b = b' ∧ c = c' := by
  have h1 := LinearIndependent.pair_iff.1 (indep h) (b - b') (c - c') (by
    rw [sub_smul, sub_smul, sub_add_sub_comm, e, sub_self])
  exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2⟩

theorem exists_triple (hV : Module.finrank K V = 2) {A B C : X} (h : ¬ OnOneLine K A B C) (P : X) :
    ∃ a b c : K, IsTriple A B C P a b c := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hs := (indep h).span_eq_top_of_card_eq_finrank' (by simp [hV])
  have hP : (P -ᵥ A : V) ∈ Submodule.span K (Set.range ![(B -ᵥ A : V), C -ᵥ A]) := by
    rw [hs]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hP
  obtain ⟨b, c, hbc⟩ := hP
  exact ⟨1 - b - c, b, c, triple_iff.2 ⟨by ring, hbc.symm⟩⟩

theorem mem_line_iff {A B C P : X} (h : ¬ OnOneLine K A B C) {a b c : K}
    (hP : IsTriple A B C P a b c) : a = 0 ↔ P ∈ line K B C := by
  obtain ⟨h1, h2⟩ := triple_iff.1 hP
  have hl : ∀ t : K, P = (t • (C -ᵥ B)) +ᵥ B ↔
      (P -ᵥ A : V) = (1 - t) • (B -ᵥ A) + t • (C -ᵥ A) := by
    intro t
    rw [← vsub_left_cancel_iff (p := A), vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A]
    constructor <;> intro e <;> rw [e] <;> module
  constructor
  · rintro rfl
    refine ⟨c, (hl c).2 ?_⟩
    rw [h2, show b = 1 - c by linear_combination h1]
  · rintro ⟨t, ht⟩
    obtain ⟨h3, h4⟩ := coords_unique h (h2.symm.trans ((hl t).1 ht))
    linear_combination h1 - h3 - h4

end

/-- The claim `m4`. -/
theorem certificate :
    -- let `A`, `B`, `C` be points of an affine space of dimension 2 that are not on one line
    (∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      Module.finrank K V = 2 → ∀ A B C : X, ¬ OnOneLine K A B C →
        -- every point `P` is `aA + bB + cC` with `a + b + c = 1` for exactly one triple
        (∀ P : X, ∃! t : K × K × K, IsTriple A B C P t.1 t.2.1 t.2.2) ∧
        -- `a = 0` holds exactly on the line `BC`
        (∀ (P : X) (a b c : K), IsTriple A B C P a b c → (a = 0 ↔ P ∈ line K B C))) ∧
    -- the same over the real numbers
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X],
      Module.finrank ℝ V = 2 → ∀ A B C : X, ¬ OnOneLine ℝ A B C →
        -- `a > 0` holds exactly for the points that are not on the line `BC` and are joined to `A`
        -- by a segment that does not meet it
        (∀ (P : X) (a b c : ℝ), IsTriple A B C P a b c →
          (0 < a ↔ P ∉ line ℝ B C ∧ ∀ R ∈ segment A P, R ∉ line ℝ B C)) ∧
        -- no point has `a`, `b` and `c` all negative
        (¬ ∃ (P : X) (a b c : ℝ), IsTriple A B C P a b c ∧ a < 0 ∧ b < 0 ∧ c < 0) ∧
        -- every other combination of signs occurs: let each of `σ`, `τ`, `ρ` be `1` or `-1`, not
        -- all `-1`; then some point has `a`, `b`, `c` with the signs `σ`, `τ`, `ρ`
        (∀ σ τ ρ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → (ρ = 1 ∨ ρ = -1) →
          ¬ (σ = -1 ∧ τ = -1 ∧ ρ = -1) →
          ∃ (P : X) (a b c : ℝ), IsTriple A B C P a b c ∧ 0 < σ * a ∧ 0 < τ * b ∧ 0 < ρ * c)) := by
  refine ⟨fun K V X _ _ _ _ hV A B C h => ⟨fun P => ?_, fun P a b c hP => mem_line_iff h hP⟩,
    fun V X _ _ _ hV A B C h => ⟨fun P a b c hP => ?_, ?_, ?_⟩⟩
  · obtain ⟨a, b, c, hP⟩ := exists_triple hV h P
    refine ⟨(a, b, c), hP, ?_⟩
    rintro ⟨a', b', c'⟩ hP'
    obtain ⟨h1, h2⟩ := triple_iff.1 hP
    obtain ⟨h1', h2'⟩ := triple_iff.1 hP'
    obtain ⟨rfl, rfl⟩ := coords_unique h (h2'.symm.trans h2)
    have : a' = a := by linear_combination h1' - h1
    rw [this]
  · obtain ⟨h1, h2⟩ := triple_iff.1 hP
    -- the first number of the point `A + t (P - A)` is `1 - t + t a`
    have hR : ∀ t : ℝ, IsTriple A B C ((t • (P -ᵥ A)) +ᵥ A) (1 - t + t * a) (t * b) (t * c) := by
      intro t
      refine triple_iff.2 ⟨by linear_combination t * h1, ?_⟩
      rw [vadd_vsub, h2]
      module
    constructor
    · intro ha
      refine ⟨fun hl => ha.ne' ((mem_line_iff h hP).2 hl), ?_⟩
      rintro R ⟨t, h0, h1, rfl⟩ hl
      have h3 := (mem_line_iff h (hR t)).2 hl
      rcases h0.eq_or_lt with rfl | h0
      · norm_num at h3
      · linarith [mul_pos h0 ha]
    · rintro ⟨h3, h4⟩
      by_contra ha
      have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 ha) fun e => h3 ((mem_line_iff h hP).1 e)
      have hp : 0 < 1 - a := by linarith
      refine h4 _ ⟨1 / (1 - a), by positivity, ?_, rfl⟩ ((mem_line_iff h (hR _)).1 ?_)
      · rw [div_le_one hp]; linarith
      · field_simp
        ring
  · rintro ⟨P, a, b, c, hP, ha, hb, hc⟩
    linarith [hP.1]
  · have mk : ∀ a b c : ℝ, a + b + c = 1 → ∃ P : X, IsTriple A B C P a b c := fun a b c e =>
      ⟨(b • (B -ᵥ A) + c • (C -ᵥ A)) +ᵥ A, triple_iff.2 ⟨e, vadd_vsub _ _⟩⟩
    rintro σ τ ρ (rfl | rfl) (rfl | rfl) (rfl | rfl) hn
    · obtain ⟨P, hP⟩ := mk (1 / 3) (1 / 3) (1 / 3) (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · obtain ⟨P, hP⟩ := mk 1 1 (-1) (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · obtain ⟨P, hP⟩ := mk 1 (-1) 1 (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · obtain ⟨P, hP⟩ := mk 3 (-1) (-1) (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · obtain ⟨P, hP⟩ := mk (-1) 1 1 (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · obtain ⟨P, hP⟩ := mk (-1) 3 (-1) (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · obtain ⟨P, hP⟩ := mk (-1) (-1) 3 (by norm_num)
      exact ⟨P, _, _, _, hP, by norm_num⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ hn

end Arche.Developments.PointsWithoutOrigin.Claim4
