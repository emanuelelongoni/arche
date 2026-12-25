import Arche.Developments.MassesAndWater.SharedA
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.affine.ceva.masses-and-water`, stated in the section "Dip
the triangle into water" and in its pause.

A height is an affine function `h : X → K`, that is, `IsAffine K h` (geo.affine.map): it has a linear
part `L` with `h(P + v) = L(v) + h(P)`.
-/

namespace Arche.Developments.MassesAndWater.Claim5

open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple mem_line_iff exists_triple triple_iff)
open Lessons.First.G1Affine.Frames (IsAffine)
open ThreePoints.Shared (three_images onOneLine_iff map_triple left_mem right_mem)
open SharedA

/-- `D` lies strictly between `B` and `C`. -/
def StrictlyBetween {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (B D C : X) :
    Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ D = (t • (C -ᵥ B)) +ᵥ B

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The first statement of the claim. -/
theorem ratio {h : X → K} (hh : IsAffine K h) {B C D : X} (hB : h B ≠ 0) (hC : h C ≠ 0)
    (hD : D ∈ line K B C) (h0 : h D = 0) :
    (D -ᵥ B : V) = (-(h B / h C)) • (C -ᵥ D) ∧ D ≠ B ∧ D ≠ C := by
  refine ⟨?_, fun e => hB (e ▸ h0), fun e => hC (e ▸ h0)⟩
  obtain ⟨t, rfl⟩ := hD
  rw [height_line hh] at h0
  have e : t = -(h B / h C) * (1 - t) := by
    field_simp
    linear_combination h0
  rw [vadd_vsub, vsub_vadd_eq_vsub_sub]
  conv_lhs => rw [e]
  module

/-- If an affine function is 0 at one corner and at a point of a side through it, it is 0 at the
other corner of this side. -/
theorem next_zero {h : X → K} (hh : IsAffine K h) {B C D : X} (hD : D ∈ line K B C) (hDC : D ≠ C)
    (h0 : h D = 0) (hC : h C = 0) : h B = 0 := by
  obtain ⟨t, rfl⟩ := hD
  rw [height_line hh, hC, mul_zero, add_zero] at h0
  refine (mul_eq_zero.1 h0).resolve_left fun e => hDC ?_
  rw [← sub_eq_zero.1 e, one_smul, vsub_vadd]

/-- A triangle has a corner outside every line. -/
theorem corner_off {A B C : X} (hABC : ¬ OnOneLine K A B C) (P Q : X) :
    ∃ R : X, R ∉ line K P Q := by
  by_contra! hc
  exact hABC ⟨P, Q -ᵥ P, hc A, hc B, hc C⟩

/-- For every line there is an affine function that is 0 exactly on this line. -/
theorem exists_height (hV : Module.finrank K V = 2) {A B C : X} (hABC : ¬ OnOneLine K A B C)
    {P Q : X} (hPQ : P ≠ Q) : ∃ h : X → K, IsAffine K h ∧ ∀ R, h R = 0 ↔ R ∈ line K P Q := by
  obtain ⟨S, hS⟩ := corner_off hABC P Q
  have hT : ¬ OnOneLine K S P Q := not_onOneLine_rot (not_onOneLine_rot
    (mt (onOneLine_iff hPQ).1 hS))
  obtain ⟨h, ⟨hh, hS1, hP, hQ⟩, -⟩ := three_images (Y := K) hV hT (1 : K) 0 0
  refine ⟨h, hh, fun R => ?_⟩
  obtain ⟨a, b, c, hR⟩ := exists_triple hV hT R
  have h1 := (triple_iff.1 (map_triple hh hR)).2
  rw [hS1, hP, hQ] at h1
  simp only [vsub_eq_sub, smul_eq_mul] at h1
  rw [← mem_line_iff hT hR, show h R = a by linear_combination h1 - hR.1]

/-- The zeros of an affine function of a plane that is not constant form a line. -/
theorem zeros_line (hV : Module.finrank K V = 2) {h : X → K} (hh : IsAffine K h)
    (hc : ¬ ∃ c : K, ∀ R, h R = c) : ∃ P Q : X, P ≠ Q ∧ ∀ R, h R = 0 ↔ R ∈ line K P Q := by
  obtain ⟨L, hL⟩ := hh
  have O : X := Classical.arbitrary X
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hc ⟨h O, fun R => by simpa using hL O (R -ᵥ O)⟩
  have hs : Function.Surjective L := LinearMap.surjective hL0
  have hker : Module.finrank K (LinearMap.ker L) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, hV] at h1
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hker
  obtain ⟨w, hw⟩ := hs (-h O)
  have hP : h (w +ᵥ O) = 0 := by rw [hL, hw, vadd_eq_add, neg_add_cancel]
  refine ⟨w +ᵥ O, v +ᵥ (w +ᵥ O), fun e => hv0 (Subtype.ext ?_), fun R => ?_⟩
  · have h1 := congrArg (· -ᵥ (w +ᵥ O)) e
    simpa using h1.symm
  · have hR : h R = L (R -ᵥ (w +ᵥ O)) := by
      have h1 := hL (w +ᵥ O) (R -ᵥ (w +ᵥ O))
      rwa [vsub_vadd, hP, vadd_eq_add, add_zero] at h1
    constructor
    · intro h0
      obtain ⟨t, ht⟩ := hspan ⟨R -ᵥ (w +ᵥ O), hR.symm.trans h0⟩
      refine ⟨t, ?_⟩
      rw [vadd_vsub, eq_vadd_iff_vsub_eq]
      exact (congrArg Subtype.val ht).symm
    · rintro ⟨t, rfl⟩
      rw [hR, vadd_vsub, vadd_vsub, map_smul, LinearMap.mem_ker.1 hv, smul_zero]

/-- If `D - B = p(C - D)` and `h(B) + p h(C) = 0`, then `h(D) = 0`. -/
theorem zero_of_ratio {h : X → K} (hh : IsAffine K h) {B C D : X} (hBC : B ≠ C) {p : K}
    (hD : D ∈ line K B C) (hp : (D -ᵥ B : V) = p • (C -ᵥ D)) (h0 : h B + p * h C = 0) :
    h D = 0 := by
  obtain ⟨t, rfl⟩ := hD
  have hv : (C -ᵥ B : V) ≠ 0 := fun e => hBC (vsub_eq_zero_iff_eq.1 e).symm
  have e : t = p * (1 - t) := by
    apply smul_left_injective K hv
    simp only
    rw [vadd_vsub, vsub_vadd_eq_vsub_sub] at hp
    rw [hp]
    module
  rw [height_line hh]
  linear_combination (1 - t) * h0 + h C * e

/-- The heights of the corners of a side that is cut strictly between them. -/
theorem opposite {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] {h : X → ℝ}
    (hh : IsAffine ℝ h) {B C D : X} (hD : StrictlyBetween B D C) (h0 : h D = 0) :
    ∃ k : ℝ, 0 < k ∧ h B = -k * h C := by
  obtain ⟨t, ht, ht', rfl⟩ := hD
  rw [height_line hh] at h0
  have h1 : 0 < 1 - t := by linarith
  refine ⟨t / (1 - t), div_pos ht h1, ?_⟩
  field_simp
  linear_combination h0

end

/-- The claim `m5`. -/
theorem certificate :
    -- let `A`, `B`, `C` be a triangle in an affine plane over a field `K`
    (∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      Module.finrank K V = 2 → ∀ A B C : X, ¬ OnOneLine K A B C →
        -- if `h` is affine and not 0 at `B` and `C`, and `D` is a point of `BC` with `h(D) = 0`,
        -- then `D - B = -(h(B)/h(C)) (C - D)`, and `D` is not a corner
        (∀ h : X → K, IsAffine K h → h B ≠ 0 → h C ≠ 0 → ∀ D ∈ line K B C, h D = 0 →
          (D -ᵥ B : V) = (-(h B / h C)) • (C -ᵥ D) ∧ D ≠ B ∧ D ≠ C) ∧
        -- let `D`, `E`, `F` be points of the lines `BC`, `CA`, `AB`, not corners
        (∀ D ∈ line K B C, ∀ E ∈ line K C A, ∀ F ∈ line K A B,
          D ≠ B → D ≠ C → E ≠ C → E ≠ A → F ≠ A → F ≠ B →
          -- if they lie on one line, this is the line `DE`,
          (OnOneLine K D E F → D ≠ E ∧ F ∈ line K D E ∧
            -- there is an affine function that is 0 exactly on this line,
            (∃ h : X → K, IsAffine K h ∧ ∀ R, h R = 0 ↔ R ∈ line K D E) ∧
            -- and every such function is not 0 at `A`, `B`, `C`
            ∀ h : X → K, IsAffine K h → (∀ R, h R = 0 ↔ R ∈ line K D E) →
              h A ≠ 0 ∧ h B ≠ 0 ∧ h C ≠ 0) ∧
          -- if the product of the three ratios is -1, there is an affine function, not constant,
          -- that is 0 at `D`, `E`, `F`
          (∀ p q r : K, (D -ᵥ B : V) = p • (C -ᵥ D) → (E -ᵥ C : V) = q • (A -ᵥ E) →
            (F -ᵥ A : V) = r • (B -ᵥ F) → p * q * r = -1 →
            ∃ h : X → K, IsAffine K h ∧ (¬ ∃ c : K, ∀ R, h R = c) ∧
              h D = 0 ∧ h E = 0 ∧ h F = 0)) ∧
        -- exactly one affine function has given values at `A`, `B`, `C`
        (∀ x y z : K, ∃! h : X → K, IsAffine K h ∧ h A = x ∧ h B = y ∧ h C = z) ∧
        -- the zeros of an affine function that is not constant form a line
        (∀ h : X → K, IsAffine K h → (¬ ∃ c : K, ∀ R, h R = c) →
          ∃ P Q : X, P ≠ Q ∧ {R | h R = 0} = line K P Q)) ∧
    -- over the real numbers no line meets all three sides strictly between the corners
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X], Module.finrank ℝ V = 2 →
      ∀ A B C : X, ¬ OnOneLine ℝ A B C → ∀ P Q : X, P ≠ Q →
        ¬ ((∃ D ∈ line ℝ P Q, StrictlyBetween B D C) ∧ (∃ E ∈ line ℝ P Q, StrictlyBetween C E A) ∧
          ∃ F ∈ line ℝ P Q, StrictlyBetween A F B)) := by
  refine ⟨fun K V X _ _ _ _ hV A B C hABC => ⟨fun h hh hB hC D hD h0 => ratio hh hB hC hD h0,
    fun D hD E hE F hF hDB hDC hEC hEA hFA hFB => ⟨fun hl => ?_, fun p q r hp hq hr hpqr => ?_⟩,
    three_images hV hABC, fun h hh hc => ?_⟩, fun V X _ _ _ hV A B C hABC P Q hPQ => ?_⟩
  · have hDE : D ≠ E := by
      -- the only common point of `BC` and `CA` is `C`
      rintro rfl
      obtain ⟨a, b, c, h1⟩ := exists_triple hV hABC D
      have ha := (mem_line_iff hABC h1).2 hD
      have hb := (mem_line_iff (not_onOneLine_rot hABC) (triple_rot h1)).2 hE
      subst ha hb
      have hc : c = 1 := by simpa using h1.1
      subst hc
      exact hDC (triple_ext h1 (triple_third A B C))
    have hFl := (onOneLine_iff hDE).1 hl
    refine ⟨hDE, hFl, exists_height hV hABC hDE, fun h hh hz => ?_⟩
    have zD : h D = 0 := (hz D).2 (left_mem D E)
    have zE : h E = 0 := (hz E).2 (right_mem D E)
    have zF : h F = 0 := (hz F).2 hFl
    -- if one corner has the height 0, all have
    have ac : h A = 0 → h C = 0 := next_zero hh hE hEA zE
    have cb : h C = 0 → h B = 0 := next_zero hh hD hDC zD
    have ba : h B = 0 → h A = 0 := next_zero hh hF hFB zF
    have key : ¬ (h A = 0 ∧ h B = 0 ∧ h C = 0) := fun ⟨h1, h2, h3⟩ =>
      hABC ⟨D, E -ᵥ D, (hz A).1 h1, (hz B).1 h2, (hz C).1 h3⟩
    tauto
  · -- the heights `1`, `pq`, `-q` of `A`, `B`, `C`
    obtain ⟨h, ⟨hh, hA, hB, hC⟩, -⟩ := three_images (Y := K) hV hABC (1 : K) (p * q) (-q)
    have hBn := not_onOneLine_rot hABC
    have zD : h D = 0 := zero_of_ratio hh (sides_ne hABC) hD hp (by rw [hB, hC]; ring)
    refine ⟨h, hh, ?_, zD, zero_of_ratio hh (sides_ne hBn) hE hq (by rw [hC, hA]; ring),
      zero_of_ratio hh (sides_ne (not_onOneLine_rot hBn)) hF hr
        (by rw [hA, hB]; linear_combination hpqr)⟩
    rintro ⟨c, hc⟩
    exact one_ne_zero (hA.symm.trans ((hc A).trans ((hc D).symm.trans zD)))
  · obtain ⟨P, Q, hPQ, hR⟩ := zeros_line hV hh hc
    exact ⟨P, Q, hPQ, Set.ext hR⟩
  · rintro ⟨⟨D, hD, bD⟩, ⟨E, hE, bE⟩, ⟨F, hF, bF⟩⟩
    obtain ⟨h, hh, hz⟩ := exists_height hV hABC hPQ
    obtain ⟨k, hk, e1⟩ := opposite hh bD ((hz D).2 hD)
    obtain ⟨l, hl, e2⟩ := opposite hh bE ((hz E).2 hE)
    obtain ⟨m, hm, e3⟩ := opposite hh bF ((hz F).2 hF)
    -- `h(A)` is a negative multiple of itself
    have h1 : (1 + m * k * l) * h A = 0 := by
      rw [e1, e2] at e3
      linear_combination e3
    have hA : h A = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    have hC : h C = 0 := by rw [e2, hA, mul_zero]
    have hB : h B = 0 := by rw [e1, hC, mul_zero]
    exact hABC ⟨P, Q -ᵥ P, (hz A).1 hA, (hz B).1 hB, (hz C).1 hC⟩

end Arche.Developments.MassesAndWater.Claim5
