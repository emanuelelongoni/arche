import Arche.Lessons.First.G1Infinity.Harmonic

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.geo.infinity.cross-ratio.the-car`, the construction of the
fourth point in the section "With a ruler and nothing else".

The projective plane is `ℙ K W` with `finrank K W = 3`. As in the certificate of
`geo.infinity.harmonic`, the line through two different points `P`, `Q` is
`P.submodule ⊔ Q.submodule`, `P` lies on a line `L` if `P.submodule ≤ L`, `IsPt P w` says that
`P = K w` with `w ≠ 0`, and `OnLine P Q R` says that the three points lie on one line.
-/

namespace Arche.Developments.TheCar.Claim8

open scoped LinearAlgebra.Projectivization OnePoint
open Module Arche.Lessons.First.G1Infinity.CrossRatio Arche.Lessons.First.G1Infinity.Harmonic

section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Three points with linearly independent vectors are not on one line. -/
theorem not_onLine {A B C : ℙ K W} {a b c : W} (ha : IsPt A a) (hb : IsPt B b) (hc : IsPt C c)
    (hi : ∀ r s t : K, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0) : ¬ OnLine A B C := by
  rintro ⟨L, hL, hA, hB, hC⟩
  have hAB : A ≠ B := ha.ne hb fun s t e => by
    obtain ⟨h1, h2, -⟩ := hi s t 0 (by rw [← e]; module)
    exact ⟨h1, h2⟩
  rw [eq_sup hL hA hB hAB, hc.le_sup_iff ha hb] at hC
  obtain ⟨s, t, e⟩ := hC
  exact neg_ne_zero.2 one_ne_zero (hi s t (-1) (by rw [e]; module)).2.2

/-- Vectors that fit the drawing: `p` and `q` with `R = K (p + q)`, and `a` with
`C = K (a + p + q)`. -/
theorem exists_vectors_of_drawing (hW : finrank K W = 3) {P Q R A C : ℙ K W} {L : Submodule K W}
    (hL : finrank K L = 2) (hP : P.submodule ≤ L) (hQ : Q.submodule ≤ L) (hR : R.submodule ≤ L)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (hA : ¬ A.submodule ≤ L)
    (hC : C.submodule ≤ A.submodule ⊔ R.submodule) (hCA : C ≠ A) (hCR : C ≠ R) :
    ∃ p q a : W, IsPt P p ∧ IsPt Q q ∧ IsPt R (p + q) ∧ IsPt A a ∧ IsPt C (a + p + q) ∧
      ∀ r s t : K, r • p + s • q + t • a = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
  obtain ⟨p, q, hp, hq, hr⟩ := exists_frame hL hP hQ hR hPQ hPR hQR
  obtain ⟨a, ha⟩ := IsPt.exists A
  obtain ⟨c, hc⟩ := IsPt.exists C
  obtain ⟨s, t, rfl⟩ := (hc.le_sup_iff ha hr).1 hC
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hc
    exact hCR (hc.of_smul.eq hr)
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hc
    exact hCA (hc.of_smul.eq ha)
  have hn : ¬ OnLine P Q A := by
    rintro ⟨M, hM, h1, h2, h3⟩
    exact hA (h3.trans ((eq_sup hM h1 h2 hPQ).trans (eq_sup hL hP hQ hPQ).symm).le)
  have ha' : IsPt A ((t⁻¹ * s) • a) := ha.smul (mul_ne_zero (inv_ne_zero ht) hs)
  refine ⟨p, q, (t⁻¹ * s) • a, hp, hq, hr, ha', ?_, fun r s t => indep3 hW hp hq ha' hn⟩
  convert hc.smul (inv_ne_zero ht) using 1
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht]
  module

/-- The construction, with the vectors of the drawing: `B = K (a + p)`, `D = K (a + q)`, and the line
`BD` meets `PQ` exactly in `K (p - q)`. -/
theorem construction {P Q A C : ℙ K W} {p q a : W} (hp : IsPt P p) (hq : IsPt Q q)
    (ha : IsPt A a) (hc : IsPt C (a + p + q))
    (hi : ∀ r s t : K, r • p + s • q + t • a = 0 → r = 0 ∧ s = 0 ∧ t = 0) :
    (P ≠ A ∧ Q ≠ C ∧ P ≠ C ∧ Q ≠ A) ∧
    (∃! B : ℙ K W, B.submodule ≤ P.submodule ⊔ A.submodule ∧
      B.submodule ≤ Q.submodule ⊔ C.submodule) ∧
    (∃! D : ℙ K W, D.submodule ≤ P.submodule ⊔ C.submodule ∧
      D.submodule ≤ Q.submodule ⊔ A.submodule) ∧
    ∀ B D : ℙ K W,
      B.submodule ≤ P.submodule ⊔ A.submodule → B.submodule ≤ Q.submodule ⊔ C.submodule →
      D.submodule ≤ P.submodule ⊔ C.submodule → D.submodule ≤ Q.submodule ⊔ A.submodule →
      (¬ OnLine A B C ∧ ¬ OnLine A B D ∧ ¬ OnLine A C D ∧ ¬ OnLine B C D) ∧ B ≠ D ∧
      ∀ T : ℙ K W, (T.submodule ≤ B.submodule ⊔ D.submodule ∧
        T.submodule ≤ P.submodule ⊔ Q.submodule) ↔ IsPt T (p - q) := by
  have hn : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hc' : IsPt C (-(a + p + q)) := by simpa only [neg_one_smul] using hc.smul hn
  have hB := common_iff hp ha hq hc'
    (fun r s t e => by
      obtain ⟨h1, h2, h3⟩ := hi r t s (by rw [← e]; module)
      exact ⟨h1, h3, h2⟩) (by module)
  have hD : ∀ D : ℙ K W, (D.submodule ≤ P.submodule ⊔ C.submodule ∧
      D.submodule ≤ Q.submodule ⊔ A.submodule) ↔ IsPt D (q + a) := fun D => by
    rw [and_comm]
    exact common_iff hq ha hp hc'
      (fun r s t e => by
        obtain ⟨h1, h2, h3⟩ := hi t r s (by rw [← e]; module)
        exact ⟨h2, h3, h1⟩) (by module) D
  have hb0 : p + a ≠ 0 := fun h => one_ne_zero (hi 1 0 1 (by rw [← h]; module)).1
  have hd0 : q + a ≠ 0 := fun h => one_ne_zero (hi 0 1 1 (by rw [← h]; module)).2.1
  refine ⟨⟨hp.ne ha fun s t e => ?_, hq.ne hc fun s t e => ?_, hp.ne hc fun s t e => ?_,
    hq.ne ha fun s t e => ?_⟩, existsUnique_of_isPt hb0 hB, existsUnique_of_isPt hd0 hD, ?_⟩
  · obtain ⟨h1, -, h3⟩ := hi s 0 t (by rw [← e]; module)
    exact ⟨h1, h3⟩
  · obtain ⟨-, h2, h3⟩ := hi t (s + t) t (by rw [← e]; module)
    exact ⟨by linear_combination h2 - h3, h3⟩
  · obtain ⟨h1, -, h3⟩ := hi (s + t) t t (by rw [← e]; module)
    exact ⟨by linear_combination h1 - h3, h3⟩
  · obtain ⟨-, h2, h3⟩ := hi 0 s t (by rw [← e]; module)
    exact ⟨h2, h3⟩
  intro B D hB1 hB2 hD1 hD2
  have hb := (hB B).1 ⟨hB1, hB2⟩
  have hd := (hD D).1 ⟨hD1, hD2⟩
  have hd' : IsPt D (-(q + a)) := by simpa only [neg_one_smul] using hd.smul hn
  have hp' : IsPt P (-p) := by simpa only [neg_one_smul] using hp.smul hn
  refine ⟨⟨not_onLine ha hb hc fun r s t e => ?_, not_onLine ha hb hd fun r s t e => ?_,
    not_onLine ha hc hd fun r s t e => ?_, not_onLine hb hc hd fun r s t e => ?_⟩,
    hb.ne hd fun s t e => ?_, fun T => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hi (s + t) t (r + s + t) (by rw [← e]; module)
    exact ⟨by linear_combination h3 - h1, by linear_combination h1 - h2, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hi s t (r + s + t) (by rw [← e]; module)
    exact ⟨by linear_combination h3 - h1 - h2, h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hi s (s + t) (r + s + t) (by rw [← e]; module)
    exact ⟨by linear_combination h3 - h2, h1, by linear_combination h2 - h1⟩
  · obtain ⟨h1, h2, h3⟩ := hi (r + s) (s + t) (r + s + t) (by rw [← e]; module)
    exact ⟨by linear_combination h3 - h2, by linear_combination h1 + h2 - h3,
      by linear_combination h3 - h1⟩
  · obtain ⟨h1, h2, -⟩ := hi s t (s + t) (by rw [← e]; module)
    exact ⟨h1, h2⟩
  · rw [common_iff hb hd' hp' hq (fun r s t e => ?_) (by module) T,
      show p + a + -(q + a) = p - q by module]
    obtain ⟨h1, h2, h3⟩ := hi (r - t) (-s) (r - s) (by rw [← e]; module)
    exact ⟨by linear_combination h3 - h2, by linear_combination -h2,
      by linear_combination h3 - h2 - h1⟩

/-- There are points `A` and `C` as the construction wants them. -/
theorem exists_choice (hW : finrank K W = 3) {L : Submodule K W} (hL : finrank K L = 2) {R : ℙ K W}
    (hR : R.submodule ≤ L) : ∃ A C : ℙ K W, ¬ A.submodule ≤ L ∧
      C.submodule ≤ A.submodule ⊔ R.submodule ∧ C ≠ A ∧ C ≠ R := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ L := by
    by_contra! h
    rw [(Submodule.eq_top_iff'.2 h : L = ⊤), finrank_top, hW] at hL
    omega
  have ha0 : a ≠ 0 := fun h => ha (h ▸ L.zero_mem)
  have hA : IsPt (Projectivization.mk K a ha0) a := ⟨ha0, rfl⟩
  obtain ⟨r, hr⟩ := IsPt.exists R
  have hAL : ¬ (Projectivization.mk K a ha0).submodule ≤ L := fun h => ha ((hA.le_iff L).1 h)
  have hAR : Projectivization.mk K a ha0 ≠ R := fun h => hAL (h ▸ hR)
  have hi := fun s t e => hA.indep hr hAR (s := s) (t := t) e
  have h0 : a + r ≠ 0 := fun h => one_ne_zero (hi 1 1 (by rw [← h]; module)).1
  have hC : IsPt (Projectivization.mk K (a + r) h0) (a + r) := ⟨h0, rfl⟩
  refine ⟨_, _, hAL, (hC.le_sup_iff hA hr).2 ⟨1, 1, by module⟩, hC.ne hA fun s t e => ?_,
    hC.ne hr fun s t e => ?_⟩
  · obtain ⟨h1, h2⟩ := hi (s + t) s (by rw [← e]; module)
    exact ⟨h2, by linear_combination h1 - h2⟩
  · obtain ⟨h1, h2⟩ := hi s (s + t) (by rw [← e]; module)
    exact ⟨h1, by linear_combination h2 - h1⟩

end

/-- The claim `m8`, over every field, also if `1 + 1 = 0`. -/
theorem certificate {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (hW : finrank K W = 3)
    -- three different points of a line `L` of a projective plane
    (L : Submodule K W) (hL : finrank K L = 2) (P Q R : ℙ K W) (hP : P.submodule ≤ L)
    (hQ : Q.submodule ≤ L) (hR : R.submodule ≤ L) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    -- one can choose `A` outside the line, and `C` on `AR`, different from `A` and `R`
    (∃ A C : ℙ K W, ¬ A.submodule ≤ L ∧ C.submodule ≤ A.submodule ⊔ R.submodule ∧ C ≠ A ∧ C ≠ R) ∧
    -- there is one point `S` of the line `PQ`, the same for all choices, with the cross ratio `-1`;
    -- it is the only point of the line with this cross ratio
    ∃ S : ℙ K W, S.submodule ≤ L ∧ cr P Q R S = ((-1 : K) : OnePoint K) ∧
      (∀ T : ℙ K W, T.submodule ≤ L → cr P Q R T = ((-1 : K) : OnePoint K) → T = S) ∧
      -- it is not `P` or `Q`, and it is a new point exactly if `1 + 1 ≠ 0`
      S ≠ P ∧ S ≠ Q ∧ (S ≠ R ↔ (2 : K) ≠ 0) ∧
      ∀ A C : ℙ K W, ¬ A.submodule ≤ L → C.submodule ≤ A.submodule ⊔ R.submodule → C ≠ A → C ≠ R →
        -- `PA`, `QC`, `PC` and `QA` are lines
        (P ≠ A ∧ Q ≠ C ∧ P ≠ C ∧ Q ≠ A) ∧
        -- `PA` and `QC` meet in exactly one point, and so do `PC` and `QA`
        (∃! B : ℙ K W, B.submodule ≤ P.submodule ⊔ A.submodule ∧
          B.submodule ≤ Q.submodule ⊔ C.submodule) ∧
        (∃! D : ℙ K W, D.submodule ≤ P.submodule ⊔ C.submodule ∧
          D.submodule ≤ Q.submodule ⊔ A.submodule) ∧
        ∀ B D : ℙ K W,
          B.submodule ≤ P.submodule ⊔ A.submodule → B.submodule ≤ Q.submodule ⊔ C.submodule →
          D.submodule ≤ P.submodule ⊔ C.submodule → D.submodule ≤ Q.submodule ⊔ A.submodule →
          -- no three of the corners `A, B, C, D` are on one line
          (¬ OnLine A B C ∧ ¬ OnLine A B D ∧ ¬ OnLine A C D ∧ ¬ OnLine B C D) ∧
          -- and the line `BD` meets the line `PQ` exactly in `S`
          B ≠ D ∧ ∀ T : ℙ K W, (T.submodule ≤ B.submodule ⊔ D.submodule ∧
            T.submodule ≤ P.submodule ⊔ Q.submodule) ↔ T = S := by
  refine ⟨exists_choice hW hL hR, ?_⟩
  obtain ⟨p, q, hp, hq, hr⟩ := exists_frame hL hP hQ hR hPQ hPR hQR
  have hi := fun s t e => hp.indep hq hPQ (s := s) (t := t) e
  have hn : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h0 : p - q ≠ 0 := fun h => one_ne_zero (hi 1 (-1) (by rw [← h]; module)).1
  obtain ⟨S, hS⟩ : ∃ S : ℙ K W, IsPt S (p - q) := ⟨_, h0, rfl⟩
  have hSL : S.submodule ≤ L := by
    rw [eq_sup hL hP hQ hPQ]
    exact (hS.le_sup_iff hp hq).2 ⟨1, -1, by module⟩
  have hcr : cr P Q R S = ((-1 : K) : OnePoint K) := by
    refine cr_eq hPQ hp hq hr ?_
    convert hS.smul hn using 1
    module
  refine ⟨S, hSL, hcr, fun T hT e => ?_, hS.ne hp fun s t e => ?_, hS.ne hq fun s t e => ?_, ?_, ?_⟩
  · have h1 := cr_spec hL hP hQ hR hT hPQ hPR hQR
    have h2 := cr_spec hL hP hQ hR hSL hPQ hPR hQR
    rw [e] at h1
    rw [hcr] at h2
    exact h1.point_unique hPQ h2
  · obtain ⟨h1, h2⟩ := hi (s + t) (-s) (by rw [← e]; module)
    exact ⟨by linear_combination -h2, by linear_combination h1 + h2⟩
  · obtain ⟨h1, h2⟩ := hi s (t - s) (by rw [← e]; module)
    exact ⟨h1, by linear_combination h1 + h2⟩
  · constructor
    · intro h h2
      refine h (hS.eq ?_)
      rwa [show p - q = p + q - (2 : K) • q by module, h2, zero_smul, sub_zero]
    · intro h2
      refine hS.ne hr fun s t e => ?_
      obtain ⟨h3, h4⟩ := hi (s + t) (t - s) (by rw [← e]; module)
      exact ⟨(mul_eq_zero.1 (by linear_combination h3 - h4 : (2 : K) * s = 0)).resolve_left h2,
        (mul_eq_zero.1 (by linear_combination h3 + h4 : (2 : K) * t = 0)).resolve_left h2⟩
  · intro A C hA hC hCA hCR
    obtain ⟨p', q', a, hp', hq', hr', ha, hc, hi'⟩ :=
      exists_vectors_of_drawing hW hL hP hQ hR hPQ hPR hQR hA hC hCA hCR
    -- the vectors `p'`, `q'` are the old ones up to a common factor
    obtain ⟨m, hm, rfl, rfl⟩ := frame_unique hPQ hp hq hr hp' hq' hr'
    have hS' : IsPt S (m • p - m • q) := by
      rw [← smul_sub]
      exact hS.smul hm
    obtain ⟨h1, h2, h3, h4⟩ := construction hp' hq' ha hc hi'
    refine ⟨h1, h2, h3, fun B D hB1 hB2 hD1 hD2 => ?_⟩
    obtain ⟨h5, h6, h7⟩ := h4 B D hB1 hB2 hD1 hD2
    refine ⟨h5, h6, fun T => (h7 T).trans ⟨fun h => h.eq hS', ?_⟩⟩
    rintro rfl
    exact hS'

end Arche.Developments.TheCar.Claim8
