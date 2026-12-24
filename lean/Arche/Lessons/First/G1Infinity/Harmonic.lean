import Mathlib.LinearAlgebra.Dual.Lemmas
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for `geo.infinity.harmonic.proof`.

The conventions are those of `CrossRatio.lean`: the line through two different points `P`, `Q` is
`P.submodule ⊔ Q.submodule`, and `P` lies on a line `L` if `P.submodule ≤ L`.
-/

namespace Arche.Lessons.First.G1Infinity.Harmonic

open scoped LinearAlgebra.Projectivization OnePoint Affine
open Module Arche.Lessons.First.G1Affine.Thales Arche.Lessons.First.G1Infinity.CrossRatio

section Plane
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The three points lie on one line. -/
def OnLine (P Q R : ℙ K W) : Prop :=
  ∃ L : Submodule K W, finrank K L = 2 ∧ P.submodule ≤ L ∧ Q.submodule ≤ L ∧ R.submodule ≤ L

/-- In a projective plane a flat that is not the whole plane lies on a line. -/
theorem exists_line (hW : finrank K W = 3) {S : Submodule K W} (hS : S ≠ ⊤) :
    ∃ L : Submodule K W, finrank K L = 2 ∧ S ≤ L := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨φ, hφ, h⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 hS)
  refine ⟨LinearMap.ker φ, ?_, h⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ), finrank_top, finrank_self, hW] at h1
  omega

/-- The vectors of three points that do not lie on one line are linearly independent. In a plane they
are therefore a basis. -/
theorem indep3 (hW : finrank K W = 3) {P Q R : ℙ K W} {u v w : W} (hP : IsPt P u) (hQ : IsPt Q v)
    (hR : IsPt R w) (h : ¬ OnLine P Q R) {r s t : K} (e : r • u + s • v + t • w = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  have hS : ⊤ ≤ Submodule.span K (Set.range ![u, v, w]) := by
    by_contra hS
    obtain ⟨L, hL, hSL⟩ := exists_line hW fun h => hS h.ge
    refine h ⟨L, hL, (hP.le_iff L).2 ?_, (hQ.le_iff L).2 ?_, (hR.le_iff L).2 ?_⟩
    · exact hSL (Submodule.subset_span ⟨0, rfl⟩)
    · exact hSL (Submodule.subset_span ⟨1, rfl⟩)
    · exact hSL (Submodule.subset_span ⟨2, rfl⟩)
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hS (by simp [hW])
  have := Fintype.linearIndependent_iff.1 hli ![r, s, t] (by simpa [Fin.sum_univ_three] using e)
  exact ⟨this 0, this 1, this 2⟩

/-- Step 1: vectors of the four corners with the sum `0`. -/
theorem exists_vectors (hW : finrank K W = 3) {A B C D : ℙ K W} (hABC : ¬ OnLine A B C)
    (hABD : ¬ OnLine A B D) (hACD : ¬ OnLine A C D) (hBCD : ¬ OnLine B C D) :
    ∃ a b c d : W, IsPt A a ∧ IsPt B b ∧ IsPt C c ∧ IsPt D d ∧ a + b + c + d = 0 := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨a, ha⟩ := IsPt.exists A
  obtain ⟨b, hb⟩ := IsPt.exists B
  obtain ⟨c, hc⟩ := IsPt.exists C
  obtain ⟨d, hd⟩ := IsPt.exists D
  -- four vectors in dimension 3 have a relation that is not trivial
  have hdep : ¬ LinearIndependent K ![a, b, c, d] := fun h => by
    have := h.fintype_card_le_finrank
    simp [hW] at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have e : g 0 • a + g 1 • b + g 2 • c + g 3 • d = 0 := by
    simpa [Fin.sum_univ_four] using hg
  -- if one coefficient is `0`, all are `0`
  have all : (g 0 = 0 ∨ g 1 = 0 ∨ g 2 = 0 ∨ g 3 = 0) → False := by
    intro h
    apply hi
    rcases h with h | h | h | h
    · obtain ⟨h1, h2, h3⟩ := indep3 hW hb hc hd hBCD (r := g 1) (s := g 2) (t := g 3)
        (by rw [← e, h]; module)
      fin_cases i <;> assumption
    · obtain ⟨h1, h2, h3⟩ := indep3 hW ha hc hd hACD (r := g 0) (s := g 2) (t := g 3)
        (by rw [← e, h]; module)
      fin_cases i <;> assumption
    · obtain ⟨h1, h2, h3⟩ := indep3 hW ha hb hd hABD (r := g 0) (s := g 1) (t := g 3)
        (by rw [← e, h]; module)
      fin_cases i <;> assumption
    · obtain ⟨h1, h2, h3⟩ := indep3 hW ha hb hc hABC (r := g 0) (s := g 1) (t := g 2)
        (by rw [← e, h]; module)
      fin_cases i <;> assumption
  exact ⟨g 0 • a, g 1 • b, g 2 • c, g 3 • d, ha.smul fun h => all (by tauto),
    hb.smul fun h => all (by tauto), hc.smul fun h => all (by tauto),
    hd.smul fun h => all (by tauto), e⟩

/-- Step 2: if `x + y + z + w = 0`, the only common point of the lines `XY` and `ZW` is
`K (x + y)`. -/
theorem common_iff {X Y Z T : ℙ K W} {x y z w : W} (hx : IsPt X x) (hy : IsPt Y y)
    (hz : IsPt Z z) (hw : IsPt T w)
    (hi : ∀ r s t : K, r • x + s • y + t • z = 0 → r = 0 ∧ s = 0 ∧ t = 0)
    (e : x + y + z + w = 0) (P : ℙ K W) :
    (P.submodule ≤ X.submodule ⊔ Y.submodule ∧ P.submodule ≤ Z.submodule ⊔ T.submodule) ↔
      IsPt P (x + y) := by
  obtain rfl : w = -(x + y + z) := (neg_eq_of_add_eq_zero_right e).symm
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp⟩ := IsPt.exists P
    obtain ⟨r, s, rfl⟩ := (hp.le_sup_iff hx hy).1 h1
    obtain ⟨r', s', h⟩ := (hp.le_sup_iff hz hw).1 h2
    obtain ⟨h3, h4, -⟩ := hi (r + s') (s + s') (s' - r') (by
      linear_combination (norm := module) -h)
    obtain rfl : r = s := by linear_combination h3 - h4
    rw [← smul_add] at hp
    exact hp.of_smul
  · intro h
    exact ⟨(h.le_sup_iff hx hy).2 ⟨1, 1, by module⟩, (h.le_sup_iff hz hw).2 ⟨-1, -1, by module⟩⟩

/-- A condition that means `P = K w` holds for exactly one point. -/
theorem existsUnique_of_isPt {w : W} (hw : w ≠ 0) {p : ℙ K W → Prop} (h : ∀ P, p P ↔ IsPt P w) :
    ∃! P, p P :=
  ⟨Projectivization.mk K w hw, (h _).2 ⟨hw, rfl⟩, fun _ hP => ((h _).1 hP).eq ⟨hw, rfl⟩⟩

/-- Steps 2 to 4 in a projective plane. -/
theorem quadrilateral (hW : finrank K W = 3) {A B C D : ℙ K W} (hABC : ¬ OnLine A B C)
    (hABD : ¬ OnLine A B D) (hACD : ¬ OnLine A C D) (hBCD : ¬ OnLine B C D) :
    (∃! P : ℙ K W, P.submodule ≤ A.submodule ⊔ B.submodule ∧
      P.submodule ≤ C.submodule ⊔ D.submodule) ∧
    (∃! Q : ℙ K W, Q.submodule ≤ A.submodule ⊔ D.submodule ∧
      Q.submodule ≤ B.submodule ⊔ C.submodule) ∧
    ∀ P Q : ℙ K W,
      P.submodule ≤ A.submodule ⊔ B.submodule → P.submodule ≤ C.submodule ⊔ D.submodule →
      Q.submodule ≤ A.submodule ⊔ D.submodule → Q.submodule ≤ B.submodule ⊔ C.submodule →
      P ≠ Q ∧
      P.submodule ⊔ Q.submodule ≠ A.submodule ⊔ C.submodule ∧
      P.submodule ⊔ Q.submodule ≠ B.submodule ⊔ D.submodule ∧
      (∃! R : ℙ K W, R.submodule ≤ P.submodule ⊔ Q.submodule ∧
        R.submodule ≤ A.submodule ⊔ C.submodule) ∧
      (∃! S : ℙ K W, S.submodule ≤ P.submodule ⊔ Q.submodule ∧
        S.submodule ≤ B.submodule ⊔ D.submodule) ∧
      ∀ R S : ℙ K W,
        R.submodule ≤ P.submodule ⊔ Q.submodule → R.submodule ≤ A.submodule ⊔ C.submodule →
        S.submodule ≤ P.submodule ⊔ Q.submodule → S.submodule ≤ B.submodule ⊔ D.submodule →
        P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ S ≠ P ∧ cr P Q R S = ((-1 : K) : OnePoint K) := by
  -- Step 1
  obtain ⟨a, b, c, d, ha, hb, hc, hd, e⟩ := exists_vectors hW hABC hABD hACD hBCD
  have hi : ∀ r s t : K, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0 :=
    fun r s t h => indep3 hW ha hb hc hABC h
  have hi' : ∀ r s t : K, r • b + s • c + t • d = 0 → r = 0 ∧ s = 0 ∧ t = 0 :=
    fun r s t h => indep3 hW hb hc hd hBCD h
  -- Step 2: `P = K p` and `Q = K q` with `p = a + b` and `q = b + c`
  have hP := common_iff ha hb hc hd hi e
  have hQ : ∀ Q : ℙ K W, (Q.submodule ≤ A.submodule ⊔ D.submodule ∧
      Q.submodule ≤ B.submodule ⊔ C.submodule) ↔ IsPt Q (b + c) := fun Q => by
    rw [and_comm, sup_comm A.submodule]
    exact common_iff hb hc hd ha hi' (by rw [← e]; abel) Q
  have hpq : ∀ s t : K, s • (a + b) + t • (b + c) = 0 → s = 0 ∧ t = 0 := fun s t h => by
    obtain ⟨h1, -, h2⟩ := hi s (s + t) t (by rw [← h]; module)
    exact ⟨h1, h2⟩
  have hp0 : a + b ≠ 0 := fun h => one_ne_zero (hpq 1 0 (by rw [h]; module)).1
  have hq0 : b + c ≠ 0 := fun h => one_ne_zero (hpq 0 1 (by rw [h]; module)).2
  refine ⟨existsUnique_of_isPt hp0 hP, existsUnique_of_isPt hq0 hQ, ?_⟩
  intro P Q hP1 hP2 hQ1 hQ2
  have p := (hP P).1 ⟨hP1, hP2⟩
  have q := (hQ Q).1 ⟨hQ1, hQ2⟩
  have hPQ : P ≠ Q := p.ne q hpq
  -- Step 3: the points of `PQ` on `AC` and on `BD`
  have hR : ∀ R : ℙ K W, (R.submodule ≤ P.submodule ⊔ Q.submodule ∧
      R.submodule ≤ A.submodule ⊔ C.submodule) ↔ IsPt R ((a + b) - (b + c)) := by
    refine fun R => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨(h.le_sup_iff p q).2 ⟨1, -1, by module⟩,
      (h.le_sup_iff ha hc).2 ⟨1, -1, by module⟩⟩⟩
    obtain ⟨r, hr⟩ := IsPt.exists R
    obtain ⟨α, β, rfl⟩ := (hr.le_sup_iff p q).1 h1
    obtain ⟨s, t, h⟩ := (hr.le_sup_iff ha hc).1 h2
    have h3 := (hi (α - s) (α + β) (β - t) (by linear_combination (norm := module) -h)).2.1
    obtain rfl : β = -α := by linear_combination h3
    refine IsPt.of_smul (c := α) ?_
    convert hr using 1
    module
  have hS : ∀ S : ℙ K W, (S.submodule ≤ P.submodule ⊔ Q.submodule ∧
      S.submodule ≤ B.submodule ⊔ D.submodule) ↔ IsPt S ((a + b) + (b + c)) := by
    obtain rfl : d = -(a + b + c) := (neg_eq_of_add_eq_zero_right e).symm
    refine fun S => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨(h.le_sup_iff p q).2 ⟨1, 1, by module⟩,
      (h.le_sup_iff hb hd).2 ⟨1, -1, by module⟩⟩⟩
    obtain ⟨r, hr⟩ := IsPt.exists S
    obtain ⟨α, β, rfl⟩ := (hr.le_sup_iff p q).1 h1
    obtain ⟨s, δ, h⟩ := (hr.le_sup_iff hb hd).1 h2
    obtain ⟨h3, -, h4⟩ := hi (α + δ) (α + β - s + δ) (β + δ)
      (by linear_combination (norm := module) -h)
    obtain rfl : β = α := by linear_combination h4 - h3
    rw [← smul_add] at hr
    exact hr.of_smul
  have hr0 : (a + b) - (b + c) ≠ 0 := fun h =>
    one_ne_zero (hpq 1 (-1) (by rw [← h]; module)).1
  have hs0 : (a + b) + (b + c) ≠ 0 := fun h =>
    one_ne_zero (hpq 1 1 (by rw [← h]; module)).1
  -- a line different from `PQ` is one that does not contain all points of `PQ`
  refine ⟨hPQ, fun h => ?_, fun h => ?_, existsUnique_of_isPt hr0 hR, existsUnique_of_isPt hs0 hS, ?_⟩
  · have h1 := (hR P).1 ⟨le_sup_left, h ▸ le_sup_left⟩
    have h2 := (hR Q).1 ⟨le_sup_right, h ▸ le_sup_right⟩
    exact hPQ (h1.eq h2)
  · have h1 := (hS P).1 ⟨le_sup_left, h ▸ le_sup_left⟩
    have h2 := (hS Q).1 ⟨le_sup_right, h ▸ le_sup_right⟩
    exact hPQ (h1.eq h2)
  -- Step 4: the vectors `p` and `-q` are suitable for the cross ratio
  intro R S hR1 hR2 hS1 hS2
  have r := (hR R).1 ⟨hR1, hR2⟩
  have s := (hS S).1 ⟨hS1, hS2⟩
  have q' : IsPt Q (-(b + c)) := by
    simpa only [neg_one_smul] using q.smul (neg_ne_zero.2 (one_ne_zero (α := K)))
  refine ⟨hPQ, p.ne r fun x y h => ?_, q.ne r fun x y h => ?_, s.ne p fun x y h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hpq (x + y) (-y) (by rw [← h]; module)
    exact ⟨by linear_combination h1 + h2, by linear_combination -h2⟩
  · obtain ⟨h1, h2⟩ := hpq y (x - y) (by rw [← h]; module)
    exact ⟨by linear_combination h1 + h2, h1⟩
  · obtain ⟨h1, h2⟩ := hpq (x + y) x (by rw [← h]; module)
    exact ⟨h2, by linear_combination h1 - h2⟩
  · refine cr_eq hPQ p q' (by rwa [← sub_eq_add_neg]) ?_
    have := s.smul (neg_ne_zero.2 (one_ne_zero (α := K)))
    convert this using 1
    module

end Plane

section Affine
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- If a point at infinity `K (0, v)` lies on the line through `A` and `B`, then `v` is a multiple of
`B - A`. -/
theorem infinity_on_line {O A B : X} {P : ℙ K (K × V)} {v : V} (hP : IsPt P ((0 : K), v))
    (h : P.submodule ≤ (hat O A).submodule ⊔ (hat O B).submodule) :
    ∃ t : K, t ≠ 0 ∧ v = t • (B -ᵥ A) := by
  obtain ⟨s, t, e⟩ := (hP.le_sup_iff (isPt_hat O A) (isPt_hat O B)).1 h
  have e1 : s + t = 0 := by simpa using congrArg Prod.fst e
  have e2 : s • (A -ᵥ O) + t • (B -ᵥ O) = v := by simpa using congrArg Prod.snd e
  obtain rfl : s = -t := eq_neg_of_add_eq_zero_left e1
  have e3 : v = t • (B -ᵥ A) := by
    rw [← e2, ← vsub_sub_vsub_cancel_right B A O]; module
  refine ⟨t, ?_, e3⟩
  rintro rfl
  exact hP.1 (by rw [e3, zero_smul]; rfl)

/-- If `R` is on the line through `K (0, v)` and `Q`, then `R - Q` is a multiple of `v`. -/
theorem point_on_line {O Q R : X} {P : ℙ K (K × V)} {v : V} (hP : IsPt P ((0 : K), v))
    (h : (hat O R).submodule ≤ P.submodule ⊔ (hat O Q).submodule) :
    ∃ t : K, R -ᵥ Q = t • v := by
  obtain ⟨s, t, e⟩ := ((isPt_hat O R).le_sup_iff hP (isPt_hat O Q)).1 h
  have e1 : t = 1 := by simpa using congrArg Prod.fst e
  have e2 : s • v + t • (Q -ᵥ O) = R -ᵥ O := by simpa using congrArg Prod.snd e
  refine ⟨s, ?_⟩
  rw [← vsub_sub_vsub_cancel_right R Q O, ← e2, e1]; module

/-- If `P = K (0, v)` lies on the lines `AB` and `CD` and the four points are not at infinity, then
the lines `AB` and `CD` of the affine space are parallel. -/
theorem parallel {O A B C D : X} {P : ℙ K (K × V)} {v : V} (hP : IsPt P ((0 : K), v))
    (h : P.submodule ≤ (hat O A).submodule ⊔ (hat O B).submodule)
    (h' : P.submodule ≤ (hat O C).submodule ⊔ (hat O D).submodule) :
    line[K, A, B] ∥ line[K, C, D] := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev,
    vectorSpan_pair_rev]
  obtain ⟨s, hs, e⟩ := infinity_on_line hP h
  obtain ⟨t, ht, e'⟩ := infinity_on_line hP h'
  rw [← Submodule.span_singleton_smul_eq hs.isUnit, ← e,
    ← Submodule.span_singleton_smul_eq ht.isUnit (D -ᵥ C), ← e']

/-- Step 5: if `cr(P, Q, R, S) = -1` and only `P` is at infinity, `Q` is the midpoint of `R`, `S`. -/
theorem midpoint_of_cr [Invertible (2 : K)] {O Q R S : X} {P : ℙ K (K × V)} {v : V}
    (hP : IsPt P ((0 : K), v)) (hQR : Q ≠ R)
    (hR : (hat O R).submodule ≤ P.submodule ⊔ (hat O Q).submodule)
    (hS : (hat O S).submodule ≤ P.submodule ⊔ (hat O Q).submodule)
    (h : cr P (hat O Q) (hat O R) (hat O S) = ((-1 : K) : OnePoint K)) :
    Q = midpoint K R S := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hP.1 rfl
  -- the line `l` through `Q` with the direction `K v`
  let l : AffineSubspace K X := AffineSubspace.mk' Q (Submodule.span K {v})
  have hl : IsLine l := ⟨⟨Q, AffineSubspace.self_mem_mk' _ _⟩, by
    rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hv0⟩
  have mem : ∀ {T : X}, (∃ t : K, T -ᵥ Q = t • v) → T ∈ l := by
    rintro T ⟨t, ht⟩
    rw [AffineSubspace.mem_mk', ht]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hI : IsInfinityOf P l := ⟨v, by
    rw [AffineSubspace.direction_mk']; exact Submodule.mem_span_singleton_self v, hP⟩
  -- part (b) of the statement on cross ratios
  obtain ⟨t, ht, e⟩ := cr_infinity O hl hI (AffineSubspace.self_mem_mk' _ _)
    (mem (point_on_line hP hR)) (mem (point_on_line hP hS)) hQR
  obtain rfl : t = -1 := OnePoint.coe_injective (e.symm.trans h)
  have hSQ : S -ᵥ Q = -(R -ᵥ Q) := by rw [ht.2, neg_one_smul]
  apply vsub_left_injective R
  change Q -ᵥ R = midpoint K R S -ᵥ R
  rw [midpoint_vsub_left, ← vsub_sub_vsub_cancel_right S R Q, hSQ, ← neg_vsub_eq_vsub_rev R Q,
    show -(R -ᵥ Q) - (R -ᵥ Q) = (2 : K) • -(R -ᵥ Q) by module, invOf_smul_smul]

end Affine

/-- Certifies `geo.infinity.harmonic.proof`. The first part is the common hypothesis with part (a) in
a projective plane over any field, the second is part (b). An inverse of `2` in `K` exists exactly if
`1 + 1 ≠ 0`. The last clause of (b) says that `AB` and `CD` are parallel if `A`, `B`, `C`, `D` are not
at infinity. -/
theorem harmonic {K : Type*} [Field K] :
    (∀ {W : Type*} [AddCommGroup W] [Module K W], finrank K W = 3 → ∀ A B C D : ℙ K W,
      ¬ OnLine A B C → ¬ OnLine A B D → ¬ OnLine A C D → ¬ OnLine B C D →
      (∃! P : ℙ K W, P.submodule ≤ A.submodule ⊔ B.submodule ∧
        P.submodule ≤ C.submodule ⊔ D.submodule) ∧
      (∃! Q : ℙ K W, Q.submodule ≤ A.submodule ⊔ D.submodule ∧
        Q.submodule ≤ B.submodule ⊔ C.submodule) ∧
      ∀ P Q : ℙ K W,
        P.submodule ≤ A.submodule ⊔ B.submodule → P.submodule ≤ C.submodule ⊔ D.submodule →
        Q.submodule ≤ A.submodule ⊔ D.submodule → Q.submodule ≤ B.submodule ⊔ C.submodule →
        P ≠ Q ∧
        P.submodule ⊔ Q.submodule ≠ A.submodule ⊔ C.submodule ∧
        P.submodule ⊔ Q.submodule ≠ B.submodule ⊔ D.submodule ∧
        (∃! R : ℙ K W, R.submodule ≤ P.submodule ⊔ Q.submodule ∧
          R.submodule ≤ A.submodule ⊔ C.submodule) ∧
        (∃! S : ℙ K W, S.submodule ≤ P.submodule ⊔ Q.submodule ∧
          S.submodule ≤ B.submodule ⊔ D.submodule) ∧
        ∀ R S : ℙ K W,
          R.submodule ≤ P.submodule ⊔ Q.submodule → R.submodule ≤ A.submodule ⊔ C.submodule →
          S.submodule ≤ P.submodule ⊔ Q.submodule → S.submodule ≤ B.submodule ⊔ D.submodule →
          P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ S ≠ P ∧ cr P Q R S = ((-1 : K) : OnePoint K)) ∧
    (∀ [Invertible (2 : K)] {V X : Type*} [AddCommGroup V] [Module K V] [AddTorsor V X] (O : X),
      finrank K V = 2 → ∀ A B C D P : ℙ K (K × V),
      ¬ OnLine A B C → ¬ OnLine A B D → ¬ OnLine A C D → ¬ OnLine B C D →
      ∀ Q R S : X,
        P.submodule ≤ A.submodule ⊔ B.submodule → P.submodule ≤ C.submodule ⊔ D.submodule →
        (hat O Q).submodule ≤ A.submodule ⊔ D.submodule →
        (hat O Q).submodule ≤ B.submodule ⊔ C.submodule →
        (hat O R).submodule ≤ P.submodule ⊔ (hat O Q).submodule →
        (hat O R).submodule ≤ A.submodule ⊔ C.submodule →
        (hat O S).submodule ≤ P.submodule ⊔ (hat O Q).submodule →
        (hat O S).submodule ≤ B.submodule ⊔ D.submodule →
        (∃ v : V, IsPt P ((0 : K), v)) →
        Q = midpoint K R S ∧
        ∀ A' B' C' D' : X, A = hat O A' → B = hat O B' → C = hat O C' → D = hat O D' →
          line[K, A', B'] ∥ line[K, C', D']) := by
  refine ⟨fun hW A B C D h1 h2 h3 h4 => quadrilateral hW h1 h2 h3 h4, ?_⟩
  intro _ V X _ _ _ O hV A B C D P h1 h2 h3 h4 Q R S hP1 hP2 hQ1 hQ2 hR1 hR2 hS1 hS2 ⟨v, hv⟩
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have hW : finrank K (K × V) = 3 := by rw [finrank_prod, finrank_self, hV]
  obtain ⟨-, -, -, -, -, h⟩ :=
    (quadrilateral hW h1 h2 h3 h4).2.2 P (hat O Q) hP1 hP2 hQ1 hQ2
  obtain ⟨-, -, hQR, -, hcr⟩ := h (hat O R) (hat O S) hR1 hR2 hS1 hS2
  refine ⟨midpoint_of_cr hv (fun h => hQR (h ▸ rfl)) hR1 hS1 hcr, ?_⟩
  rintro A' B' C' D' rfl rfl rfl rfl
  exact parallel hv hP1 hP2

end Arche.Lessons.First.G1Infinity.Harmonic
