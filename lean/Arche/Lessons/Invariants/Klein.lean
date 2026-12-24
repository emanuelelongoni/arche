import Arche.Lessons.Invariants.KleinForms
import Arche.Lessons.Invariants.KleinCovariants
namespace Arche.Lessons.Invariants.Klein
noncomputable section
open MvPolynomial Arche.Lessons.Invariants.Invariant Arche.Lessons.Invariants.KleinGroup
open Arche.Lessons.Invariants.KleinForms Arche.Lessons.Invariants.KleinCovariants
open Arche.Lessons.Invariants.KleinOrbits (orbit_card orbit_unique card_vertices orbit_vertices)
open Arche.Lessons.Invariants.KleinSphere (sphere)
open Arche.Lessons.Invariants.KleinVertices (vertices standard)

/-! ### Step 2: the three forms are invariant, and their zeros are the exceptional orbits -/

/-- The number of points in the orbit of `p`. -/
abbrev size (p : Pt) : ℕ := Nat.card (MulAction.orbit G p)

/-- An invariant form of degree `d` whose zeros are the points with an orbit of `d` elements. -/
structure Exceptional (F : Form) (d : ℕ) : Prop where
  hom : F.IsHomogeneous d
  inv : F ∈ fixed act
  ne : F ≠ 0
  zero : ∀ p : Pt, eval p.rep F = 0 ↔ size p = d

/-- If every zero has an orbit of `d` points, then the zeros are the whole orbit. -/
lemma exceptional {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (inv : F ∈ fixed act) (nz : F ≠ 0)
    (hd : 0 < d) (h60 : d ≠ 60) (h : ∀ p : Pt, eval p.rep F = 0 → size p = d) : Exceptional F d := by
  refine ⟨hF, inv, nz, fun p => ⟨h p, fun hp => ?_⟩⟩
  obtain ⟨q, hq⟩ := exists_zero hF hd
  have s := h q hq
  obtain ⟨g, rfl⟩ := orbit_unique (p := q) (q := p) (s.trans hp.symm) (by rw [show Nat.card _ = d from s]; exact h60)
  have := (zero_act g hF q).mpr hq
  rwa [inv g] at this

/-- An invariant form that vanishes at a zero of an exceptional form is divisible by this form. -/
lemma Exceptional.divide {F : Form} {d : ℕ} (e : Exceptional F d) {E : Form} {n : ℕ}
    (hE : E.IsHomogeneous n) (inv : E ∈ fixed act) (nz : E ≠ 0) {p : Pt} (hp : eval p.rep E = 0)
    (s : size p = d) : ∃ E' k, E = F * E' ∧ E' ∈ fixed act ∧ E'.IsHomogeneous k ∧ E' ≠ 0 ∧ n = d + k := by
  obtain ⟨c, k, h1, -, h2, h3, h4⟩ := KleinForms.divide e.hom e.inv e.ne ((e.zero p).mpr s)
  have k0 : k = 0 := by change d = size p + k at h4; omega
  subst k0
  obtain ⟨c, rfl⟩ := constant h2
  have c0 : c ≠ 0 := by rintro rfl; exact h3 C_0
  obtain ⟨E', k, e1, e2, e3, e4, e5⟩ := KleinForms.divide hE inv nz hp
  have cc : (C c : Form) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ c0, C_1]
  refine ⟨C c⁻¹ * E', k, ?_, (fixed act).mul_mem ((fixed act).algebraMap_mem _) e2, e3.C_mul _,
    mul_ne_zero (fun h => by rw [h, mul_zero] at cc; exact zero_ne_one cc) e4, ?_⟩
  · rw [e1, h1]; linear_combination -(orbitForm p * E') * cc
  · rw [e5]; change size p + k = _; rw [s]

lemma f_ne : f ≠ 0 := fun h => by have := f_one; rw [h] at this; simp at this
lemma H_ne : H ≠ 0 := fun h => by have := H_inf; rw [h] at this; simp at this
lemma T_ne : T ≠ 0 := fun h => by have := T_inf; rw [h] at this; simp at this

/-- `f` vanishes at the twelve vertices. -/
lemma f_vertex (i : Fin 12) : eval (vec i) f = 0 := by
  rw [eval_f]
  rcases vec_cases i with ⟨-, e⟩ | ⟨-, e⟩ | ⟨k, hk, -, e⟩ | ⟨k, hk, -, e⟩ <;> rw [e]
  · simp
  · simp
  · have := (KleinVertices.root_iff _).mpr ⟨k, hk, Or.inl rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (ε ^ k * (ε ^ 2 + ε ^ 3)) * this
  · have := (KleinVertices.root_iff _).mpr ⟨k, hk, Or.inr rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (ε ^ k * (ε + ε ^ 4)) * this

lemma f_fixed : f ∈ fixed act := by
  obtain ⟨E, hE⟩ : orbitForm (pt 0) ∣ f := by
    apply product_dvd f_homogeneous
    intro p hp
    rw [mem_points, orbit_vertices] at hp
    obtain ⟨i, rfl⟩ := hp
    exact (zero_mk f_homogeneous (vec_ne i)).mpr (f_vertex i)
  obtain ⟨k, hk, hom⟩ := cofactor f_homogeneous f_ne (product_homogeneous _) hE
  rw [card_points, card_vertices] at hk
  have k0 : k = 0 := by omega
  subst k0
  obtain ⟨c, rfl⟩ := constant hom
  rw [hE]
  exact (fixed act).mul_mem (orbitForm_fixed _) ((fixed act).algebraMap_mem _)

lemma act_pull (g : G) : act.act g =
    pull (g⁻¹.1.val 0 0) (g⁻¹.1.val 0 1) (g⁻¹.1.val 1 0) (g⁻¹.1.val 1 1) := by
  change pullback g⁻¹.1.val = _
  ext i : 1
  fin_cases i <;> simp only [pullback, pull, aeval_X, Fin.sum_univ_two] <;> rfl

/-- `H` and `T` are invariant by the chain rule, because `f` is invariant and `det g = 1`. -/
lemma HT_fixed : H ∈ fixed act ∧ T ∈ fixed act := by
  have h (g : G) : act.act g H = H ∧ act.act g T = T := by
    have hd := g⁻¹.1.det_coe
    rw [Matrix.det_fin_two] at hd
    have hf := f_fixed g
    rw [act_pull] at hf ⊢
    exact covariants _ _ _ _ hd hf
  exact ⟨fun g => (h g).1, fun g => (h g).2⟩

/-- The zeros of `f` are the orbit with `12` points. -/
lemma f_exceptional : Exceptional f 12 := by
  refine exceptional f_homogeneous f_fixed f_ne (by norm_num) (by norm_num) fun p hp => ?_
  obtain ⟨E, k, -, -, -, -, h⟩ := KleinForms.divide f_homogeneous f_fixed f_ne hp
  have := orbit_card p
  change 12 = size p + k at h
  change size p = 12 ∨ size p = 20 ∨ size p = 30 ∨ size p = 60 at this
  omega

/-- The zeros of `H` are the orbit with `20` points. -/
lemma H_exceptional : Exceptional H 20 := by
  refine exceptional H_homogeneous HT_fixed.1 H_ne (by norm_num) (by norm_num) fun p hp => ?_
  obtain ⟨E, k, -, e1, e2, e3, h⟩ := KleinForms.divide H_homogeneous HT_fixed.1 H_ne hp
  obtain ⟨a, b, c, e, hk⟩ := degrees k E e2 e1 e3
  have := orbit_card p
  change 20 = size p + k at h
  change size p = 12 ∨ size p = 20 ∨ size p = 30 ∨ size p = 60 at this
  omega

/-- The zeros of `T` are the orbit with `30` points. -/
lemma T_exceptional : Exceptional T 30 := by
  refine exceptional T_homogeneous HT_fixed.2 T_ne (by norm_num) (by norm_num) fun p hp => ?_
  obtain ⟨E, k, -, e1, e2, e3, h⟩ := KleinForms.divide T_homogeneous HT_fixed.2 T_ne hp
  obtain ⟨a, b, c, e, hk⟩ := degrees k E e2 e1 e3
  have := orbit_card p
  change 30 = size p + k at h
  change size p = 12 ∨ size p = 20 ∨ size p = 30 ∨ size p = 60 at this
  omega

/-! ### Step 3: the relation -/

/-- The combination of `f ^ 5` and `H ^ 3` that vanishes at `p`. -/
def pencil (p : Pt) : Form :=
  C (eval p.rep H ^ 3) * f ^ 5 + C (-eval p.rep f ^ 5) * H ^ 3

lemma pencil_homogeneous (p : Pt) : (pencil p).IsHomogeneous 60 :=
  ((f_homogeneous.pow 5).C_mul _).add ((H_homogeneous.pow 3).C_mul _)

lemma pencil_zero (p : Pt) : eval p.rep (pencil p) = 0 := by simp [pencil]; ring

lemma pencil_ne {p : Pt} (hp : eval p.rep f ≠ 0) : pencil p ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0]) h
  simp [pencil, f_inf, H_inf] at this
  exact hp this

lemma pencil_mem (p : Pt) : pencil p ∈ Algebra.adjoin ℂ {f, H, T} := by
  have hf : f ∈ Algebra.adjoin ℂ {f, H, T} := Algebra.subset_adjoin (by simp)
  have hH : H ∈ Algebra.adjoin ℂ {f, H, T} := Algebra.subset_adjoin (by simp)
  exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hf 5))
    (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hH 3))

lemma adjoin_le : Algebra.adjoin ℂ {f, H, T} ≤ fixed act := by
  rw [Algebra.adjoin_le_iff]
  rintro F (rfl | rfl | rfl)
  · exact f_fixed
  · exact HT_fixed.1
  · exact HT_fixed.2

/-- The combination that vanishes at a zero of `T` is a multiple of `T ^ 2`; two coefficients give the
scalars. -/
theorem relation : T ^ 2 + H ^ 3 = 1728 * f ^ 5 := by
  obtain ⟨p, hp⟩ := exists_zero T_homogeneous (by norm_num)
  have sp := (T_exceptional.zero p).mp hp
  have fp : eval p.rep f ≠ 0 := by rw [ne_eq, f_exceptional.zero p, sp]; norm_num
  obtain ⟨E, k, h1, h2, h3, h4, h5⟩ := T_exceptional.divide (pencil_homogeneous p)
    (adjoin_le (pencil_mem p)) (pencil_ne fp) (pencil_zero p) sp
  obtain rfl : k = 30 := by omega
  -- the other `30` zeros are the same orbit
  obtain ⟨q, hq⟩ := exists_zero h3 (by norm_num)
  have sq : size q = 30 := by
    obtain ⟨E', k, -, e1, e2, e3, h⟩ := KleinForms.divide h3 h2 h4 hq
    obtain ⟨a, b, c, e, hk⟩ := degrees k E' e2 e1 e3
    have := orbit_card q
    change 30 = size q + k at h
    change size q = 12 ∨ size q = 20 ∨ size q = 30 ∨ size q = 60 at this
    omega
  obtain ⟨E', k, e1, -, e3, e4, e5⟩ := T_exceptional.divide h3 h2 h4 hq sq
  obtain rfl : k = 0 := by omega
  obtain ⟨c, rfl⟩ := constant e3
  have c0 : c ≠ 0 := by rintro rfl; exact e4 C_0
  have cc : (C c⁻¹ : Form) * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ c0, C_1]
  have rel : T ^ 2 = C (c⁻¹ * eval p.rep H ^ 3) * f ^ 5 + C (c⁻¹ * -eval p.rep f ^ 5) * H ^ 3 := by
    rw [e1, pencil] at h1
    rw [C_mul, C_mul]
    linear_combination -T ^ 2 * cc - C c⁻¹ * h1
  obtain ⟨hb, ha⟩ := compareScalars _ _ rel
  rw [rel, ha, hb, map_ofNat C 1728, C_neg, C_1]
  ring

/-! ### Step 4: the three forms generate all invariants -/

/-- Every homogeneous invariant is a polynomial in `f`, `H`, `T`: divide by the form of a zero. -/
lemma generate (d : ℕ) : ∀ F : Form, F.IsHomogeneous d → F ∈ fixed act →
    F ∈ Algebra.adjoin ℂ {f, H, T} := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro F hF inv
    by_cases nz : F = 0
    · rw [nz]; exact zero_mem _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨c, rfl⟩ := constant hF
      exact Subalgebra.algebraMap_mem _ c
    obtain ⟨p, hp⟩ := exists_zero hF hd
    have step {Q : Form} {n : ℕ} (e : Exceptional Q n) (hn : 0 < n)
        (mem : Q ∈ Algebra.adjoin ℂ {f, H, T}) (s : size p = n) : F ∈ Algebra.adjoin ℂ {f, H, T} := by
      obtain ⟨E, k, h1, h2, h3, -, h5⟩ := e.divide hF inv nz hp s
      rw [h1]
      exact mul_mem mem (ih k (by omega) E h3 h2)
    rcases orbit_card p with s | s | s | s
    · exact step f_exceptional (by norm_num) (Algebra.subset_adjoin (by simp)) s
    · exact step H_exceptional (by norm_num) (Algebra.subset_adjoin (by simp)) s
    · exact step T_exceptional (by norm_num) (Algebra.subset_adjoin (by simp)) s
    · -- an orbit of `60` points is the set of zeros of a combination of `f ^ 5` and `H ^ 3`
      have fp : eval p.rep f ≠ 0 := by
        rw [ne_eq, f_exceptional.zero p]; change ¬ Nat.card _ = 12; rw [s]; norm_num
      obtain ⟨c, k, h1, -, h2, h3, h4⟩ := KleinForms.divide (pencil_homogeneous p)
        (adjoin_le (pencil_mem p)) (pencil_ne fp) (pencil_zero p)
      obtain rfl : k = 0 := by omega
      obtain ⟨c, rfl⟩ := constant h2
      have c0 : c ≠ 0 := by rintro rfl; exact h3 C_0
      have cc : (C c : Form) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ c0, C_1]
      obtain ⟨E, k, e1, e2, e3, -, e5⟩ := KleinForms.divide hF inv nz hp
      have : F = pencil p * (C c⁻¹ * E) := by
        rw [e1, h1]; linear_combination -(orbitForm p * E) * cc
      rw [this]
      exact mul_mem (pencil_mem p) (mul_mem (Subalgebra.algebraMap_mem _ _) (ih k (by omega) E e3 e2))

/-- `ring.invariants.klein.proof`: Klein's theorem on the binary icosahedral group `G`, the subgroup of
`SL₂(ℂ)` generated by `matA` and `matB`.

* `G` has `120` elements, and `G / {1, -1}` is isomorphic to `A₅`.
* The points `∞`, `0` and the zeros of `z ^ 10 + 11 z ^ 5 - 1` on the sphere (`vertices`) are the
  vertices of a regular icosahedron: a rotation and a scaling bring them to the standard one.
* `G` acts on the sphere by rotations, exactly `1` and `-1` act trivially, and the rotations that
  occur are exactly those that preserve the vertices.
* `H` and `T` are the two determinants of derivatives.
* `ℂ[x, y]^G = ℂ[f, H, T]` and `T² + H³ = 1728 f⁵`. -/
theorem klein :
    Nat.card G = 120 ∧
    (∃ π : G →* alternatingGroup (Fin 5), Function.Surjective π ∧
      ∀ g, π g = 1 ↔ g.1 = 1 ∨ g.1 = -1) ∧
    (∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ c : ℝ, 0 < c ∧
      vertices = (fun v => c • Q.mulVec v) '' standard) ∧
    (∃ R : G →* Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∀ g : G, ∀ v, sphere (g.1.val.mulVec v) = (R g).1.mulVec (sphere v)) ∧
      (∀ g, R g = 1 ↔ g.1 = 1 ∨ g.1 = -1) ∧
      ∀ r, r ∈ R.range ↔ r.1.mulVec '' vertices = vertices) ∧
    H = C (1 / 121) * Matrix.det !![pderiv 0 (pderiv 0 f), pderiv 1 (pderiv 0 f);
      pderiv 0 (pderiv 1 f), pderiv 1 (pderiv 1 f)] ∧
    T = C (1 / 20) * Matrix.det !![pderiv 0 f, pderiv 1 f; pderiv 0 H, pderiv 1 H] ∧
    fixed (ofMatrices (Matrix.SpecialLinearGroup.toGL.comp G.subtype)) =
      Algebra.adjoin ℂ {f, H, T} ∧
    T ^ 2 + H ^ 3 = 1728 * f ^ 5 := by
  refine ⟨card_G, ⟨π, π_surjective, π_eq_one⟩, KleinVertices.icosahedron,
    ⟨KleinSphere.R, KleinSphere.sphere_act, KleinSphere.R_eq_one, KleinRotations.range_R⟩,
    H_eq, T_eq, le_antisymm (fun F hF => ?_) adjoin_le, relation⟩
  rw [← sum_homogeneousComponent F]
  exact sum_mem fun d _ => generate d _ (homogeneousComponent_isHomogeneous d F) (parts act hF d)

end
end Arche.Lessons.Invariants.Klein
