import Arche.Lessons.PlaneCurves.Group
import Arche.Lessons.PlaneCurves.HessianLocal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The nine inflection points of a smooth cubic, by the determinant of the second derivatives.
-/

namespace Arche.Lessons.PlaneCurves.Inflection

open MvPolynomial Basic Matrix Lines Gradient ThirdPoint Hessian HessianLocal
  Arche.Lessons.PlaneCurves.Group

variable {k : Type*} [Field k]

/-- `P` is an inflection point: the tangent at `P` meets the curve three times in `P`. -/
def IsInflection (F : Hom k) (P : Plane k) : Prop :=
  Vanishes F P ∧ projInt F (lin (grad F P.rep)) P = 3

/-! ### Step 3 -/

section nine
variable [IsAlgClosed k] [CharZero k] (C : Cubic k)

omit [CharZero k] in
lemma tangent_ne_top (P : Plane k) :
    projInt C.form (lin (grad C.form P.rep)) P ≠ ⊤ := by
  have hg : grad C.form P.rep ≠ 0 := fun hc => P.rep_ne_zero (C.smooth _ fun i => congrFun hc i)
  obtain ⟨D, hD, -⟩ := line_list C.homogeneous C.smooth hg
  rw [hD P]; exact ENat.natCast_ne_top _

/-- Step 2 for the curve: the inflection points are the common zeros of `F` and `H`. -/
lemma isInflection_iff (P : Plane k) :
    IsInflection C.form P ↔ Vanishes C.form P ∧ Vanishes (hess C.form) P :=
  and_congr_right fun hP =>
    (hessian_at_point C.homogeneous C.smooth hP (tangent_ne_top C P)).1

lemma hessian_one {P : Plane k} (h : IsInflection C.form P) : projInt C.form (hess C.form) P = 1 :=
  (hessian_at_point C.homogeneous C.smooth h.1 (tangent_ne_top C P)).2 h.2

/-- `F` does not divide `H`: otherwise the number would be infinite at each point. -/
lemma not_dvd_hess : ¬ C.form ∣ hess C.form := by
  intro hd
  obtain ⟨D, hD, h3⟩ := line_list C.homogeneous C.smooth (a := ![1, 0, 0])
    (fun h => one_ne_zero (congrFun h 0))
  obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [h3]; norm_num : 0 < D.card)
  have vP := ((hD.mem_iff C.homogeneous (lin_homogeneous _)).1 hP).1
  have vH : Vanishes (hess C.form) P := by
    obtain ⟨K, hK⟩ := hd
    rw [Vanishes, hK, map_mul, show eval P.rep C.form = 0 from vP, zero_mul]
  have h1 := hessian_one C ((isInflection_iff C P).2 ⟨vP, vH⟩)
  have : Infinite k := IsAlgClosed.instInfinite
  have h2 : projInt C.form (hess C.form) P = ⊤ := by
    refine Local.interNum_eq_top (q := dehom (subst (chart P).1 C.form))
      (dehom_subst_ne_zero C.homogeneous (smooth_ne_zero C.homogeneous C.smooth) (chart_spec P).1)
      ((vanishes_chart C.homogeneous (chart_spec P)).1 vP) dvd_rfl ?_
    exact map_dvd dehom (map_dvd (subst _) hd)
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- There are nine inflection points. -/
lemma nine : {P | IsInflection C.form P}.ncard = 9 := by
  classical
  obtain ⟨D, hD, h9⟩ := Rules.exists_list C.homogeneous (hess_homogeneous C.homogeneous)
    (by norm_num) (by norm_num)
    ((smooth_irreducible C.homogeneous C.smooth).isRelPrime_iff_not_dvd.2 (not_dvd_hess C))
  have hmem (P : Plane k) : P ∈ D ↔ IsInflection C.form P := by
    rw [hD.mem_iff C.homogeneous (hess_homogeneous C.homogeneous), isInflection_iff]
  have hnd : D.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro P
    by_cases h : P ∈ D
    · have h1 := hessian_one C ((hmem P).1 h)
      rw [hD P] at h1
      have h1 : Multiset.count P D = 1 := by exact_mod_cast h1
      convert h1.le
    · rw [Multiset.count_eq_zero_of_notMem h]; exact zero_le_one
  have : {P | IsInflection C.form P} = (D.toFinset : Set (Plane k)) := by
    ext P; simp [hmem]
  rw [this, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd, h9]

end nine

/-! ### Step 4 -/

section plane
variable [IsAlgClosed k] {C : Cubic k}

/-- The tangent at `P` meets the curve three times in `P` exactly if `P * P = P`. -/
lemma inflection_iff_star (P : Pts C.form) : IsInflection C.form P.1 ↔ star C P P = P := by
  classical
  have h := star_spec C P P P.1
  rw [lineOf, ite_eq_left rfl] at h
  rw [IsInflection, and_iff_right P.2, h]
  constructor
  · intro h3
    have h3 : Multiset.count P.1 ({P.1, P.1, (star C P P).1} : Multiset (Plane k)) = 3 := by
      exact_mod_cast h3
    by_contra hne
    have : P.1 ≠ (star C P P).1 := fun h => hne (Subtype.ext h.symm)
    simp [this] at h3
  · intro e
    rw [e]
    simp

lemma inflection_iff_sum {O : Pts C.form} (hO : IsInflection C.form O.1) (P : Pts C.form) :
    IsInflection C.form P.1 ↔ plus O (plus O P P) P = O := by
  rw [sum_zero_iff ((inflection_iff_star O).1 hO), onLine_iff, inflection_iff_star]

variable (C) in
/-- The inflection points as a subgroup. -/
noncomputable def torsion (O : Pts C.form) : @AddSubgroup (Pts C.form) (group C O).toAddGroup :=
  let _ := group C O
  (nsmulAddMonoidHom (α := Pts C.form) 3).ker

lemma mem_torsion {O : Pts C.form} (hO : IsInflection C.form O.1) (P : Pts C.form) :
    P ∈ torsion C O ↔ IsInflection C.form P.1 := by
  let _ := group C O
  rw [inflection_iff_sum hO]
  change 3 • P = 0 ↔ P + P + P = 0
  rw [show 3 • P = P + P + P by rw [succ_nsmul, two_nsmul]]

/-- An abelian group with nine elements in which `3 x = 0` is `ℤ/3 × ℤ/3`. -/
lemma nine_elements {A : Type*} [AddCommGroup A] (h9 : Nat.card A = 9) (h3 : ∀ x : A, 3 • x = 0) :
    Nonempty (A ≃+ ZMod 3 × ZMod 3) := by
  let _ : Module (ZMod 3) A := AddCommGroup.zmodModule h3
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [h9]; norm_num)
  have hf : Module.finrank (ZMod 3) A = 2 := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := A)
    rw [h9, Nat.card_zmod] at this
    exact (Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num) : 2 ≤ 3)
      (by simpa using this : 3 ^ 2 = 3 ^ _)).symm
  exact ⟨(LinearEquiv.ofFinrankEq A (ZMod 3 × ZMod 3) (by rw [hf]; simp)).toAddEquiv⟩

lemma torsion_equiv [CharZero k] {O : Pts C.form} (hO : IsInflection C.form O.1) :
    letI := group C O
    Nonempty (torsion C O ≃+ ZMod 3 × ZMod 3) := by
  let _ := group C O
  refine nine_elements ?_ fun x => Subtype.ext x.2
  rw [← nine C, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun P => ⟨P.1.1, (mem_torsion hO P.1).1 P.2⟩
      invFun := fun P => ⟨⟨P.1, P.2.1⟩, (mem_torsion hO _).2 P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The points of the curve on a line through two different points of it. -/
lemma on_line_iff {P Q : Pts C.form} (hPQ : P ≠ Q) {a : Fin 3 → k} (ha : a ≠ 0)
    (hP : Vanishes (lin a) P.1) (hQ : Vanishes (lin a) Q.1) (R : Pts C.form) :
    Vanishes (lin a) R.1 ↔ R = P ∨ R = Q ∨ R = star C P Q := by
  have h1 : P.1 ≠ Q.1 := fun h => hPQ (Subtype.ext h)
  obtain ⟨c, hc⟩ := line_unique h1 hP hQ
  have hc0 : c ≠ 0 := by rintro rfl; exact ha (by simpa using hc)
  have e : a = c • lineOf C.form P.1 Q.1 := by rw [lineOf, ite_eq_right h1, hc]
  have h2 : Vanishes (lin a) R.1 ↔ Vanishes (lin (lineOf C.form P.1 Q.1)) R.1 := by
    rw [e, lin_smul, Vanishes, Vanishes, map_mul, eval_C]; simp [hc0]
  have h3 := (star_spec C P Q).mem_iff C.homogeneous (lin_homogeneous _) (P := R.1)
  have h4 (S : Pts C.form) : R.1 = S.1 ↔ R = S := ⟨Subtype.ext, congrArg _⟩
  refine h2.trans ((and_iff_right R.2).symm.trans (h3.symm.trans ?_))
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, h4]

/-- The third inflection point on the line is `-P - Q`, and it is different from `P` and `Q`. -/
lemma third_inflection {A : Type*} [AddCommGroup A] {p q : A} (hp : 3 • p = 0) (hq : 3 • q = 0)
    (h : p ≠ q) : 3 • (-p - q) = 0 ∧ -p - q ≠ p ∧ -p - q ≠ q := by
  have hp' : p + p + p = 0 := by rw [← hp, succ_nsmul, two_nsmul]
  have hq' : q + q + q = 0 := by rw [← hq, succ_nsmul, two_nsmul]
  refine ⟨by rw [smul_sub, smul_neg, hp, hq]; simp, fun e => h ?_, fun e => h ?_⟩
  · have : q = -(p + p) := by rw [← sub_eq_zero] at e ⊢; rw [← neg_eq_zero, ← e]; abel
    rw [this, eq_neg_iff_add_eq_zero, ← hp']; abel
  · have : p = -(q + q) := by rw [← sub_eq_zero] at e ⊢; rw [← neg_eq_zero, ← e]; abel
    rw [this, eq_comm, eq_neg_iff_add_eq_zero, ← hq']; abel

/-! The affine plane over the field with three elements. -/

/-- The plane over the field with three elements. -/
abbrev V := ZMod 3 × ZMod 3

/-- Its lines: the triples of different points with the sum `0`. -/
def LV : Finset (Finset V) :=
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2).image fun p => {p.1, p.2, -p.1 - p.2}

lemma LV_card : LV.card = 12 := by decide +kernel

lemma LV_three : ∀ L ∈ LV, L.card = 3 := by decide +kernel

lemma LV_two : ∀ p q : V, p ≠ q → (LV.filter fun L => p ∈ L ∧ q ∈ L).card = 1 := by
  decide +kernel

lemma LV_parallel : ∀ L ∈ LV, ∀ p : V, p ∉ L →
    (LV.filter fun L' => p ∈ L' ∧ Disjoint L L').card = 1 := by decide +kernel

end plane

/-- The lines of the configuration: the sets of all inflection points on a line of the projective
plane that contains at least two of them. -/
def inflectionLines (F : Hom k) : Set (Set (Plane k)) :=
  {S | ∃ a : Fin 3 → k, a ≠ 0 ∧ S = {R | IsInflection F R ∧ Vanishes (lin a) R} ∧
    ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q}

section configuration
variable [IsAlgClosed k] [CharZero k] (C : Cubic k)

/-- Coordinates in the plane over the field with three elements. -/
lemma exists_coordinates : ∃ φ : V → Plane k, Function.Injective φ ∧
    (∀ P, IsInflection C.form P ↔ ∃ v, φ v = P) ∧
    ∀ p q : V, p ≠ q → ∀ a : Fin 3 → k, a ≠ 0 → Vanishes (lin a) (φ p) → Vanishes (lin a) (φ q) →
      ∀ r, Vanishes (lin a) (φ r) ↔ r ∈ ({p, q, -p - q} : Finset V) := by
  obtain ⟨O', hO⟩ : {P | IsInflection C.form P}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [nine C]; norm_num)
  let O : Pts C.form := ⟨O', hO.1⟩
  have hO : IsInflection C.form O.1 := hO
  let _ := group C O
  obtain ⟨e⟩ := torsion_equiv hO
  have inj : Function.Injective fun v => ((e.symm v).1).1 :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
  refine ⟨fun v => ((e.symm v).1).1, inj, fun P => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact ⟨e ⟨⟨P, h.1⟩, (mem_torsion hO _).2 h⟩, by simp⟩
  · rintro ⟨v, rfl⟩; exact (mem_torsion hO _).1 (e.symm v).2
  · intro p q hpq a ha hp hq r
    have h1 : (e.symm p).1 ≠ (e.symm q).1 := fun h => hpq (e.symm.injective (Subtype.ext h))
    have h2 : star C (e.symm p).1 (e.symm q).1 = (e.symm (-p - q)).1 := by
      rw [← onLine_iff, ← sum_zero_iff ((inflection_iff_star O).1 hO)]
      change ((e.symm p).1 + (e.symm q).1 + (e.symm (-p - q)).1 : Pts C.form) = 0
      have h : e.symm p + e.symm q + e.symm (-p - q) = 0 := by
        rw [← map_add, ← map_add, show p + q + (-p - q) = 0 by abel, map_zero]
      exact congrArg Subtype.val h
    rw [on_line_iff h1 ha hp hq, h2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have key (s : V) : (e.symm r).1 = (e.symm s).1 ↔ r = s :=
      ⟨fun h => e.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
    rw [key, key, key]

omit [IsAlgClosed k] [CharZero k] in
lemma lines_eq {φ : V → Plane k} (inj : Function.Injective φ)
    (hφ : ∀ P, IsInflection C.form P ↔ ∃ v, φ v = P)
    (hl : ∀ p q : V, p ≠ q → ∀ a : Fin 3 → k, a ≠ 0 → Vanishes (lin a) (φ p) →
      Vanishes (lin a) (φ q) → ∀ r, Vanishes (lin a) (φ r) ↔ r ∈ ({p, q, -p - q} : Finset V)) :
    inflectionLines C.form = (fun L : Finset V => φ '' (L : Set V)) '' (LV : Set (Finset V)) := by
  have img {p q : V} (hpq : p ≠ q) {a : Fin 3 → k} (ha : a ≠ 0) (hp : Vanishes (lin a) (φ p))
      (hq : Vanishes (lin a) (φ q)) : {R | IsInflection C.form R ∧ Vanishes (lin a) R} =
        φ '' (({p, q, -p - q} : Finset V) : Set V) := by
    ext R
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, rfl⟩ := (hφ R).1 h1
      exact ⟨r, (hl p q hpq a ha hp hq r).1 h2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(hφ _).2 ⟨r, rfl⟩, (hl p q hpq a ha hp hq r).2 hr⟩
  ext S
  constructor
  · rintro ⟨a, ha, rfl, P, ⟨hP, hP'⟩, Q, ⟨hQ, hQ'⟩, hPQ⟩
    obtain ⟨p, rfl⟩ := (hφ P).1 hP
    obtain ⟨q, rfl⟩ := (hφ Q).1 hQ
    have hpq : p ≠ q := fun h => hPQ (by rw [h])
    refine ⟨{p, q, -p - q}, ?_, (img hpq ha hP' hQ').symm⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, q), by simpa using hpq, rfl⟩)
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hL)
    have hpq : p ≠ q := by simpa using hpq
    have hne : φ p ≠ φ q := fun h => hpq (inj h)
    obtain ⟨hp, hq⟩ := cross_vanishes (φ p) (φ q)
    exact ⟨_, cross_rep_ne_zero hne, (img hpq (cross_rep_ne_zero hne) hp hq).symm,
      φ p, ⟨p, by simp, rfl⟩, φ q, ⟨q, by simp, rfl⟩, hne⟩

/-- geo.plane-curves.inflection.proof. The nine inflection points of a smooth cubic. -/
theorem inflection :
    -- (a)
    ({P | IsInflection C.form P}.ncard = 9 ∧
      ∀ P, IsInflection C.form P ↔ Vanishes C.form P ∧
        Vanishes (Matrix.of fun i j => pderiv i (pderiv j C.form)).det P) ∧
    -- (b)
    (∀ O : Pts C.form, IsInflection C.form O.1 →
      letI := group C O
      (∀ P : Pts C.form, IsInflection C.form P.1 ↔ P + P + P = O) ∧
      ∃ T : AddSubgroup (Pts C.form), (∀ P, P ∈ T ↔ IsInflection C.form P.1) ∧
        Nonempty (T ≃+ ZMod 3 × ZMod 3)) ∧
    -- (c) one more point on the line through two of them
    (∀ P Q : Plane k, IsInflection C.form P → IsInflection C.form Q → P ≠ Q →
      ∀ a : Fin 3 → k, a ≠ 0 → Vanishes (lin a) P → Vanishes (lin a) Q →
        ∃! R, IsInflection C.form R ∧ Vanishes (lin a) R ∧ R ≠ P ∧ R ≠ Q) ∧
    -- (c) twelve lines with three points each, which form an affine plane
    ((inflectionLines C.form).ncard = 12 ∧ (∀ S ∈ inflectionLines C.form, S.ncard = 3) ∧
      (∀ P Q, IsInflection C.form P → IsInflection C.form Q → P ≠ Q →
        ∃! S, S ∈ inflectionLines C.form ∧ P ∈ S ∧ Q ∈ S) ∧
      ∀ S ∈ inflectionLines C.form, ∀ P, IsInflection C.form P → P ∉ S →
        ∃! S', S' ∈ inflectionLines C.form ∧ P ∈ S' ∧ Disjoint S S') := by
  obtain ⟨φ, inj, hφ, hl⟩ := exists_coordinates C
  have hlines := lines_eq C inj hφ hl
  have injL : Function.Injective fun L : Finset V => φ '' (L : Set V) :=
    fun L L' h => Finset.coe_injective (inj.image_injective h)
  refine ⟨⟨nine C, isInflection_iff C⟩, fun O hO => ⟨inflection_iff_sum hO,
    torsion C O, mem_torsion hO, torsion_equiv hO⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hP hQ hPQ a ha h1 h2
    obtain ⟨p, rfl⟩ := (hφ P).1 hP
    obtain ⟨q, rfl⟩ := (hφ Q).1 hQ
    have hpq : p ≠ q := fun h => hPQ (by rw [h])
    have three : ∀ v : V, 3 • v = 0 := by decide
    obtain ⟨-, n1, n2⟩ := third_inflection (three p) (three q) hpq
    refine ⟨φ (-p - q), ⟨(hφ _).2 ⟨_, rfl⟩, (hl p q hpq a ha h1 h2 _).2 (by simp),
      fun h => n1 (inj h), fun h => n2 (inj h)⟩, ?_⟩
    rintro R ⟨hR, h3, h4, h5⟩
    obtain ⟨r, rfl⟩ := (hφ R).1 hR
    have := (hl p q hpq a ha h1 h2 r).1 h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd rfl h4
    · exact absurd rfl h5
    · rfl
  · rw [hlines, Set.ncard_image_of_injective _ injL, Set.ncard_coe_finset, LV_card]
  · rw [hlines]
    rintro _ ⟨L, hL, rfl⟩
    simp only
    rw [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, LV_three L hL]
  · intro P Q hP hQ hPQ
    obtain ⟨p, rfl⟩ := (hφ P).1 hP
    obtain ⟨q, rfl⟩ := (hφ Q).1 hQ
    obtain ⟨L, hL⟩ := Finset.card_eq_one.1 (LV_two p q fun h => hPQ (by rw [h]))
    have hL' (L' : Finset V) : (L' ∈ LV ∧ p ∈ L' ∧ q ∈ L') ↔ L' = L := by
      have := Finset.ext_iff.1 hL L'
      simpa only [Finset.mem_filter, Finset.mem_singleton] using this
    rw [hlines]
    obtain ⟨l1, l2, l3⟩ := (hL' L).2 rfl
    refine ⟨_, ⟨⟨L, l1, rfl⟩, ⟨p, l2, rfl⟩, ⟨q, l3, rfl⟩⟩, ?_⟩
    rintro _ ⟨⟨L', h1, rfl⟩, h2, h3⟩
    have h2 := (inj.mem_set_image).1 h2
    have h3 := (inj.mem_set_image).1 h3
    rw [(hL' L').1 ⟨h1, h2, h3⟩]
  · rw [hlines]
    rintro _ ⟨M, hM, rfl⟩ P hP hPM
    obtain ⟨p, rfl⟩ := (hφ P).1 hP
    obtain ⟨L, hL⟩ := Finset.card_eq_one.1 (LV_parallel M hM p fun h => hPM ⟨p, h, rfl⟩)
    have hL' (L' : Finset V) : (L' ∈ LV ∧ p ∈ L' ∧ Disjoint M L') ↔ L' = L := by
      have := Finset.ext_iff.1 hL L'
      simpa only [Finset.mem_filter, Finset.mem_singleton] using this
    obtain ⟨l1, l2, l3⟩ := (hL' L).2 rfl
    refine ⟨_, ⟨⟨L, l1, rfl⟩, ⟨p, l2, rfl⟩,
      (Set.disjoint_image_iff inj).2 (Finset.disjoint_coe.2 l3)⟩, ?_⟩
    rintro _ ⟨⟨L', h1, rfl⟩, h2, h3⟩
    have h2 := (inj.mem_set_image).1 h2
    have h3 := Finset.disjoint_coe.1 ((Set.disjoint_image_iff inj).1 h3)
    rw [(hL' L').1 ⟨h1, h2, h3⟩]

end configuration

end Arche.Lessons.PlaneCurves.Inflection

