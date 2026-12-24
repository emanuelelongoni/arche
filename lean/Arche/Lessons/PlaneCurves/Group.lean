import Arche.Lessons.PlaneCurves.ThirdPoint
import Arche.Lessons.PlaneCurves.NinePoints

/-!
The group on the points of a smooth cubic, by the theorem on nine points.
-/

namespace Arche.Lessons.PlaneCurves.Group

open MvPolynomial Basic Matrix Lines Gradient ThirdPoint

variable {k : Type*} [Field k]

/-- A line meets the curve in three points. -/
lemma line_list [IsAlgClosed k] {F : Hom k} (hF : F.IsHomogeneous 3) (hs : Smooth F)
    {a : Fin 3 → k} (ha : a ≠ 0) : ∃ D : Multiset (Plane k), IsList F (lin a) D ∧ D.card = 3 :=
  Rules.exists_list hF (lin_homogeneous a) (by norm_num) le_rfl (line_relPrime hF hs ha)

/-- The set of the zeros of `F` in the projective plane. -/
def Pts (F : Hom k) := {P : Plane k // Vanishes F P}

/-- A smooth form of degree three. -/
structure Cubic (k : Type*) [Field k] where
  form : Hom k
  homogeneous : form.IsHomogeneous 3
  smooth : ∀ v : Fin 3 → k, (∀ i, eval v (pderiv i form) = 0) → v = 0

variable [IsAlgClosed k] (C : Cubic k)

/-- The list of the common points of the curve and a line is `P, Q, R`. -/
def OnLine (P Q R : Pts C.form) : Prop :=
  ∃ a : Fin 3 → k, a ≠ 0 ∧ ∀ X : Plane k, projInt C.form (lin a) X =
    open Classical in Multiset.count X ({P.1, Q.1, R.1} : Multiset (Plane k))

/-- The third common point with the line through `P` and `Q`, for `P = Q` with the tangent. -/
lemma exists_third (P Q : Pts C.form) : ∃ R : Pts C.form,
    IsList C.form (lin (lineOf C.form P.1 Q.1)) {P.1, Q.1, R.1} := by
  obtain ⟨D, hD, h3⟩ := line_list C.homogeneous C.smooth (lineOf_ne_zero C.smooth P.1 Q.1)
  obtain ⟨R, rfl⟩ := third_of_list C.homogeneous P.2 Q.2 hD h3
  exact ⟨⟨R, ((hD.mem_iff C.homogeneous (lin_homogeneous _)).1 (by simp)).1⟩, hD⟩

/-- `P * Q`. -/
noncomputable def star (P Q : Pts C.form) : Pts C.form := (exists_third C P Q).choose

lemma star_spec (P Q : Pts C.form) :
    IsList C.form (lin (lineOf C.form P.1 Q.1)) {P.1, Q.1, (star C P Q).1} :=
  (exists_third C P Q).choose_spec

variable {C}

lemma onLine_star (P Q : Pts C.form) : OnLine C P Q (star C P Q) :=
  ⟨_, lineOf_ne_zero C.smooth _ _, star_spec C P Q⟩

lemma onLine_iff {P Q R : Pts C.form} : OnLine C P Q R ↔ star C P Q = R := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact Subtype.ext (third_unique C.homogeneous C.smooth (lineOf_ne_zero C.smooth _ _) ha
      (star_spec C P Q) h)
  · rintro rfl; exact onLine_star P Q

omit [IsAlgClosed k] in
lemma OnLine.swap {P Q R : Pts C.form} (h : OnLine C P Q R) : OnLine C Q P R := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun X => by rw [h X]; congr 2; exact Multiset.cons_swap _ _ _⟩

omit [IsAlgClosed k] in
lemma OnLine.rotate {P Q R : Pts C.form} (h : OnLine C P Q R) : OnLine C P R Q := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun X => by
    rw [h X]; congr 2; exact congrArg _ (Multiset.pair_comm _ _)⟩

/-- `P * Q` is symmetric. -/
lemma star_comm (P Q : Pts C.form) : star C P Q = star C Q P :=
  onLine_iff.1 (onLine_star Q P).swap

/-- `P * (P * Q) = Q`. -/
lemma star_star (P Q : Pts C.form) : star C P (star C P Q) = Q :=
  onLine_iff.1 (onLine_star P Q).rotate

/-! ### Step 1 -/

/-- `P + Q = O * (P * Q)`. -/
noncomputable def plus (O P Q : Pts C.form) : Pts C.form := star C O (star C P Q)

/-- `P * (O * O)`. -/
noncomputable def opp (O P : Pts C.form) : Pts C.form := star C P (star C O O)

lemma plus_comm (O P Q : Pts C.form) : plus O P Q = plus O Q P := by rw [plus, star_comm P, plus]

lemma plus_zero (O P : Pts C.form) : plus O P O = P := by rw [plus, star_comm P, star_star]

lemma plus_opp (O P : Pts C.form) : plus O P (opp O P) = O := by
  rw [plus, opp, star_star, star_star]

/-! ### Step 2 -/

/-- Three lines are not a multiple of the curve. -/
lemma three_lines {a b c : Fin 3 → k} : ¬ C.form ∣ lin a * lin b * lin c ∨ a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra! h
  obtain ⟨h, ha, hb, hc⟩ := h
  have hp := (smooth_irreducible C.homogeneous C.smooth).prime
  have hn {a : Fin 3 → k} (ha : a ≠ 0) : ¬ C.form ∣ lin a :=
    (smooth_irreducible C.homogeneous C.smooth).isRelPrime_iff_not_dvd.1
      (line_relPrime C.homogeneous C.smooth ha)
  rcases hp.dvd_or_dvd h with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · exact hn ha h
    · exact hn hb h
  · exact hn hc h

/-- The six lines: `(P + Q) * R = P * (Q + R)`. -/
lemma six_lines (O P Q R : Pts C.form) :
    star C (plus O P Q) R = star C P (plus O Q R) := by
  -- the first three lines
  obtain ⟨a₁, n₁, h₁⟩ := onLine_star P Q
  obtain ⟨a₂, n₂, h₂⟩ := onLine_star O (star C Q R)
  obtain ⟨a₃, n₃, h₃⟩ := onLine_star (plus O P Q) R
  -- the other three lines
  obtain ⟨b₁, m₁, g₁⟩ := onLine_star Q R
  obtain ⟨b₂, m₂, g₂⟩ := onLine_star O (star C P Q)
  obtain ⟨b₃, m₃, g₃⟩ := onLine_star P (plus O Q R)
  have h0 := smooth_ne_zero C.homogeneous C.smooth
  have H := IsList.mul C.homogeneous h0 (IsList.mul C.homogeneous h0 h₁ h₂) h₃
  have G := IsList.mul C.homogeneous h0 (IsList.mul C.homogeneous h0 g₁ g₂) g₃
  have deg (a b c : Fin 3 → k) : (lin a * lin b * lin c).IsHomogeneous 3 :=
    ((lin_homogeneous a).mul (lin_homogeneous b)).mul (lin_homogeneous c)
  -- the eight common points
  let E : Multiset (Plane k) := {P.1, Q.1, R.1, O.1, (star C P Q).1, (star C Q R).1,
    (plus O P Q).1, (plus O Q R).1}
  refine Subtype.ext (NinePoints.ninth_point C.homogeneous C.smooth (deg a₁ a₂ a₃) (deg b₁ b₂ b₃)
    (by have := three_lines (C := C) (a := a₁) (b := a₂) (c := a₃); tauto)
    (by have := three_lines (C := C) (a := b₁) (b := b₂) (c := b₃); tauto) (E := E) rfl ?_ ?_)
  · convert H using 1
    simp only [E, Multiset.insert_eq_cons, ← Multiset.singleton_add, plus]
    abel
  · convert G using 1
    simp only [E, Multiset.insert_eq_cons, ← Multiset.singleton_add, plus]
    abel

lemma plus_assoc (O P Q R : Pts C.form) : plus O (plus O P Q) R = plus O P (plus O Q R) := by
  rw [plus, six_lines, ← plus]

variable (C) in
/-- The group with the neutral element `O` and the addition `P + Q = O * (P * Q)`. -/
@[instance_reducible] noncomputable def group (O : Pts C.form) : AddCommGroup (Pts C.form) where
  add := plus O
  zero := O
  neg := opp O
  add_assoc := plus_assoc O
  zero_add P := (plus_comm O O P).trans (plus_zero O P)
  add_zero := plus_zero O
  add_comm := plus_comm O
  neg_add_cancel P := (plus_comm O _ _).trans (plus_opp O P)
  nsmul := @nsmulRec _ ⟨O⟩ ⟨plus O⟩
  zsmul := @zsmulRec _ ⟨O⟩ ⟨plus O⟩ ⟨opp O⟩ (@nsmulRec _ ⟨O⟩ ⟨plus O⟩)

/-! ### Step 3 -/

lemma sum_zero_iff {O : Pts C.form} (hO : star C O O = O) (P Q R : Pts C.form) :
    plus O (plus O P Q) R = O ↔ OnLine C P Q R := by
  let _ := group C O
  have e1 : plus O (plus O P Q) R = O ↔ plus O P Q = opp O R :=
    (add_eq_zero_iff_eq_neg (a := (plus O P Q : Pts C.form)) (b := R))
  have e2 : opp O R = star C O R := by rw [opp, hO, star_comm]
  rw [e1, e2, onLine_iff, plus]
  constructor
  · intro h
    have := congrArg (star C O) h
    rwa [star_star, star_star] at this
  · rintro rfl; rfl

/-! ### Step 4 -/

/-- `P + Q = O' + (P ⊕ Q)`. -/
lemma plus_change (O O' P Q : Pts C.form) : plus O P Q = plus O O' (plus O' P Q) := by
  rw [plus, plus, plus, star_star]

lemma cancel_aux {A : Type*} [AddCommGroup A] {p q o z : A} (h : (p + o) + (q + o) = o + z) :
    (p + q) + o = z := by
  apply add_left_cancel (a := o)
  rw [← h]; abel

/-- The map `P ↦ P + O'` takes the first addition to the second. -/
lemma change_add (O O' P Q : Pts C.form) :
    plus O (plus O P Q) O' = plus O' (plus O P O') (plus O Q O') :=
  @cancel_aux _ (group C O) P Q O' _ (plus_change O O' (plus O P O') (plus O Q O'))

variable (C) in
/-- The isomorphism `P ↦ P + O'`. -/
noncomputable def change (O O' : Pts C.form) :
    @AddEquiv (Pts C.form) (Pts C.form) (group C O).toAdd (group C O').toAdd :=
  @AddEquiv.mk _ _ (group C O).toAdd (group C O').toAdd
    { toFun := fun P => plus O P O'
      invFun := fun P => plus O P (opp O O')
      left_inv := fun P => @add_neg_cancel_right _ (group C O).toAddGroup P O'
      right_inv := fun P => @neg_add_cancel_right _ (group C O).toAddGroup P O' }
    fun P Q => change_add O O' P Q

/-- geo.plane-curves.group.proof. The group on the points of a smooth cubic. The first two parts
fix the operation `P * Q`: it is the only point `R` such that `P, Q, R` is the list of the common
points of the curve with the line through `P` and `Q`, or with the tangent if `P = Q`. -/
theorem cubicGroup :
    (∀ P Q R : Pts C.form, star C P Q = R ↔
      ∃ a : Fin 3 → k, a ≠ 0 ∧ (P ≠ Q → Vanishes (lin a) P.1 ∧ Vanishes (lin a) Q.1) ∧
        (P = Q → a = fun i => eval P.1.rep (pderiv i C.form)) ∧
        ∀ X : Plane k, projInt C.form (lin a) X =
          open Classical in Multiset.count X ({P.1, Q.1, R.1} : Multiset (Plane k))) ∧
    -- (a)
    (∀ O : Pts C.form, ∃ G : AddCommGroup (Pts C.form),
      (∀ P Q, G.toAdd.add P Q = star C O (star C P Q)) ∧ G.toZero.zero = O ∧ G = group C O) ∧
    -- (b)
    (∀ O : Pts C.form, star C O O = O → ∀ P Q R : Pts C.form,
      letI := group C O
      P + Q + R = O ↔ OnLine C P Q R) ∧
    -- (c)
    (∀ O O' : Pts C.form, Nonempty (@AddEquiv (Pts C.form) (Pts C.form)
      (group C O).toAdd (group C O').toAdd)) := by
  refine ⟨fun P Q R => ⟨?_, ?_⟩, fun O => ⟨group C O, fun _ _ => rfl, rfl, rfl⟩,
    fun O hO P Q R => sum_zero_iff hO P Q R, fun O O' => ⟨change C O O'⟩⟩
  · rintro rfl
    refine ⟨_, lineOf_ne_zero C.smooth P.1 Q.1, fun _ => lineOf_vanishes C.homogeneous P.2 Q.1,
      ?_, star_spec C P Q⟩
    rintro rfl
    rw [lineOf]; simp only [↓reduceIte]; rfl
  · rintro ⟨a, ha, -, -, h⟩
    exact onLine_iff.1 ⟨a, ha, h⟩

end Arche.Lessons.PlaneCurves.Group

