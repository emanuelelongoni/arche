import Arche.Lessons.RiemannIntegral.Fundamental

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Basic

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs

/-!
Shared objects for the certificates of
`dev.ana.integral.fundamental-one.broken-milometer`.

The cuttings, the lower and upper sums and the integral are those of
`Arche.Lessons.RiemannIntegral.Defs`. A cutting is built there by putting neighbouring pieces
together. Here it gets its set of inner cutting points, and this set is shown to decide everything:
every finite set of points strictly between `a` and `b` belongs to a cutting, and a cutting with
more points has a larger or equal lower sum and a smaller or equal upper sum.
-/

variable {a b d : ℝ} {f g : ℝ → ℝ}

/-- The inner cutting points of a cutting (the two ends `a` and `b` are not counted). -/
noncomputable def cuts {a b : ℝ} (p : Defs.Partition a b) : Finset ℝ :=
  Defs.Partition.rec (motive := fun _ _ _ => Finset ℝ) (fun _ => ∅)
    (fun {_ d _} _ _ l r => insert d (l ∪ r)) p

@[simp] theorem cuts_one (h : a < b) : cuts (.one h) = ∅ := rfl

@[simp] theorem cuts_join (p : Defs.Partition a d) (q : Defs.Partition d b) :
    cuts (p.join q) = insert d (cuts p ∪ cuts q) := rfl

theorem lower_join (p : Defs.Partition a d) (q : Defs.Partition d b) :
    lower f (p.join q) = lower f p + lower f q := rfl

theorem upper_join (p : Defs.Partition a d) (q : Defs.Partition d b) :
    upper f (p.join q) = upper f p + upper f q := rfl

/-- The cutting points lie strictly between the ends. -/
theorem cuts_mem (p : Defs.Partition a b) : ∀ x ∈ cuts p, a < x ∧ x < b := by
  induction p with
  | one h => simp
  | join p q l r =>
    intro x hx
    rw [cuts_join, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨p.lt, q.lt⟩
    · exact ⟨(l x hx).1, (l x hx).2.trans q.lt⟩
    · exact ⟨p.lt.trans (r x hx).1, (r x hx).2⟩

/-- One more cutting point can always be added. -/
theorem exists_insert (p : Defs.Partition a b) (l : a < d) (r : d < b) :
    ∃ q : Defs.Partition a b, cuts q = insert d (cuts p) := by
  induction p with
  | one h => exact ⟨(Defs.Partition.one l).join (.one r), by simp⟩
  | @join x y z p q L R =>
    rcases lt_trichotomy d y with e | rfl | e
    · obtain ⟨u, hu⟩ := L l e
      exact ⟨u.join q, by ext t; simp [hu]; tauto⟩
    · exact ⟨p.join q, by simp⟩
    · obtain ⟨u, hu⟩ := R e r
      exact ⟨p.join u, by ext t; simp [hu]; tauto⟩

/-- Every finite set of points strictly between `a` and `b` is the set of points of a cutting. -/
theorem exists_cuts (h : a < b) (S : Finset ℝ) (H : ∀ x ∈ S, a < x ∧ x < b) :
    ∃ p : Defs.Partition a b, cuts p = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.one h, rfl⟩
  | insert x S _ ih =>
    obtain ⟨p, rfl⟩ := ih fun y hy => H y (Finset.mem_insert_of_mem hy)
    have hx := H x (Finset.mem_insert_self _ _)
    exact exists_insert p hx.1 hx.2

/-- A cutting can be taken apart at each of its points, and the sums do not change. -/
theorem split (q : Defs.Partition a b) (h : d ∈ cuts q) :
    ∃ (u : Defs.Partition a d) (v : Defs.Partition d b), Refines (u.join v) q ∧
      (∀ x ∈ cuts q, x < d → x ∈ cuts u) ∧ (∀ x ∈ cuts q, d < x → x ∈ cuts v) := by
  induction q with
  | one h => simp at h
  | @join x y z p q L R =>
    have hp := cuts_mem p
    have hq := cuts_mem q
    rw [cuts_join, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · refine ⟨p, q, .refl _, ?_, ?_⟩
      · intro t ht l
        rw [cuts_join, Finset.mem_insert, Finset.mem_union] at ht
        rcases ht with rfl | ht | ht
        · exact absurd l (lt_irrefl _)
        · exact ht
        · exact absurd l (hq t ht).1.not_gt
      · intro t ht l
        rw [cuts_join, Finset.mem_insert, Finset.mem_union] at ht
        rcases ht with rfl | ht | ht
        · exact absurd l (lt_irrefl _)
        · exact absurd l (hp t ht).2.not_gt
        · exact ht
    · obtain ⟨u, v, H, A, B⟩ := L h
      refine ⟨u, v.join q, ?_, ?_, ?_⟩
      · refine Refines.trans ?_ (H.joined (.refl q))
        intro f _
        simp only [lower_join, upper_join, add_assoc, le_refl, and_self]
      · intro t ht l
        rw [cuts_join, Finset.mem_insert, Finset.mem_union] at ht
        rcases ht with rfl | ht | ht
        · exact absurd l (hp d h).2.not_gt
        · exact A t ht l
        · exact absurd (l.trans (hp d h).2) (hq t ht).1.not_gt
      · intro t ht l
        rw [cuts_join, Finset.mem_insert, Finset.mem_union] at ht ⊢
        rcases ht with rfl | ht | ht
        · exact .inl rfl
        · exact .inr (.inl (B t ht l))
        · exact .inr (.inr ht)
    · obtain ⟨u, v, H, A, B⟩ := R h
      refine ⟨p.join u, v, ?_, ?_, ?_⟩
      · refine Refines.trans ?_ ((Refines.refl p).joined H)
        intro f _
        simp only [lower_join, upper_join, add_assoc, le_refl, and_self]
      · intro t ht l
        rw [cuts_join, Finset.mem_insert, Finset.mem_union] at ht ⊢
        rcases ht with rfl | ht | ht
        · exact .inl rfl
        · exact .inr (.inl ht)
        · exact .inr (.inr (A t ht l))
      · intro t ht l
        rw [cuts_join, Finset.mem_insert, Finset.mem_union] at ht
        rcases ht with rfl | ht | ht
        · exact absurd l (hq d h).1.not_gt
        · exact absurd (l.trans (hp t ht).2) (hq d h).1.not_gt
        · exact B t ht l

/-- A cutting with more points: the lower sum does not fall, the upper sum does not rise. -/
theorem refines_of_subset (p q : Defs.Partition a b) (h : cuts p ⊆ cuts q) : Refines p q := by
  induction p with
  | one e => exact refineOne e q
  | @join x y z p s L R =>
    rw [cuts_join] at h
    obtain ⟨u, v, H, A, B⟩ := split q (h (Finset.mem_insert_self _ _))
    refine Refines.trans (Refines.joined (L u fun t ht => ?_) (R v fun t ht => ?_)) H
    · exact A t (h (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))) (cuts_mem p t ht).2
    · exact B t (h (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))) (cuts_mem s t ht).1

/-- The sums depend only on the cutting points. -/
theorem sums_eq (h : Bounded f a b) (p q : Defs.Partition a b) (e : cuts p = cuts q) :
    lower f p = lower f q ∧ upper f p = upper f q := by
  have A := refines_of_subset p q e.subset f h
  have B := refines_of_subset q p e.symm.subset f h
  exact ⟨le_antisymm A.1 B.1, le_antisymm B.2 A.2⟩

/-- The sums depend only on the values between `a` and `b`. -/
theorem sums_congr (p : Defs.Partition a b) (h : ∀ t ∈ Icc a b, f t = g t) :
    lower f p = lower g p ∧ upper f p = upper g p := by
  induction p with
  | @one x y e =>
    have E : f '' Icc x y = g '' Icc x y := image_congr h
    constructor
    · change sInf (f '' Icc x y) * _ = sInf (g '' Icc x y) * _
      rw [E]
    · change sSup (f '' Icc x y) * _ = sSup (g '' Icc x y) * _
      rw [E]
  | join p q L R =>
    obtain ⟨A, B⟩ := L fun t ht => h t (Icc_subset_Icc le_rfl q.lt.le ht)
    obtain ⟨C, D⟩ := R fun t ht => h t (Icc_subset_Icc p.lt.le le_rfl ht)
    exact ⟨congrArg₂ (· + ·) A C, congrArg₂ (· + ·) B D⟩

/-- Integrability and the integral depend only on the values between `a` and `b`. -/
theorem integral_congr (e : a ≤ b) (h : ∀ t ∈ Icc a b, f t = g t) :
    (Integrable g a b → Integrable f a b) ∧ integral f a b = integral g a b := by
  constructor
  · rintro ⟨⟨M, B⟩, H⟩
    refine ⟨⟨M, fun t ht => by rw [h t ht]; exact B t ht⟩, fun ε E => ?_⟩
    obtain ⟨p, P⟩ := H ε E
    exact ⟨p, by rw [(sums_congr p h).1, (sums_congr p h).2]; exact P⟩
  · rcases e.eq_or_lt with rfl | e
    · simp
    · have E : lower (a := a) (b := b) f = lower g := funext fun p => (sums_congr p h).1
      rw [integral, integral, ite_eq_left e, ite_eq_left e, lowerIntegral, lowerIntegral, E]

/-- If `F` has the slope `f` everywhere, the change of `F` lies between the lower and the upper sum
of `f`, for every cutting: on each piece by the mean value theorem, then add. -/
theorem change_between (B : Bounded f a b) (F : ℝ → ℝ)
    (H : ∀ t ∈ Icc a b, HasDerivWithinAt F (f t) (Icc a b) t) (p : Defs.Partition a b) :
    lower f p ≤ F b - F a ∧ F b - F a ≤ upper f p := by
  induction p with
  | @one x y e =>
    obtain ⟨z, hz, Z⟩ := exists_hasDerivAt_eq_slope F f e
      (fun t ht => (H t ht).continuousWithinAt)
      (fun t ht => (H t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    obtain ⟨L, U⟩ := B.bounds (Ioo_subset_Icc_self hz)
    rw [← (eq_div_iff (sub_ne_zero.mpr e.ne')).mp Z]
    exact ⟨mul_le_mul_of_nonneg_right L (sub_nonneg.mpr e.le),
      mul_le_mul_of_nonneg_right U (sub_nonneg.mpr e.le)⟩
  | @join x y z p q l r =>
    have i : Icc x y ⊆ Icc x z := Icc_subset_Icc le_rfl q.lt.le
    have j : Icc y z ⊆ Icc x z := Icc_subset_Icc p.lt.le le_rfl
    obtain ⟨A, C⟩ := l (B.sub le_rfl q.lt.le) fun t ht => (H t (i ht)).mono i
    obtain ⟨D, E⟩ := r (B.sub p.lt.le le_rfl) fun t ht => (H t (j ht)).mono j
    rw [lower_join, upper_join]
    constructor <;> linarith

/-- `∫ₓʸ f = ∫ₐʸ f - ∫ₐˣ f` for all `x`, `y` between `a` and `b`, also for `y < x`. -/
theorem integral_between (h : Integrable f a b) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    integral f x y = integral f a y - integral f a x := by
  rcases lt_trichotomy x y with e | rfl | e
  · exact (Fundamental.increment h hx.1 hy.2 e).2.symm
  · simp
  · rw [integral_swap, ← (Fundamental.increment h hy.1 hx.2 e).2]
    exact neg_sub _ _

end Arche.Developments.BrokenMilometer.Basic
