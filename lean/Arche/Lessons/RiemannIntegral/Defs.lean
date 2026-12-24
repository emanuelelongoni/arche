import Mathlib

noncomputable section
namespace Arche.Lessons.RiemannIntegral.Defs
open Set

/-- Binary bracketing of consecutive strictly positive pieces. -/
inductive Partition : ℝ → ℝ → Type
  | one {a b} (h : a < b) : Partition a b
  | join {a d b} (p : Partition a d) (q : Partition d b) : Partition a b

variable {a b d : ℝ} {f : ℝ → ℝ}

theorem Partition.lt (p : Partition a b) : a < b := by
  induction p with
  | one h => exact h
  | join _ _ l r => exact l.trans r

def Partition.total (w : ℝ → ℝ → ℝ) (p : Partition a b) : ℝ :=
  Partition.rec (motive := fun _ _ _ => ℝ) (fun {x y} _ => w x y)
    (fun _ _ l r => l + r) p

def lo (f : ℝ → ℝ) (a b : ℝ) := sInf (f '' Icc a b)
def hi (f : ℝ → ℝ) (a b : ℝ) := sSup (f '' Icc a b)
def lower (f : ℝ → ℝ) (p : Partition a b) := p.total fun x y => lo f x y * (y-x)
def upper (f : ℝ → ℝ) (p : Partition a b) := p.total fun x y => hi f x y * (y-x)
def Bounded (f : ℝ → ℝ) (a b : ℝ) := ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M

/-- The small-gap formulation of ana.integral.riemann. -/
def Integrable (f : ℝ → ℝ) (a b : ℝ) :=
  Bounded f a b ∧ ∀ ε : ℝ, 0 < ε → ∃ p : Partition a b, upper f p - lower f p < ε

def lowerIntegral (f : ℝ → ℝ) (a b : ℝ) := sSup (range (lower (a := a) (b := b) f))
def integral (f : ℝ → ℝ) (a b : ℝ) :=
  if a < b then lowerIntegral f a b else if b < a then -lowerIntegral f b a else 0

@[simp] theorem integral_self : integral f a a = 0 := by simp [integral]
theorem integral_swap : integral f b a = -integral f a b := by
  unfold integral
  split_ifs <;> linarith

theorem Bounded.sub (h : Bounded f a b) {x y : ℝ} (l : a ≤ x) (r : y ≤ b) :
    Bounded f x y := by
  obtain ⟨M,H⟩ := h
  exact ⟨M, fun t ht => H t (Icc_subset_Icc l r ht)⟩

theorem Bounded.bounds (h : Bounded f a b) {x : ℝ} (hx : x ∈ Icc a b) :
    lo f a b ≤ f x ∧ f x ≤ hi f a b := by
  obtain ⟨M,H⟩ := h
  exact ⟨csInf_le ⟨-M, by rintro _ ⟨t,ht,rfl⟩; exact (abs_le.mp (H t ht)).1⟩
    (mem_image_of_mem f hx), le_csSup ⟨M, by rintro _ ⟨t,ht,rfl⟩; exact (abs_le.mp (H t ht)).2⟩
    (mem_image_of_mem f hx)⟩

theorem le_lo {c : ℝ} (h : a ≤ b) (H : ∀ t ∈ Icc a b, c ≤ f t) : c ≤ lo f a b :=
  le_csInf ((nonempty_Icc.mpr h).image f) (by rintro _ ⟨t,ht,rfl⟩; exact H t ht)

theorem hi_le {c : ℝ} (h : a ≤ b) (H : ∀ t ∈ Icc a b, f t ≤ c) : hi f a b ≤ c :=
  csSup_le ((nonempty_Icc.mpr h).image f) (by rintro _ ⟨t,ht,rfl⟩; exact H t ht)

theorem cellBounds (h : Bounded f a b) (p : Partition a b) :
    lo f a b * (b-a) ≤ lower f p ∧ lower f p ≤ upper f p ∧
    upper f p ≤ hi f a b * (b-a) := by
  induction p with
  | one e =>
    have H := h.bounds (left_mem_Icc.mpr e.le)
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right (H.1.trans H.2) (sub_nonneg.mpr e.le), le_rfl⟩
  | @join x y z p q l r =>
    obtain ⟨l₁,l₂,l₃⟩ := l (h.sub le_rfl q.lt.le)
    obtain ⟨r₁,r₂,r₃⟩ := r (h.sub p.lt.le le_rfl)
    have aux {u v : ℝ} (a : x ≤ u) (b : v ≤ z) (e : u < v) :=
      And.intro (mul_le_mul_of_nonneg_right (le_lo (f := f) e.le
        (fun _ ht => (h.bounds (Icc_subset_Icc a b ht)).1)) (sub_nonneg.mpr e.le))
        (mul_le_mul_of_nonneg_right (hi_le (f := f) e.le
        (fun _ ht => (h.bounds (Icc_subset_Icc a b ht)).2)) (sub_nonneg.mpr e.le))
    obtain ⟨A,B⟩ := aux le_rfl q.lt.le p.lt
    obtain ⟨C,D⟩ := aux p.lt.le le_rfl q.lt
    change _ ≤ lower f p + lower f q ∧ lower f p + lower f q ≤ upper f p + upper f q ∧
      upper f p + upper f q ≤ _
    exact ⟨by linarith, add_le_add l₂ r₂, by linarith⟩



def Refines (p q : Partition a b) := ∀ f, Bounded f a b →
  lower f p ≤ lower f q ∧ upper f q ≤ upper f p

theorem Refines.refl (p : Partition a b) : Refines p p := fun _ _ => ⟨le_rfl, le_rfl⟩

theorem Refines.trans {p q r : Partition a b} (h : Refines p q) (k : Refines q r) :
    Refines p r := fun f H => ⟨(h f H).1.trans (k f H).1, (k f H).2.trans (h f H).2⟩

theorem Refines.joined {p r : Partition a d} {q s : Partition d b}
    (l : Refines p r) (u : Refines q s) : Refines (p.join q) (r.join s) := by
  intro f h
  obtain ⟨A,B⟩ := l f (h.sub le_rfl q.lt.le)
  obtain ⟨C,D⟩ := u f (h.sub p.lt.le le_rfl)
  exact ⟨add_le_add A C, add_le_add B D⟩

theorem refineOne (e : a < b) (p : Partition a b) : Refines (.one e) p :=
  fun _ h => ⟨(cellBounds h p).1, (cellBounds h p).2.2⟩

theorem cut (p : Partition a b) (l : a < d) (r : d < b) :
    ∃ u : Partition a d, ∃ v : Partition d b, Refines p (u.join v) := by
  induction p with
  | one e => exact ⟨.one l, .one r, refineOne e _⟩
  | @join x y z p q L R =>
    rcases lt_trichotomy d y with e|e|e
    · obtain ⟨u,v,H⟩ := L l e
      refine ⟨u,v.join q,(H.joined (.refl q)).trans ?_⟩
      intro f _
      change (lower f u + lower f v) + lower f q ≤ lower f u + (lower f v + lower f q) ∧
        upper f u + (upper f v + upper f q) ≤ (upper f u + upper f v) + upper f q
      simp [add_assoc]
    · subst y; exact ⟨p,q,.refl _⟩
    · obtain ⟨u,v,H⟩ := R e r
      refine ⟨p.join u,v,((Refines.refl p).joined H).trans ?_⟩
      intro f _
      change lower f p + (lower f u + lower f v) ≤ (lower f p + lower f u) + lower f v ∧
        (upper f p + upper f u) + upper f v ≤ upper f p + (upper f u + upper f v)
      simp [add_assoc]

theorem common (p q : Partition a b) : ∃ r, Refines p r ∧ Refines q r := by
  induction p with
  | one e => exact ⟨q,refineOne e q,.refl _⟩
  | join p s L R =>
    obtain ⟨u,v,H⟩ := cut q p.lt s.lt
    obtain ⟨i,A,B⟩ := L u
    obtain ⟨j,C,D⟩ := R v
    exact ⟨i.join j,A.joined C,H.trans (B.joined D)⟩

theorem enclosure (h : Bounded f a b) (p : Partition a b) :
    lower f p ≤ integral f a b ∧ integral f a b ≤ upper f p := by
  rw [integral, ite_eq_left p.lt]
  have cross (q : Partition a b) : lower f q ≤ upper f p := by
    obtain ⟨r,A,B⟩ := common q p
    exact (A f h).1.trans ((cellBounds h r).2.1.trans (B f h).2)
  have H : upper f p ∈ upperBounds (range (lower (a := a) (b := b) f)) := by
    rintro _ ⟨q,rfl⟩; exact cross q
  exact ⟨le_csSup ⟨_,H⟩ (mem_range_self p), csSup_le ⟨_,mem_range_self p⟩ H⟩

theorem Integrable.unique (h : Integrable f a b) {c : ℝ}
    (H : ∀ p : Partition a b, lower f p ≤ c ∧ c ≤ upper f p) : integral f a b = c := by
  by_contra e
  obtain ⟨p,hp⟩ := h.2 _ (abs_pos.mpr (sub_ne_zero.mpr e))
  obtain ⟨A,B⟩ := H p
  obtain ⟨C,D⟩ := enclosure h.1 p
  exact (not_le.mpr hp) (abs_le.mpr ⟨by linarith, by linarith⟩)


def upperIntegral (f : ℝ → ℝ) (a b : ℝ) := sInf (range (upper (a := a) (b := b) f))

/-- The two formulations of integrability in ana.integral.riemann agree. -/
theorem criterion (e : a < b) (h : Bounded f a b) :
    Integrable f a b ↔ lowerIntegral f a b = upperIntegral f a b := by
  let p : Partition a b := .one e
  have B : BddBelow (range (upper (a := a) (b := b) f)) :=
    ⟨integral f a b,by rintro _ ⟨q,rfl⟩; exact (enclosure h q).2⟩
  have U (q : Partition a b) : upperIntegral f a b ≤ upper f q :=
    csInf_le B (mem_range_self q)
  have L : integral f a b ≤ upperIntegral f a b := by
    apply le_csInf ⟨_,mem_range_self p⟩
    rintro _ ⟨q,rfl⟩
    exact (enclosure h q).2
  rw [← show integral f a b = lowerIntegral f a b by rw [integral,ite_eq_left e]]
  constructor
  · intro k
    exact k.unique (fun q => ⟨(enclosure h q).1.trans L,U q⟩)
  · intro E
    refine ⟨h,fun ε P => ?_⟩
    have A : ∃ q : Partition a b, integral f a b - ε/2 < lower f q := by
      by_contra! H
      have T : lowerIntegral f a b ≤ integral f a b - ε/2 := by
        apply csSup_le ⟨_,mem_range_self p⟩
        rintro _ ⟨q,rfl⟩
        exact H q
      rw [integral,ite_eq_left e] at T
      linarith
    have C : ∃ q : Partition a b, upper f q < integral f a b + ε/2 := by
      by_contra! H
      have T : integral f a b + ε/2 ≤ upperIntegral f a b := by
        apply le_csInf ⟨_,mem_range_self p⟩
        rintro _ ⟨q,rfl⟩
        exact H q
      linarith
    obtain ⟨q,Q⟩ := A
    obtain ⟨r,R⟩ := C
    obtain ⟨s,I,J⟩ := common q r
    exact ⟨s,by linarith [(I f h).1,(J f h).2]⟩

end Arche.Lessons.RiemannIntegral.Defs
