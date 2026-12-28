import Arche.Lessons.Astra.FldFormulas1.Shared

/-! Poincaré–Volterra. The code of a continuation records only the successive
rational discs, in reverse order. No function is encoded in the list. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Branches
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Arche.Lessons.EntirePaths.Monodromy (germ)

abbrev Disc := ℚ × ℚ × ℚ

def disk (q : Disc) : Set ℂ := ball ⟨q.1, q.2.1⟩ (q.2.2 : ℝ)

/-- Rational discs form a basis, with a choice of radius strictly inside the given ball. -/
theorem smaller {x c : ℂ} {r : ℝ} (hx : x ∈ ball c r) :
    ∃ q, x ∈ disk q ∧ disk q ⊆ ball c r := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt x.re (show 0 < ε/4 by positivity)
  obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt x.im (show 0 < ε/4 by positivity)
  let y : ℂ := ⟨a,b⟩
  have hd : dist x y < ε/2 := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    change |x.re - (a : ℝ)| + |x.im - (b : ℝ)| < ε/2
    rw [Real.dist_eq] at ha hb
    linarith
  obtain ⟨q, hq, hr⟩ := exists_rat_btwn hd
  refine ⟨(a, b, q), mem_ball.mpr hq, Subset.trans ?_ hsub⟩
  change ball y (q : ℝ) ⊆ ball x ε
  exact ball_subset_ball' (by linarith [dist_comm y x])

/-- Values of a function representing a branch are used only inside E. -/
def Branch (D : Set ℂ) (f : Fn) (E : Set ℂ) (h : Fn) : Prop :=
  (∃ (c : ℂ) (r : ℝ), E = ball c r) ∧ DifferentiableOn ℂ h E ∧
  ∃ (a b : ℂ) (_ : a ∈ D) (_ : b ∈ E) (p : Path a b), Along p f h

def last (D : Set ℂ) : List Disc → Set ℂ
  | [] => D
  | q :: _ => disk q

inductive Chain (D : Set ℂ) (f : Fn) : List Disc → Fn → Prop
  | start : Chain D f [] f
  | step {l : List Disc} {g h : Fn} {q : Disc}
      (prev : Chain D f l g) (hol : DifferentiableOn ℂ h (disk q))
      (meet : (last D l ∩ disk q).Nonempty) (eq : EqOn g h (last D l ∩ disk q)) :
      Chain D f (q :: l) h

variable {D E : Set ℂ} {f g h : Fn} {l : List Disc} {q : Disc}

lemma last_open (o : IsOpen D) (l : List Disc) : IsOpen (last D l) := by
  cases l
  · exact o
  · exact isOpen_ball

lemma last_convex (c : Convex ℝ D) (l : List Disc) : Convex ℝ (last D l) := by
  cases l
  · exact c
  · exact convex_ball _ _

lemma Chain.hol (C : Chain D f l g) (hf : DifferentiableOn ℂ f D) :
    DifferentiableOn ℂ g (last D l) := by
  cases C with
  | start => exact hf
  | step _ hg _ _ => exact hg

lemma Chain.append (C : Chain D f l g) (o : IsOpen D) (c : Convex ℝ D)
    (hf : DifferentiableOn ℂ f D) {z : ℂ} (hz : z ∈ last D l) (he : z ∈ disk q)
    (hh : DifferentiableOn ℂ h (disk q)) (e : g =ᶠ[𝓝 z] h) :
    Chain D f (q :: l) h := by
  refine .step C hh ⟨z, hz, he⟩ ?_
  exact (germ ((last_open o l).inter isOpen_ball) ((last_convex c l).inter (convex_ball _ _))
    ((C.hol hf).mono inter_subset_left) (hh.mono inter_subset_right) ⟨hz, he⟩).mp e

/-- Step 1. Subdivide the interval into pieces served by single rational discs.
The final disc need not have its centre on the path. -/
theorem chain_of_branch (o : IsOpen D) (c : Convex ℝ D) (hf : DifferentiableOn ℂ f D)
    (B : Branch D f (disk q) h) : ∃ l, Chain D f (q :: l) h := by
  obtain ⟨_, hh, a, b, ha, hb, p, H⟩ := B
  obtain ⟨F, r, hF, endEq⟩ := along_iff.mp H
  choose d mem sub using fun t => smaller (mem_ball_self (x := p t) (hF.pos t))
  let V (t : I) := interior {s | p s ∈ disk (d t) ∧ F s =ᶠ[𝓝 (p s)] F t}
  have cover (t : I) : t ∈ V t := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (p.continuous.continuousAt.eventually (isOpen_ball.mem_nhds (mem t))).and
      ((hF.near t).mono fun _ e => e.2)
  obtain ⟨t, t0, mt, ⟨n, hn⟩, cap⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := V) (fun _ => isOpen_interior)
      fun x _ => mem_iUnion.mpr ⟨x, cover x⟩
  have reach (i : ℕ) : ∃ l g, Chain D f l g ∧ p (t i) ∈ last D l ∧
      g =ᶠ[𝓝 (p (t i))] F (t i) := by
    induction i with
    | zero =>
      rw [t0]
      exact ⟨[], f, .start, by rw [p.source]; exact ha, hF.start.symm⟩
    | succ i ih =>
      obtain ⟨l, g, C, hz, e⟩ := ih
      obtain ⟨u, hu⟩ := cap i
      have le := mt (Nat.le_succ i)
      have lo : p (t i) ∈ disk (d u) ∧ F (t i) =ᶠ[𝓝 (p (t i))] F u :=
        interior_subset (hu (left_mem_Icc.mpr le))
      have hi : p (t (i+1)) ∈ disk (d u) ∧ F (t (i+1)) =ᶠ[𝓝 (p (t (i+1)))] F u :=
        interior_subset (hu (right_mem_Icc.mpr le))
      exact ⟨d u :: l, F u, C.append o c hf hz lo.1 ((hF.hol u).mono (sub u))
        (e.trans lo.2), hi.1, hi.2.symm⟩
  obtain ⟨l, g, C, hz, e⟩ := reach n
  rw [hn n le_rfl, p.target] at hz e
  exact ⟨l, C.append o c hf hz hb hh (e.trans endEq)⟩

/-- Step 2. Although the paths and the points of overlap can differ, the final
functions from one code agree everywhere on the last disc. -/
theorem Chain.unique (o : IsOpen D) (C : Chain D f l g) (K : Chain D f l h) :
    EqOn g h (last D l) := by
  induction C generalizing h with
  | start => cases K; exact fun _ _ => rfl
  | @step l g u q prev hu meet eq ih =>
    cases K with
    | @step _ v _ _ prev' hv _ eq' =>
      obtain ⟨z, hz⟩ := meet
      have e : EqOn u h (last D l ∩ disk q) :=
        eq.symm.trans (((ih prev').mono inter_subset_left).trans eq')
      exact (germ isOpen_ball (convex_ball _ _) hu hv hz.2).mp
        (eventuallyEq_of_mem (((last_open o l).inter isOpen_ball).mem_nhds hz) e)

/-- Step 4, backwards through the chain. -/
lemma Chain.nonzero (C : Chain D f l g) (o : IsOpen D) (c : Convex ℝ D)
    (hf : DifferentiableOn ℂ f D) (hn : ¬ EqOn f 0 D) : ¬ EqOn g 0 (last D l) := by
  induction C with
  | start => exact hn
  | @step l g u q prev _ meet eq ih =>
    intro hzero
    obtain ⟨z, hz⟩ := meet
    apply ih
    refine (germ (last_open o l) (last_convex c l) (prev.hol hf) (by fun_prop) hz.1).mp ?_
    exact eventuallyEq_of_mem (((last_open o l).inter isOpen_ball).mem_nhds hz)
      (eq.trans (hzero.mono inter_subset_right))

/-- Store a function on its disc by extending it by zero. This identifies exactly
those representatives which agree on the disc. -/
def rationalBranches (D : Set ℂ) (f : Fn) : Set (Set ℂ × Fn) :=
  {P | ∃ (q : Disc) (h : Fn), Branch D f (disk q) h ∧ P = (disk q, (disk q).indicator h)}

/-- Step 3. Each fibre over a finite list is a subsingleton. -/
theorem countableBranches (o : IsOpen D) (c : Convex ℝ D) (hf : DifferentiableOn ℂ f D) :
    (rationalBranches D f).Countable := by
  let ends (l : List Disc) : Set (Set ℂ × Fn) :=
    {P | ∃ g, Chain D f l g ∧ P = (last D l, (last D l).indicator g)}
  have sub (l : List Disc) : (ends l).Subsingleton := by
    rintro _ ⟨g, C, rfl⟩ _ ⟨h, K, rfl⟩
    refine Prod.ext rfl (funext fun z => ?_)
    change (last D l).indicator g z = (last D l).indicator h z
    by_cases hz : z ∈ last D l
    · rw [indicator_of_mem hz, indicator_of_mem hz, Chain.unique o C K hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  apply (Set.countable_iUnion fun l => (sub l).countable).mono
  rintro _ ⟨q, h, B, rfl⟩
  obtain ⟨l, C⟩ := chain_of_branch o c hf B
  exact mem_iUnion.mpr ⟨q :: l, h, C, rfl⟩

/-- Step 4. Travel inside the last disc from the old endpoint to the specified
point z. No rationality assumption on the old disc is needed. -/
theorem Branch.restrict (B : Branch D f E h) {z : ℂ} (hz : z ∈ E) :
    ∃ q, z ∈ disk q ∧ disk q ⊆ E ∧ Branch D f (disk q) h := by
  obtain ⟨⟨c, r, rfl⟩, hh, a, b, ha, hb, p, H⟩ := B
  obtain ⟨q, hq, sub⟩ := smaller hz
  have move : Along (Path.segment b z) h h := by
    refine ⟨fun _ => h, ⟨fun t => hh.analyticOnNhd isOpen_ball _ ?_,
      fun _ => .of_forall fun _ => .refl _ _⟩, .refl _ _, .refl _ _⟩
    exact (convex_ball _ _).segment_subset hb hz
      (by rw [← Path.range_segment]; exact mem_range_self t)
  exact ⟨q, hq, sub, ⟨_, _, rfl⟩, hh.mono sub, a, z, ha, hq, _, H.trans move⟩

/-- All the zeros, allowing arbitrary terminal discs and endpoints. -/
def zeros (D : Set ℂ) (f : Fn) : Set ℂ :=
  {z | ∃ E h, Branch D f E h ∧ z ∈ E ∧ h z = 0}

theorem certificate {c : ℂ} {r : ℝ} (_hr : 0 < r) (f : Fn)
    (hf : DifferentiableOn ℂ f (ball c r)) :
    (rationalBranches (ball c r) f).Countable ∧
    (¬ EqOn f 0 (ball c r) →
      (∀ E h, Branch (ball c r) f E h → ¬ EqOn h 0 E) ∧ (zeros (ball c r) f).Countable) := by
  have count := countableBranches isOpen_ball (convex_ball _ _) hf
  refine ⟨count, fun hn => ?_⟩
  have nz (q : Disc) (h : Fn) (B : Branch (ball c r) f (disk q) h) : ¬ EqOn h 0 (disk q) := by
    obtain ⟨_, C⟩ := chain_of_branch isOpen_ball (convex_ball _ _) hf B
    exact C.nonzero isOpen_ball (convex_ball _ _) hf hn
  let Z (P : Set ℂ × Fn) := {z ∈ P.1 | P.2 z = 0}
  have small : ∀ P ∈ rationalBranches (ball c r) f, (Z P).Countable := by
    rintro _ ⟨q, h, B, rfl⟩
    apply (countableZeros (B.2.1.analyticOnNhd isOpen_ball) (nz q h B)).mono
    rintro z ⟨hz, he⟩
    exact ⟨hz, (indicator_of_mem hz h).symm.trans he⟩
  constructor
  · intro E h B he
    obtain ⟨_, z, _, hz, _⟩ := B.2.2
    obtain ⟨q, _, sub, hq⟩ := B.restrict hz
    exact nz q h hq (he.mono sub)
  · apply (count.biUnion (t := fun P _ => Z P) small).mono
    rintro z ⟨E, h, B, hz, he⟩
    obtain ⟨q, hq, _, b⟩ := B.restrict hz
    exact mem_iUnion₂.mpr ⟨(disk q, (disk q).indicator h), ⟨q, h, b, rfl⟩, hq,
      (indicator_of_mem hq h).trans he⟩

end Arche.Lessons.Astra.FldFormulas1.Branches
