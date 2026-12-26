import Arche.Lessons.Next.N4Most.ClosedCover
import Arche.Lessons.SecondProofs.NowhereDifferentiable

/-! Most continuous functions on `[0,1]` are monotone on no interval, and many of them have no derivative
at any point. The space `E = C([0,1], ℝ)` and the derivative within `[0,1]` are those of
`ana.second-proofs.nowhere`. -/

namespace Arche.Lessons.Next.N4Most.Monotone
open Set Metric ClosedCover Baire SecondProofs.NowhereDifferentiable

/-- The functions that do not decrease on `[p,q]`. -/
def Up (p q : I) : Set E := {f | MonotoneOn f (Icc p q)}
/-- The functions that do not increase on `[p,q]`. -/
def Down (p q : I) : Set E := {f | AntitoneOn f (Icc p q)}
/-- The functions that are monotone on `[p,q]`. -/
def Mono (p q : I) : Set E := {f | MonotoneOn f (Icc p q) ∨ AntitoneOn f (Icc p q)}

/-- A set that contains no ball of positive radius. -/
def NoBall (A : Set E) : Prop := ∀ (f : E) (r : ℝ), 0 < r → ¬ ball f r ⊆ A

/-- Step 1. `M` is closed, since an inequality of values passes to the limit. -/
lemma up_closed (p q : I) : IsClosed (Up p q) := by
  refine IsSeqClosed.isClosed fun u f hu hf x hx y hy hxy => ?_
  have lim (z : I) : Filter.Tendsto (fun k => u k z) Filter.atTop (nhds (f z)) :=
    ((continuous_eval_const z).tendsto f).comp hf
  exact le_of_tendsto_of_tendsto' (lim x) (lim y) fun k => hu k hx hy hxy

/-- The dent: `0` outside `[c, c+δ]`, the value `h` at `c + δ/2`, and linear between. -/
noncomputable def dent (c δ h : ℝ) : E :=
  ⟨fun x => max 0 (h - 2*h/δ * |(x:ℝ) - (c + δ/2)|), by fun_prop⟩

lemma dent_le {c δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (x : I) : |dent c δ h x| ≤ h := by
  have : 0 ≤ 2*h/δ * |(x:ℝ) - (c + δ/2)| := by positivity
  change |max 0 (h - 2*h/δ * |(x:ℝ) - (c + δ/2)|)| ≤ h
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le hh.le (by linarith)

/-- Step 1. Near each `f` there is a function that decreases somewhere in `[p,q]`. -/
lemma up_dent {p q : I} (hpq : p < q) (f : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E, dist g f ≤ ε/2 ∧ g ∉ Up p q := by
  have hpq' : (p:ℝ) < q := hpq
  -- an interval `[c, c+δ]` with `c = p` on which `f` changes by less than `ε/4`
  obtain ⟨η, hη, near⟩ := Metric.continuous_iff.mp f.continuous p (ε/4) (by linarith)
  let δ := min (η/2) (q - p)
  have hδ : 0 < δ := lt_min (half_pos hη) (by linarith)
  have δη : δ ≤ η/2 := min_le_left _ _
  have δq : δ ≤ q - p := min_le_right _ _
  let m : I := ⟨p + δ/2, by linarith [p.2.1], by linarith [q.2.2]⟩
  have pm : p ≤ m := show (p:ℝ) ≤ p + δ/2 by linarith
  have mq : m ≤ q := show (p:ℝ) + δ/2 ≤ q by linarith
  have hm : |f m - f p| < ε/4 := near m (by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(p:ℝ) + δ/2 - p| < η
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith)
  let φ := dent p δ (ε/2)
  have φp : φ p = 0 := by
    change max 0 (ε/2 - 2*(ε/2)/δ * |(p:ℝ) - (p + δ/2)|) = 0
    rw [show (p:ℝ) - (p + δ/2) = -(δ/2) by ring, abs_neg, abs_of_pos (half_pos hδ),
      show 2*(ε/2)/δ * (δ/2) = ε/2 by field_simp, sub_self, max_self]
  have φm : φ m = ε/2 := by
    change max 0 (ε/2 - 2*(ε/2)/δ * |(p:ℝ) + δ/2 - (p + δ/2)|) = ε/2
    rw [sub_self, abs_zero, mul_zero, sub_zero]
    exact max_eq_right (by linarith)
  refine ⟨f - φ, (ContinuousMap.dist_le (by linarith)).mpr fun x => ?_, fun h => ?_⟩
  · rw [Real.dist_eq, sub_apply, sub_sub_cancel_left, abs_neg]
    exact dent_le hδ (by linarith) x
  · have := h (left_mem_Icc.mpr hpq.le) ⟨pm, mq⟩ pm
    rw [sub_apply, sub_apply, φp, φm] at this
    linarith [(abs_lt.mp hm).2]

lemma up_noBall {p q : I} (hpq : p < q) : NoBall (Up p q) := fun f r hr sub => by
  obtain ⟨g, near, out⟩ := up_dent hpq f hr
  exact out (sub (mem_ball.mpr (by linarith)))

/-- Step 1. The functions that do not increase are the `-f` with `f` in `M`. -/
lemma down_eq (p q : I) : Down p q = (fun f : E => -f) ⁻¹' Up p q := by
  ext f
  exact ⟨fun h x hx y hy hxy => neg_le_neg (h hx hy hxy),
    fun h x hx y hy hxy => neg_le_neg_iff.mp (h hx hy hxy)⟩

lemma down_closed (p q : I) : IsClosed (Down p q) := by
  rw [down_eq]; exact (up_closed p q).preimage continuous_neg

lemma down_noBall {p q : I} (hpq : p < q) : NoBall (Down p q) := fun f r hr sub => by
  refine up_noBall hpq (-f) r hr fun g hg => ?_
  have : -g ∈ Down p q := sub (by rwa [mem_ball, ← dist_neg_neg, neg_neg])
  rw [down_eq] at this
  simpa using this

/-- Step 1. The union of two closed sets without a ball contains no ball. -/
lemma union_noBall {A B : Set E} (cA : IsClosed A) (hA : NoBall A) (hB : NoBall B) :
    NoBall (A ∪ B) := fun f r hr sub => by
  -- the ball contains a point outside the first set, and a smaller ball around it lies in the second
  obtain ⟨g, hg, gA⟩ := not_subset.mp (hA f r hr)
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter cA.isOpen_compl) g ⟨hg, gA⟩
  exact hB g s hs fun h hh => (sub (hb hh).1).resolve_left (hb hh).2

/-- Step 1, part (a). -/
theorem partA {p q : I} (hpq : p < q) : IsClosed (Mono p q) ∧ NoBall (Mono p q) :=
  ⟨(up_closed p q).union (down_closed p q),
    union_noBall (up_closed p q) (up_noBall hpq) (down_noBall hpq)⟩

/-- The pairs `p < q` of rational numbers in `[0,1]`. -/
def Pair : Type := {c : ℚ × ℚ // 0 ≤ (c.1:ℝ) ∧ (c.1:ℝ) < c.2 ∧ (c.2:ℝ) ≤ 1}

instance : Countable Pair := inferInstanceAs (Countable (Subtype _))

/-- The functions that are monotone between the two rational numbers. -/
def MonoPair (c : Pair) : Set E :=
  Mono ⟨c.1.1, c.2.1, c.2.2.1.le.trans c.2.2.2⟩ ⟨c.1.2, c.2.1.trans c.2.2.1.le, c.2.2.2⟩

lemma monoPair (c : Pair) : IsClosed (MonoPair c) ∧ NoBall (MonoPair c) := partA c.2.2.1

/-- Step 2. Each interval contains one with rational ends. -/
lemma rational {f : E} {J : Set I} (hJ : J.OrdConnected) {a b : I} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a < b) (h : MonotoneOn f J ∨ AntitoneOn f J) : ∃ c, f ∈ MonoPair c := by
  obtain ⟨p, h1, h2⟩ := exists_rat_btwn (show (a:ℝ) < b from hab)
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn h2
  refine ⟨⟨(p, q), a.2.1.trans h1.le, h3, h4.le.trans b.2.2⟩, ?_⟩
  have sub : Icc (⟨p, a.2.1.trans h1.le, h2.le.trans b.2.2⟩ : I)
      ⟨q, a.2.1.trans (h1.trans h3).le, h4.le.trans b.2.2⟩ ⊆ J := fun x hx =>
    hJ.out ha hb ⟨h1.le.trans (show (p:ℝ) ≤ x from hx.1), (show (x:ℝ) ≤ q from hx.2).trans h4.le⟩
  exact h.imp (fun h => h.mono sub) fun h => h.mono sub

/-- A closed set without a ball is nowhere dense. -/
lemma nowhereDense {A : Set E} (hA : IsClosed A) (hn : NoBall A) : NowhereDense A := by
  rintro ⟨V, hV, ⟨f, hf⟩, sub⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hV f hf
  exact hn f r hr (hb.trans (hA.closure_eq ▸ sub))

/-- Step 2, part (b). -/
theorem partB : MostPoints fun f : E => ∀ p q : I, p < q → f ∉ Mono p q := by
  have : Nonempty Pair := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨l, hl⟩ := exists_surjective_nat Pair
  refine Meagre.mono (B := ⋃ n, MonoPair (l n))
    ⟨_, fun n => nowhereDense (monoPair (l n)).1 (monoPair (l n)).2, rfl⟩ fun f hf => ?_
  simp only [mem_ofPred_eq, not_forall, not_not] at hf
  obtain ⟨p, q, hpq, h⟩ := hf
  obtain ⟨c, hc⟩ := rational ordConnected_Icc (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le)
    hpq h
  obtain ⟨n, rfl⟩ := hl c
  exact mem_iUnion.mpr ⟨n, hc⟩

/-- Step 3, part (c). -/
theorem partC (f : E) {r : ℝ} (hr : 0 < r) : ∃ g ∈ ball f r,
    (∀ J : Set I, J.OrdConnected → J.Nontrivial → ¬ (MonotoneOn g J ∨ AntitoneOn g J)) ∧
    ∀ x, ¬ DiffAt g x := by
  obtain ⟨A, cA, nA, hA⟩ := nowhere.1
  by_contra! H
  obtain ⟨i, V, hV, ⟨g, hg⟩, -, sub⟩ := baire_closed (F := Sum.elim MonoPair A) isOpen_ball
    ⟨f, mem_ball_self hr⟩ (by rintro (c | n); exacts [(monoPair c).1, cA n]) (fun g hg => by
      by_cases h : ∃ x, DiffAt g x
      · obtain ⟨n, hn⟩ := hA g h
        exact mem_iUnion.mpr ⟨Sum.inr n, hn⟩
      · have : ∃ J : Set I, J.OrdConnected ∧ J.Nontrivial ∧ (MonotoneOn g J ∨ AntitoneOn g J) := by
          by_contra! K
          obtain ⟨x, hx⟩ := H g hg K
          exact h ⟨x, hx⟩
        obtain ⟨J, hJ, nt, mono⟩ := this
        obtain ⟨a, ha, b, hb, hab⟩ := nt.exists_lt
        obtain ⟨c, hc⟩ := rational hJ ha hb hab mono
        exact mem_iUnion.mpr ⟨Sum.inl c, hc⟩)
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.mp hV g hg
  rcases i with c | n
  exacts [(monoPair c).2 g s hs (hb.trans sub), nA n g s hs (hb.trans sub)]

/-- `x.top.most.monotone.solution`, all three parts. In (c) an interval of positive length is a set of points
of `[0,1]` that has at least two elements and contains with two points all between them. -/
theorem monotone :
    (∀ p q : I, p < q → IsClosed (Mono p q) ∧ ∀ (f : E) (r : ℝ), 0 < r → ¬ ball f r ⊆ Mono p q) ∧
    (MostPoints fun f : E => ∀ p q : I, p < q → f ∉ Mono p q) ∧
    ∀ (f : E) (r : ℝ), 0 < r → ∃ g ∈ ball f r,
      (∀ J : Set I, J.OrdConnected → J.Nontrivial → ¬ (MonotoneOn g J ∨ AntitoneOn g J)) ∧
      ∀ x, ¬ DiffAt g x :=
  ⟨fun _ _ h => partA h, partB, fun f _ hr => partC f hr⟩

end Arche.Lessons.Next.N4Most.Monotone
