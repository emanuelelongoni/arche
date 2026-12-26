import Arche.Lessons.Next.N4Most.ClosedCover
import Arche.Lessons.SecondProofs.NowhereDifferentiable
import Arche.Lessons.ContinuousFunctions.Injective

/-! Most continuous functions on `[0,1]` are monotone on no interval, have different values at different
rational numbers and have no derivative at any point. None of them is injective on an interval. The space `E = C([0,1], ℝ)` and the derivative within `[0,1]` are those of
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

/-- The functions with equal values at `p` and `q`. -/
def Same (p q : I) : Set E := {f | f p = f q}

/-- Step 2. The set is closed, since an equation of values passes to the limit. -/
lemma same_closed (p q : I) : IsClosed (Same p q) := by
  refine IsSeqClosed.isClosed fun u f hu hf => ?_
  have lim (z : I) : Filter.Tendsto (fun k => u k z) Filter.atTop (nhds (f z)) :=
    ((continuous_eval_const z).tendsto f).comp hf
  exact tendsto_nhds_unique ((lim p).congr fun k => hu k) (lim q)

/-- Step 2. The function `f(x) + εx`. -/
noncomputable def tilt (f : E) (ε : ℝ) : E := ⟨fun x => f x + ε * x, by fun_prop⟩

lemma tilt_dist (f : E) {ε : ℝ} (hε : 0 < ε) : dist (tilt f ε) f ≤ ε := by
  refine (ContinuousMap.dist_le hε.le).mpr fun x => ?_
  change dist (f x + ε * x) (f x) ≤ ε
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hε.le x.2.1)]
  exact mul_le_of_le_one_right hε.le x.2.2

lemma tilt_out {p q : I} (hpq : p < q) {f : E} (hf : f ∈ Same p q) {ε : ℝ} (hε : 0 < ε) :
    tilt f ε ∉ Same p q := by
  intro h
  have h1 : f p + ε * p = f q + ε * q := h
  have h2 : f p = f q := hf
  have h3 : 0 < ε * ((q:ℝ) - p) := mul_pos hε (sub_pos.mpr (show (p:ℝ) < q from hpq))
  linarith

/-- Step 2, part (b). -/
theorem partB {p q : I} (hpq : p < q) : IsClosed (Same p q) ∧ NoBall (Same p q) := by
  refine ⟨same_closed p q, fun f r hr sub => ?_⟩
  exact tilt_out hpq (sub (mem_ball_self hr)) (half_pos hr)
    (sub (mem_ball.mpr ((tilt_dist f (half_pos hr)).trans_lt (half_lt_self hr))))

/-- The pairs `p < q` of rational numbers in `[0,1]`. -/
def Pair : Type := {c : ℚ × ℚ // 0 ≤ (c.1:ℝ) ∧ (c.1:ℝ) < c.2 ∧ (c.2:ℝ) ≤ 1}

instance : Countable Pair := inferInstanceAs (Countable (Subtype _))

/-- The first number of a pair, as a point of `[0,1]`. -/
def Pair.fst (c : Pair) : I := ⟨c.1.1, c.2.1, c.2.2.1.le.trans c.2.2.2⟩
/-- The second number of a pair, as a point of `[0,1]`. -/
def Pair.snd (c : Pair) : I := ⟨c.1.2, c.2.1.trans c.2.2.1.le, c.2.2.2⟩

lemma Pair.lt (c : Pair) : c.fst < c.snd := c.2.2.1

/-- Step 3. Each interval contains one with rational ends. -/
lemma rational {f : E} {J : Set I} (hJ : J.OrdConnected) {a b : I} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a < b) (h : MonotoneOn f J ∨ AntitoneOn f J) : ∃ c : Pair, f ∈ Mono c.fst c.snd := by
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

/-- The three wishes of (c). An interval of positive length is a set of points of `[0,1]` that has at least two
elements and contains with two points all between them. -/
def Wishes (f : E) : Prop :=
  (∀ J : Set I, J.OrdConnected → J.Nontrivial → ¬ (MonotoneOn f J ∨ AntitoneOn f J)) ∧
  (∀ x y : I, (x:ℝ) ∈ range ((↑) : ℚ → ℝ) → (y:ℝ) ∈ range ((↑) : ℚ → ℝ) → x ≠ y → f x ≠ f y) ∧
  ∀ x, ¬ DiffAt f x

/-- Step 3. Two different rational numbers of `[0,1]` with equal values are a pair as in (b). -/
lemma same_pair {f : E} {x y : I} (hx : (x:ℝ) ∈ range ((↑) : ℚ → ℝ))
    (hy : (y:ℝ) ∈ range ((↑) : ℚ → ℝ)) (hxy : x < y) (h : f x = f y) :
    ∃ c : Pair, f ∈ Same c.fst c.snd := by
  obtain ⟨x, x0, x1⟩ := x
  obtain ⟨y, y0, y1⟩ := y
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  exact ⟨⟨(s, t), x0, hxy, y1⟩, h⟩

/-- Step 3. All functions that fail one of the wishes lie in countably many closed sets without a ball. -/
lemma failures : ∃ F : ℕ → Set E, (∀ n, IsClosed (F n)) ∧ (∀ n, NoBall (F n)) ∧
    ∀ f, ¬ Wishes f → f ∈ ⋃ n, F n := by
  obtain ⟨A, cA, nA, hA⟩ := nowhere.1
  let B : Pair ⊕ Pair ⊕ ℕ → Set E :=
    Sum.elim (fun c => Mono c.fst c.snd) (Sum.elim (fun c => Same c.fst c.snd) A)
  obtain ⟨l, hl⟩ := exists_surjective_nat (Pair ⊕ Pair ⊕ ℕ)
  have hB : ∀ i, IsClosed (B i) ∧ NoBall (B i) := by
    rintro (c | c | n)
    exacts [partA c.lt, partB c.lt, ⟨cA n, nA n⟩]
  refine ⟨fun n => B (l n), fun n => (hB _).1, fun n => (hB _).2, fun f hf => ?_⟩
  suffices ∃ i, f ∈ B i by
    obtain ⟨i, hi⟩ := this
    obtain ⟨n, rfl⟩ := hl i
    exact mem_iUnion.mpr ⟨n, hi⟩
  by_contra! out
  refine hf ⟨fun J hJ nt mono => ?_, fun x y hx hy hxy h => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := nt.exists_lt
    obtain ⟨c, hc⟩ := rational hJ ha hb hab mono
    exact out (.inl c) hc
  · obtain ⟨c, hc⟩ := hxy.lt_or_gt.elim (fun l => same_pair hx hy l h)
      fun l => same_pair hy hx l h.symm
    exact out (.inr (.inl c)) hc
  · obtain ⟨n, hn⟩ := hA f ⟨x, hx⟩
    exact out (.inr (.inr n)) hn

/-- Step 3, part (c): most functions have the three properties, and each ball contains one that has them. -/
theorem partC : MostPoints Wishes ∧ ∀ (f : E) (r : ℝ), 0 < r → ∃ g ∈ ball f r, Wishes g := by
  obtain ⟨F, cF, nF, hF⟩ := failures
  refine ⟨Meagre.mono ⟨F, fun n => nowhereDense (cF n) (nF n), rfl⟩ hF, fun f r hr => ?_⟩
  by_contra! H
  -- otherwise the closed sets cover the ball, and one of them contains a ball
  obtain ⟨n, V, hV, ⟨g, hg⟩, -, sub⟩ :=
    baire_closed isOpen_ball ⟨f, mem_ball_self hr⟩ cF fun g hg => hF g (H g hg)
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.mp hV g hg
  exact nF n g s hs (hb.trans sub)

/-- Step 4. A function in `C` that is injective on an interval is monotone on an interval `[a,b]` inside it. -/
lemma mono_of_injOn {f : E} {J : Set I} (hJ : J.OrdConnected) {a b : I} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a < b) (inj : InjOn f J) : f ∈ Mono a b := by
  -- the function as a function on the line
  let F : ℝ → ℝ := IccExtend zero_le_one f
  have val (x : I) : F x = f x := IccExtend_val _ _ x
  have mem {x : ℝ} (hx : x ∈ Icc (a:ℝ) b) : x ∈ Icc (0:ℝ) 1 := ⟨a.2.1.trans hx.1, hx.2.trans b.2.2⟩
  have injF : InjOn F (Icc (a:ℝ) b) := fun x hx y hy e =>
    congrArg Subtype.val (inj (hJ.out ha hb (show (⟨x, mem hx⟩ : I) ∈ Icc a b from hx))
      (hJ.out ha hb (show (⟨y, mem hy⟩ : I) ∈ Icc a b from hy))
      ((val ⟨x, mem hx⟩).symm.trans (e.trans (val ⟨y, mem hy⟩))))
  have contF : ContinuousOn F (Icc (a:ℝ) b) := (f.continuous.Icc_extend' (h := zero_le_one)).continuousOn
  refine (ContinuousFunctions.Injective.orderInverse (show (a:ℝ) < b from hab) contF injF).1.imp
    (fun up x hx y hy hxy => ?_) fun down x hx y hy hxy => ?_
  · rw [← val, ← val]; exact up.monotoneOn hx hy hxy
  · rw [← val, ← val]; exact down.antitoneOn hx hy hxy

/-- Step 4, part (d): the answer is no. -/
theorem partD {f : E} (hf : Wishes f) (J : Set I) (hJ : J.OrdConnected) (nt : J.Nontrivial) :
    ¬ InjOn f J := fun inj => by
  obtain ⟨a, ha, b, hb, hab⟩ := nt.exists_lt
  exact hf.1 (Icc a b) ordConnected_Icc
    ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩ (mono_of_injOn hJ ha hb hab inj)

/-- `x.top.most.monotone.solution`, all four parts. (a) The functions that are monotone on `[p,q]` form a closed
set without a ball. (b) So do the functions with `f(p) = f(q)`. (c) Most functions have the three properties
in `Wishes`, and each ball contains such a function. (d) A function with the three properties is not injective
on any interval of positive length. -/
theorem monotone :
    (∀ p q : I, p < q → IsClosed (Mono p q) ∧ ∀ (f : E) (r : ℝ), 0 < r → ¬ ball f r ⊆ Mono p q) ∧
    (∀ p q : I, p < q → IsClosed {f : E | f p = f q} ∧
      ∀ (f : E) (r : ℝ), 0 < r → ¬ ball f r ⊆ {f : E | f p = f q}) ∧
    (MostPoints Wishes ∧ ∀ (f : E) (r : ℝ), 0 < r → ∃ g ∈ ball f r, Wishes g) ∧
    ∀ f : E, Wishes f → ∀ J : Set I, J.OrdConnected → J.Nontrivial → ¬ InjOn f J :=
  ⟨fun _ _ h => partA h, fun _ _ h => partB h, partC, fun _ hf => partD hf⟩

end Arche.Lessons.Next.N4Most.Monotone
