import Mathlib

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.ContinuousFunctions.Discontinuities

/-- ana.cont.monotone-jumps.proof. Inject the discontinuities into the rationals. -/
theorem jumps {f : ℝ → ℝ} (m : Monotone f) :
    {x | ¬ ContinuousAt f x}.Countable := by
  let L (x : ℝ) := f '' Iio x
  let R (x : ℝ) := f '' Ioi x
  have left (x) : f x ∈ upperBounds (L x) := by
    rintro _ ⟨y,hy,rfl⟩; exact m (le_of_lt hy)
  have right (x) : f x ∈ lowerBounds (R x) := by
    rintro _ ⟨y,hy,rfl⟩; exact m (le_of_lt hy)
  have gap (x) (hx : ¬ ContinuousAt f x) : sSup (L x) < sInf (R x) := by
    have nl : (L x).Nonempty := (nonempty_Iio).image f
    have nr : (R x).Nonempty := (nonempty_Ioi).image f
    have l := csSup_le nl (left x)
    have r := le_csInf nr (right x)
    by_contra! h
    apply hx
    apply Metric.continuousAt_iff'.mpr
    intro ε he
    obtain ⟨_,⟨y,hy,rfl⟩,ly⟩ := exists_lt_of_lt_csSup nl
      (show f x - ε < sSup (L x) by linarith)
    obtain ⟨_,⟨z,hz,rfl⟩,uz⟩ := exists_lt_of_csInf_lt nr
      (show sInf (R x) < f x + ε by linarith)
    filter_upwards [Ioo_mem_nhds (show y < x from hy) (show x < z from hz)] with t ht
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [m ht.1.le, m ht.2.le]
  let D := {x | ¬ ContinuousAt f x}
  choose q hq using fun x : D => exists_rat_btwn (gap x x.property)
  have strict : StrictMono q := by
    intro x z hxz
    obtain ⟨y,hy,hz⟩ := exists_between (show (x : ℝ) < z from hxz)
    have l := csInf_le (show BddBelow (R x) from ⟨_,right x⟩)
      (show f y ∈ R x from ⟨y,hy,rfl⟩)
    have r := le_csSup (show BddAbove (L z) from ⟨_,left z⟩)
      (show f y ∈ L z from ⟨y,hz,rfl⟩)
    exact_mod_cast ((hq x).2.trans_le (l.trans r)).trans (hq z).1
  exact countable_coe_iff.mp strict.injective.countable

open scoped Classical in
def popcorn (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

private lemma ratValue (q : ℚ) : popcorn q = 1 / (q.den : ℝ) := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q,rfl⟩
  rw [popcorn, dite_eq_left h, show h.choose = q from Rat.cast_injective h.choose_spec]

private lemma irrValue {x} (h : Irrational x) : popcorn x = 0 :=
  dite_eq_right (show ¬ ∃ q : ℚ, (q : ℝ) = x from h)

private lemma few (x : ℝ) (N : ℕ) :
    {y : ℝ | dist y x < 1 ∧ ∃ q : ℚ, (q : ℝ) = y ∧ q.den ≤ N}.Finite := by
  let A (d : ℕ) := Icc ⌊(x-1)*d⌋ ⌈(x+1)*d⌉
  let B (d : ℕ) := (fun k : ℤ => (k : ℝ) / d) '' A d
  have finite : (⋃ d ∈ Iic N, B d).Finite :=
    (finite_Iic N).biUnion fun d _ => (finite_Icc _ _).image _
  apply finite.subset
  rintro _ ⟨h,q,rfl,hq⟩
  refine mem_biUnion hq ⟨q.num, ?_, (Rat.cast_def q).symm⟩
  rw [Real.dist_eq, abs_lt, Rat.cast_def] at h
  have p : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  constructor
  · apply Int.cast_le (R := ℝ) |>.mp
    exact (Int.floor_le _).trans ((lt_div_iff₀ p).mp (by linarith [h.1])).le
  · apply Int.cast_le (R := ℝ) |>.mp
    exact ((div_lt_iff₀ p).mp (by linarith [h.2])).le.trans (Int.le_ceil _)

private lemma points (x : ℝ) : ContinuousAt popcorn x ↔ Irrational x := by
  constructor
  · intro h
    rintro ⟨q,rfl⟩
    have p : 0 < popcorn q := by
      rw [ratValue]; have := q.den_pos; positivity
    obtain ⟨d,hd,H⟩ := Metric.continuousAt_iff.mp h _ p
    obtain ⟨y,hy,l,u⟩ := exists_irrational_btwn (show (q : ℝ) < q+d by linarith)
    have e := H (x := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    simp [irrValue hy, Real.dist_eq, abs_of_pos p] at e
  · intro hx
    apply Metric.continuousAt_iff'.mpr
    intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    have away := (few x (n+1)).isClosed.isOpen_compl.mem_nhds
      (show x ∉ {y : ℝ | dist y x < 1 ∧ ∃ q : ℚ, (q : ℝ) = y ∧ q.den ≤ n+1} from
        fun ⟨_,q,e,_⟩ => hx.ne_rat q e.symm)
    filter_upwards [away, Metric.ball_mem_nhds x one_pos] with y hy hball
    rw [irrValue hx, Real.dist_eq, sub_zero]
    by_cases h : Irrational y
    · simpa [irrValue h] using he
    · unfold Irrational at h
      rw [not_not] at h
      obtain ⟨q,rfl⟩ := h
      have big : n+1 < q.den := lt_of_not_ge fun l => hy ⟨hball,q,rfl,l⟩
      have p : (n : ℝ)+1 < q.den := by exact_mod_cast big
      rw [ratValue, abs_of_pos (by have := q.den_pos; positivity)]
      exact (one_div_lt_one_div_of_lt (by positivity) p).trans hn

private structure Segment where
  a : ℝ
  b : ℝ
  lt : a < b

private def closed (I : Segment) := Icc I.a I.b
private def inside (I : Segment) := Ioo I.a I.b

private lemma shrink {f : ℝ → ℝ} (h : ∀ q : ℚ, ContinuousAt f q)
    (I : Segment) (r ε : ℝ) (he : 0 < ε) :
    ∃ J : Segment, closed J ⊆ inside I ∧ r ∉ closed J ∧
      ∀ y ∈ closed J, ∀ z ∈ closed J, dist (f y) (f z) ≤ ε := by
  obtain ⟨q,hq⟩ : ∃ q : ℚ, (q : ℝ) ∈ inside I ∧ (q : ℝ) ≠ r := by
    obtain ⟨q,l,u⟩ := exists_rat_btwn I.lt
    by_cases e : (q : ℝ) = r
    · obtain ⟨p,L,U⟩ := exists_rat_btwn l
      exact ⟨p,⟨L,U.trans u⟩, U.ne.trans_eq e⟩
    · exact ⟨q,⟨l,u⟩,e⟩
  have near := Metric.continuousAt_iff'.mp (h q) (ε/2) (by positivity)
  have avoid : {r}ᶜ ∈ 𝓝 (q : ℝ) := isClosed_singleton.isOpen_compl.mem_nhds hq.2
  have within : inside I ∈ 𝓝 (q : ℝ) := Ioo_mem_nhds hq.1.1 hq.1.2
  obtain ⟨d,hd,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem within (inter_mem avoid near))
  rw [Real.closedBall_eq_Icc] at H
  refine ⟨⟨q-d,q+d,by linarith⟩, fun _ hy => (H hy).1,
    fun hr => (H hr).2.1 rfl, ?_⟩
  intro y hy z hz
  have Y : dist (f y) (f q) < ε/2 := (H hy).2.2
  have Z : dist (f z) (f q) < ε/2 := (H hz).2.2
  linarith [dist_triangle_right (f y) (f z) (f q)]

private lemma irrationalPoint {f : ℝ → ℝ} (h : ∀ q : ℚ, ContinuousAt f q) :
    ∃ x, Irrational x ∧ ContinuousAt f x := by
  obtain ⟨r,onto⟩ := exists_surjective_nat ℚ
  choose next spec using fun (n : ℕ) (I : Segment) =>
    shrink h I (r n) (1 / ((n : ℝ)+1)) (by positivity)
  let A : ℕ → Segment := Nat.rec (motive := fun _ => Segment) ⟨0,1,one_pos⟩ next
  let J (n : ℕ) := A (n+1)
  have step (n : ℕ) : closed (J (n+1)) ⊆ inside (J n) := (spec (n+1) (J n)).1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closed (J n)) (fun n => (step n).trans Ioo_subset_Icc_self)
    (fun n => nonempty_Icc.mpr (J n).lt.le) isCompact_Icc (fun _ => isClosed_Icc)
  have mem := mem_iInter.mp hx
  refine ⟨x, ?_, Metric.continuousAt_iff'.mpr ?_⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨n,rfl⟩ := onto q
    exact (spec n (A n)).2.1 (mem n)
  · intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    have H := step n (mem (n+1))
    filter_upwards [Ioo_mem_nhds H.1 H.2] with y hy
    exact ((spec n (A n)).2.2 y (Ioo_subset_Icc_self hy) _ (mem n)).trans_lt hn

/-- ana.cont.continuous-at-irrationals.proof. Reduced denominators and nested intervals. -/
theorem continuitySets : (∀ x, ContinuousAt popcorn x ↔ Irrational x) ∧
    ¬ ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ ∃ q : ℚ, (q : ℝ) = x := by
  refine ⟨points, ?_⟩
  rintro ⟨f,h⟩
  obtain ⟨x,hx,c⟩ := irrationalPoint (f := f) fun q => (h q).mpr ⟨q,rfl⟩
  exact hx ((h x).mp c)

end Arche.Lessons.ContinuousFunctions.Discontinuities
