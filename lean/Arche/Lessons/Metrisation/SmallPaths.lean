import Arche.Lessons.CompactSpaces.Lebesgue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Paths in complete, locally connected metric spaces, by chains inside chains. -/

namespace Arche.Lessons.Metrisation.SmallPaths
open Set Metric Filter Topology

variable {X : Type*} [MetricSpace X]

/-- A connected open set inside `V` in which two points have a distance of at most `η`. -/
structure Small (η : ℝ) (V W : Set X) : Prop where
  isOpen : IsOpen W
  conn : IsConnected W
  sub : W ⊆ V
  near : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ η

/-- One link `p_{i-1}, p_i ∈ V_i` of a chain. -/
def Link (η : ℝ) (V : Set X) (p q : X) : Prop := ∃ W, Small η V W ∧ p ∈ W ∧ q ∈ W

/-- A chain from `x` to `y`, with at least one link. -/
def Chain (η : ℝ) (V : Set X) : X → X → Prop := Relation.TransGen (Link η V)

/-- Every point of an open set has a small connected open neighbourhood in it. -/
lemma small_nhd [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V) {η : ℝ} (hη : 0 < η)
    {z : X} (hz : z ∈ V) : ∃ W, Small η V W ∧ z ∈ W := by
  have hzB : z ∈ V ∩ ball z (η/2) := ⟨hz, mem_ball_self (half_pos hη)⟩
  have hs := connectedComponentIn_subset (V ∩ ball z (η/2)) z
  refine ⟨connectedComponentIn (V ∩ ball z (η/2)) z,
    ⟨(hV.inter isOpen_ball).connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hzB,
      hs.trans inter_subset_left, fun u hu v hv => ?_⟩, mem_connectedComponentIn hzB⟩
  have h1 := mem_ball.mp (hs hu).2
  have h2 := mem_ball'.mp (hs hv).2
  linarith [dist_triangle u z v]

/-- Step 1. The set of the points that a chain reaches is open and closed in `V`. -/
theorem chains [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V) (hc : IsConnected V)
    {η : ℝ} (hη : 0 < η) {x y : X} (hx : x ∈ V) (hy : y ∈ V) : Chain η V x y := by
  let Z := {z | z ∈ V ∧ Chain η V x z}
  let N := {z | z ∈ V ∧ ¬ Chain η V x z}
  have hZ : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
    obtain ⟨W, hW, hzW⟩ := small_nhd hV hη hz.1
    exact ⟨W, fun w hw => ⟨hW.sub hw, hz.2.tail ⟨W, hW, hzW, hw⟩⟩, hW.isOpen, hzW⟩
  have hN : IsOpen N := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
    obtain ⟨W, hW, hzW⟩ := small_nhd hV hη hz.1
    exact ⟨W, fun w hw => ⟨hW.sub hw, fun h => hz.2 (h.tail ⟨W, hW, hw, hzW⟩)⟩, hW.isOpen, hzW⟩
  have hxZ : x ∈ Z := by
    obtain ⟨W, hW, hxW⟩ := small_nhd hV hη hx
    exact ⟨hx, .single ⟨W, hW, hxW, hxW⟩⟩
  by_contra hn
  obtain ⟨z, -, h1, h2⟩ := hc.isPreconnected Z N hZ hN
    (fun z hz => (em (Chain η V x z)).imp (⟨hz, ·⟩) (⟨hz, ·⟩)) ⟨x, hx, hxZ⟩ ⟨y, hy, hy, hn⟩
  exact h2.2 h1.2

/-- `g` is the step function of a chain from `x` to `y` along a division of `[a,b)`: on one piece
it is constant with the value `p_{i-1}`, and pieces are put side by side. -/
inductive Stair (η : ℝ) (V : Set X) (g : ℝ → X) : ℝ → ℝ → X → X → Prop
  | one {a b x y W} : a < b → Small η V W → x ∈ W → y ∈ W → (∀ t ∈ Ico a b, g t = x) →
      Stair η V g a b x y
  | cat {a b c x y z} : Stair η V g a b x y → Stair η V g b c y z → Stair η V g a c x z

namespace Stair
variable {η : ℝ} {V : Set X} {g : ℝ → X} {a b : ℝ} {x y : X}

lemma lt (h : Stair η V g a b x y) : a < b := by
  induction h with
  | one h => exact h
  | cat _ _ h1 h2 => exact h1.trans h2

lemma start (h : Stair η V g a b x y) : g a = x := by
  induction h with
  | one h _ _ _ hg => exact hg _ ⟨le_rfl, h⟩
  | cat _ _ h1 _ => exact h1

lemma congr (h : Stair η V g a b x y) {g' : ℝ → X} (e : ∀ t ∈ Ico a b, g' t = g t) :
    Stair η V g' a b x y := by
  induction h with
  | one h hW hx hy hg => exact .one h hW hx hy fun t ht => (e t ht).trans (hg t ht)
  | cat h1 h2 i1 i2 =>
    exact .cat (i1 fun t ht => e t ⟨ht.1, ht.2.trans h2.lt⟩)
      (i2 fun t ht => e t ⟨h1.lt.le.trans ht.1, ht.2⟩)

lemma mono (h : Stair η V g a b x y) {V' : Set X} (hs : V ⊆ V') : Stair η V' g a b x y := by
  induction h with
  | one h hW hx hy hg => exact .one h ⟨hW.1, hW.2, hW.3.trans hs, hW.4⟩ hx hy hg
  | cat _ _ i1 i2 => exact .cat i1 i2

lemma mem (h : Stair η V g a b x y) : ∀ t ∈ Ico a b, g t ∈ V := by
  induction h with
  | one h hW hx hy hg => exact fun t ht => hg t ht ▸ hW.sub hx
  | @cat a b c _ _ _ _ _ i1 i2 =>
    intro t ht
    rcases lt_or_ge t b with h | h
    · exact i1 t ⟨ht.1, h⟩
    · exact i2 t ⟨h, ht.2⟩

/-- Near the right end the step function is near the last point. -/
lemma near_end (h : Stair η V g a b x y) :
    ∃ δ > 0, ∀ s ∈ Ico a b, b - δ < s → dist (g s) y ≤ η := by
  induction h with
  | one h hW hx hy hg => exact ⟨1, one_pos, fun s hs _ => hg s hs ▸ hW.near _ hx _ hy⟩
  | @cat a b c _ _ _ _ h2 _ i2 =>
    obtain ⟨δ, hδ, h⟩ := i2
    refine ⟨min δ (c - b), lt_min hδ (sub_pos.mpr h2.lt), fun s hs hs' => ?_⟩
    have := min_le_left δ (c - b)
    have := min_le_right δ (c - b)
    exact h s ⟨by linarith, hs.2⟩ (by linarith)

/-- Near a point `t` the step function has only values near `g t`. -/
lemma near_point (h : Stair η V g a b x y) :
    ∀ t ∈ Ico a b, ∃ δ > 0, ∀ s ∈ Ico a b, |s - t| < δ → dist (g s) (g t) ≤ η := by
  induction h with
  | one h hW hx hy hg =>
    exact fun t ht => ⟨1, one_pos, fun s hs _ => by
      rw [hg s hs, hg t ht]; exact hW.near _ hx _ hx⟩
  | @cat a b c _ _ _ h1 h2 i1 i2 =>
    intro t ht
    rcases lt_or_ge t b with htb | htb
    · obtain ⟨δ, hδ, h⟩ := i1 t ⟨ht.1, htb⟩
      refine ⟨min δ (b - t), lt_min hδ (sub_pos.mpr htb), fun s hs hs' => ?_⟩
      obtain ⟨u1, u2⟩ := lt_min_iff.mp hs'
      exact h s ⟨hs.1, by linarith [le_abs_self (s - t)]⟩ u1
    obtain ⟨δ, hδ, h⟩ := i2 t ⟨htb, ht.2⟩
    rcases htb.eq_or_lt with rfl | htb
    · obtain ⟨δ', hδ', h'⟩ := h1.near_end
      refine ⟨min δ δ', lt_min hδ hδ', fun s hs hs' => ?_⟩
      obtain ⟨u1, u2⟩ := lt_min_iff.mp hs'
      rcases lt_or_ge s b with hsb | hsb
      · rw [h2.start]
        exact h' s ⟨hs.1, hsb⟩ (by linarith [neg_abs_le (s - b)])
      · exact h s ⟨hsb, hs.2⟩ u1
    · refine ⟨min δ (t - b), lt_min hδ (sub_pos.mpr htb), fun s hs hs' => ?_⟩
      obtain ⟨u1, u2⟩ := lt_min_iff.mp hs'
      exact h s ⟨by linarith [neg_abs_le (s - t)], hs.2⟩ u1

end Stair

/-- Put two step functions side by side. -/
lemma glue {η : ℝ} {V : Set X} {g h : ℝ → X} {a b c : ℝ} {x y z : X}
    (hg : Stair η V g a b x y) (hh : Stair η V h b c y z) :
    Stair η V (fun t => if t < b then g t else h t) a c x z :=
  .cat (hg.congr fun _ ht => ite_eq_left ht.2) (hh.congr fun _ ht => ite_eq_right (not_lt.mpr ht.1))

/-- A chain has a step function on every interval. -/
lemma stair_of_chain {η : ℝ} {V : Set X} {x y : X} (h : Chain η V x y) :
    ∀ a b : ℝ, a < b → ∃ g, Stair η V g a b x y := by
  induction h with
  | single h =>
    obtain ⟨W, hW, hx, hy⟩ := h
    exact fun a b hab => ⟨fun _ => x, .one hab hW hx hy fun _ _ => rfl⟩
  | tail _ h ih =>
    obtain ⟨W, hW, hy, hz⟩ := h
    intro a b hab
    obtain ⟨m, h1, h2⟩ := exists_between hab
    obtain ⟨g, hg⟩ := ih a m h1
    exact ⟨_, glue hg (.one (g := fun _ => _) h2 hW hy hz fun _ _ => rfl)⟩

/-- The next step function: a chain in each `V_i` from `p_{i-1}` to `p_i`. -/
lemma refine_stair [LocallyConnectedSpace X] {η η' : ℝ} (hη' : 0 < η') {V : Set X} {g : ℝ → X}
    {a b : ℝ} {x y : X} (h : Stair η V g a b x y) :
    ∃ g', Stair η' V g' a b x y ∧ ∀ t ∈ Ico a b, dist (g t) (g' t) ≤ η := by
  induction h with
  | one h hW hx hy hg =>
    obtain ⟨g', hg'⟩ := stair_of_chain (chains hW.isOpen hW.conn hη' hx hy) _ _ h
    exact ⟨g', hg'.mono hW.sub, fun t ht => hg t ht ▸ hW.near _ hx _ (hg'.mem t ht)⟩
  | @cat a b c _ _ _ _ _ i1 i2 =>
    obtain ⟨g₁, s₁, d₁⟩ := i1
    obtain ⟨g₂, s₂, d₂⟩ := i2
    refine ⟨_, glue s₁ s₂, fun t ht => ?_⟩
    split_ifs with h
    · exact d₁ t ⟨ht.1, h⟩
    · exact d₂ t ⟨not_lt.mp h, ht.2⟩

/-- Step 2. The step functions; `1/2/2^n` is the number `2⁻ⁿ` of the text, with `n` counted
from 0. -/
theorem steps [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V) (hc : IsConnected V)
    {x y : X} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ g : ℕ → unitInterval → X, (∀ n t, g n t ∈ V) ∧ (∀ n, g n 0 = x ∧ g n 1 = y) ∧
      (∀ n t, dist (g n t) (g (n+1) t) ≤ 1/2/2^n) ∧
      ∀ n t, ∀ᶠ s in 𝓝 t, dist (g n s) (g n t) ≤ 1/2/2^n := by
  have pos (n : ℕ) : (0:ℝ) < 1/2/2^n := by positivity
  let T (n : ℕ) := {g : ℝ → X // Stair (1/2/2^n) V g 0 1 x y}
  have first : Nonempty (T 0) := by
    obtain ⟨g, hg⟩ := stair_of_chain (chains hV hc (pos 0) hx hy) 0 1 one_pos
    exact ⟨g, hg⟩
  have next (n : ℕ) (g : T n) : ∃ g' : T (n+1), ∀ t ∈ Ico (0:ℝ) 1,
      dist (g.1 t) (g'.1 t) ≤ 1/2/2^n := by
    obtain ⟨g', h1, h2⟩ := refine_stair (pos (n+1)) g.2
    exact ⟨⟨g', h1⟩, h2⟩
  choose nx hnx using next
  let G : ∀ n, T n := fun n => Nat.rec first.some nx n
  have hG (n : ℕ) : ∀ t ∈ Ico (0:ℝ) 1, dist ((G n).1 t) ((G (n+1)).1 t) ≤ 1/2/2^n := hnx n (G n)
  let g (n : ℕ) (t : unitInterval) : X := if (t:ℝ) < 1 then (G n).1 t else y
  have lt {t : unitInterval} (h : (t:ℝ) < 1) (n : ℕ) : g n t = (G n).1 t := ite_eq_left h
  have ge {t : unitInterval} (h : ¬ (t:ℝ) < 1) (n : ℕ) : g n t = y := ite_eq_right h
  refine ⟨g, fun n t => ?_, fun n => ⟨?_, ge (by simp) n⟩, fun n t => ?_, fun n t => ?_⟩
  · by_cases h : (t:ℝ) < 1
    · rw [lt h]; exact (G n).2.mem _ ⟨t.2.1, h⟩
    · rwa [ge h]
  · rw [lt (by simp)]; exact (G n).2.start
  · by_cases h : (t:ℝ) < 1
    · rw [lt h n, lt h (n+1)]; exact hG n _ ⟨t.2.1, h⟩
    · rw [ge h n, ge h (n+1), dist_self]; exact (pos n).le
  · by_cases h : (t:ℝ) < 1
    · obtain ⟨δ, hδ, H⟩ := (G n).2.near_point t ⟨t.2.1, h⟩
      filter_upwards [ball_mem_nhds t (lt_min hδ (sub_pos.mpr h))] with s hs
      obtain ⟨u1, u2⟩ := lt_min_iff.mp (mem_ball.mp hs)
      rw [Subtype.dist_eq, Real.dist_eq] at u1 u2
      have hs1 : (s:ℝ) < 1 := by linarith [le_abs_self ((s:ℝ) - t)]
      rw [lt h, lt hs1]
      exact H s ⟨s.2.1, hs1⟩ u1
    · obtain ⟨δ, hδ, H⟩ := (G n).2.near_end
      filter_upwards [ball_mem_nhds t hδ] with s hs
      rw [ge h]
      by_cases hs1 : (s:ℝ) < 1
      · rw [lt hs1]
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
        exact H s ⟨s.2.1, hs1⟩ (by linarith [neg_abs_le ((s:ℝ) - t), not_lt.mp h])
      · rw [ge hs1, dist_self]; exact (pos n).le

/-- Step 3, part (a). The limit of the step functions is a path. -/
theorem path [CompleteSpace X] [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V)
    (hc : IsConnected V) {x y : X} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ f : unitInterval → X, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ range f ⊆ closure V := by
  obtain ⟨g, gV, ends, step, loc⟩ := steps hV hc hx hy
  have lim (t) : ∃ z, Tendsto (fun n => g n t) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (C := 1) fun n => step n t)
  choose f hf using lim
  have err (n t) : dist (g n t) (f t) ≤ 1/2^n :=
    dist_le_of_le_geometric_two_of_tendsto (C := 1) (fun n => step n t) (hf t) n
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/3 by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    rw [one_div_pow] at hn
    filter_upwards [loc n t] with s hs
    have e : (1:ℝ)/2/2^n = 1/2^n/2 := by ring
    have h1 := err n s
    rw [dist_comm] at h1
    have p : (0:ℝ) < 1/2^n := by positivity
    linarith [dist_triangle4 (f s) (g n s) (g n t) (f t), err n t]
  · exact tendsto_nhds_unique (hf 0) (by simp only [(ends _).1]; exact tendsto_const_nhds)
  · exact tendsto_nhds_unique (hf 1) (by simp only [(ends _).2]; exact tendsto_const_nhds)
  · rintro _ ⟨t, rfl⟩
    exact mem_closure_of_tendsto (hf t) (.of_forall fun n => gV n t)

/-- Step 4, part (b). -/
theorem short [CompactSpace X] [LocallyConnectedSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∃ f : unitInterval → X, Continuous f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ s t, dist (f s) (f t) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := CompactSpaces.Lebesgue.radius
    (fun W : {W : Set X // Small ε univ W} => W.1) (fun W => W.2.isOpen) (fun z => by
      obtain ⟨W, hW, hz⟩ := small_nhd isOpen_univ hε (mem_univ z)
      exact ⟨⟨W, hW⟩, hz⟩)
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  obtain ⟨⟨V, hV⟩, hB⟩ := h x
  obtain ⟨f, cf, f0, f1, hr⟩ := path hV.isOpen hV.conn (hB (mem_ball_self hδ))
    (hB (mem_ball'.mpr hxy))
  refine ⟨f, cf, f0, f1, fun s t => ?_⟩
  have key : (f s, f t) ∈ {p : X × X | dist p.1 p.2 ≤ ε} := by
    have hm : (f s, f t) ∈ closure (V ×ˢ V) := by
      rw [closure_prod_eq]; exact ⟨hr ⟨s, rfl⟩, hr ⟨t, rfl⟩⟩
    refine closure_minimal ?_ (isClosed_le continuous_dist continuous_const) hm
    exact fun p hp => hV.near _ hp.1 _ hp.2
  exact key

/-- top.metrisation.small-paths.proof. Parts (a) and (b). -/
theorem smallPaths (X : Type*) [MetricSpace X] [CompleteSpace X] [LocallyConnectedSpace X] :
    (∀ V : Set X, IsOpen V → IsConnected V → ∀ x ∈ V, ∀ y ∈ V,
      ∃ f : unitInterval → X, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ range f ⊆ closure V) ∧
    (CompactSpace X → ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∃ f : unitInterval → X, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ ∀ s t, dist (f s) (f t) ≤ ε) :=
  ⟨fun _ hV hc _ hx _ hy => path hV hc hx hy, fun _ _ hε => short hε⟩

end Arche.Lessons.Metrisation.SmallPaths
