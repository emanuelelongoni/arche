import Mathlib

namespace Arche.Lessons.CompactSpaces.Metrisation
open Set Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X]

private lemma shrink (B : ℕ → Set X) (bo : ∀ i, IsOpen (B i))
    (small : ∀ O : Set X, IsOpen O → ∀ x ∈ O, ∃ i, x ∈ B i ∧ closure (B i) ⊆ O) :
    NormalSpace X := by
  classical
  constructor
  intro A C ha hc hd
  let U (s : Set X) (i : ℕ) := if closure (B i) ⊆ sᶜ then B i else ∅
  have avoid (s : Set X) (i : ℕ) : closure (U s i) ⊆ sᶜ := by
    unfold U
    split
    · assumption
    simp
  let V (s t : Set X) (n : ℕ) := U t n \ ⋃ i ∈ Finset.range (n+1), closure (U s i)
  have op (s t : Set X) : IsOpen (⋃ n, V s t n) := by
    apply isOpen_iUnion
    intro n
    have h : IsOpen (U t n) := by unfold U; split; exact bo n; exact isOpen_empty
    exact h.sdiff (isClosed_biUnion_finset (fun _ _ => isClosed_closure))
  have cov (s t : Set X) (ht : IsClosed t) (dis : Disjoint s t) : s ⊆ ⋃ n, V s t n := by
    intro x hx
    obtain ⟨i,hi,sub⟩ := small _ ht.isOpen_compl x (disjoint_left.mp dis hx)
    refine mem_iUnion.mpr ⟨i, by simpa [U,sub] using hi, fun he => ?_⟩
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp he
    exact avoid s j hj hx
  refine ⟨_,_,op A C,op C A,cov A C hc hd,cov C A ha hd.symm,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  rcases le_total i j with l|l
  · exact hj.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le l),subset_closure hi.1⟩)
  exact hi.2 (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le l),subset_closure hj.1⟩)

private lemma coordinates [NormalSpace X] (B : ℕ → Set X) (bo : ∀ i, IsOpen (B i))
    (small : ∀ O : Set X, IsOpen O → ∀ x ∈ O, ∃ i, x ∈ B i ∧ closure (B i) ⊆ O) :
    ∃ f : ℕ → C(X,ℝ), (∀ i x, f i x ∈ Icc (0 : ℝ) 1) ∧
      ∀ O : Set X, IsOpen O → ∀ x ∈ O, ∃ n, f n x = 1 ∧ ∀ y ∉ O, f n y = 0 := by
  have pair (i j : ℕ) : ∃ f : C(X,ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (closure (B i) ⊆ B j → EqOn f 0 (B j)ᶜ ∧ EqOn f 1 (closure (B i))) := by
    by_cases h : closure (B i) ⊆ B j
    · obtain ⟨f,z,o,b⟩ := exists_continuous_zero_one_of_isClosed (bo j).isClosed_compl
        isClosed_closure (disjoint_left.mpr fun _ hy hx => hy (h hx))
      exact ⟨f,b,fun _ => ⟨z,o⟩⟩
    exact ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩,fun k => (h k).elim⟩
  choose g b e using pair
  refine ⟨fun n => g n.unpair.1 n.unpair.2, fun _ => b _ _, fun O ho x hx => ?_⟩
  obtain ⟨j,hj,sj⟩ := small O ho x hx
  obtain ⟨i,hi,si⟩ := small _ (bo j) x hj
  refine ⟨Nat.pair i j, ?_⟩
  simp only [Nat.unpair_pair]
  exact ⟨(e i j si).2 (subset_closure hi), fun y hy => (e i j si).1
    (fun h => hy (sj (subset_closure h)))⟩

private lemma weighted [T2Space X] (f : ℕ → C(X,ℝ)) (b : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (sep : ∀ O : Set X, IsOpen O → ∀ x ∈ O, ∃ n, f n x = 1 ∧ ∀ y ∉ O, f n y = 0) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› := by
  let w (n : ℕ) := (1/2 : ℝ)^n / 2
  have wp (n : ℕ) : 0 < w n := by unfold w; positivity
  have sw : Summable w := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).div_const 2
  let u (x y : X) (n : ℕ) := w n * |f n x - f n y|
  have nn (x y : X) (n : ℕ) : 0 ≤ u x y n := mul_nonneg (wp n).le (abs_nonneg _)
  have bd (x y : X) (n : ℕ) : ‖u x y n‖ ≤ w n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nn x y n)]
    apply mul_le_of_le_one_right (wp n).le
    obtain ⟨a,c⟩ := b n x
    obtain ⟨d,e⟩ := b n y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sm (x y : X) := Summable.of_norm_bounded sw (bd x y)
  let d (x y : X) := ∑' n, u x y n
  have outside (O : Set X) (ho : IsOpen O) (x : X) (hx : x ∈ O) :
      ∃ n, ∀ y ∉ O, w n ≤ d x y := by
    obtain ⟨n,hx',hy⟩ := sep O ho x hx
    refine ⟨n, fun y h => ?_⟩
    have l := (sm x y).le_tsum n (fun j _ => nn x y j)
    exact (show w n = u x y n by simp [u,hx',hy y h]).le.trans l
  have eq (x y : X) (h : d x y = 0) : x = y := by
    by_contra ne
    obtain ⟨n,l⟩ := outside _ (isClosed_singleton (x := y)).isOpen_compl x ne
    exact (wp n).not_ge ((l y (by simp)).trans h.le)
  have self (x : X) : d x x = 0 := by simp [d,u]
  have symm (x y : X) : d x y = d y x := by simp only [d,u,abs_sub_comm (f _ x) (f _ y)]
  have tri (x y z : X) : d x z ≤ d x y + d y z := by
    unfold d
    rw [← (sm x y).tsum_add (sm y z)]
    apply (sm x z).tsum_le_tsum _ ((sm x y).add (sm y z))
    intro n
    unfold u
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (wp n).le
  have ct (x : X) : Continuous (d x) :=
    continuous_tsum (f := fun n y => u x y n)
      (fun n => continuous_const.mul (continuous_const.sub (f n).continuous).abs)
      sw (fun n y => bd x y n)
  have compat (O : Set X) : IsOpen O ↔ ∀ x ∈ O, ∃ ε > 0, ∀ y, d x y < ε → y ∈ O := by
    constructor
    · intro ho x hx
      obtain ⟨n,h⟩ := outside O ho x hx
      exact ⟨w n,wp n,fun y l => by_contra fun hy => l.not_ge (h y hy)⟩
    intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨ε,p,e⟩ := h x hx
    exact Filter.mem_of_superset ((isOpen_lt (ct x) continuous_const).mem_nhds
      (show d x x < ε by rw [self]; exact p)) (fun y hy => e y hy)
  exact ⟨MetricSpace.ofDistTopology d self symm tri compat eq,rfl⟩

/-- top.compact.metrisation.proof. A compatible metric from a countable basis and regularity. -/
theorem metric [T2Space X] [SecondCountableTopology X]
    (reg : ∀ V : Set X, IsOpen V → ∀ x ∈ V, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ V) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› := by
  obtain ⟨b,hb,_,base⟩ := exists_countable_basis X
  obtain ⟨B,h⟩ := (hb.insert ∅).exists_eq_range (insert_nonempty ..)
  have bo (i : ℕ) : IsOpen (B i) := by
    have mem : B i ∈ insert ∅ b := h.symm ▸ mem_range_self i
    rcases mem_insert_iff.mp mem with e|e
    · rw [e]; exact isOpen_empty
    exact base.isOpen e
  have small (O : Set X) (ho : IsOpen O) (x : X) (hx : x ∈ O) :
      ∃ i, x ∈ B i ∧ closure (B i) ⊆ O := by
    obtain ⟨U,hu,hx',sub⟩ := reg O ho x hx
    obtain ⟨V,hv,hv',s⟩ := base.exists_subset_of_mem_open hx' hu
    have mem : V ∈ range B := h ▸ (mem_insert_of_mem _ hv)
    obtain ⟨i,rfl⟩ := mem
    exact ⟨i,hv',(closure_mono s).trans sub⟩
  let : NormalSpace X := shrink B bo small
  obtain ⟨f,bound,sep⟩ := coordinates B bo small
  exact weighted f bound sep
end Arche.Lessons.CompactSpaces.Metrisation
