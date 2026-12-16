import Arche.Lessons.Dyadic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.Monoid
import Arche.Lessons.Infinity
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.DenselyOrdered

/-! M073. Keep the same finite list throughout a neighbourhood.
Use closed supports for both local finiteness and subordination. -/
namespace Arche.Weights
open Set Topology Filter
noncomputable section

variable {X I J : Type*} [TopologicalSpace X] {f : I → X → ℝ} {U : I → Set X}

def region (f : I → X → ℝ) (i : I) := closure {x | f i x ≠ 0}

def total (f : I → X → ℝ) (x : X) := ∑ᶠ i, f i x

def share (f : I → X → ℝ) (i : I) (x : X) := f i x / total f x

theorem finiteList (hf : LocallyFinite (region f)) (x : X) :
    ∃ V ∈ 𝓝 x, ∃ s : Finset I, ∀ y ∈ V,
      (∀ i, y ∈ region f i → i ∈ s) ∧ total f y = ∑ i ∈ s, f i y := by
  obtain ⟨V, hx, meet⟩ := hf x
  refine ⟨V, hx, meet.toFinset, fun y hy => ?_⟩
  have keep : ∀ i, y ∈ region f i → i ∈ meet.toFinset :=
    fun i hi => meet.mem_toFinset.mpr ⟨y, hi, hy⟩
  exact ⟨keep, finsum_eq_sum_of_support_subset _ fun i hi => keep i (subset_closure hi)⟩

theorem sumRule (hf : LocallyFinite (region f)) (hc : ∀ i, Continuous (f i)) :
    (∀ x, {i | x ∈ region f i}.Finite) ∧ Continuous (total f) := by
  constructor
  · intro x
    obtain ⟨V, hx, s, keep⟩ := finiteList hf x
    exact s.finite_toSet.subset fun i hi => (keep x (mem_of_mem_nhds hx)).1 i hi
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨V, hx, s, keep⟩ := finiteList hf x
    have cont := continuous_finsetSum (f := f) s (fun i _ => hc i)
    apply cont.continuousAt.congr
    filter_upwards [hx] with y hy
    exact (keep y hy).2.symm

theorem positive (hf : LocallyFinite (region f)) (nn : ∀ i x, 0 ≤ f i x)
    (lit : ∀ x, ∃ i, 0 < f i x) (x : X) : 0 < total f x := by
  obtain ⟨V, hx, s, keep⟩ := finiteList hf x
  obtain ⟨included, eq⟩ := keep x (mem_of_mem_nhds hx)
  obtain ⟨i, hi⟩ := lit x
  rw [eq]
  exact hi.trans_le (Finset.single_le_sum (f := fun j => f j x)
    (fun j _ => nn j x) (included i (subset_closure hi.ne')))

theorem sameRegion (pos : ∀ x, 0 < total f x) : region (share f) = region f := by
  funext i
  have same : {x | share f i x ≠ 0} = {x | f i x ≠ 0} := by
    ext x
    simp [share, (pos x).ne']
  exact congrArg closure same

theorem allShares (hf : LocallyFinite (region f)) (pos : ∀ x, 0 < total f x)
    (x : X) : total (share f) x = 1 := by
  obtain ⟨V, hx, s, keep⟩ := finiteList hf x
  obtain ⟨included, eq⟩ := keep x (mem_of_mem_nhds hx)
  have sub : Function.support (fun i => share f i x) ⊆ s := by
    intro i hi
    apply included i
    rw [← sameRegion pos]
    exact subset_closure hi
  change (∑ᶠ i, share f i x) = 1
  rw [finsum_eq_sum_of_support_subset _ sub]
  simp only [share, ← Finset.sum_div, ← eq, div_self (pos x).ne']

def Partition (U : I → Set X) (p : I → X → ℝ) : Prop :=
  (∀ i, Continuous (p i)) ∧ (∀ i x, 0 ≤ p i x) ∧ LocallyFinite (region p) ∧
  (∀ i, region p i ⊆ U i) ∧ ∀ x, total p x = 1

theorem normalise (hf : LocallyFinite (region f)) (hc : ∀ i, Continuous (f i))
    (nn : ∀ i x, 0 ≤ f i x) (lit : ∀ x, ∃ i, 0 < f i x)
    (sub : ∀ i, region f i ⊆ U i) :
    (∀ x, 0 < total f x) ∧ region (share f) = region f ∧ Partition U (share f) := by
  have pos := positive hf nn lit
  have cont := (sumRule hf hc).2
  have same := sameRegion pos
  exact ⟨pos, same, fun i => (hc i).div cont (fun x => (pos x).ne'),
    fun i x => div_nonneg (nn i x) (pos x).le, same.symm ▸ hf,
    by rw [same]; exact sub, allShares hf pos⟩

section Lamps
open Arche.Infinity Arche.Infinity.WithPole

def lamp (i : ℕ) (x : WithPole ℕ) : ℝ := by
  classical
  exact if x = old i then 1 else 0

theorem pieces (i : ℕ) : IsOpen ({old i} : Set (WithPole ℕ)) ∧
    IsClosed ({old i} : Set (WithPole ℕ)) := by
  refine ⟨(discreteOpens _).mpr (by simp), isOpen_compl_iff.mp ?_⟩
  apply (discreteOpens _).mpr
  intro _
  rw [preimage_compl, compl_compl, show old ⁻¹' ({old i} : Set (WithPole ℕ)) = {i} by ext; simp]
  exact finite_singleton i

theorem oneLamp (i : ℕ) : Continuous (lamp i) ∧ region lamp i = {old i} := by
  obtain ⟨op, cl⟩ := pieces i
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ ({old i} : Set (WithPole ℕ))
    · apply (continuousAt_const (y := (1 : ℝ))).congr
      filter_upwards [op.mem_nhds h] with y hy
      exact (ite_eq_left (show y = old i from hy)).symm
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [cl.isOpen_compl.mem_nhds h] with y hy
      exact (ite_eq_right (show y ≠ old i from hy)).symm
  · have eq : {x | lamp i x ≠ 0} = {old i} := by ext; simp [lamp]
    rw [region, eq, cl.closure_eq]

theorem atNumber (m : ℕ) :
    {i | old m ∈ region lamp i} = {m} ∧ total lamp (old m) = 1 ∧
    ∃ V ∈ 𝓝 (old m), {i | (region lamp i ∩ V).Nonempty} = {m} := by
  have eq : {i | old m ∈ region lamp i} = {m} := by
    ext i
    simp [(oneLamp i).2, eq_comm]
  refine ⟨eq, ?_, {old m}, (pieces m).1.mem_nhds rfl, ?_⟩
  · rw [total, finsum_eq_single _ m]
    · simp [lamp]
    · intro i hi
      simp [lamp, Ne.symm hi]
  · simpa using eq

theorem atPole : {i | pole ∈ region lamp i} = ∅ ∧ total lamp pole = 0 := by
  constructor
  · ext i
    simp [(oneLamp i).2]
  · simp [total, lamp]

theorem jump : ¬Continuous (total lamp) := by
  intro h
  have low : total lamp ⁻¹' Iio (1 / 2) = {pole} := by
    ext x
    cases x with
    | old n => norm_num [(atNumber n).2.1]
    | pole => norm_num [atPole.2]
  have op := h.isOpen_preimage _ (isOpen_Iio (a := (1 / 2 : ℝ)))
  rw [low] at op
  have omitted := (discreteOpens _).mp op rfl
  rw [show old ⁻¹' ({pole} : Set (WithPole ℕ)) = ∅ by ext; simp, compl_empty] at omitted
  exact infinite_univ omitted

theorem crowd (V : Set (WithPole ℕ)) (h : V ∈ 𝓝 pole) :
    {i | (region lamp i ∩ V).Nonempty}.Infinite := by
  obtain ⟨W, sub, op, hw⟩ := mem_nhds_iff.mp h
  have many := ((discreteOpens _).mp op hw).infinite_compl
  rw [compl_compl] at many
  exact many.mono fun i hi => ⟨old i, by rw [(oneLamp i).2]; exact rfl, sub hi⟩

theorem failure :
    (∀ i, Continuous (lamp i)) ∧ (∀ i, region lamp i = {old i}) ∧
    (∀ x, {i | x ∈ region lamp i}.Finite) ∧
    (∀ n, total lamp (old n) = 1) ∧ total lamp pole = 0 ∧
    ¬Continuous (total lamp) ∧ ¬LocallyFinite (region lamp) := by
  refine ⟨fun i => (oneLamp i).1, fun i => (oneLamp i).2, ?_,
    fun i => (atNumber i).2.1, atPole.2, jump, ?_⟩
  · rintro (m | _)
    · rw [(atNumber m).1]
      exact finite_singleton m
    · rw [atPole.1]
      exact finite_empty
  · intro h
    obtain ⟨V, hv, few⟩ := h pole
    exact crowd V hv few

end Lamps

theorem protectEdge (N : ∀ F : Set X, IsClosed F → Arche.Separation.Protect F)
    {K V : Set X} (cl : IsClosed K) (op : IsOpen V) (sub : K ⊆ V) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ K, g x = 1) ∧ closure {x | g x ≠ 0} ⊆ V := by
  obtain ⟨W, hw, kw, _, room⟩ := Arche.Separation.recover (N K cl) V op sub
  have d : Disjoint Wᶜ K := disjoint_left.mpr fun _ h k => h (kw k)
  obtain ⟨g, cont, bounds, off, onK⟩ := Arche.Dial.separate N hw.isClosed_compl cl d
  have inside : {x | g x ≠ 0} ⊆ W :=
    fun x hx => Classical.byContradiction fun h => hx (off x h)
  exact ⟨g, cont, bounds, onK, (closure_mono inside).trans room⟩

omit [TopologicalSpace X] in
theorem labels {V : J → Set X} (h : ∀ j, ∃ i, V j ⊆ U i) :
    ∃ c : J → I, ∀ j, V j ⊆ U (c j) := by
  choose c hc using h
  exact ⟨c, hc⟩

theorem fromCores (N : ∀ F : Set X, IsClosed F → Arche.Separation.Protect F)
    {V K : J → Set X} (c : J → I) (op : ∀ j, IsOpen (V j)) (lf : LocallyFinite V)
    (refines : ∀ j, V j ⊆ U (c j)) (closed : ∀ j, IsClosed (K j))
    (inside : ∀ j, K j ⊆ V j) (cover : ∀ x, ∃ j, x ∈ K j) :
    ∃ p : J → X → ℝ, Partition V p ∧ (∀ j, region p j ⊆ U (c j)) := by
  choose f hc values onK withinV using fun j => protectEdge N (closed j) (op j) (inside j)
  have finite : LocallyFinite (region f) := lf.subset withinV
  have lit (x : X) : ∃ j, 0 < f j x := by
    obtain ⟨j, hj⟩ := cover x
    exact ⟨j, (onK j x hj).symm ▸ zero_lt_one⟩
  obtain ⟨_, same, good⟩ := normalise finite hc (fun j x => (values j x).1) lit withinV
  exact ⟨share f, good, fun j => by rw [same]; exact (withinV j).trans (refines j)⟩

section Track

def zone : Bool → Set ℝ
  | false => Iio 2
  | true => Ioi (-2)

def score : Bool → ℝ → ℝ
  | false => fun x => max (1 - x) 0
  | true => fun x => max (1 + x) 0

def blend (x : ℝ) := 8 * share score false x + 20 * share score true x

theorem onTrack (x : ℝ) : x ∈ zone false ∨ x ∈ zone true := by
  rcases le_or_gt x 0 with h | h
  · exact Or.inl (mem_Iio.mpr (by linarith))
  · exact Or.inr (mem_Ioi.mpr (by linarith))

theorem margins : ∀ i, region score i ⊆ zone i := by
  intro i
  cases i
  · have sub : {x | score false x ≠ 0} ⊆ Iic (1:ℝ) := by
      exact fun _ h => le_of_not_gt (fun e => h (max_eq_right (sub_nonpos.mpr e.le)))
    exact (closure_minimal sub isClosed_Iic).trans (Iic_subset_Iio.mpr (by norm_num))
  · have sub : {x | score true x ≠ 0} ⊆ Ici (-1:ℝ) := by
      exact fun x h => le_of_not_gt (fun (e : x < -1) => h (max_eq_right (by linarith)))
    exact (closure_minimal sub isClosed_Ici).trans (Ici_subset_Ioi.mpr (by norm_num))

theorem scoreCont : ∀ i, Continuous (score i)
  | false => (continuous_const.sub continuous_id).max continuous_const
  | true => (continuous_const.add continuous_id).max continuous_const

theorem shortEdge :
    Continuous (score false) ∧ IsOpen (Iio (1:ℝ)) ∧
    {x | score false x ≠ 0} = Iio 1 ∧ score false 1 = 0 ∧
    region score false = Iic 1 ∧ 1 ∈ region score false ∧
    ¬region score false ⊆ Iio 1 := by
  have nz : {x | score false x ≠ 0} = Iio 1 := by
    ext x
    change max (1 - x) 0 ≠ 0 ↔ x < 1
    rw [ne_eq, max_eq_right_iff, sub_nonpos, not_le]
  have support : region score false = Iic 1 := by rw [region, nz, closure_Iio]
  have hit : 1 ∈ region score false := by rw [support]; exact self_mem_Iic
  exact ⟨scoreCont false, isOpen_Iio, nz, by simp [score], support, hit,
    fun sub => (lt_irrefl (1:ℝ)) (sub hit)⟩

theorem scoreNN : ∀ i x, 0 ≤ score i x
  | false, _ => le_max_right _ _
  | true, _ => le_max_right _ _

theorem scoreLit (x : ℝ) : ∃ i, 0 < score i x := by
  rcases le_or_gt x 0 with h | h
  · exact ⟨false, lt_max_of_lt_left (by linarith)⟩
  · exact ⟨true, lt_max_of_lt_left (by linarith)⟩

theorem pairTotal (g : Bool → ℝ → ℝ) (x : ℝ) :
    total g x = g false x + g true x := by
  rw [total, finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]

theorem commonFactor (i : Bool) (x : ℝ) :
    share score i x = score i x * (score false x + score true x)⁻¹ := by
  rw [share, pairTotal, div_eq_mul_inv]

theorem leftOnly (one : ∀ x, total (share score) x = 1) (x : ℝ) (hx : x ≤ -1) :
    blend x = 8 := by
  have off : share score true x = 0 := by
    simp only [share, score, max_eq_right (by linarith : 1 + x ≤ 0), zero_div]
  have on := one x
  rw [pairTotal, off, add_zero] at on
  norm_num [blend, off, on]

theorem rightOnly (one : ∀ x, total (share score) x = 1) (x : ℝ) (hx : x ≥ 1) :
    blend x = 20 := by
  have off : share score false x = 0 := by
    simp only [share, score, max_eq_right (by linarith : 1 - x ≤ 0), zero_div]
  have on := one x
  rw [pairTotal, off, zero_add] at on
  norm_num [blend, off, on]

theorem equalHalves :
    score false 0 = 1 ∧ score true 0 = 1 ∧ share score false 0 = 1 / 2 ∧
    share score true 0 = 1 / 2 ∧ blend 0 = 14 := by
  norm_num [blend, share, pairTotal, score]

theorem disagree : ¬∃ g : ℝ → ℝ, (∀ x < 2, g x = 8) ∧ ∀ x > -2, g x = 20 := by
  rintro ⟨g, a, b⟩
  exact (by norm_num : (8:ℝ) ≠ 20) ((a 0 (by norm_num)).symm.trans (b 0 (by norm_num)))

theorem track :
    (∀ x, x ∈ zone false ∨ x ∈ zone true) ∧ (∀ i, IsOpen (zone i)) ∧
    (∀ i, Continuous (score i)) ∧ (∀ i x, 0 ≤ score i x) ∧
    (∀ i, region score i ⊆ zone i) ∧ (∀ x, 0 < total score x) ∧
    region (share score) = region score ∧ Partition zone (share score) ∧
    (∀ i x, x ∉ zone i → share score i x = 0) ∧
    Continuous blend ∧ (∀ x ≤ -1, blend x = 8) ∧
    (∀ x ≥ 1, blend x = 20) ∧ blend 0 = 14 ∧
    ¬∃ g : ℝ → ℝ, (∀ x < 2, g x = 8) ∧ ∀ x > -2, g x = 20 := by
  obtain ⟨pos, same, good⟩ := normalise (locallyFinite_of_finite _) scoreCont scoreNN scoreLit margins
  have one := good.2.2.2.2
  refine ⟨onTrack, ?_, scoreCont, scoreNN, margins, pos, same, good, ?_, ?_,
    leftOnly one, rightOnly one, equalHalves.2.2.2.2, disagree⟩
  · rintro (_|_)
    · exact isOpen_Iio
    · exact isOpen_Ioi
  · exact fun i x h => Classical.byContradiction fun ne => h (good.2.2.2.1 i (subset_closure ne))
  · exact (continuous_const.mul (good.1 false)).add (continuous_const.mul (good.1 true))

end Track
end
end Arche.Weights
