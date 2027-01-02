import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic

/-!
# As many as the points of the line, or more?

`x.set.match.how-many.solution`: open sets, bijections of `ℕ`, monotone functions, bijections of `ℝ`.
-/

namespace Arche.Lessons.Next.N8Sizes.HowMany

open Cardinal Set

/-! ### Step 1: open sets -/

/-- The pairs of rational numbers whose interval lies in `U`. -/
def pairs (U : Set ℝ) : Set (ℚ × ℚ) := {p | p.1 < p.2 ∧ Ioo (p.1 : ℝ) p.2 ⊆ U}

/-- An open set is the union of the intervals with rational ends that it contains. -/
theorem union_of_pairs {U : Set ℝ} (hU : IsOpen U) :
    U = ⋃ p ∈ pairs U, Ioo (p.1 : ℝ) p.2 := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
    refine mem_iUnion₂.mpr ⟨(p, q), ⟨?_, ?_⟩, hpx, hxq⟩
    · exact_mod_cast hpx.trans hxq
    · exact (Ioo_subset_Ioo hap.le hqb.le).trans hab
  · exact iUnion₂_subset fun p hp => hp.2

theorem open_sets : #{U : Set ℝ // IsOpen U} = #ℝ := by
  apply le_antisymm
  · have h : #{U : Set ℝ // IsOpen U} ≤ #(Set (ℚ × ℚ)) := by
      refine mk_le_of_injective (f := fun U => pairs U.1) fun U V h => Subtype.ext ?_
      rw [union_of_pairs U.2, union_of_pairs V.2]
      simp only at h
      rw [h]
    refine h.trans (le_of_eq ?_)
    rw [mk_set, mk_eq_aleph0, two_power_aleph0, mk_real]
  · refine mk_le_of_injective (f := fun x : ℝ => (⟨Ioo x (x + 1), isOpen_Ioo⟩ :
      {U : Set ℝ // IsOpen U})) fun x y h => ?_
    have h' : Ioo x (x + 1) = Ioo y (y + 1) := congrArg Subtype.val h
    rw [← csInf_Ioo (lt_add_one x), h', csInf_Ioo (lt_add_one y)]

/-! ### Step 2: rearrangements of the whole numbers -/

open Classical in
/-- Exchange `2n` and `2n + 1` for all `n ∈ A`, and fix all other numbers. -/
noncomputable def exchange (A : Set ℕ) (k : ℕ) : ℕ :=
  if k / 2 ∈ A then (if k % 2 = 0 then k + 1 else k - 1) else k

theorem exchange_twice (A : Set ℕ) (k : ℕ) : exchange A (exchange A k) = k := by
  by_cases h : k / 2 ∈ A
  · by_cases h2 : k % 2 = 0
    · have e : exchange A k = k + 1 := by simp [exchange, h, h2]
      have h3 : (k + 1) / 2 = k / 2 := by omega
      have h4 : ¬ (k + 1) % 2 = 0 := by omega
      rw [e, exchange, h3, ite_eq_left h, ite_eq_right h4]; omega
    · have e : exchange A k = k - 1 := by simp [exchange, h, h2]
      have h3 : (k - 1) / 2 = k / 2 := by omega
      have h4 : (k - 1) % 2 = 0 := by omega
      rw [e, exchange, h3, ite_eq_left h, ite_eq_left h4]; omega
  · have e : exchange A k = k := by simp [exchange, h]
    rw [e, e]

theorem exchange_even (A : Set ℕ) (n : ℕ) : exchange A (2 * n) = 2 * n + 1 ↔ n ∈ A := by
  have h : 2 * n / 2 = n := by omega
  by_cases hn : n ∈ A <;> simp [exchange, h, hn]

theorem rearrangements : #(ℕ ≃ ℕ) = #ℝ := by
  apply le_antisymm
  · have h : #(ℕ ≃ ℕ) ≤ #(ℕ → ℕ) := mk_le_of_injective DFunLike.coe_injective
    refine h.trans (le_of_eq ?_)
    simp [mk_real]
  · have h : #(Set ℕ) ≤ #(ℕ ≃ ℕ) := by
      refine mk_le_of_injective
        (f := fun A => Function.Involutive.toPerm (exchange A) (exchange_twice A)) fun A B h => ?_
      have h' : exchange A = exchange B := congrArg DFunLike.coe h
      ext n
      rw [← exchange_even A, ← exchange_even B, h']
    refine le_trans (le_of_eq ?_) h
    rw [mk_set, mk_nat, two_power_aleph0, mk_real]

/-! ### Step 3: monotone functions -/

/-- The points at which `f` is not continuous. -/
def jumps (f : ℝ → ℝ) : Set ℝ := {x | ¬ ContinuousAt f x}

/-- Two functions that agree at the rational points and at the points where one of them is not
continuous agree everywhere: at a common point of continuity both values are limits of the values at
rational points. -/
theorem agree {f g : ℝ → ℝ} (hq : ∀ q : ℚ, f q = g q)
    (hf : ∀ x ∈ jumps f, f x = g x) (hg : ∀ x ∈ jumps g, f x = g x) : f = g := by
  funext x
  by_cases h1 : x ∈ jumps f
  · exact hf x h1
  by_cases h2 : x ∈ jumps g
  · exact hg x h2
  have cf : ContinuousAt f x := not_not.mp h1
  have cg : ContinuousAt g x := not_not.mp h2
  -- approach `x` along the rational points
  have : (nhdsWithin x (range ((↑) : ℚ → ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (Rat.denseRange_cast (𝕜 := ℝ) x)
  refine tendsto_nhds_unique (l := nhdsWithin x (range ((↑) : ℚ → ℝ)))
    (cf.tendsto.mono_left nhdsWithin_le_nhds)
    ((cg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨q, rfl⟩ := hy
  exact (hq q).symm

theorem monotone_functions : #{f : ℝ → ℝ // ∀ x y, x ≤ y → f x ≤ f y} = #ℝ := by
  apply le_antisymm
  · -- a sequence that runs through the rational points and the points of discontinuity
    have run : ∀ f : {f : ℝ → ℝ // ∀ x y, x ≤ y → f x ≤ f y},
        ∃ s : ℕ → ℝ, range ((↑) : ℚ → ℝ) ∪ jumps f.1 = range s := by
      intro f
      have hm : Monotone f.1 := fun x y h => f.2 x y h
      exact ((countable_range _).union hm.countable_not_continuousAt).exists_eq_range
        ⟨((0 : ℚ) : ℝ), Or.inl (mem_range_self _)⟩
    choose s hs using run
    have h : #{f : ℝ → ℝ // ∀ x y, x ≤ y → f x ≤ f y} ≤ #(ℕ → ℝ × ℝ) := by
      refine mk_le_of_injective (f := fun f n => (s f n, f.1 (s f n))) fun f g h => ?_
      have same : ∀ x ∈ range (s f) ∪ range (s g), f.1 x = g.1 x := by
        have pt : ∀ n, s f n = s g n ∧ f.1 (s f n) = g.1 (s g n) := fun n =>
          Prod.ext_iff.mp (congrFun h n)
        rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
        · rw [(pt n).2, (pt n).1]
        · rw [← (pt n).2, (pt n).1]
      rw [← hs f, ← hs g] at same
      exact Subtype.ext (agree (fun q => same q (Or.inl (Or.inl (mem_range_self q))))
        (fun x hx => same x (Or.inl (Or.inr hx))) (fun x hx => same x (Or.inr (Or.inr hx))))
    refine h.trans (le_of_eq ?_)
    simp [mk_real, continuum_power_aleph0]
  · -- the constant functions
    refine mk_le_of_injective (f := fun c : ℝ =>
      (⟨fun _ => c, fun _ _ _ => le_rfl⟩ : {f : ℝ → ℝ // ∀ x y, x ≤ y → f x ≤ f y})) fun a b h => ?_
    exact congrFun (congrArg Subtype.val h) 0

/-! ### Step 4: rearrangements of the line -/

open Classical in
/-- Exchange `x` and `-x` for all `x ∈ A`, and fix all other numbers. -/
noncomputable def flip (A : Set (Ioi (0 : ℝ))) (x : ℝ) : ℝ :=
  if ∃ a ∈ A, (a : ℝ) = |x| then -x else x

theorem flip_twice (A : Set (Ioi (0 : ℝ))) (x : ℝ) : flip A (flip A x) = x := by
  by_cases h : ∃ a ∈ A, (a : ℝ) = |x|
  · have e : flip A x = -x := ite_eq_left h
    have h' : ∃ a ∈ A, (a : ℝ) = |-x| := by rwa [abs_neg]
    rw [e, flip, ite_eq_left h', neg_neg]
  · have e : flip A x = x := ite_eq_right h
    rw [e, e]

theorem flip_pos (A : Set (Ioi (0 : ℝ))) (a : Ioi (0 : ℝ)) : flip A a = -a ↔ a ∈ A := by
  have ha : (0 : ℝ) < a := a.2
  constructor
  · intro h
    by_contra hn
    have : flip A a = a := by
      refine ite_eq_right ?_
      rintro ⟨b, hb, e⟩
      rw [abs_of_pos ha] at e
      exact hn (Subtype.ext e ▸ hb)
    linarith
  · intro h
    exact ite_eq_left ⟨a, h, (abs_of_pos ha).symm⟩

/-- The positive numbers have the size of the line, by `x ↦ 2 ^ x`. -/
theorem positive : #(Ioi (0 : ℝ)) = #ℝ := by
  refine le_antisymm (mk_set_le _) ?_
  refine mk_le_of_injective (f := fun x : ℝ =>
    (⟨(2 : ℝ) ^ x, Real.rpow_pos_of_pos two_pos x⟩ : Ioi (0 : ℝ))) fun x y h => ?_
  exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective (congrArg Subtype.val h)

theorem line_rearrangements : #ℝ < #(ℝ ≃ ℝ) := by
  have h : #(Set (Ioi (0 : ℝ))) ≤ #(ℝ ≃ ℝ) := by
    refine mk_le_of_injective
      (f := fun A => Function.Involutive.toPerm (flip A) (flip_twice A)) fun A B h => ?_
    have h' : flip A = flip B := congrArg DFunLike.coe h
    ext a
    rw [← flip_pos A, ← flip_pos B, h']
  refine lt_of_lt_of_le ?_ h
  rw [mk_set, ← positive]
  exact cantor _

/-- `x.set.match.how-many.solution`. (a) The open subsets of the line, (b) the bijections of the whole
numbers and (c) the monotone functions on the line are as many as the points of the line. (d) The
bijections of the line are more. -/
theorem how_many :
    #{U : Set ℝ // IsOpen U} = #ℝ ∧
    #(ℕ ≃ ℕ) = #ℝ ∧
    #{f : ℝ → ℝ // ∀ x y, x ≤ y → f x ≤ f y} = #ℝ ∧
    #ℝ < #(ℝ ≃ ℝ) :=
  ⟨open_sets, rearrangements, monotone_functions, line_rearrangements⟩

end Arche.Lessons.Next.N8Sizes.HowMany
