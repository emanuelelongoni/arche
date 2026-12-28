import Mathlib.Analysis.Complex.ExponentialBounds
import Arche.Lessons.Permutations.AverageNumberOfCycles
import Arche.Developments.HundredBoxes.Claim1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.PermutationsBoxesAndNails1.Count

open Equiv Finset Filter Topology
open Arche.Developments.HundredBoxes.Claim1
open Arche.Lessons.Permutations.AverageNumberOfCycles

section Counting

variable {X : Type*} [Fintype X] [DecidableEq X] {m k : ℕ}

lemma unique_long (hn : Fintype.card X ≤ 2*m) (s : Perm X)
    {A B : Finset X} (ha : A ∈ cycles s) (hb : B ∈ cycles s)
    (la : m < #A) (lb : m < #B) : A = B := by
  by_contra h
  have hd : _root_.Disjoint A B := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr fun z hz hw => h ?_
    have e := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    ext t
    simp only [cyc, mem_filter, mem_univ, true_and]
    exact ⟨e.symm.trans, e.trans⟩
  have := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hd] at this
  omega

lemma support_eq (s : Perm X) {x : X} (hx : s x ≠ x) :
    (s.cycleOf x).supportFinset = cyc s x := by
  ext y
  simp only [Perm.mem_supportFinset_cycleOf_iff' hx, cyc, mem_filter, mem_univ, true_and]

lemma factor_mem (s : Perm X) {g : Perm X} (hg : g ∈ s.cycleFactorsFinset) :
    g.supportFinset ∈ cycles s := by
  obtain ⟨x,hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hg).1.nonempty_supportFinset
  have hm := Perm.mem_supportFinset_iff.mp (Perm.mem_cycleFactorsFinset_supportFinset_le hg hx)
  rw [Perm.cycle_is_cycleOf hx hg, support_eq s hm]
  exact mem_image.mpr ⟨x,mem_univ _,rfl⟩

lemma indicator (hm : 1 ≤ m) (hn : Fintype.card X ≤ 2*m) (s : Perm X) (hk : m < k) :
    cyclesOfLength s k = if ∃ C ∈ cycles s, #C = k then 1 else 0 := by
  rw [cyclesOfLength, ite_eq_right (show k ≠ 1 by omega)]
  split
  · next h =>
      obtain ⟨C,hC,e⟩ := h
      obtain ⟨x,_,rfl⟩ := mem_image.mp hC
      have hx : s x ≠ x := fun he => by
        have := ((certificate s).2.1 x).mpr he
        omega
      refine card_eq_one.mpr ⟨s.cycleOf x, eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
          (Perm.mem_supportFinset_iff.mpr hx), by rw [support_eq s hx,e]⟩
      · intro g hg
        obtain ⟨hg,eg⟩ := mem_filter.mp hg
        have eq := unique_long hn s (factor_mem s hg)
          (show cyc s x ∈ cycles s from mem_image.mpr ⟨x,mem_univ _,rfl⟩)
          (by omega) (by omega)
        apply Perm.cycle_is_cycleOf _ hg
        rw [eq]
        simp [cyc, Perm.SameCycle.refl]
  · next h =>
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun g hg => ?_
      exact h ⟨_, factor_mem s (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩

lemma one_length (hm : 1 ≤ m) (hn : Fintype.card X ≤ 2*m)
    (hk : m < k) (hle : k ≤ Fintype.card X) :
    (↑(#{s : Perm X | ∃ C ∈ cycles s, #C = k}) : ℝ) =
      (Nat.factorial (Fintype.card X) : ℝ) * (1 / (k : ℝ)) := by
  have H := byLength (show 1 ≤ k by omega) hle
  simp_rw [indicator hm hn _ hk] at H
  rw [card_filter, ← H, Nat.cast_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

lemma bad_indicator (hn : Fintype.card X ≤ 2*m) (s : Perm X) :
    (if ¬∀ C ∈ cycles s, #C ≤ m then 1 else 0 : ℕ) =
      ∑ k ∈ Ioc m (Fintype.card X), if ∃ C ∈ cycles s, #C = k then 1 else 0 := by
  split
  · next h =>
      push Not at h
      obtain ⟨C,hC,e⟩ := h
      rw [sum_eq_single_of_mem #C (mem_Ioc.mpr ⟨e,card_le_univ C⟩)]
      · exact (ite_eq_left (show ∃ D ∈ cycles s, #D = #C from ⟨C,hC,rfl⟩)).symm
      · intro k hk ne
        apply ite_eq_right
        rintro ⟨D,hD,rfl⟩
        exact ne (congrArg Finset.card (unique_long hn s hD hC (mem_Ioc.mp hk).1 e))
  · next h =>
      have good := not_not.mp h
      refine (sum_eq_zero fun k hk => ite_eq_right ?_).symm
      rintro ⟨C,hC,rfl⟩
      exact (mem_Ioc.mp hk).1.not_ge (good C hC)

/-- Count the permutations without a long cycle by removing disjoint length classes. -/
theorem count (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ)
    (hm : 1 ≤ m) (_hmn : m ≤ Fintype.card X) (hn : Fintype.card X ≤ 2*m) :
    (↑(#{s : Perm X | ∀ C ∈ cycles s, C.card ≤ m}) : ℝ) =
      (Nat.factorial (Fintype.card X) : ℝ) * (1 - ∑ k ∈ Ioc m (Fintype.card X), 1 / (k : ℝ)) := by
  have B : (↑(#{s : Perm X | ¬∀ C ∈ cycles s, C.card ≤ m}) : ℝ) =
      (Nat.factorial (Fintype.card X) : ℝ) * (∑ k ∈ Ioc m (Fintype.card X), 1 / (k : ℝ)) := by
    rw [card_filter]
    simp_rw [bad_indicator hn]
    rw [sum_comm,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← card_filter]
    exact one_length hm hn (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2
  rw [mul_sub,mul_one,← B,eq_sub_iff_add_eq,← Nat.cast_add,card_filter_add_card_filter_not,
    card_univ,Fintype.card_perm]

end Counting

noncomputable section

def share (m : ℕ) : ℝ := 1 - ∑ k ∈ Ioc m (2*m), 1 / (k : ℝ)

lemma interval (a b : ℕ) : Ioc a b = Ico (a+1) (b+1) := by
  ext i
  simp only [mem_Ioc,mem_Ico]
  omega

lemma difference (m : ℕ) :
    share m - share (m+1) = 1 / (2*(m:ℝ)+1) - 1 / (2*(m:ℝ)+2) := by
  unfold share
  rw [interval,interval,sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega),
    show 2*(m+1)+1 = ((2*m+1)+1)+1 by omega, sum_range_succ _ (2*m+1+1),
    sum_range_succ _ (2*m+1),sum_range_succ _ (m+1)]
  push_cast
  rw [show 2*(m:ℝ)+1+1 = 2*((m:ℝ)+1) by ring, show 2*(m:ℝ)+2 = 2*((m:ℝ)+1) by ring]
  rw [div_mul_eq_div_div_swap]
  ring

lemma falling : StrictAnti share := by
  apply strictAnti_nat_of_succ_lt
  intro m
  rw [← sub_pos,difference,sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

lemma bars {x : ℝ} (hx : 0 < x) :
    1/(x+1) < (∫ t in x..x+1, 1/t) ∧ (∫ t in x..x+1, 1/t) < 1/x := by
  have h : x < x+1 := by linarith
  have c : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc x (x+1)) :=
    continuousOn_const.div continuousOn_id (fun _ ht => (hx.trans_le ht.1).ne')
  constructor
  · have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      h (continuousOn_const (c := 1/(x+1))) c
      (fun t ht => one_div_le_one_div_of_le (hx.trans ht.1) ht.2)
      ⟨x,Set.left_mem_Icc.mpr h.le,one_div_lt_one_div_of_lt hx h⟩
    simpa using e
  · have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      h c (continuousOn_const (c := 1/x))
      (fun t ht => one_div_le_one_div_of_le hx ht.1.le)
      ⟨x+1,Set.right_mem_Icc.mpr h.le,one_div_lt_one_div_of_lt hx h⟩
    simpa using e

lemma log_step (k : ℕ) (hk : 0 < k) :
    1 / (↑(k+1 : ℕ) : ℝ) < Real.log ↑(k+1 : ℕ) - Real.log k ∧
    Real.log ↑(k+1 : ℕ) - Real.log k < 1 / (k : ℝ) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have e := bars hp
  rw [integral_one_div_of_pos hp (by positivity), Real.log_div (by positivity) hp.ne'] at e
  simpa using e

lemma comparison (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((2*(m:ℝ)+1)/(m+1 : ℝ)) < ∑ k ∈ Ioc m (2*m), 1 / (k : ℝ) ∧
    (∑ k ∈ Ioc m (2*m), 1 / (k : ℝ)) < Real.log 2 := by
  have e (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
      (∑ k ∈ Ico a b, 1 / (↑(k+1 : ℕ) : ℝ)) < Real.log ((b : ℝ)/a) ∧
      Real.log ((b : ℝ)/a) < ∑ k ∈ Ico a b, 1 / (k : ℝ) := by
    have ne : (Ico a b).Nonempty := ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩⟩
    have hb : 1 ≤ b := ha.trans hab.le
    rw [Real.log_div (by positivity) (by positivity),
      ← sum_Ico_sub (fun k : ℕ => Real.log k) hab.le]
    exact ⟨sum_lt_sum_of_nonempty ne fun k hk =>
        (log_step k (ha.trans (mem_Ico.mp hk).1)).1,
      sum_lt_sum_of_nonempty ne fun k hk =>
        (log_step k (ha.trans (mem_Ico.mp hk).1)).2⟩
  rw [interval]
  constructor
  · have h := (e (m+1) (2*m+1) (by omega) (by omega)).2
    push_cast at h
    exact h
  · have h := (e m (2*m) hm (by omega)).1
    rw [← sum_Ico_add (fun k : ℕ => 1/(k : ℝ)) m (2*m) 1]
    have eq : ((↑(2*m : ℕ) : ℝ)/m) = 2 := by
      push_cast
      field_simp
    rw [eq] at h
    simpa only [add_comm 1] using h

lemma limit : Tendsto share atTop (𝓝 (1 - Real.log 2)) := by
  have h : Tendsto (fun m : ℕ => (2*(m:ℝ)+1)/(m+1 : ℝ)) atTop (𝓝 2) := by
    have h' := (tendsto_const_nhds (x := (2:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h'
    refine h'.congr fun m => ?_
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.sub ((Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp h))
  · filter_upwards [eventually_ge_atTop 1] with m hm using
      sub_le_sub_left (comparison m hm).2.le _
  · filter_upwards [eventually_ge_atTop 1] with m hm using
      sub_le_sub_left (comparison m hm).1.le _


/-- grp.permutations.no-long-cycle.proof. Steps 1–2 count cycles and permutations,
and Steps 3–4 give the exact drop, integral bounds and limit for the half-size case. -/
theorem certificate :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ),
      1 ≤ m → m ≤ Fintype.card X → Fintype.card X ≤ 2*m →
      (∀ s : Perm X, ∀ A ∈ cycles s, ∀ B ∈ cycles s, m < #A → m < #B → A = B) ∧
      (∀ k ∈ Ioc m (Fintype.card X),
        (↑(#{s : Perm X | ∃ C ∈ cycles s, #C = k}) : ℝ) =
          (Nat.factorial (Fintype.card X) : ℝ) / k) ∧
      (↑(#{s : Perm X | ∀ C ∈ cycles s, C.card ≤ m}) : ℝ) =
        (Nat.factorial (Fintype.card X) : ℝ) * (1 - ∑ k ∈ Ioc m (Fintype.card X), 1 / (k : ℝ))) ∧
    (∀ m : ℕ, 1 ≤ m →
      share m - share (m+1) = 1 / (2*(m:ℝ)+1) - 1 / (2*(m:ℝ)+2) ∧
      0 < share m - share (m+1) ∧
      Real.log ((2*(m:ℝ)+1)/(m+1 : ℝ)) < ∑ k ∈ Ioc m (2*m), 1 / (k : ℝ) ∧
      1 - Real.log 2 < share m) ∧
    StrictAnti share ∧ Tendsto share atTop (𝓝 (1 - Real.log 2)) ∧
      0.3068 < 1 - Real.log 2 ∧ 1 - Real.log 2 < 0.3069 := by
  refine ⟨?_,fun m hm => ⟨difference m,sub_pos.mpr (falling (Nat.lt_succ_self m)),
    (comparison m hm).1,sub_lt_sub_left (comparison m hm).2 _⟩,falling,limit,
    by linarith [Real.log_two_lt_d9],by linarith [Real.log_two_gt_d9]⟩
  intro X _ _ m hm hmn hn
  refine ⟨fun s _ ha _ hb => unique_long hn s ha hb,?_,count X m hm hmn hn⟩
  intro k hk
  rw [one_length hm hn (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2,mul_one_div]

end

end Arche.Lessons.Astra.PermutationsBoxesAndNails1.Count

