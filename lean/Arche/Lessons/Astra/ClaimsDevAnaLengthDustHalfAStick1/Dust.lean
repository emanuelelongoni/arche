import Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Shared
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust

open MeasureTheory Set Filter Topology Shared
open scoped ENNReal
noncomputable section

/-- At stage n every binary word of length n locates one stick.
The newest choice of side is at the head of the word. -/
abbrev Word (n : ℕ) := Fin n → Bool

def len (s : ℝ) (n : ℕ) := s * (1/2 : ℝ)^n + (1-s) * (1/4 : ℝ)^n
def cut (s : ℝ) (n : ℕ) := 2 * (1-s) / 4^n

def start (s : ℝ) : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | n+1, w => start s n (Fin.tail w) + if w 0 then len s n - len s (n+1) else 0

def stick (s : ℝ) (n : ℕ) (w : Word n) : Set ℝ :=
  Icc (start s n w) (start s n w + len s n)
def stage (s : ℝ) (n : ℕ) := ⋃ w, stick s n w
def dust (s : ℝ) := ⋂ n, stage s n
def cuts (s : ℝ) := ⋃ n, stage s n \ stage s (n+1)

variable {s : ℝ} (hs : 0 < s) (hu : s < 1)

lemma split_len (n : ℕ) : len s n = 2 * len s (n+1) + cut s (n+1) := by
  simp only [len, cut, div_pow, one_pow, pow_succ]
  ring

include hs hu in
lemma sizes (n : ℕ) : 0 < len s (n+1) ∧ 0 < cut s (n+1) ∧ 2 * cut s (n+1) < len s n := by
  have pm : 0 < 1-s := by linarith
  refine ⟨by unfold len; positivity, by unfold cut; positivity, ?_⟩
  have pos : 0 < s * (1/2 : ℝ)^n := by positivity
  simp only [len, cut, div_pow, one_pow, pow_succ] at *
  have he : 2 * (2 * (1-s) / ((4:ℝ)^n * 4)) = (1-s) * (1/4^n) := by ring
  rw [he]
  exact lt_add_of_pos_left _ pos

@[simp] lemma initial : stage s 0 = Icc 0 1 := by
  simp [stage,stick,start,len]
  rw [iUnion_const]

include hs hu in
lemma sub (n : ℕ) (w : Word (n+1)) :
    stick s (n+1) w ⊆ stick s n (Fin.tail w) := by
  obtain ⟨hp,hq,_⟩ := sizes hs hu n
  have h := split_len (s := s) n
  simp only [stick,start]
  split <;> apply Icc_subset_Icc <;> linarith

include hs hu in
lemma decreasing : Antitone (stage s) := by
  apply antitone_nat_of_succ_le
  intro n
  exact iUnion_subset fun w => (sub hs hu n w).trans (subset_iUnion _ _)

include hs hu in
lemma apart (n : ℕ) : Pairwise (fun i j => Disjoint (stick s n i) (stick s n j)) := by
  induction n with
  | zero => exact fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))
  | succ n ih =>
    intro i j ne
    by_cases h : Fin.tail i = Fin.tail j
    · have h0 : i 0 ≠ j 0 := by
        intro he
        apply ne
        funext k
        cases k using Fin.cases with
        | zero => exact he
        | succ k => exact congrFun h k
      obtain ⟨hp,hq,_⟩ := sizes hs hu n
      have hh := split_len (s := s) n
      apply Set.disjoint_left.mpr
      intro x
      simp only [stick,start,h,mem_Icc]
      cases hi : i 0 <;> cases hj : j 0 <;> simp_all only [Bool.false_eq_true, ite_false, ite_true,
        not_true_eq_false, ne_eq] <;> intros <;> grind
    · exact (ih h).mono (sub hs hu n i) (sub hs hu n j)

lemma closed (s : ℝ) (n : ℕ) : IsClosed (stage s n) :=
  isClosed_iUnion_of_finite fun _ => isClosed_Icc

include hs hu in
lemma length_stage (n : ℕ) :
    volume (stage s n) = ENNReal.ofReal (s + (1-s) * (1/2 : ℝ)^n) := by
  have pm : 0 < 1-s := by linarith
  have lp : 0 ≤ len s n := by unfold len; positivity
  have eq : (2 : ℝ)^n * len s n = s + (1-s) * (1/2 : ℝ)^n := by
    unfold len
    rw [mul_add,mul_left_comm,mul_left_comm _ (1-s),← mul_pow,← mul_pow]
    norm_num
  rw [stage, measure_iUnion (apart hs hu n) (fun _ => measurableSet_Icc), tsum_fintype]
  simp only [stick,Real.volume_Icc,add_sub_cancel_left,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  rw [← eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  norm_num

include hs hu in
lemma length_dust : volume (dust s) = ENNReal.ofReal s := by
  have t := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (closed s n).measurableSet.nullMeasurableSet) (decreasing hs hu)
    ⟨0, by rw [length_stage hs hu]; exact ENNReal.ofReal_ne_top⟩
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  apply tendsto_nhds_unique t
  simp only [Function.comp_def, length_stage hs hu]
  simpa using ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := s) |>.add (tendsto_const_nhds (x := 1-s) |>.mul p))

/-- The gap has the prescribed length and is centred, with equal closed sticks on both sides. -/
lemma children (n : ℕ) (w : Word n) :
    let a := start s n w
    let l := len s (n+1)
    stick s (n+1) (Fin.cons false w) = Icc a (a+l) ∧
    stick s (n+1) (Fin.cons true w) = Icc (a + l + cut s (n+1)) (a + len s n) := by
  dsimp only
  simp only [stick,start,Fin.tail_cons,Fin.cons_zero,Bool.false_eq_true,ite_false,ite_true,
    add_zero]
  have h := split_len (s := s) n
  have e : start s n w + (len s n - len s (n+1)) = start s n w + len s (n+1) + cut s (n+1) := by linarith
  rw [e, show start s n w + len s (n+1) + cut s (n+1) + len s (n+1) = start s n w + len s n by linarith]
  simp

include hs hu in
theorem any_length :
    stage s 0 = Icc 0 1 ∧
    (∀ n, Fintype.card (Word n) = 2^n ∧
      Pairwise (fun i j => Disjoint (stick s n i) (stick s n j)) ∧
      2 * cut s (n+1) < len s n ∧
      ∀ w : Word n, let a := start s n w
                     let l := len s (n+1)
                     stick s (n+1) (Fin.cons false w) = Icc a (a+l) ∧
                     stick s (n+1) (Fin.cons true w) =
                       Icc (a + l + cut s (n+1)) (a + len s n)) ∧
    IsClosed (dust s) ∧ volume (dust s) = ENNReal.ofReal s := by
  exact ⟨initial,fun n => ⟨by simp [Word], apart hs hu n, (sizes hs hu n).2.2, children n⟩,
    isClosed_iInter (closed s), length_dust hs hu⟩

private theorem gap {ι : Type} [Finite ι] (J : ι → Set ℝ) (closed : ∀ i, IsClosed (J i))
    (disj : Pairwise (fun i j => Disjoint (J i) (J j))) {x y : ℝ} (lt : x < y)
    (hx : x ∈ ⋃ i, J i) (hy : y ∈ ⋃ i, J i)
    (small : ∀ i, x ∈ J i → y ∉ J i) : ∃ z ∈ Set.Ioo x y, z ∉ ⋃ i, J i := by
  by_contra h
  have cover : Set.Icc x y ⊆ ⋃ i, J i := by
    rintro z ⟨xz, zy⟩
    rcases xz.eq_or_lt with rfl | a
    · exact hx
    rcases zy.eq_or_lt with rfl | b
    · exact hy
    exact of_not_not fun hz => h ⟨z, ⟨a, b⟩, hz⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  let rest := ⋃ j : {k // k ≠ i}, J j.val
  have closedRest : IsClosed rest := isClosed_iUnion_of_finite fun j => closed j.val
  have split : Set.Icc x y ⊆ J i ∪ rest := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (cover hz)
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, e⟩, hj⟩)
  have yr : y ∈ rest := (split (Set.right_mem_Icc.mpr lt.le)).resolve_left (small i hi)
  obtain ⟨z, _, zi, zr⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    (J i) rest (closed i) closedRest split
    ⟨x, Set.left_mem_Icc.mpr lt.le, hi⟩ ⟨y, Set.right_mem_Icc.mpr lt.le, yr⟩
  obtain ⟨j, zj⟩ := Set.mem_iUnion.mp zr
  exact Set.disjoint_left.mp (disj j.property) zj zi


include hs hu in
lemma unit_partition : cuts s = Icc 0 1 \ dust s := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,h₁,h₂⟩ := mem_iUnion.mp hx
    exact ⟨initial (s := s) ▸ decreasing hs hu (Nat.zero_le n) h₁,
      fun h => h₂ (mem_iInter.mp h _)⟩
  · rintro ⟨hx,hn⟩
    by_contra hc
    apply hn
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => rwa [initial]
    | succ n ih =>
      by_contra he
      exact hc (mem_iUnion.mpr ⟨n,ih,he⟩)

private lemma shorter (n : ℕ) (hn : 1 ≤ n) : len (1/2) n < 1 / 2^n := by
  have cmp : (1 / 4 : ℝ)^n < (1/2 : ℝ)^n :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  rw [div_pow, div_pow, one_pow] at cmp
  unfold len
  rw [div_pow, div_pow, one_pow]
  linarith

private lemma between {x y : ℝ} (hx : x ∈ dust (1/2)) (hy : y ∈ dust (1/2)) (lt : x < y) :
    ∃ z ∈ Ioo x y, z ∈ cuts (1/2) := by
  have a : (0 : ℝ) < 1/2 := by norm_num
  have b : (1/2 : ℝ) < 1 := by norm_num
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨n,hN,hn⟩ := ((t.eventually (gt_mem_nhds (sub_pos.mpr lt))).and
    (eventually_ge_atTop 1)).exists
  rw [div_pow,one_pow] at hN
  have small (i : Word n) (hi : x ∈ stick (1/2) n i) (hj : y ∈ stick (1/2) n i) : False := by
    have := shorter n hn
    linarith [hi.1,hj.2]
  obtain ⟨z,hz,nz⟩ := gap _ (fun _ => isClosed_Icc) (apart a b n) lt
    (mem_iInter.mp hx n) (mem_iInter.mp hy n) small
  have ux : x ∈ Icc (0 : ℝ) 1 := initial (s := 1/2) ▸ mem_iInter.mp hx 0
  have uy : y ∈ Icc (0 : ℝ) 1 := initial (s := 1/2) ▸ mem_iInter.mp hy 0
  rw [unit_partition a b]
  exact ⟨z,hz,⟨ux.1.trans hz.1.le, hz.2.le.trans uy.2⟩,fun h => nz (mem_iInter.mp h n)⟩

theorem half_stick :
    (∀ n : ℕ, 1 ≤ n → len (1/2) n < 1 / 2^n) ∧
    (∀ x ∈ dust (1/2), ∀ y ∈ dust (1/2), x < y → ∃ z ∈ Ioo x y, z ∈ cuts (1/2)) ∧
    HasSum (fun n : ℕ => (2 : ℝ)^n / 4^(n+1)) (1/2) ∧
    volume (cuts (1/2)) = ENNReal.ofReal (1/2) := by
  have a : (0 : ℝ) < 1/2 := by norm_num
  have b : (1/2 : ℝ) < 1 := by norm_num
  refine ⟨shorter,fun _ hx _ hy => between hx hy,?_,?_⟩
  · have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1/4 : ℝ)
    convert h using 1
    · funext n
      rw [show (1/2 : ℝ) = 2/4 by norm_num,div_pow,pow_succ]
      ring
    · norm_num
  · have sub : dust (1/2) ⊆ Icc (0 : ℝ) 1 := by
      rw [← initial (s := 1/2)]
      exact iInter_subset _ 0
    rw [unit_partition a b,measure_sdiff sub (isClosed_iInter (closed (1/2))).measurableSet.nullMeasurableSet
      (by rw [length_dust a b]; exact ENNReal.ofReal_ne_top),Real.volume_Icc,length_dust a b,
      ← ENNReal.ofReal_sub _ a.le]
    norm_num

theorem prices :
    price (cuts (1/2)) = 1 ∧ price (dust (1/2)) = ENNReal.ofReal (1/2) ∧
    cuts (1/2) ∪ dust (1/2) = Icc 0 1 ∧ price (cuts (1/2) ∪ dust (1/2)) = 1 := by
  have a : (0 : ℝ) < 1/2 := by norm_num
  have b : (1/2 : ℝ) < 1 := by norm_num
  have cd := unit_partition a b
  have ds : dust (1/2) ⊆ Icc (0 : ℝ) 1 := by
    rw [← initial (s := 1/2)]
    exact iInter_subset _ 0
  have cs : cuts (1/2) ⊆ Icc (0 : ℝ) 1 := by rw [cd]; exact sdiff_subset
  have dense : closure (cuts (1/2)) = Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (closure_minimal cs isClosed_Icc) ?_
    intro x hx
    by_contra neg
    obtain ⟨l,r,⟨hl,hr⟩,free⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (isClosed_closure.isOpen_compl.mem_nhds neg)
    have stay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (tt : t ∈ Ioo l r) : t ∈ dust (1/2) := by
      by_contra nt
      exact free tt (subset_closure (by rw [cd]; exact ⟨ht,nt⟩))
    have hxd := stay x hx ⟨hl,hr⟩
    rcases hx.2.eq_or_lt with e | e
    · obtain ⟨y,hy,yx⟩ := exists_between (max_lt (show 0 < x by linarith) hl)
      obtain ⟨hy0,hyl⟩ := max_lt_iff.mp hy
      have hyd := stay y ⟨hy0.le,yx.le.trans hx.2⟩ ⟨hyl,yx.trans hr⟩
      obtain ⟨z,⟨yz,zx⟩,hz⟩ := between hyd hxd yx
      exact free (show z ∈ Ioo l r from ⟨hyl.trans yz,zx.trans hr⟩) (subset_closure hz)
    · obtain ⟨y,xy,hy⟩ := exists_between (lt_min e hr)
      obtain ⟨hy1,hyr⟩ := lt_min_iff.mp hy
      have hyd := stay y ⟨hx.1.trans xy.le,hy1.le⟩ ⟨hl.trans xy,hyr⟩
      obtain ⟨z,⟨xz,zy⟩,hz⟩ := between hxd hyd xy
      exact free (show z ∈ Ioo l r from ⟨hl.trans xz,zy.trans hyr⟩) (subset_closure hz)
  have both : cuts (1/2) ∪ dust (1/2) = Icc 0 1 := by rw [cd, sdiff_union_of_subset ds]
  have bounded := Metric.isBounded_Icc (0 : ℝ) 1
  have dc : IsClosed (dust (1/2)) := isClosed_iInter (closed (1/2))
  rw [price_eq (bounded.subset cs),dense,price_eq (bounded.subset ds),dc.closure_eq,
    length_dust a b,both,price_eq bounded,isClosed_Icc.closure_eq,Real.volume_Icc]
  simp

end
end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Dust
