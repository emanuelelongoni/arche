import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the atom
'One total' and proved in the list before it. Rows and columns are numbered from 1: `a j k` is the
entry in row `j` and column `k`, and the entries `a 0 k` and `a j 0` play no part.
-/

open Filter Topology Finset

/-- The places of a table: the pairs `(j, k)` with `j, k ≥ 1`. -/
abbrev Place : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}

/-- The place in which rows and columns are exchanged. -/
def mirror : Place ≃ Place where
  toFun p := ⟨p.1.swap, p.2.2, p.2.1⟩
  invFun p := ⟨p.1.swap, p.2.2, p.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There is an order in which one can go through all the places. -/
def anOrder : ℕ ≃ Place := Nat.pairEquiv.symm.trans
  { toFun := fun p => ⟨(p.1 + 1, p.2 + 1), by omega, by omega⟩
    invFun := fun p => (p.1.1 - 1, p.1.2 - 1)
    left_inv := fun p => by simp
    right_inv := fun p => by
      obtain ⟨⟨j, k⟩, hj, hk⟩ := p
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at hj hk ⊢
      omega }

variable {V : Type*} [NormedAddCommGroup V]

/-- The sum `v 1 + v 2 + v 3 + …` has the value `s`: its partial sums converge to `s`. -/
def SumsTo (v : ℕ → V) (s : V) : Prop := Tendsto (fun n => ∑ i ∈ Icc 1 n, v i) atTop (𝓝 s)

/-- The sum `v 1 + v 2 + v 3 + …` converges absolutely: the sum of the lengths has a value. -/
def Absolutely (v : ℕ → V) : Prop := ∃ L : ℝ, SumsTo (fun i => ‖v i‖) L

/-- If the partial sums of the lengths have a bound, the sum converges absolutely. -/
theorem absolutely_of_bound {v : ℕ → V} {M : ℝ} (h : ∀ n, ∑ i ∈ Icc 1 n, ‖v i‖ ≤ M) :
    Absolutely v :=
  ⟨_, tendsto_atTop_ciSup (fun _ _ hmn => sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right hmn) fun _ _ _ => norm_nonneg _) ⟨M, by rintro _ ⟨n, rfl⟩; exact h n⟩⟩

/-- In a complete space an absolutely convergent sum has a value. -/
theorem Absolutely.value [CompleteSpace V] {v : ℕ → V} (h : Absolutely v) : ∃ s, SumsTo v s := by
  obtain ⟨L, hL⟩ := h
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (Tendsto.cauchySeq hL) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, ← sum_sdiff_eq_sub (Icc_subset_Icc_right hn)] at h1
  rw [dist_eq_norm, ← sum_sdiff_eq_sub (Icc_subset_Icc_right hn)]
  exact (norm_sum_le _ _).trans_lt ((le_abs_self _).trans_lt h1)

/-- The places in the first `m` rows and the first `n` columns. -/
def box (m n : ℕ) : Finset Place := (Icc 1 m ×ˢ Icc 1 n).subtype _

theorem mem_box {m n : ℕ} {p : Place} : p ∈ box m n ↔ p.1.1 ≤ m ∧ p.1.2 ≤ n := by
  obtain ⟨⟨j, k⟩, hj, hk⟩ := p
  simp only [box, mem_subtype, mem_product, mem_Icc] at hj hk ⊢
  omega

theorem sum_box {W : Type*} [AddCommMonoid W] (g : ℕ → ℕ → W) (m n : ℕ) :
    ∑ p ∈ box m n, g p.1.1 p.1.2 = ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, g j k := by
  rw [← sum_product', box]
  refine sum_subtype_of_mem (fun p : ℕ × ℕ => g p.1 p.2) fun p hp => ?_
  exact ⟨(mem_Icc.1 (mem_product.1 hp).1).1, (mem_Icc.1 (mem_product.1 hp).2).1⟩

/-- `F₀` holds nearly everything: finitely many places outside of it have lengths with a sum less
than `ε`. -/
def Holds (a : ℕ → ℕ → V) (F₀ : Finset Place) (ε : ℝ) : Prop :=
  ∀ F : Finset Place, Disjoint F F₀ → ∑ p ∈ F, ‖a p.1.1 p.1.2‖ < ε

/-- There is such a set, by the argument of the text with the least upper bound. -/
theorem exists_holds {a : ℕ → ℕ → V} {M : ℝ}
    (hM : ∀ F : Finset Place, ∑ p ∈ F, ‖a p.1.1 p.1.2‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀, Holds a F₀ ε := by
  classical
  obtain ⟨B, hB⟩ := Real.exists_isLUB
    (Set.range_nonempty fun F : Finset Place => ∑ p ∈ F, ‖a p.1.1 p.1.2‖)
    ⟨M, by rintro _ ⟨F, rfl⟩; exact hM F⟩
  obtain ⟨_, ⟨F₀, rfl⟩, h₀, -⟩ := hB.exists_between (sub_lt_self B hε)
  refine ⟨F₀, fun F hF => ?_⟩
  have h : ∑ p ∈ F ∪ F₀, ‖a p.1.1 p.1.2‖ ≤ B := hB.1 ⟨F ∪ F₀, rfl⟩
  rw [sum_union hF] at h
  simp only at h₀
  linarith

/-- Two finite parts that contain `F₀` differ by less than `2ε`. -/
theorem Holds.near {a : ℕ → ℕ → V} {F₀ : Finset Place} {ε : ℝ} (h : Holds a F₀ ε)
    {F F' : Finset Place} (hF : F₀ ⊆ F) (hF' : F₀ ⊆ F') :
    ‖∑ p ∈ F, a p.1.1 p.1.2 - ∑ p ∈ F', a p.1.1 p.1.2‖ < 2 * ε := by
  classical
  have key : ∀ F : Finset Place, F₀ ⊆ F →
      ‖∑ p ∈ F, a p.1.1 p.1.2 - ∑ p ∈ F₀, a p.1.1 p.1.2‖ < ε := fun F hF => by
    rw [← sum_sdiff hF, add_sub_cancel_right]
    exact (norm_sum_le _ _).trans_lt (h _ sdiff_disjoint)
  have h1 := norm_sub_le_norm_sub_add_norm_sub (∑ p ∈ F, a p.1.1 p.1.2)
    (∑ p ∈ F₀, a p.1.1 p.1.2) (∑ p ∈ F', a p.1.1 p.1.2)
  rw [norm_sub_rev (∑ p ∈ F₀, a p.1.1 p.1.2)] at h1
  linarith [key F hF, key F' hF']

/-- The first `n` places of an order. -/
def first (σ : ℕ ≃ Place) (n : ℕ) : Finset Place := (range n).map σ.toEmbedding

theorem sum_first {W : Type*} [AddCommMonoid W] (σ : ℕ ≃ Place) (g : Place → W) (n : ℕ) :
    ∑ p ∈ first σ n, g p = ∑ i ∈ range n, g (σ i) := by simp [first]

/-- Sooner or later all places of `F₀` have been visited. -/
theorem visited (σ : ℕ ≃ Place) (F₀ : Finset Place) : ∀ᶠ n in atTop, F₀ ⊆ first σ n := by
  obtain ⟨N, hN⟩ := (F₀.map σ.symm.toEmbedding).exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  refine mem_map.2 ⟨σ.symm p, mem_range.2 ?_, by simp⟩
  exact (mem_range.1 (hN (mem_map_of_mem _ hp))).trans_le hn

/-- `S` is at most `2ε` away from every finite part that contains an `F₀` as above. -/
def Total (a : ℕ → ℕ → V) (S : V) : Prop := ∀ ε > 0, ∀ F₀, Holds a F₀ ε → ∀ F, F₀ ⊆ F →
  ‖∑ p ∈ F, a p.1.1 p.1.2 - S‖ ≤ 2 * ε

/-- One order settles at a number `S`, and this is the total. -/
theorem exists_total [CompleteSpace V] {a : ℕ → ℕ → V} {M : ℝ}
    (hM : ∀ F : Finset Place, ∑ p ∈ F, ‖a p.1.1 p.1.2‖ ≤ M) : ∃ S, Total a S := by
  have hc : CauchySeq fun n => ∑ p ∈ first anOrder n, a p.1.1 p.1.2 := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨F₀, h₀⟩ := exists_holds hM (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (visited anOrder F₀)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    linarith [h₀.near (hN m hm) (hN n hn)]
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨S, fun ε _ F₀ h₀ F hF => le_of_tendsto (hS.const_sub _).norm ?_⟩
  filter_upwards [visited anOrder F₀] with n hn
  exact (h₀.near hF hn).le

/-- Every order gives the total. -/
theorem Total.order {a : ℕ → ℕ → V} {S : V} (h : Total a S) {M : ℝ}
    (hM : ∀ F : Finset Place, ∑ p ∈ F, ‖a p.1.1 p.1.2‖ ≤ M) (σ : ℕ ≃ Place) :
    Tendsto (fun n => ∑ i ∈ range n, a (σ i).1.1 (σ i).1.2) atTop (𝓝 S) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨F₀, h₀⟩ := exists_holds hM (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (visited σ F₀)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h _ (by positivity) F₀ h₀ _ (hN n hn)
  rw [sum_first σ fun p => a p.1.1 p.1.2] at h1
  rw [dist_eq_norm]
  linarith

/-- The sister: every row converges absolutely, the sum of the row sums `r j` converges absolutely,
and it has the value `S`. As soon as all rows of `F₀` are among the rows added up, the result is at
most `2ε` away from `S`. -/
def RowsGive (a : ℕ → ℕ → V) (S : V) : Prop :=
  ∃ r : ℕ → V, (∀ j ≥ 1, Absolutely (a j) ∧ SumsTo (a j) (r j)) ∧ Absolutely r ∧ SumsTo r S ∧
    ∀ ε > 0, ∀ F₀, Holds a F₀ ε → ∀ m, (∀ p ∈ F₀, p.1.1 ≤ m) →
      ‖∑ j ∈ Icc 1 m, r j - S‖ ≤ 2 * ε

theorem Total.rows [CompleteSpace V] {a : ℕ → ℕ → V} {S : V} (h : Total a S) {M : ℝ}
    (hM : ∀ F : Finset Place, ∑ p ∈ F, ‖a p.1.1 p.1.2‖ ≤ M) : RowsGive a S := by
  have hbox : ∀ m n, ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, ‖a j k‖ ≤ M := fun m n => by
    rw [← sum_box fun j k => ‖a j k‖]
    exact hM _
  -- the sizes in one row have a bound
  have hrow : ∀ j : ℕ, ∃ s, 1 ≤ j → Absolutely (a j) ∧ SumsTo (a j) s := fun j => by
    by_cases hj : 1 ≤ j
    · have ha : Absolutely (a j) := absolutely_of_bound (M := M) fun n =>
        (single_le_sum (f := fun j => ∑ k ∈ Icc 1 n, ‖a j k‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_Icc.2 ⟨hj, le_rfl⟩)).trans
          (hbox j n)
      obtain ⟨s, hs⟩ := ha.value
      exact ⟨s, fun _ => ⟨ha, hs⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose r hr using hrow
  have wide : ∀ m, Tendsto (fun n => ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, a j k) atTop
      (𝓝 (∑ j ∈ Icc 1 m, r j)) := fun m =>
    tendsto_finsetSum _ fun j hj => (hr j (mem_Icc.1 hj).1).2
  -- so have the row sums
  have hsum : Absolutely r := absolutely_of_bound (M := M) fun m => by
    have h1 : Tendsto (fun n => ∑ j ∈ Icc 1 m, ‖∑ k ∈ Icc 1 n, a j k‖) atTop
        (𝓝 (∑ j ∈ Icc 1 m, ‖r j‖)) :=
      tendsto_finsetSum _ fun j hj => Tendsto.norm (hr j (mem_Icc.1 hj).1).2
    exact le_of_tendsto' h1 fun n => (sum_le_sum fun _ _ => norm_sum_le _ _).trans (hbox m n)
  -- every wide enough piece of these rows contains `F₀`; the width goes to infinity
  have near : ∀ ε > 0, ∀ F₀, Holds a F₀ ε → ∀ m, (∀ p ∈ F₀, p.1.1 ≤ m) →
      ‖∑ j ∈ Icc 1 m, r j - S‖ ≤ 2 * ε := fun ε hε F₀ h₀ m hm => by
    refine le_of_tendsto ((wide m).sub_const S).norm ?_
    filter_upwards [eventually_ge_atTop (F₀.sup fun p => p.1.2)] with n hn
    rw [← sum_box a]
    exact h ε hε F₀ h₀ _ fun p hp => mem_box.2
      ⟨hm p hp, (le_sup (f := fun p : Place => p.1.2) hp).trans hn⟩
  refine ⟨r, hr, hsum, Metric.tendsto_atTop.2 fun ε hε => ?_, near⟩
  obtain ⟨F₀, h₀⟩ := exists_holds hM (show 0 < ε / 3 by positivity)
  refine ⟨F₀.sup fun p => p.1.1, fun m hm => ?_⟩
  have h1 := near _ (by positivity) F₀ h₀ m fun p hp =>
    (le_sup (f := fun p : Place => p.1.1) hp).trans hm
  rw [dist_eq_norm]
  linarith

theorem sum_mirror {W : Type*} [AddCommMonoid W] (g : ℕ → ℕ → W) (F : Finset Place) :
    ∑ p ∈ F.map mirror.toEmbedding, g p.1.1 p.1.2 = ∑ p ∈ F, g p.1.2 p.1.1 := by
  rw [sum_map]
  rfl

/-- The brother does the same with columns. -/
theorem Total.mirror {a : ℕ → ℕ → V} {S : V} (h : Total a S) : Total (fun k j => a j k) S := by
  intro ε hε F₀ h₀ F hF
  rw [← sum_mirror a]
  refine h ε hε (F₀.map Claim4.mirror.toEmbedding) (fun G hG => ?_) _ (map_subset_map.2 hF)
  have h1 := h₀ (G.map Claim4.mirror.toEmbedding) (disjoint_left.2 fun p hp hp₀ => ?_)
  · rwa [sum_mirror fun k j => ‖a j k‖] at h1
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    exact disjoint_left.1 hG hq (mem_map.2 ⟨_, hp₀, rfl⟩)

/-- The claim `m4`: let the entries lie in a complete normed space, and let the sums of the sizes of
finitely many entries have one common bound. -/
theorem certificate {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] (a : ℕ → ℕ → V)
    (hM : ∃ M : ℝ, ∀ F : Finset Place, ∑ p ∈ F, ‖a p.1.1 p.1.2‖ ≤ M) :
    -- then there is one `S`, and only one, such that
    ∃! S : V,
      -- every order in which one goes through all the places gives `S`, absolutely,
      (∀ σ : ℕ ≃ Place,
        Tendsto (fun n => ∑ i ∈ range n, a (σ i).1.1 (σ i).1.2) atTop (𝓝 S) ∧
        ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n, ‖a (σ i).1.1 (σ i).1.2‖) atTop (𝓝 L)) ∧
      -- all rows, and the sum of the row sums, converge absolutely, and rows first gives `S`,
      RowsGive a S ∧
      -- the same holds for the columns,
      RowsGive (fun k j => a j k) S ∧
      -- and if nothing of `ε` or more lies outside of `F₀`, every finite part that contains `F₀`
      -- is at most `2ε` away from `S`
      ∀ ε > 0, ∀ F₀, Holds a F₀ ε → ∀ F, F₀ ⊆ F → ‖∑ p ∈ F, a p.1.1 p.1.2 - S‖ ≤ 2 * ε := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨S, hS⟩ := exists_total hM
  have hM' : ∀ F : Finset Place, ∑ p ∈ F, ‖a p.1.2 p.1.1‖ ≤ M := fun F => by
    rw [← sum_mirror fun j k => ‖a j k‖]
    exact hM _
  refine ⟨S, ⟨fun σ => ⟨hS.order hM σ, ?_⟩, hS.rows hM, hS.mirror.rows hM', hS⟩,
    fun S' h => tendsto_nhds_unique (h.1 anOrder).1 (hS.order hM anOrder)⟩
  refine ⟨_, tendsto_atTop_ciSup (fun m n hmn => sum_le_sum_of_subset_of_nonneg
    (range_mono hmn) fun _ _ _ => norm_nonneg _) ⟨M, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  simp only
  rw [← sum_first σ fun p => ‖a p.1.1 p.1.2‖]
  exact hM _

end Arche.Developments.CoinsAndDebts.Claim4
