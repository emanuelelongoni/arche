import Mathlib
import Arche.Lessons.Percolation.Harris
import Arche.Lessons.Percolation.Junctions
import Arche.Lessons.Percolation.Rays
import Arche.Lessons.Percolation.Separation

/-! Step 1 of `NoInfinite`: if there is almost surely an infinite cluster, infinite paths leave a large
square in each of the four directions with a high probability. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Arms
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Symmetry Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.ContourCount Arche.Lessons.Percolation.Separation
open Arche.Lessons.Percolation.Paths Arche.Lessons.Percolation.Rays

variable {p : I}

lemma neighbours_finite (v : Pt) : (grid.neighborSet v).Finite := by
  refine (Set.finite_range fun i => v + vec i).subset fun w hw => ?_
  obtain ⟨i, rfl⟩ := exists_vec hw
  exact ⟨i, rfl⟩

/-- An infinite open path leaves `S` by an open edge from `s` to `t` with `(s, t) ∈ E` and never
returns to `S`. By König's lemma (`exists_path` below) this means that the connected part of `t` in the
open graph on the vertices outside of `S` is infinite. -/
def Arm (S : Set Pt) (E : Set (Pt × Pt)) (ω : grid.edgeSet → Bool) : Prop :=
  ∃ s ∈ S, ∃ t ∉ S, (s, t) ∈ E ∧ (openGraph ω).Adj s t ∧ (cluster (cut S ω) t).Infinite

/-- The infinite path that belongs to an arm. -/
lemma exists_path {S : Set Pt} {E : Set (Pt × Pt)} {ω : grid.edgeSet → Bool} (h : Arm S E ω) :
    ∃ f : ℕ → Pt, Function.Injective f ∧ f 0 ∈ S ∧ (f 0, f 1) ∈ E ∧ (∀ k, f (k + 1) ∉ S) ∧
      ∀ k, (openGraph ω).Adj (f k) (f (k + 1)) := by
  obtain ⟨s, hs, t, ht, e, a, inf⟩ := h
  obtain ⟨f, f0, inj, adj⟩ := exists_ray (H := openGraph (cut S ω))
    (fun u => (neighbours_finite u).subset fun w hw => hw.1) inf
  rw [openGraph_cut] at adj
  have out : ∀ k, f k ∉ S := fun k => (adj k).2.1
  let g : ℕ → Pt := fun k => Nat.casesOn k s f
  refine ⟨g, ?_, hs, ?_, out, ?_⟩
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (show f j ∈ S from (show s = f j from h) ▸ hs) (out j)
    · exact absurd (show f i ∈ S from (show f i = s from h) ▸ hs) (out i)
    · exact congrArg _ (inj h)
  · change (s, f 0) ∈ E; rwa [f0]
  · rintro (_ | k)
    · change (openGraph ω).Adj s (f 0); rwa [f0]
    · exact (adj k).1

lemma measurableSet_arm (S : Set Pt) (E : Set (Pt × Pt)) :
    MeasurableSet {ω : grid.edgeSet → Bool | Arm S E ω} := by
  have : {ω : grid.edgeSet → Bool | Arm S E ω} = ⋃ s, ⋃ _ : s ∈ S, ⋃ t, ⋃ _ : t ∉ S,
      ⋃ _ : (s, t) ∈ E, {ω | (openGraph ω).Adj s t} ∩ cut S ⁻¹' {ω | (cluster ω t).Infinite} := by
    ext ω
    simp only [Arm, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
  rw [this]
  exact .iUnion fun s => .iUnion fun _ => .iUnion fun t => .iUnion fun _ => .iUnion fun _ =>
    (measurableSet_adj s t).inter (measurable_cut S (measurableSet_infinite t))

lemma isUpperSet_arm (S : Set Pt) (E : Set (Pt × Pt)) :
    IsUpperSet {ω : grid.edgeSet → Bool | Arm S E ω} := by
  rintro ω ω' h ⟨s, hs, t, ht, e, a, inf⟩
  exact ⟨s, hs, t, ht, e, openGraph_mono h a, inf.mono (cluster_mono (cut_mono S h) t)⟩

/-- Turning maps arms to arms. -/
lemma arm_pull (φ : grid ≃g grid) {S : Set Pt} (hS : ∀ v, φ v ∈ S ↔ v ∈ S) {E F : Set (Pt × Pt)}
    (hE : ∀ s t, (φ s, φ t) ∈ F ↔ (s, t) ∈ E) (ω : grid.edgeSet → Bool) :
    Arm S E (pull φ ω) ↔ Arm S F ω := by
  have c := Junctions.cut_pull φ hS ω
  constructor
  · rintro ⟨s, hs, t, ht, e, a, inf⟩
    rw [c, infinite_pull] at inf
    exact ⟨φ s, (hS s).mpr hs, φ t, mt (hS t).mp ht, (hE s t).mpr e, (adj_pull φ ω s t).mpr a, inf⟩
  · rintro ⟨s, hs, t, ht, e, a, inf⟩
    obtain ⟨s, rfl⟩ := φ.surjective s
    obtain ⟨t, rfl⟩ := φ.surjective t
    refine ⟨s, (hS s).mp hs, t, mt (hS t).mpr ht, (hE s t).mp e, (adj_pull φ ω s t).mp a, ?_⟩
    rwa [c, infinite_pull]

/-- Four classes of exits of `S` that are permuted by turning. If an infinite cluster meets `S` with a
probability larger than `1 - (1/8)^4`, each class has an arm with a probability larger than `7/8`, by
Harris's inequality. -/
theorem arms_large {S : Set Pt} (fS : S.Finite) (φ : grid ≃g grid) (hS : ∀ v, φ v ∈ S ↔ v ∈ S)
    (E : Fin 4 → Set (Pt × Pt)) (hE : ∀ i s t, (φ s, φ t) ∈ E (i + 1) ↔ (s, t) ∈ E i)
    (cover : ∀ s ∈ S, ∀ t ∉ S, grid.Adj s t → ∃ i, (s, t) ∈ E i)
    (large : 1 - (1 / 8 : ℝ) ^ 4 <
      (law grid.edgeSet p).real {ω | ∃ v ∈ S, (cluster ω v).Infinite}) (i : Fin 4) :
    7 / 8 < (law grid.edgeSet p).real {ω | Arm S (E i) ω} := by
  have next : ∀ i, (law grid.edgeSet p).real {ω | Arm S (E (i + 1)) ω} =
      (law grid.edgeSet p).real {ω | Arm S (E i) ω} := fun i => by
    have := law_pull φ p (measurableSet_arm S (E i))
    simp only [mem_ofPred_eq, arm_pull φ hS (hE i)] at this
    exact congrArg ENNReal.toReal this
  have same : ∀ i, (law grid.edgeSet p).real {ω | Arm S (E i) ω} =
      (law grid.edgeSet p).real {ω | Arm S (E 0) ω} := by
    intro i
    fin_cases i
    exacts [rfl, next 0, (next 1).trans (next 0), (next 2).trans ((next 1).trans (next 0))]
  have h := Harris.same_probability (p := p) (k := 4) (by norm_num) (fun i => measurableSet_arm S (E i))
    (fun i => isUpperSet_arm S (E i)) same rfl
  set u := (law grid.edgeSet p).real (⋃ i, {ω | Arm S (E i) ω})
  have le : (law grid.edgeSet p).real {ω | ∃ v ∈ S, (cluster ω v).Infinite} ≤ u := by
    refine measureReal_mono ?_
    rintro ω ⟨v, hv, inf⟩
    obtain ⟨s, hs, t, ht, a, -, inf⟩ := exists_arm fS neighbours_finite hv inf
    obtain ⟨i, hi⟩ := cover s hs t ht a.1
    exact mem_iUnion.mpr ⟨i, s, hs, t, ht, hi, a, inf⟩
  have u1 : u ≤ 1 := measureReal_le_one
  have small : (1 - u) ^ (1 / (4 : ℕ) : ℝ) < 1 / 8 := by
    have := Real.rpow_lt_rpow (sub_nonneg.mpr u1) (by linarith : 1 - u < (1 / 8 : ℝ) ^ 4)
      (by norm_num : (0 : ℝ) < 1 / (4 : ℕ))
    rwa [one_div ((4 : ℕ) : ℝ), Real.pow_rpow_inv_natCast (by norm_num) (by norm_num), ← one_div] at this
  rw [same i]
  linarith

/-- The probability that an infinite cluster meets the `n`-th of growing sets tends to `1`. -/
lemma eventually_large {S : ℕ → Set Pt} (mono : Monotone S) (all : ∀ v, ∃ n, v ∈ S n)
    (h : law grid.edgeSet p {ω | Percolates ω} = 1) :
    ∀ᶠ n in atTop, 1 - (1 / 8 : ℝ) ^ 4 <
      (law grid.edgeSet p).real {ω | ∃ v ∈ S n, (cluster ω v).Infinite} := by
  have e : (⋃ n, {ω : grid.edgeSet → Bool | ∃ v ∈ S n, (cluster ω v).Infinite}) =
      {ω | Percolates ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, v, -, i⟩; exact ⟨v, i⟩
    · rintro ⟨v, i⟩
      obtain ⟨n, hn⟩ := all v
      exact ⟨n, v, hn, i⟩
  have t := tendsto_measure_iUnion_atTop (μ := law grid.edgeSet p)
    (s := fun n => {ω : grid.edgeSet → Bool | ∃ v ∈ S n, (cluster ω v).Infinite})
    fun m n l ω ⟨v, hv, i⟩ => ⟨v, mono l hv, i⟩
  rw [e, h] at t
  have r := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
  exact r.eventually (lt_mem_nhds (by norm_num))

/-! ### The two squares -/

/-- Turning by a right angle around `(0, 0)`. -/
def turn : grid ≃g grid where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := fun {u v} => by
    change |-u.2 - -v.2| + |u.1 - v.1| = 1 ↔ |u.1 - v.1| + |u.2 - v.2| = 1
    rw [neg_sub_neg, abs_sub_comm v.2, add_comm]

/-- The exits to the right, up, to the left and down. -/
def exits (i : Fin 4) : Set (Pt × Pt) := {e | e.2 = e.1 + vec i}

/-- Step 1 for the open paths. -/
lemma open_arms {n : ℕ} (large : 1 - (1 / 8 : ℝ) ^ 4 <
    (law grid.edgeSet p).real {ω | ∃ v ∈ square n, (cluster ω v).Infinite}) (i : Fin 4) :
    7 / 8 < (law grid.edgeSet p).real {ω | Arm (square n) (exits i) ω} := by
  refine arms_large (Crossings.finite_square n) turn (fun v => ?_) exits (fun i s t => ?_)
    (fun s _ t _ a => exists_vec a) large i
  · change |-v.2| ≤ n ∧ |v.1| ≤ n ↔ |v.1| ≤ n ∧ |v.2| ≤ n
    rw [abs_neg]; exact and_comm
  · have : turn s + vec (i + 1) = turn (s + vec i) := by
      change ((-s.2, s.1) : Pt) + vec (i + 1) = (-(s + vec i).2, (s + vec i).1)
      fin_cases i <;> ext <;> simp [vec] <;> ring
    change turn t = turn s + vec (i + 1) ↔ t = s + vec i
    rw [this]; exact turn.injective.eq_iff

/-- Turning by a right angle around the centre of `S*`, which is the point `(0, 0)`. -/
def dualTurn : dual ≃g dual where
  toFun v := (-v.2 - 1, v.1)
  invFun v := (v.2, -v.1 - 1)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := fun {u v} => by
    change |-u.2 - 1 - (-v.2 - 1)| + |u.1 - v.1| = 1 ↔ |u.1 - v.1| + |u.2 - v.2| = 1
    rw [sub_sub_sub_cancel_right, neg_sub_neg, abs_sub_comm v.2, add_comm]

/-- The right, the upper, the left and the lower part of the border of `S*`: each corner belongs to
exactly one of them. -/
def part (n : ℕ) : Fin 4 → Set Pt :=
  ![{c | c.1 = n ∧ c.2 ≠ -(n : ℤ) - 1}, {c | c.2 = n ∧ c.1 ≠ n}, {c | c.1 = -(n : ℤ) - 1 ∧ c.2 ≠ n},
    {c | c.2 = -(n : ℤ) - 1 ∧ c.1 ≠ -(n : ℤ) - 1}]

/-- Step 1 for the dual paths. -/
lemma dual_arms {n : ℕ} (large : 1 - (1 / 8 : ℝ) ^ 4 <
    (law dual.edgeSet p).real {ω | ∃ v ∈ dualSquare n, (cluster ω v).Infinite}) (i : Fin 4) :
    7 / 8 < (law dual.edgeSet p).real {ω | Arm (dualSquare n) {e | e.1 ∈ part n i} ω} := by
  have fin : (dualSquare n).Finite := by
    refine ((Set.finite_Icc (-(n : ℤ) - 1) n).prod (Set.finite_Icc (-(n : ℤ) - 1) n)).subset ?_
    rintro v ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  refine arms_large fin dualTurn (fun v => ?_) (fun i => {e | e.1 ∈ part n i}) (fun i s t => ?_)
    (fun s hs t ht a => ?_) large i
  · change (-(n : ℤ) - 1 ≤ -v.2 - 1 ∧ -v.2 - 1 ≤ n ∧ -(n : ℤ) - 1 ≤ v.1 ∧ v.1 ≤ n) ↔
      (-(n : ℤ) - 1 ≤ v.1 ∧ v.1 ≤ n ∧ -(n : ℤ) - 1 ≤ v.2 ∧ v.2 ≤ n)
    omega
  · change ((-s.2 - 1, s.1) : Pt) ∈ part n (i + 1) ↔ s ∈ part n i
    fin_cases i <;> simp [part] <;> omega
  · obtain ⟨i, rfl⟩ := exists_vec a
    simp only [dualSquare, mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hs ht
    have : s ∈ part n 0 ∨ s ∈ part n 1 ∨ s ∈ part n 2 ∨ s ∈ part n 3 := by
      simp only [part, Matrix.cons_val, mem_ofPred_eq]
      fin_cases i <;> simp [vec] at ht <;> omega
    rcases this with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

end Arche.Lessons.Percolation.Arms
