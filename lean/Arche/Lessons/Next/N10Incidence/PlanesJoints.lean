import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! geo.incidence.eg-planes-joints: planes in space whose lines make many joints. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.PlanesJoints

abbrev Pt := Fin 3 → ℝ

/-- The line through `x` with the direction `v`. -/
def lineThrough (x v : Pt) : Set Pt := Set.range fun t : ℝ => x + t • v

/-- A line of the space. -/
def IsLine (ℓ : Set Pt) : Prop := ∃ x v, v ≠ 0 ∧ ℓ = lineThrough x v

/-- A joint of a set of lines: a point on three of them with linearly independent directions. -/
def joints (𝓛 : Set (Set Pt)) : Set Pt :=
  {x | ∃ v : Fin 3 → Pt, LinearIndependent ℝ v ∧ ∀ m, lineThrough x (v m) ∈ 𝓛}

/-- The plane `x + i y + i² z = i³`. -/
def E (i : ℕ) : Set Pt := {p | p 0 + i * p 1 + (i : ℝ) ^ 2 * p 2 = (i : ℝ) ^ 3}

/-- The lines in which two of the planes `E 1, …, E k` meet. -/
def lines (k : ℕ) : Set (Set Pt) := {ℓ | ∃ i ∈ Icc 1 k, ∃ j ∈ Icc 1 k, i ≠ j ∧ ℓ = E i ∩ E j}

/-! ### The planes -/

lemma cast_ne {i j : ℕ} (h : i ≠ j) : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)

/-- Any three of the planes have exactly one common point: the determinant is that of Vandermonde. -/
lemma three {i j l : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃! p, p ∈ E i ∧ p ∈ E j ∧ p ∈ E l := by
  let c : Fin 3 → ℝ := ![i, j, l]
  let M := Matrix.vandermonde c
  have hc : Function.Injective c := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [c, eq_comm]
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc))
  have eqn : ∀ p : Pt, (p ∈ E i ∧ p ∈ E j ∧ p ∈ E l) ↔ M.mulVec p = fun a => c a ^ 3 := by
    intro p
    rw [funext_iff]
    simp [Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, c,
      Matrix.vandermonde_apply, E]
  simp only [eqn]
  exact Function.Bijective.existsUnique
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hM, Matrix.mulVec_surjective_iff_isUnit.mpr hM⟩ _

/-- The polynomial `T³ - z T² - y T - x`. -/
def poly (p : Pt) : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C (p 2) * Polynomial.X ^ 2 - Polynomial.C (p 1) * Polynomial.X -
    Polynomial.C (p 0)

/-- No four planes have a common point: their numbers are zeros of a polynomial of degree three. -/
lemma at_most_three (p : Pt) (s : Finset ℕ) (h : ∀ i ∈ s, p ∈ E i) : s.card ≤ 3 := by
  have hd : (poly p).natDegree = 3 := by unfold poly; compute_degree!
  have h0 : poly p ≠ 0 := fun h => by rw [h] at hd; simp at hd
  rw [← card_image_of_injective s (Nat.cast_injective (R := ℝ)), ← hd]
  refine Polynomial.card_le_degree_of_subset_roots fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_val.mp hx)
  rw [Polynomial.mem_roots h0, Polynomial.IsRoot.def]
  have := h i hi
  simp only [E, Set.mem_ofPred_eq] at this
  simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  linarith

/-! ### The lines -/

/-- The direction of `E i ∩ E j`. -/
def dir (i j : ℕ) : Pt := ![(i : ℝ) * j, -((i : ℝ) + j), 1]

lemma dir_ne (i j : ℕ) : dir i j ≠ 0 := fun h => by simpa [dir] using congrFun h 2

/-- If `x` lies in two planes, these meet in the line through `x` with the direction `dir i j`. -/
lemma meet {i j : ℕ} (hij : i ≠ j) {x : Pt} (hi : x ∈ E i) (hj : x ∈ E j) :
    E i ∩ E j = lineThrough x (dir i j) := by
  have hc := cast_ne hij
  simp only [E, Set.mem_ofPred_eq] at hi hj
  ext p
  simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, lineThrough, Set.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : p 1 = x 1 - (p 2 - x 2) * (i + j) := by
      apply mul_left_cancel₀ hc; linear_combination h1 - h2 - hi + hj
    refine ⟨p 2 - x 2, funext fun a => ?_⟩
    fin_cases a
    · simp [dir]; rw [e1] at h1; linear_combination hi - h1
    · simp [dir]; linear_combination -e1
    · simp [dir]
  · rintro ⟨t, rfl⟩
    simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by linear_combination hi, by linear_combination hj⟩

/-- Two of the planes have a common point. -/
lemma two {i j : ℕ} (hij : i ≠ j) : ∃ x, x ∈ E i ∧ x ∈ E j := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ({i, j} : Finset ℕ)
  simp only [mem_insert, mem_singleton, not_or] at hl
  obtain ⟨x, ⟨h1, h2, _⟩, _⟩ := three hij (Ne.symm hl.1) (Ne.symm hl.2)
  exact ⟨x, h1, h2⟩

lemma meet_isLine {i j : ℕ} (hij : i ≠ j) : IsLine (E i ∩ E j) := by
  obtain ⟨x, hi, hj⟩ := two hij
  exact ⟨x, _, dir_ne i j, meet hij hi hj⟩

/-- No line lies in three planes, since these have only one common point. -/
lemma not_in_third {i j l : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ E i ∩ E j ⊆ E l := by
  intro h
  obtain ⟨x, hi, hj⟩ := two hij
  have hx : x + (1 : ℝ) • dir i j ∈ E i ∩ E j := by rw [meet hij hi hj]; exact ⟨1, rfl⟩
  have := (three hij hil hjl).unique ⟨hi, hj, h ⟨hi, hj⟩⟩ ⟨hx.1, hx.2, h hx⟩
  exact dir_ne i j (by simpa using this)

/-- The numbers of the planes that contain a set. -/
def above (k : ℕ) (ℓ : Set Pt) : Finset ℕ := (Icc 1 k).filter fun i => ℓ ⊆ E i

lemma above_meet {k i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 k) (hij : i ≠ j) :
    above k (E i ∩ E j) = {i, j} := by
  ext l
  simp only [above, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    by_contra! hl
    exact not_in_third hij hl.1.symm hl.2.symm h
  · rintro (rfl | rfl)
    · exact ⟨hi, Set.inter_subset_left⟩
    · exact ⟨hj, Set.inter_subset_right⟩

/-- Different pairs give different lines, so the lines are as many as the pairs. -/
lemma lines_card (k : ℕ) : (lines k).Finite ∧ (lines k).ncard = k.choose 2 := by
  have b : Set.BijOn (above k) (lines k) ((Icc 1 k).powersetCard 2 : Finset (Finset ℕ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, hi, j, hj, hij, rfl⟩
      rw [above_meet hi hj hij, mem_coe, mem_powersetCard]
      exact ⟨by simp [insert_subset_iff, hi, hj] , card_pair hij⟩
    · rintro _ ⟨i, hi, j, hj, hij, rfl⟩ _ ⟨a, ha, c, hc, hac, rfl⟩ e
      rw [above_meet hi hj hij, above_meet ha hc hac] at e
      have : ∀ a b : ℕ, E a ∩ E b = {x | ∀ i ∈ ({a, b} : Finset ℕ), x ∈ E i} := fun a b => by
        ext; simp
      rw [this, this, e]
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_coe.mp hs)
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h2
      exact ⟨_, ⟨i, h1 (by simp), j, h1 (by simp), hij, rfl⟩,
        above_meet (h1 (by simp)) (h1 (by simp)) hij⟩
  refine ⟨b.finite_iff_finite.mpr (finite_toSet _), ?_⟩
  rw [b.ncard_eq, Set.ncard_coe_finset, card_powersetCard,
    Nat.card_Icc, Nat.add_sub_cancel]

/-! ### The joints -/

/-- The three directions at the common point of three planes are independent. A plane `a ⬝ v = 0`
that contained them would be parallel to `E i` and to `E j`. -/
lemma dir_independent {i j l : ℕ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    LinearIndependent ℝ ![dir i j, dir i l, dir j l] := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![dir i j, dir i l, dir j l]
  change LinearIndependent ℝ M.row
  rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨a, ha, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  have h3 := congrFun h 2
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, dir] at h1 h2 h3
  -- parallel to `E i`
  have i1 : a 1 = i * a 0 := by
    apply mul_left_cancel₀ (cast_ne hjl); linear_combination h2 - h1
  have i2 : a 2 = i ^ 2 * a 0 := by linear_combination h1 + (i + j) * i1
  -- parallel to `E j`
  have j1 : a 1 = j * a 0 := by
    apply mul_left_cancel₀ (cast_ne hil); linear_combination h3 - h1
  have a0 : a 0 = 0 := by
    apply (mul_eq_zero.mp (_ : ((i : ℝ) - j) * a 0 = 0)).resolve_left (cast_ne hij)
    linear_combination j1 - i1
  apply ha
  funext m
  fin_cases m
  · exact a0
  · simpa [a0] using i1
  · simpa [a0] using i2

/-- The numbers of the planes through a point. -/
def through (k : ℕ) (x : Pt) : Finset ℕ := (Icc 1 k).filter fun i => x ∈ E i

/-- The common point of three planes is a joint. -/
lemma isJoint {k i j l : ℕ} (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 k) (hl : l ∈ Icc 1 k)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {x : Pt} (h1 : x ∈ E i) (h2 : x ∈ E j)
    (h3 : x ∈ E l) : x ∈ joints (lines k) := by
  refine ⟨_, dir_independent hij hil hjl, fun m => ?_⟩
  fin_cases m
  · exact ⟨i, hi, j, hj, hij, (meet hij h1 h2).symm⟩
  · exact ⟨i, hi, l, hl, hil, (meet hil h1 h3).symm⟩
  · exact ⟨j, hj, l, hl, hjl, (meet hjl h2 h3).symm⟩

lemma self_mem (x v : Pt) : x ∈ lineThrough x v := ⟨0, by simp⟩

/-- Independent directions at one point belong to different lines. -/
lemma lines_ne {x : Pt} {v : Fin 3 → Pt} (hv : LinearIndependent ℝ v) :
    lineThrough x (v 0) ≠ lineThrough x (v 1) := by
  intro e
  have : x + v 0 ∈ lineThrough x (v 1) := e ▸ ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := this
  have ht : t • v 1 = v 0 := add_left_cancel ht
  have h := Fintype.linearIndependent_iff.mp hv ![1, -t, 0] (by
    simp [Fin.sum_univ_three, ht]) 0
  simp at h

/-- A joint lies on exactly three of the planes: two of its lines have different pairs, and no four
planes have a common point. -/
lemma joint_three {k : ℕ} {x : Pt} (h : x ∈ joints (lines k)) : (through k x).card = 3 := by
  obtain ⟨v, hv, hl⟩ := h
  refine le_antisymm (at_most_three x _ fun i hi => (mem_filter.mp hi).2) ?_
  by_contra! lt
  obtain ⟨i, hi, j, hj, hij, e⟩ := hl 0
  obtain ⟨a, ha, b, hb, hab, f⟩ := hl 1
  have mi : x ∈ E i ∩ E j := e ▸ self_mem _ _
  have ma : x ∈ E a ∩ E b := f ▸ self_mem _ _
  have s1 : ({i, j} : Finset ℕ) = through k x := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, through, mem_filter, mi.1, mi.2, mem_Icc.mp hi, mem_Icc.mp hj])
    (by rw [card_pair hij]; omega)
  have s2 : ({a, b} : Finset ℕ) = through k x := eq_of_subset_of_card_le
    (by simp [insert_subset_iff, through, mem_filter, ma.1, ma.2, mem_Icc.mp ha, mem_Icc.mp hb])
    (by rw [card_pair hab]; omega)
  have : ∀ a b : ℕ, E a ∩ E b = {x | ∀ i ∈ ({a, b} : Finset ℕ), x ∈ E i} := fun a b => by
    ext; simp
  exact lines_ne hv (by rw [e, f, this, this, s1, s2])

/-- So the joints are as many as the triples of planes. -/
lemma joints_card (k : ℕ) :
    (joints (lines k)).Finite ∧ (joints (lines k)).ncard = k.choose 3 := by
  have b : Set.BijOn (through k) (joints (lines k))
      ((Icc 1 k).powersetCard 3 : Finset (Finset ℕ)) := by
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · exact mem_coe.mpr (mem_powersetCard.mpr ⟨filter_subset _ _, joint_three hx⟩)
    · intro x hx y _ e
      obtain ⟨i, j, l, hij, hil, hjl, s⟩ := card_eq_three.mp (joint_three hx)
      have mx : ∀ m ∈ ({i, j, l} : Finset ℕ), x ∈ E m := fun m hm =>
        (mem_filter.mp (s ▸ hm : m ∈ through k x)).2
      have my : ∀ m ∈ ({i, j, l} : Finset ℕ), y ∈ E m := fun m hm =>
        (mem_filter.mp ((e.symm.trans s) ▸ hm : m ∈ through k y)).2
      exact (three hij hil hjl).unique
        ⟨mx i (by simp), mx j (by simp), mx l (by simp)⟩
        ⟨my i (by simp), my j (by simp), my l (by simp)⟩
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_coe.mp hs)
      obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := card_eq_three.mp h2
      obtain ⟨x, ⟨hi, hj, hl⟩, _⟩ := three hij hil hjl
      have jx := isJoint (h1 (by simp)) (h1 (by simp)) (h1 (by simp)) hij hil hjl hi hj hl
      refine ⟨x, jx, (eq_of_subset_of_card_le (fun m hm => ?_) ?_).symm⟩
      · refine mem_filter.mpr ⟨h1 hm, ?_⟩
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      · rw [joint_three jx, h2]
  refine ⟨b.finite_iff_finite.mpr (finite_toSet _), ?_⟩
  rw [b.ncard_eq, Set.ncard_coe_finset, card_powersetCard,
    Nat.card_Icc, Nat.add_sub_cancel]

/-! ### The numbers -/

lemma choose_two (k : ℕ) : ((k.choose 2 : ℕ) : ℝ) = k * (k - 1) / 2 := Nat.cast_choose_two ℝ k

lemma choose_three (k : ℕ) : ((k.choose 3 : ℕ) : ℝ) = k * (k - 1) * (k - 2) / 6 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 2, Nat.cast_add, ih, choose_two]; push_cast; ring

lemma const : (1 / 6 : ℝ) * 2 ^ (3 / 2 : ℝ) = √2 / 3 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

/-- The quotient tends to `√2 / 3`. -/
lemma quotient_tendsto : Filter.Tendsto
    (fun k : ℕ => ((k.choose 3 : ℕ) : ℝ) / ((k.choose 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    Filter.atTop (nhds (√2 / 3)) := by
  have inv : Filter.Tendsto (fun k : ℕ => 1 / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have l : Filter.Tendsto (fun k : ℕ => (1 - 1 / (k : ℝ)) * (1 - 2 * (1 / (k : ℝ))) / 6 /
      ((1 - 1 / (k : ℝ)) / 2) ^ (3 / 2 : ℝ)) Filter.atTop
      (nhds ((1 - 0) * (1 - 2 * 0) / 6 / ((1 - 0) / 2) ^ (3 / 2 : ℝ))) := by
    have one := inv.const_sub 1
    refine Filter.Tendsto.div ((one.mul ((inv.const_mul 2).const_sub 1)).div_const 6)
      ((one.div_const 2).rpow_const (Or.inl (by norm_num))) ?_
    positivity
  have c : ((1 - 0) * (1 - 2 * 0) / 6 / ((1 - 0) / 2) ^ (3 / 2 : ℝ) : ℝ) = √2 / 3 := by
    rw [← const, sub_zero, Real.div_rpow one_pos.le two_pos.le, Real.one_rpow]
    norm_num
  rw [c] at l
  refine l.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have h1 : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one k0]; linarith
  rw [choose_three, choose_two]
  have p : ((k : ℝ) * (k - 1) / 2) ^ (3 / 2 : ℝ) = k ^ 3 * ((1 - 1 / (k : ℝ)) / 2) ^ (3 / 2 : ℝ) := by
    rw [show (k : ℝ) * (k - 1) / 2 = k ^ 2 * ((1 - 1 / (k : ℝ)) / 2) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (k : ℝ) 2,
      ← Real.rpow_mul k0.le, ← Real.rpow_natCast (k : ℝ) 3]
    norm_num
  rw [p, show (k : ℝ) * (k - 1) * (k - 2) / 6 =
    k ^ 3 * ((1 - 1 / (k : ℝ)) * (1 - 2 * (1 / (k : ℝ))) / 6) by field_simp]
  rw [mul_div_mul_left _ _ (by positivity)]

/-! ### The cubic grid -/

/-- The points with coordinates in `1, …, n`. -/
def grid (n : ℕ) : Set Pt := {x | ∀ a, ∃ m ∈ Icc 1 n, x a = m}

/-- The unit vector of an axis. -/
def ax (a : Fin 3) : Pt := Pi.single a 1

/-- The lines through the points of the grid in the directions of the axes. -/
def gridLines (n : ℕ) : Set (Set Pt) := {ℓ | ∃ a, ∃ x ∈ grid n, ℓ = lineThrough x (ax a)}

/-- The line with the direction `a` on which the next two coordinates are `u` and `w`. -/
def axis (z : Fin 3 × ℕ × ℕ) : Set Pt := {p | p (z.1 + 1) = z.2.1 ∧ p (z.1 + 2) = z.2.2}

lemma axis_eq (a : Fin 3) (x : Pt) {u w : ℕ} (hu : x (a + 1) = u) (hw : x (a + 2) = w) :
    lineThrough x (ax a) = axis (a, u, w) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    fin_cases a <;> simp_all [axis, ax]
  · rintro ⟨h1, h2⟩
    refine ⟨p a - x a, funext fun b => ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [ax]

lemma axis_inj : Function.Injective axis := by
  rintro ⟨a, u, w⟩ ⟨b, r, s⟩ h
  let p : Pt := fun c => if c = a + 1 then u else if c = a + 2 then w else 0
  have hp : p ∈ axis (a, u, w) := by fin_cases a <;> simp [axis, p]
  have hq : p + ax a ∈ axis (a, u, w) := by fin_cases a <;> simp [axis, p, ax]
  rw [h] at hp hq
  have ab : a = b := by
    by_contra hne
    have q1 := hq.1; have q2 := hq.2; have p1 := hp.1; have p2 := hp.2
    simp only [Pi.add_apply] at q1 q2 p1 p2
    rw [p1] at q1; rw [p2] at q2
    fin_cases a <;> fin_cases b <;> simp_all [ax]
  subst ab
  have p1 := hp.1; have p2 := hp.2
  have : u = r ∧ w = s := by
    fin_cases a <;> simp [p] at p1 p2 <;> exact ⟨by exact_mod_cast p1, by exact_mod_cast p2⟩
  rw [this.1, this.2]

lemma gridLines_eq (n : ℕ) :
    gridLines n = ((univ ×ˢ (Icc 1 n ×ˢ Icc 1 n)).image axis : Finset (Set Pt)) := by
  ext ℓ
  simp only [gridLines, Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_product,
    mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, x, hx, rfl⟩
    obtain ⟨u, hu, e⟩ := hx (a + 1)
    obtain ⟨w, hw, f⟩ := hx (a + 2)
    exact ⟨a, u, w, ⟨hu, hw⟩, (axis_eq a x e f).symm⟩
  · rintro ⟨a, u, w, ⟨hu, hw⟩, rfl⟩
    refine ⟨a, fun c => if c = a + 1 then (u : ℝ) else w, fun c => ?_, ?_⟩
    · by_cases h : c = a + 1
      · exact ⟨u, hu, by simp [h]⟩
      · exact ⟨w, hw, by simp [h]⟩
    · exact (axis_eq a _ (by simp) (by fin_cases a <;> simp)).symm

/-- The grid has `3 n²` lines. -/
lemma gridLines_card (n : ℕ) : (gridLines n).ncard = 3 * n ^ 2 := by
  rw [gridLines_eq, Set.ncard_coe_finset, card_image_of_injective _ axis_inj]
  simp [sq]

/-- The joints are exactly the points of the grid. -/
lemma grid_joints (n : ℕ) : joints (gridLines n) = grid n := by
  ext x
  constructor
  · rintro ⟨v, hv, h⟩ c
    -- two of the lines have different directions, and one of them is not that of `c`
    have key : ∀ m, ∃ a : Fin 3, ∃ u ∈ Icc 1 n, ∃ w ∈ Icc 1 n,
        lineThrough x (v m) = axis (a, u, w) := by
      intro m
      obtain ⟨a, y, hy, e⟩ := h m
      obtain ⟨u, hu, f⟩ := hy (a + 1)
      obtain ⟨w, hw, g⟩ := hy (a + 2)
      exact ⟨a, u, hu, w, hw, e.trans (axis_eq a y f g)⟩
    have coord : ∀ m, ∀ a : Fin 3, ∀ u ∈ Icc 1 n, ∀ w ∈ Icc 1 n,
        lineThrough x (v m) = axis (a, u, w) → c ≠ a → ∃ m ∈ Icc 1 n, x c = m := by
      intro m a u hu w hw e hc
      have mem : x ∈ axis (a, u, w) := e ▸ self_mem _ _
      have : c = a + 1 ∨ c = a + 2 := by clear mem hu hw e; revert a c; decide
      rcases this with rfl | rfl
      · exact ⟨u, hu, mem.1⟩
      · exact ⟨w, hw, mem.2⟩
    obtain ⟨a, u, hu, w, hw, e⟩ := key 0
    obtain ⟨b, r, hr, s, hs, f⟩ := key 1
    by_cases hc : c = a
    · refine coord 1 b r hr s hs f fun hb => lines_ne (x := x) hv ?_
      have ab : a = b := hc.symm.trans hb
      subst ab
      have m0 : x ∈ axis (a, u, w) := e ▸ self_mem _ _
      have m1 : x ∈ axis (a, r, s) := f ▸ self_mem _ _
      have ur : u = r := by exact_mod_cast m0.1.symm.trans m1.1
      have ws : w = s := by exact_mod_cast m0.2.symm.trans m1.2
      rw [e, f, ur, ws]
    · exact coord 0 a u hu w hw e hc
  · intro hx
    refine ⟨ax, ?_, fun a => ⟨a, x, hx, rfl⟩⟩
    convert (Pi.basisFun ℝ (Fin 3)).linearIndependent using 1
    funext a
    simp [ax]

/-- The grid has `n³` points. -/
lemma grid_card (n : ℕ) : (grid n).ncard = n ^ 3 := by
  have e : grid n = ((Fintype.piFinset fun _ : Fin 3 => Icc 1 n).image
      fun (f : Fin 3 → ℕ) a => (f a : ℝ) : Finset Pt) := by
    ext x
    simp only [grid, Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, Fintype.mem_piFinset]
    constructor
    · intro h
      choose f hf e using h
      exact ⟨f, hf, funext fun a => (e a).symm⟩
    · rintro ⟨f, hf, rfl⟩ a
      exact ⟨f a, hf a, rfl⟩
  rw [e, Set.ncard_coe_finset, card_image_of_injective]
  · simp
  · intro f g h
    exact funext fun a => Nat.cast_injective (R := ℝ) (congrFun h a)

lemma grid_quotient {n : ℕ} (hn : 1 ≤ n) :
    ((n ^ 3 : ℕ) : ℝ) / ((3 * n ^ 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 3 ^ (-(3 / 2) : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_mul n0.le, ← Real.rpow_natCast (n : ℝ) 3, Real.rpow_neg (by norm_num)]
  norm_num
  field_simp

/-- `3^{-3/2}` is less than half of `√2 / 3`. -/
lemma less_than_half : (3 : ℝ) ^ (-(3 / 2) : ℝ) < √2 / 3 / 2 := by
  have h : ((3 : ℝ) ^ (-(3 / 2) : ℝ)) ^ 2 = 1 / 27 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [h, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- geo.incidence.eg-planes-joints. For `k ≥ 3` and the planes `E 1, …, E k`: three have exactly
one common point, four have none, two meet in a line, and the lines of two pairs meet only if the
pairs have a common plane. There are `k (k-1) / 2` lines. The joints are exactly the common points
of three planes, each joint lies on exactly three planes, and there are `k (k-1) (k-2) / 6`. For
`k = 5` both numbers are `10`. The quotient of the joints by `L^(3/2)` tends to
`2^(3/2) / 6 = √2 / 3`; for the lines of a cubic grid it is `3^(-3/2)`, less than half of this. -/
theorem planes_joints :
    (∀ k : ℕ, 3 ≤ k →
      (∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 k, ∀ l ∈ Icc 1 k, i ≠ j → i ≠ l → j ≠ l →
        ∃! p, p ∈ E i ∧ p ∈ E j ∧ p ∈ E l) ∧
      (∀ s ⊆ Icc 1 k, s.card = 4 → ¬ ∃ p, ∀ i ∈ s, p ∈ E i) ∧
      (∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 k, i ≠ j → IsLine (E i ∩ E j)) ∧
      (∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 k, ∀ a ∈ Icc 1 k, ∀ b ∈ Icc 1 k, i ≠ j → a ≠ b →
        ((E i ∩ E j) ∩ (E a ∩ E b)).Nonempty → i = a ∨ i = b ∨ j = a ∨ j = b) ∧
      ((lines k).Finite ∧ ((lines k).ncard : ℝ) = k * (k - 1) / 2) ∧
      joints (lines k) = {p | ∃ i ∈ Icc 1 k, ∃ j ∈ Icc 1 k, ∃ l ∈ Icc 1 k,
        i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ p ∈ E i ∧ p ∈ E j ∧ p ∈ E l} ∧
      (∀ p ∈ joints (lines k), ((Icc 1 k).filter fun i => p ∈ E i).card = 3) ∧
      (joints (lines k)).Finite ∧
        ((joints (lines k)).ncard : ℝ) = k * (k - 1) * (k - 2) / 6) ∧
    ((lines 5).ncard = 10 ∧ (joints (lines 5)).ncard = 10) ∧
    Filter.Tendsto (fun k => ((joints (lines k)).ncard : ℝ) / ((lines k).ncard : ℝ) ^ (3 / 2 : ℝ))
      Filter.atTop (nhds (1 / 6 * 2 ^ (3 / 2 : ℝ))) ∧
    (1 / 6 : ℝ) * 2 ^ (3 / 2 : ℝ) = √2 / 3 ∧
    (∀ n : ℕ, 1 ≤ n → (gridLines n).ncard = 3 * n ^ 2 ∧ joints (gridLines n) = grid n ∧
      (joints (gridLines n)).ncard = n ^ 3 ∧
      ((joints (gridLines n)).ncard : ℝ) / ((gridLines n).ncard : ℝ) ^ (3 / 2 : ℝ) =
        3 ^ (-(3 / 2) : ℝ)) ∧
    (3 : ℝ) ^ (-(3 / 2) : ℝ) < √2 / 3 / 2 := by
  refine ⟨fun k _ => ⟨fun i _ j _ l _ => three, ?_, fun i _ j _ => meet_isLine, ?_, ?_, ?_,
    fun p => joint_three, (joints_card k).1, ?_⟩, ?_, ?_, const, fun n hn => ?_, less_than_half⟩
  · rintro s _ h ⟨p, hp⟩
    have := at_most_three p s hp
    omega
  · rintro i _ j _ a _ b _ hij hab ⟨p, ⟨h1, h2⟩, h3, h4⟩
    by_contra! h
    have := at_most_three p {i, j, a, b} (by simp [h1, h2, h3, h4])
    rw [card_insert_of_notMem (by simp [hij, h.1, h.2.1]),
      card_insert_of_notMem (by simp [h.2.2.1, h.2.2.2]), card_pair hab] at this
    omega
  · rw [(lines_card k).2, choose_two]; exact ⟨(lines_card k).1, rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, j, l, hij, hil, hjl, s⟩ := card_eq_three.mp (joint_three hx)
      have m : ∀ m ∈ ({i, j, l} : Finset ℕ), m ∈ Icc 1 k ∧ x ∈ E m := fun m hm =>
        mem_filter.mp (s ▸ hm : m ∈ through k x)
      have mi := m i (by simp); have mj := m j (by simp); have ml := m l (by simp)
      exact ⟨i, mi.1, j, mj.1, l, ml.1, hij, hil, hjl, mi.2, mj.2, ml.2⟩
    · rintro ⟨i, hi, j, hj, l, hl, hij, hil, hjl, h1, h2, h3⟩
      exact isJoint hi hj hl hij hil hjl h1 h2 h3
  · rw [(joints_card k).2, choose_three]
  · rw [(lines_card 5).2, (joints_card 5).2]; decide
  · simp only [(lines_card _).2, (joints_card _).2]
    rw [const]; exact quotient_tendsto
  · rw [grid_joints, gridLines_card, grid_card]
    exact ⟨rfl, rfl, rfl, grid_quotient hn⟩

end Arche.Lessons.Next.N10Incidence.PlanesJoints
