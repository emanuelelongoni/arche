import Arche.Lessons.HardySpaces.PickMatrix
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.ComplexAnalysis.OpenMapping

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Arche.Lessons.HardySpaces.PickSchur

open Arche.Lessons.HardySpaces (D mem_D openD)
open Arche.Lessons.HardySpaces.PickMatrix
open Arche.Lessons.ComplexAnalysis.Schwarz (phi schwarz)

variable {n : ℕ} {a x y : ℂ}

private lemma mem : x ∈ D ↔ ‖x‖ < 1 := mem_D

private lemma denom (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : 1 - conj a * x ≠ 0 := by
  intro h
  have e : ‖conj a * x‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, norm_conj] at e
  nlinarith [norm_nonneg a, norm_nonneg x]

private lemma denom' (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : 1 - a * conj x ≠ 0 := by
  simpa using denom (a := conj a) (x := conj x) (by simpa) (by simpa)

/-- The formula of step 3 for the maps of the disc. -/
lemma formula (hx : 1 - conj a * x ≠ 0) (hy : 1 - a * conj y ≠ 0) :
    1 - phi a x * conj (phi a y) =
      (1 - a * conj a) * (1 - x * conj y) / ((1 - conj a * x) * (1 - a * conj y)) := by
  simp only [phi, map_div₀, map_sub, map_mul, map_one, conj_conj]
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hx hy), sub_mul,
    div_mul_cancel₀ _ (mul_ne_zero hx hy)]
  ring

lemma moves (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : ‖phi a x‖ < 1 := by
  have f := formula (a := a) (x := x) (y := x) (denom ha hx) (denom' ha hx)
  have e : (1 - conj a * x) * (1 - a * conj x) = ((‖1 - conj a * x‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← mul_conj']; simp
  rw [e, mul_conj', mul_conj', mul_conj'] at f
  have g : 1 - ‖phi a x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / ‖1 - conj a * x‖ ^ 2 := by
    exact_mod_cast f
  have pos : 0 < 1 - ‖phi a x‖ ^ 2 := by
    rw [g]
    have := norm_pos_iff.mpr (denom ha hx)
    have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    positivity
  nlinarith [norm_nonneg (phi a x)]

lemma hol (ha : ‖a‖ < 1) : DifferentiableOn ℂ (phi a) D := by
  intro x hx
  unfold phi
  exact ((differentiableAt_id.sub_const a).div ((differentiableAt_const (1 : ℂ)).sub
    (differentiableAt_id.const_mul (conj a))) (denom ha (mem.mp hx))).differentiableWithinAt

lemma undo (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : phi (-a) (phi a x) = x := by
  rw [phi, div_eq_iff (denom (by simpa) (moves ha hx)), map_neg, phi]
  linear_combination div_mul_cancel₀ (x - a) (denom ha hx)

lemma phi_ne (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (h : x ≠ a) : phi a x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h) (denom ha hx)

@[simp] lemma phi_self : phi a a = 0 := by simp [phi]
@[simp] lemma phi_neg_zero : phi (-a) 0 = a := by simp [phi]

/-- A bounded function that is not constant has its values in the open disc. -/
lemma strict {f : ℂ → ℂ} (df : DifferentiableOn ℂ f D) (b : ∀ x ∈ D, ‖f x‖ ≤ 1) :
    (∃ c, EqOn f (fun _ => c) D) ∨ ∀ x ∈ D, ‖f x‖ < 1 := by
  by_cases h : ∃ c, EqOn f (fun _ => c) D
  · exact Or.inl h
  right
  intro x hx
  obtain ⟨y,hy,l⟩ := (ComplexAnalysis.OpenMapping.openImage openD
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0,by simp⟩) df h).2 x hx
  exact l.trans_le (b y hy)

/-! Step 1 -/

lemma diag {z w : Fin n → ℂ} (hz : ∀ i, ‖z i‖ < 1) (h : Psd (Q z w)) (i : Fin n) : ‖w i‖ ≤ 1 := by
  have p : 0 ≤ Q z w i i := ((psd_iff _).mp h).diag_nonneg (i := i)
  have e : Q z w i i = (((1 - ‖w i‖ ^ 2) / (1 - ‖z i‖ ^ 2) : ℝ) : ℂ) := by
    simp [Q, mul_conj']
  rw [e, zero_le_real] at p
  have d : 0 < 1 - ‖z i‖ ^ 2 := by nlinarith [hz i, norm_nonneg (z i)]
  have := (le_div_iff₀ d).mp p
  nlinarith [norm_nonneg (w i)]

lemma one_point {z w : Fin 1 → ℂ} (hz : ∀ i, ‖z i‖ < 1) : Solvable z w ↔ Psd (Q z w) := by
  constructor
  · rintro ⟨f,-,b,v⟩ c
    have hw : ‖w 0‖ ≤ 1 := v 0 ▸ b _ (mem.mpr (hz 0))
    have e : ∑ i, ∑ j, Q z w i j * c i * conj (c j) =
        (((1 - ‖w 0‖ ^ 2) / (1 - ‖z 0‖ ^ 2) * ‖c 0‖ ^ 2 : ℝ) : ℂ) := by
      simp [Q, mul_conj', mul_assoc]
    rw [e, zero_le_real]
    have d : 0 < 1 - ‖z 0‖ ^ 2 := by nlinarith [hz 0, norm_nonneg (z 0)]
    have : 0 ≤ 1 - ‖w 0‖ ^ 2 := by nlinarith [norm_nonneg (w 0)]
    positivity
  · intro h
    exact ⟨fun _ => w 0, differentiableOn_const _, fun _ _ => diag hz h 0,
      fun i => by rw [Subsingleton.elim i 0]⟩

lemma extreme {z w : Fin n → ℂ} (hz : ∀ i, ‖z i‖ < 1) {i : Fin n} (hi : 1 ≤ ‖w i‖) :
    Solvable z w ↔ Psd (Q z w) := by
  constructor
  · rintro ⟨f,df,b,v⟩
    have all : ∀ j, w j = w i := by
      rcases strict df b with ⟨c,hc⟩ | h
      · intro j
        rw [← v, ← v, hc (mem.mpr (hz j)), hc (mem.mpr (hz i))]
      · exact absurd (h _ (mem.mpr (hz i))) (by rw [v]; exact not_lt.mpr hi)
    have one : ‖w i‖ = 1 := le_antisymm (v i ▸ b _ (mem.mpr (hz i))) hi
    intro c
    simp [Q, all, mul_conj', one]
  · intro h
    have one : ‖w i‖ = 1 := le_antisymm (diag hz h i) hi
    have qi : Q z w i i = 0 := by simp [Q, mul_conj', one]
    have all (j) : w j = w i := by
      have e := entries h i j
      rw [qi, zero_mul, mul_conj'] at e
      have e' : ‖Q z w i j‖ ^ 2 ≤ 0 := by exact_mod_cast e
      have q0 : Q z w i j = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Q z w i j)])
      have u : 1 - w i * conj (w j) = 0 := (div_eq_zero_iff.mp q0).resolve_right
        (denom' (hz i) (hz j))
      have v : conj (w i) * w j = 1 := by
        have := congrArg conj (sub_eq_zero.mp u)
        simpa using this.symm
      have m : w i * conj (w i) = 1 := by rw [mul_conj', one]; simp
      linear_combination w i * v - w j * m
    exact ⟨fun _ => w i, differentiableOn_const _, fun _ _ => one.le, fun j => (all j).symm⟩

/-! Step 2 -/

/-- The new values. -/
def next (z w : Fin (n + 1) → ℂ) (j : Fin n) : ℂ := phi (w 0) (w j.succ) / phi (z 0) (z j.succ)

lemma functions {z w : Fin (n + 1) → ℂ} (hz : ∀ i, ‖z i‖ < 1) (inj : Function.Injective z)
    (hw : ∀ i, ‖w i‖ < 1) :
    Solvable z w ↔ Solvable (fun j : Fin n => z j.succ) (next z w) := by
  have ne (j : Fin n) : phi (z 0) (z j.succ) ≠ 0 :=
    phi_ne (hz 0) (hz _) fun e => Fin.succ_ne_zero j (inj e)
  constructor
  · rintro ⟨f,df,b,v⟩
    have s : ∀ x ∈ D, ‖f x‖ < 1 := by
      rcases strict df b with ⟨c,hc⟩ | h
      · intro x hx
        rw [hc hx, ← hc (mem.mpr (hz 0)), v]
        exact hw 0
      · exact h
    have nz : ‖-z 0‖ < 1 := by simpa using hz 0
    let F := fun x => phi (w 0) (f (phi (-z 0) x))
    have mz : MapsTo (phi (-z 0)) D D := fun x hx => mem.mpr (moves nz (mem.mp hx))
    have dF : DifferentiableOn ℂ F D :=
      (hol (hw 0)).comp (df.comp (hol nz) mz) fun x hx => mem.mpr (s _ (mz hx))
    have mF : MapsTo F D D := fun x hx => mem.mpr (moves (hw 0) (s _ (mz hx)))
    have F0 : F 0 = 0 := by simp [F, v]
    obtain ⟨le,der,-⟩ := schwarz dF mF F0
    let g := dslope F 0
    have dg : DifferentiableOn ℂ g D := fun x hx =>
      ((dF.analyticAt (openD.mem_nhds hx)).dslope 0).differentiableAt.differentiableWithinAt
    have fact (x) : x * g x = F x := by simpa [F0, smul_eq_mul, g] using sub_smul_dslope F 0 x
    have bg : ∀ x ∈ D, ‖g x‖ ≤ 1 := by
      intro x hx
      by_cases x0 : x = 0
      · rw [x0]; simpa [g, dslope_same] using der
      · have := le x hx
        rw [← fact, norm_mul] at this
        exact le_of_mul_le_mul_left (by simpa using this) (norm_pos_iff.mpr x0)
    refine ⟨fun x => g (phi (z 0) x), dg.comp (hol (hz 0))
      fun x hx => mem.mpr (moves (hz 0) (mem.mp hx)),
      fun x hx => bg _ (mem.mpr (moves (hz 0) (mem.mp hx))), fun j => ?_⟩
    rw [next, eq_div_iff (ne j), mul_comm, fact]
    simp only [F, undo (hz 0) (hz _), v]
  · rintro ⟨h,dh,b,v⟩
    have nw : ‖-w 0‖ < 1 := by simpa using hw 0
    have m : MapsTo (fun x => phi (z 0) x * h x) D D := by
      intro x hx
      apply mem.mpr
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (b x hx)).trans_lt (moves (hz 0) (mem.mp hx))
    refine ⟨fun x => phi (-w 0) (phi (z 0) x * h x),
      (hol nw).comp ((hol (hz 0)).mul dh) m, fun x hx => (moves nw (mem.mp (m hx))).le, ?_⟩
    refine Fin.cases ?_ fun j => ?_
    · simp
    · simp only [v, next]
      rw [mul_div_cancel₀ _ (ne j), undo (hw 0) (hw _)]

/-! Step 3 -/

lemma scale {M N : Fin n → Fin n → ℂ} {d : Fin n → ℂ} (hd : ∀ i, d i ≠ 0)
    (e : ∀ i j, N i j = d i * M i j * conj (d j)) : Psd M ↔ Psd N := by
  have s (c : Fin n → ℂ) : ∑ i, ∑ j, N i j * c i * conj (c j) =
      ∑ i, ∑ j, M i j * (d i * c i) * conj (d j * c j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [e, map_mul]; ring
  constructor
  · intro h c
    rw [s]
    exact h _
  · intro h c
    have := h fun i => c i / d i
    rw [s] at this
    simpa only [mul_div_cancel₀ _ (hd _)] using this

lemma remove {R : Fin (n + 1) → Fin (n + 1) → ℂ} (row : ∀ j, R 0 j = 1) (col : ∀ i, R i 0 = 1) :
    Psd R ↔ Psd fun i j : Fin n => R i.succ j.succ - 1 := by
  have s (c : Fin (n + 1) → ℂ) : ∑ i, ∑ j, R i j * c i * conj (c j) =
      (∑ i, c i) * conj (∑ i, c i) +
        ∑ i : Fin n, ∑ j : Fin n, (R i.succ j.succ - 1) * c i.succ * conj (c j.succ) := by
    have p := sum_mul_sum univ univ (fun i : Fin n => c i.succ) fun j : Fin n => conj (c j.succ)
    simp only [Fin.sum_univ_succ, row, col, sub_mul, sum_sub_distrib, map_add, map_sum, one_mul,
      sum_add_distrib, ← p]
    rw [← mul_sum, ← sum_mul]
    ring
  constructor
  · intro h c
    have := h (Fin.cons (-∑ i, c i) c)
    rw [s] at this
    simpa [Fin.sum_univ_succ] using this
  · intro h c
    rw [s]
    refine add_nonneg ?_ (h fun i => c i.succ)
    rw [mul_conj']
    exact_mod_cast sq_nonneg ‖∑ i, c i‖

lemma matrices {z w : Fin (n + 1) → ℂ} (hz : ∀ i, ‖z i‖ < 1) (inj : Function.Injective z)
    (hw : ∀ i, ‖w i‖ < 1) :
    Psd (Q z w) ↔ Psd (Q (fun j : Fin n => z j.succ) (next z w)) := by
  let s i := phi (z 0) (z i)
  let v i := phi (w 0) (w i)
  let R i j := (1 - v i * conj (v j)) / (1 - s i * conj (s j))
  have real {a : ℂ} (ha : ‖a‖ < 1) : ∃ t : ℝ, t ≠ 0 ∧ 1 - a * conj a = t * t := by
    have p : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    refine ⟨√(1 - ‖a‖ ^ 2), (Real.sqrt_pos.mpr p).ne', ?_⟩
    rw [mul_conj', ← ofReal_mul, Real.mul_self_sqrt p.le]; simp
  obtain ⟨t,t0,ht⟩ := real (hz 0)
  obtain ⟨u,u0,hu⟩ := real (hw 0)
  have t0' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr t0
  have u0' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr u0
  have ne (j : Fin n) : s j.succ ≠ 0 :=
    phi_ne (hz 0) (hz _) fun e => Fin.succ_ne_zero j (inj e)
  have fz (i j) : 1 - s i * conj (s j) = _ := formula (denom (hz 0) (hz i)) (denom' (hz 0) (hz j))
  have fw (i j) : 1 - v i * conj (v j) = _ := formula (denom (hw 0) (hw i)) (denom' (hw 0) (hw j))
  have one : Psd (Q z w) ↔ Psd R := by
    refine scale (d := fun i => (u / t) * ((1 - conj (z 0) * z i) / (1 - conj (w 0) * w i)))
      (fun i => mul_ne_zero (div_ne_zero u0' t0')
        (div_ne_zero (denom (hz 0) (hz i)) (denom (hw 0) (hw i)))) fun i j => ?_
    have h1 := denom (hz 0) (hz i)
    have h2 := denom' (hz 0) (hz j)
    have h3 := denom (hw 0) (hw i)
    have h4 := denom' (hw 0) (hw j)
    have h5 := denom' (hz i) (hz j)
    simp only [R, fz, fw, ht, hu, Q, map_mul, map_div₀, map_sub, map_one, conj_conj, conj_ofReal]
    field_simp
  have two : Psd R ↔ Psd fun i j : Fin n => R i.succ j.succ - 1 :=
    remove (fun j => by simp [R, s, v]) (fun i => by simp [R, s, v])
  have three : Psd (Q (fun j : Fin n => z j.succ) (next z w)) ↔
      Psd fun i j : Fin n => R i.succ j.succ - 1 := by
    refine scale (d := fun i => s i.succ * ((1 - conj (z 0) * z i.succ) / t))
      (fun i => mul_ne_zero (ne i) (div_ne_zero (denom (hz 0) (hz _)) t0')) fun i j => ?_
    have h1 := denom (hz 0) (hz i.succ)
    have h2 := denom' (hz 0) (hz j.succ)
    have h5 := denom' (hz i.succ) (hz j.succ)
    have h6 : 1 - s i.succ * conj (s j.succ) ≠ 0 :=
      denom' (moves (hz 0) (hz _)) (moves (hz 0) (hz _))
    have vi : v i.succ = s i.succ * next z w i := (mul_div_cancel₀ _ (ne i)).symm
    have vj : v j.succ = s j.succ * next z w j := (mul_div_cancel₀ _ (ne j)).symm
    have r : R i.succ j.succ - 1 = s i.succ * conj (s j.succ) *
        ((1 - next z w i * conj (next z w j)) / (1 - s i.succ * conj (s j.succ))) := by
      simp only [R, vi, vj, map_mul]
      field_simp
      ring
    rw [r, fz, ht]
    simp only [Q, map_mul, map_div₀, map_sub, map_one, conj_conj, conj_ofReal]
    field_simp
  exact one.trans (two.trans three.symm)

/-- ana.hardy.pick.proof-by-schur: the theorem of Pick and Nevanlinna by the algorithm of Schur. -/
theorem pick {n : ℕ} (hn : 1 ≤ n) (z w : Fin n → ℂ) (hz : ∀ i, z i ∈ D)
    (inj : Function.Injective z) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧
      ∀ i, f (z i) = w i) ↔
    ∀ c : Fin n → ℂ, 0 ≤ ∑ i, ∑ j,
      (1 - w i * conj (w j)) / (1 - z i * conj (z j)) * c i * conj (c j) := by
  change Solvable z w ↔ Psd (Q z w)
  replace hz : ∀ i, ‖z i‖ < 1 := fun i => mem.mp (hz i)
  induction n, hn using Nat.le_induction with
  | base => exact one_point hz
  | succ n hn ih =>
    by_cases h : ∃ i, 1 ≤ ‖w i‖
    · obtain ⟨i,hi⟩ := h
      exact extreme hz hi
    push Not at h
    rw [functions hz inj h, matrices hz inj h]
    exact ih _ _ (inj.comp (Fin.succ_injective n)) fun i => hz _

end Arche.Lessons.HardySpaces.PickSchur
