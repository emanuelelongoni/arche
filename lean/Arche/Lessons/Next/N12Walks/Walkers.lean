import Arche.Lessons.Next.N12Walks.Diagonal

/-!
# Several walkers on a commutative group

`s (n, i)` is the step number `n` of the `i`-th walker. All steps are independent and have the same
law, with values in a countable commutative group `G`, written with multiplication as in `Visits`.
The differences of the positions form a walk of their own, and the chance that all walkers are
together after `n` steps is a sum of powers.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Walkers
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Visits (Steps pos)

variable {G Ω : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableSpace Ω] {P : Measure Ω}

/-! ## One walker -/

/-- `w_n(x)`, the chance that the walk is at `x` after `n` steps. -/
def w (P : Measure Ω) (s : ℕ → Ω → G) (n : ℕ) (x : G) : ℝ≥0∞ := P {ω | pos (fun k => s k ω) n = x}

/-- The place after `n` steps depends measurably on the steps. -/
lemma pos_meas (n : ℕ) : Measurable fun x : ℕ → G => pos x n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable fun p : G × G => p.1 * p.2).comp
      (ih.prodMk (measurable_pi_apply n))

lemma walk_meas {s : ℕ → Ω → G} (m : ∀ k, Measurable (s k)) (n : ℕ) :
    Measurable fun ω => pos (fun k => s k ω) n :=
  (pos_meas n).comp (.of_eval m)

omit [CommGroup G] [MeasurableSingletonClass G] [Countable G] in
/-- Two walks whose steps have the same law have the same law as sequences of steps. -/
lemma same_steps {s t : ℕ → Ω → G} (hs : iIndepFun s P) (ht : iIndepFun t P)
    (e : ∀ k, IdentDistrib (s k) (t k) P P) :
    IdentDistrib (fun ω k => s k ω) (fun ω k => t k ω) P P :=
  IdentDistrib.pi e hs ht

lemma w_congr {s t : ℕ → Ω → G} (hs : iIndepFun s P) (ht : iIndepFun t P)
    (e : ∀ k, IdentDistrib (s k) (t k) P P) (n : ℕ) (x : G) : w P s n x = w P t n x :=
  (same_steps hs ht e).measure_mem_eq (pos_meas n (measurableSet_singleton x))

/-- If a step and the opposite step have the same law, then `w_n(x⁻¹) = w_n(x)`. -/
lemma w_inv {s : ℕ → Ω → G} (h : Steps P s) (sym : ∀ k, IdentDistrib (s k) (fun ω => (s k ω)⁻¹) P P)
    (n : ℕ) (x : G) : w P s n x⁻¹ = w P s n x := by
  have opp (y : ℕ → G) : pos (fun k => (y k)⁻¹) n = (pos y n)⁻¹ := by
    induction n with
    | zero => simp [pos]
    | succ n ih => rw [pos, pos, ih, mul_inv]
  rw [w_congr h.indep (h.indep.comp (fun _ y => y⁻¹) fun _ => measurable_of_countable _) sym n x⁻¹]
  simp only [w, Function.comp_def, opp, inv_inj]

/-- The walk is somewhere after `n` steps. -/
lemma mass [IsProbabilityMeasure P] {s : ℕ → Ω → G} (m : ∀ k, Measurable (s k)) (n : ℕ) :
    ∑' x, w P s n x = 1 := by
  have k := measure_iUnion (μ := P) (f := fun x : G => {ω | pos (fun k => s k ω) n = x})
    (fun x y xy => disjoint_left.2 fun ω a b => xy (a.symm.trans b))
    fun x => walk_meas m n (measurableSet_singleton x)
  rw [show (⋃ x : G, {ω | pos (fun k => s k ω) n = x}) = univ by ext; simp, measure_univ] at k
  exact k.symm

/-- To be at `x` after `j + i` steps: add over the change `y` in the last `i` steps. -/
theorem split {s : ℕ → Ω → G} (h : Steps P s) (j i : ℕ) (x : G) :
    w P s (j + i) x = ∑' y, w P s j (x * y⁻¹) * w P s i y := by
  let c (m : ℕ) (y : Fin m → G) : G := pos (fun k => if k' : k < m then y ⟨k, k'⟩ else 1) m
  have hc (m : ℕ) (y : ℕ → G) : pos y m = c m fun k => y k :=
    Visits.pos_congr fun k hk => by simp [hk]
  have mc (m : ℕ) : Measurable (c m) := measurable_of_countable _
  have ind : IndepFun (fun ω => pos (fun k => s k ω) j) (fun ω => pos (fun k => s (j + k) ω) i) P := by
    simp only [hc]
    exact (Visits.later_indep h j i).comp (mc j) (mc i)
  have law (y : G) : P {ω | pos (fun k => s (j + k) ω) i = y} = w P s i y := by
    simp only [w, hc]
    exact ((Visits.later_law h j i).comp (mc i)).measure_mem_eq (measurableSet_singleton y)
  have e : {ω | pos (fun k => s k ω) (j + i) = x} = ⋃ y,
      (fun ω => pos (fun k => s k ω) j) ⁻¹' {x * y⁻¹} ∩
        (fun ω => pos (fun k => s (j + k) ω) i) ⁻¹' {y} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
      Visits.pos_add]
    exact ⟨fun a => ⟨_, by rw [← a, mul_inv_cancel_right], rfl⟩,
      fun ⟨y, a, b⟩ => by rw [a, b, inv_mul_cancel_right]⟩
  rw [w, e, measure_iUnion]
  · refine tsum_congr fun y => ?_
    rw [ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
    exact congrArg _ (law y)
  · exact fun y z yz => disjoint_left.2 fun ω a b => yz (a.2.symm.trans b.2)
  · exact fun y => (walk_meas h.meas j (measurableSet_singleton _)).inter
      (walk_meas (fun k => h.meas _) i (measurableSet_singleton _))

/-- The sum of the squares is the chance to be at the start after `2n` steps. -/
theorem squares {s : ℕ → Ω → G} (h : Steps P s)
    (sym : ∀ k, IdentDistrib (s k) (fun ω => (s k ω)⁻¹) P P) (n : ℕ) :
    ∑' x, w P s n x ^ 2 = w P s (2 * n) 1 := by
  rw [two_mul, split h]
  exact tsum_congr fun x => by rw [one_mul, w_inv h sym, sq]

/-! ## Several walkers -/

/-- The steps of the walkers, numbered by `ι`, are independent and have the same law. -/
structure Team {ι : Type*} (P : Measure Ω) (s : ℕ × ι → Ω → G) : Prop where
  meas : ∀ p, Measurable (s p)
  indep : iIndepFun s P
  law : ∀ p q, IdentDistrib (s p) (s q) P P

/-- The place of the walker `i` after `n` steps. -/
def place {ι : Type*} (s : ℕ × ι → Ω → G) (i : ι) (n : ℕ) (ω : Ω) : G := pos (fun k => s (k, i) ω) n

/-- All walkers are at the same place after `n` steps. -/
def Together {ι : Type*} (s : ℕ × ι → Ω → G) (n : ℕ) (ω : Ω) : Prop :=
  ∀ i j, place s i n ω = place s j n ω

omit [MeasurableSingletonClass G] [Countable G] [CommGroup G] in
lemma column {ι : Type*} {s : ℕ × ι → Ω → G} (h : Team P s) (i : ι) :
    iIndepFun (fun k => s (k, i)) P := h.indep.precomp fun _ _ e => (Prod.ext_iff.1 e).1

omit [MeasurableSingletonClass G] [Countable G] [CommGroup G] in
lemma one_walk {ι : Type*} {s : ℕ × ι → Ω → G} (h : Team P s) (i : ι) :
    Steps P fun k => s (k, i) := ⟨fun _ => h.meas _, column h i, fun _ => h.law _ _⟩

/-- All walkers are together with the chance `∑_x w_n(x)^m`. -/
theorem together {ι : Type*} [Fintype ι] {s : ℕ × ι → Ω → G} (h : Team P s) (i₀ : ι) (n : ℕ) :
    P {ω | Together s n ω} = ∑' x, w P (fun k => s (k, i₀)) n x ^ Fintype.card ι := by
  have ind := (Diagonal.rows (Y := fun p : ι × ℕ => s (p.2, p.1)) (fun p => h.meas _)
    (h.indep.precomp (g := Prod.swap) Prod.swap_injective)).comp (fun _ x => pos x n)
      fun _ => pos_meas n
  have e : {ω | Together s n ω} = ⋃ x, ⋂ i ∈ (Finset.univ : Finset ι), {ω | place s i n ω = x} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_univ, true_imp_iff]
    exact ⟨fun a => ⟨_, fun i => a i i₀⟩, fun ⟨x, a⟩ i j => (a i).trans (a j).symm⟩
  rw [e, measure_iUnion]
  · refine tsum_congr fun x => ?_
    rw [ind.meas_biInter (S := Finset.univ) (s := fun i => {ω | place s i n ω = x})
      fun i _ => ⟨{x}, measurableSet_singleton _, rfl⟩, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ =>
      w_congr (column h i) (column h i₀) (fun k => h.law _ _) n x
  · refine fun x y xy => disjoint_left.2 fun ω a b => xy ?_
    simp only [mem_iInter, Finset.mem_univ, true_imp_iff] at a b
    exact (a i₀).symm.trans (b i₀)
  · exact fun x => Finset.measurableSet_biInter _ fun i _ =>
      walk_meas (fun k => h.meas _) n (measurableSet_singleton x)

/-! ## The differences -/

variable {m : ℕ}

/-- The differences to the first walker. -/
def diff (y : Fin (m + 1) → G) : Fin m → G := fun i => y i.succ * (y 0)⁻¹

/-- The step number `n` of the walk of the differences. -/
def dstep (s : ℕ × Fin (m + 1) → Ω → G) (n : ℕ) (ω : Ω) : Fin m → G := diff fun i => s (n, i) ω

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] [MeasurableSpace Ω] in
/-- The walk of the differences is at the vector of the differences of the places. -/
lemma dpos (s : ℕ × Fin (m + 1) → Ω → G) (n : ℕ) (ω : Ω) :
    pos (fun k => dstep s k ω) n = diff fun i => place s i n ω := by
  induction n with
  | zero => funext i; simp [pos, diff, place]
  | succ n ih =>
    rw [pos, ih]
    funext i
    simp only [Pi.mul_apply, diff, dstep, place, pos, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

omit [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G] [MeasurableSpace Ω] in
/-- It is at the neutral element exactly if all walkers are together. -/
lemma dhome (s : ℕ × Fin (m + 1) → Ω → G) (n : ℕ) (ω : Ω) :
    pos (fun k => dstep s k ω) n = 1 ↔ Together s n ω := by
  rw [dpos]
  constructor
  · intro a
    have b (i : Fin (m + 1)) : place s i n ω = place s 0 n ω := by
      refine Fin.cases rfl (fun i => ?_) i
      exact mul_inv_eq_one.1 (congrFun a i)
    exact fun i j => (b i).trans (b j).symm
  · exact fun a => funext fun i => mul_inv_eq_one.2 (a _ _)

/-- The differences form a walk with independent steps of the same law. -/
lemma dsteps {s : ℕ × Fin (m + 1) → Ω → G} (h : Team P s) : Steps P (dstep s) := by
  have md : Measurable (diff (G := G) (m := m)) := measurable_of_countable _
  have row (n : ℕ) := h.indep.precomp (g := fun i : Fin (m + 1) => (n, i))
    fun _ _ e => (Prod.ext_iff.1 e).2
  exact ⟨fun n => md.comp (.of_eval fun i => h.meas (n, i)),
    (Diagonal.rows h.meas h.indep).comp (fun _ => diff) fun _ => md,
    fun n => (IdentDistrib.pi (fun i => h.law (n, i) (0, i)) (row n) (row 0)).comp md⟩

/-- Step 2: it is enough to look at the sum of the chances to be together. -/
theorem criterion {s : ℕ × Fin (m + 1) → Ω → G} (h : Team P s) :
    (∑' n, P {ω | Together s n ω} = ∞ → ∀ᵐ ω ∂P, {n | Together s n ω}.Infinite) ∧
    (∑' n, P {ω | Together s n ω} < ∞ → ∀ᵐ ω ∂P, {n | Together s n ω}.Finite) := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  obtain ⟨-, ⟨-, -, inf, fin⟩, -, geo, sum⟩ := Visits.visits (dsteps h)
  have total : ∑' n, P {ω | Together s n ω} = (1 - Visits.F P (dstep s))⁻¹ := by
    rw [← sum, ← geo]; simp only [Visits.u, dhome]
  have le : Visits.F P (dstep s) ≤ 1 := prob_le_one
  simp only [Visits.IsReturn, dhome] at inf fin
  rw [total]
  constructor
  · intro e
    rw [ENNReal.inv_eq_top, tsub_eq_zero_iff_le] at e
    filter_upwards [inf (le_antisymm le e)] with ω a using a.mono fun _ b => And.right b
  · intro e
    refine (fin (lt_of_le_of_ne le fun c => ?_)).mono fun ω a =>
      (a.insert 0).subset fun n b => ?_
    · simp [c] at e
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hn, b⟩

end Arche.Lessons.Next.N12Walks.Walkers
