import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate

/-! Path averages, independent signs and the two observations of the comb walk. -/

noncomputable section
namespace Arche.Lessons.Astra.ProbWalksChanceAndNets3.Shared
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal
open Arche.Lessons.Next.N12Walks.GraphWalk
open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Astra.ProbWalksChanceAndNets1 Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate

section Trees

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {α β : Type} {G : SimpleGraph α} [LF G] {a : α} {X : ℕ → Ω → α}

/-- Hold a path fixed after the last observation. -/
def stop (n : ℕ) (u : ℕ → α) (i : ℕ) := u (min i n)
def front (x : α) (u : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => u i

/-- Average a test of the entire stopped path, including the starting point. -/
def tree (R : Rule α) : ℕ → ((ℕ → α) → ℝ) → α → ℝ
  | 0, f, x => f (fun _ => x)
  | n+1, f, x => R.P 1 (tree R n (fun u => f (front x u))) x

lemma tree_mul (R : Rule α) (n : ℕ) (f : (ℕ → α) → ℝ) (c : ℝ) (x : α) :
    tree R n (fun u => c * f u) x = c * tree R n f x := by
  induction n generalizing f x with
  | zero => rfl
  | succ n ih =>
    rw [tree,tree]
    have h := funext (ih (fun u => f (front x u)))
    rw [h, Rule.mul]

lemma tree_head (R : Rule α) (n : ℕ) (f : α → ℝ) (x : α) :
    tree R n (fun u => f (u 0)) x = f x := by
  induction n generalizing f x with
  | zero => rfl
  | succ n ih =>
    rw [tree]
    change R.P 1 (tree R n (fun _ => f x)) x = _
    rw [show tree R n (fun _ => f x) = fun _ => f x from funext (ih (fun _ => f x)), Rule.cn]

lemma tree_tip (R : Rule α) (n : ℕ) (f : α → ℝ) (x : α) :
    tree R n (fun u => f (u n)) x = R.P n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [tree]
    change R.P 1 (tree R n (fun u => f (u n))) x = _
    rw [funext ih, ← Rule.plus, Nat.add_comm]

/-- At each leaf we know the chance of the test event on that exact history.
Undo the last n steps of conditioning, keeping the initial prefix fixed. -/
lemma expand [Countable α] (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v)
    {T : Set Ω} (m : MeasurableSet T) (n k : ℕ) (x : ℕ → α) (f : (ℕ → α) → ℝ)
    (h : ∀ y, (∀ i ≤ k, y i = x i) →
      μ.real (Pre X y (k+n) ∩ T) =
        μ.real (Pre X y (k+n)) * f (stop n (fun i => y (k+i)))) :
    μ.real (Pre X x k ∩ T) = μ.real (Pre X x k) * tree (graph G d) n f (x k) := by
  induction n generalizing k x f with
  | zero =>
    have e : stop 0 (fun i => x (k+i)) = fun _ => x k := by ext; simp [stop]
    simpa [e,tree] using h x (fun _ _ => rfl)
  | succ n ih =>
    rw [H.split d x k m, tree, Rule.step]
    change _ = _ * ((∑ z ∈ nb G (x k), tree (graph G d) n (fun u => f (front (x k) u)) z) /
      (deg G (x k) : ℝ))
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have step : μ.real (Pre X (Function.update x (k+1) z) (k+1)) =
        μ.real (Pre X x k) / deg G (x k) := by
      rw [pre_update]
      exact H.step k x z (mem_nb.mp hz)
    rw [ih (k+1) _ (fun u => f (front (x k) u)), step, Function.update_self]
    · ring
    intro y hy
    have old : ∀ i ≤ k, y i = x i := fun i hi =>
      (hy i (by omega)).trans (Function.update_of_ne (by omega) _ _)
    have e : stop (n+1) (fun i => y (k+i)) =
        front (x k) (stop n (fun i => y (k+1+i))) := by
      funext i
      cases i with
      | zero => simpa [stop,front] using old k le_rfl
      | succ i =>
        simp only [stop, front]
        congr 1
        omega
    rw [show k+1+n = k+(n+1) by omega, h y old, e]

lemma tree_prob [Countable α] (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v)
    {T : Set Ω} (m : MeasurableSet T) (n : ℕ) (f : (ℕ → α) → ℝ)
    (h : ∀ y, μ.real (Pre X y n ∩ T) = μ.real (Pre X y n) * f (stop n y)) :
    μ.real T = tree (graph G d) n f a := by
  have := H.prob
  have start : μ.real (Pre X (fun _ => a) 0) = 1 := by simpa using H.pre_zero univ
  rw [← H.pre_zero T, expand H d m n 0 _ f, start, one_mul]
  intro y _
  simpa only [zero_add] using h y

lemma on_leaf {T U : Set Ω} {r : ℝ}
    (h : ∀ ω ∈ U, (if ω ∈ T then (1:ℝ) else 0) = r) :
    μ.real (U ∩ T) = μ.real U * r := by
  rcases U.eq_empty_or_nonempty with hU | ⟨ω,hω⟩
  · simp [hU]
  by_cases ht : ω ∈ T
  · have e : r = 1 := by simpa [ht] using (h ω hω).symm
    have hu : U ⊆ T := fun w hw => by simpa [e] using h w hw
    rw [inter_eq_left.mpr hu,e,mul_one]
  · have e : r = 0 := by simpa [ht] using (h ω hω).symm
    have hu : Disjoint U T := disjoint_left.mpr fun w hw => by simpa [e] using h w hw
    rw [disjoint_iff_inter_eq_empty.mp hu,e,mul_zero,measureReal_empty]

lemma single [Countable α] (H : IsWalk G a μ X) (d : ∀ v, 0 < deg G v)
    {T : Set Ω} (m : MeasurableSet T) (n : ℕ) (f : (ℕ → α) → ℝ)
    (h : ∀ y ω, ω ∈ Pre X y n → (if ω ∈ T then (1:ℝ) else 0) = f (stop n y)) :
    μ.real T = tree (graph G d) n f a :=
  tree_prob H d m n f fun y => on_leaf (h y)

/-- Independent paths let us evaluate a joint event by two nested path trees. -/
lemma double [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Y : ℕ → Ω → α} {b : α} (H : IsWalk G a μ X) (J : IsWalk G b μ Y)
    (I : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) μ)
    (d : ∀ v, 0 < deg G v) {T : Set Ω} (m : MeasurableSet T) (n : ℕ)
    (f : (ℕ → α) → (ℕ → α) → ℝ)
    (h : ∀ x y ω, ω ∈ Pre X x n → ω ∈ Pre Y y n →
      (if ω ∈ T then (1:ℝ) else 0) = f (stop n x) (stop n y)) :
    μ.real T = tree (graph G d) n (fun u => tree (graph G d) n (f u) b) a := by
  refine tree_prob H d m n _ fun x => ?_
  rw [← tree_mul]
  refine tree_prob J d ((H.meas_pre x n).inter m) n _ fun y => ?_
  let B (z : ℕ → α) := {u : ℕ → α | ∀ i ≤ n, u i = z i}
  have mb (z : ℕ → α) : MeasurableSet (B z) := by
    simp only [B, Set.ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurableSet_eq_fun
      (measurable_pi_apply i) measurable_const
  have ep : μ.real (Pre Y y n ∩ Pre X x n) = μ.real (Pre Y y n) * μ.real (Pre X x n) := by
    have e := I.symm.measure_inter_preimage_eq_mul _ _ (mb y) (mb x)
    exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul
  rw [← inter_assoc, on_leaf (U := Pre Y y n ∩ Pre X x n) (T := T) (r := f (stop n x) (stop n y))
    (fun ω hω => h x y ω hω.2 hω.1), ep, mul_assoc]

end Trees

section Line

def line : SimpleGraph ℤ where
  Adj x y := y = x+1 ∨ y = x-1
  symm := ⟨by intros; omega⟩
  loopless := ⟨by intros; omega⟩

instance : LF line := ⟨fun x => (S.out x).finite_toSet.subset fun y h => by
  change y = x+1 ∨ y = x-1 at h
  simpa [S] using h⟩

lemma neighbours (x : ℤ) : nb line x = S.out x := by
  ext y
  simp [line,S]

lemma degree_line (x : ℤ) : deg line x = 2 := by
  rw [deg,neighbours]
  simp (disch := simp only [Finset.mem_singleton]; omega) [S,Finset.card_insert_of_notMem]

lemma positive (x : ℤ) : 0 < deg line x := by rw [degree_line]; decide

lemma line_rule : graph line positive = S := by
  have n : nb line = S.out := funext neighbours
  unfold graph
  congr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ε Z : ℕ → Ω → ℤ}

/-- Index zero is the first sign. -/
def sums (ε : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ := ∑ i ∈ Finset.range n, ε i ω

structure FairSigns (μ : Measure Ω) (ε : ℕ → Ω → ℤ) : Prop where
  meas : ∀ i, Measurable (ε i)
  indep : iIndepFun ε μ
  half : ∀ i z, z = 1 ∨ z = -1 → μ.real {ω | ε i ω = z} = 1 / 2

lemma sign_split (h : FairSigns μ ε) (x : ℕ → ℤ) (n : ℕ) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    μ.real (Pre (sums ε) x n ∩ {ω | ε n ω = z}) = μ.real (Pre (sums ε) x n) / 2 := by
  let A := Finset.range n
  let B : Finset ℕ := {n}
  have dis : Disjoint A B := by simp [A,B]
  let U := {u : A → ℤ | ∀ i ≤ n, ∑ j ∈ Finset.range i,
    (if hj : j ∈ A then u ⟨j,hj⟩ else 0) = x i}
  let T := {v : B → ℤ | v ⟨n,by simp [B]⟩ = z}
  have eq : (fun ω (i : A) => ε i ω) ⁻¹' U = Pre (sums ε) x n := by
    ext ω
    simp only [mem_preimage, U, Pre, mem_ofPred_eq, sums]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have q : ∀ j ∈ Finset.range i, j ∈ A := fun _ hj => Finset.range_mono hi hj
    rw [Finset.sum_congr rfl fun j hj => dite_eq_left (q j hj)]
  have e := (h.indep.indepFun_finset A B dis h.meas).measure_inter_preimage_eq_mul
    U T (Set.to_countable U).measurableSet (Set.to_countable T).measurableSet
  rw [eq] at e
  change μ (Pre (sums ε) x n ∩ {ω | ε n ω = z}) = μ _ * μ {ω | ε n ω = z} at e
  rw [measureReal_def,e,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,h.half n z hz]
  ring

lemma sign_walk [IsProbabilityMeasure μ] (h : FairSigns μ ε) :
    IsWalk line 0 μ (sums ε) where
  prob := inferInstance
  meas n z := by
    have hm : Measurable (sums ε n) := by
      unfold sums
      exact Finset.measurable_fun_sum _ fun i _ => h.meas i
    exact hm (measurableSet_singleton z)
  start := by simp [sums]
  step n x y hy := by
    change y = x n + 1 ∨ y = x n - 1 at hy
    change μ.real (Pre (sums ε) x n ∩ {ω | sums ε (n+1) ω = y}) = _
    have e : Pre (sums ε) x n ∩ {ω | sums ε (n+1) ω = y} =
        Pre (sums ε) x n ∩ {ω | ε n ω = y - x n} := by
      ext ω
      refine and_congr_right fun hω => ?_
      change sums ε (n+1) ω = y ↔ ε n ω = y - x n
      rw [show sums ε (n+1) ω = sums ε n ω + ε n ω from Finset.sum_range_succ _ _,
        hω n le_rfl]
      omega
    rw [e, degree_line, Nat.cast_ofNat]
    exact sign_split h x n _ (by omega)

lemma sums_indep (I : IndepFun (fun ω i => Z i ω) (fun ω i => ε i ω) μ) :
    IndepFun (fun ω i => Z i ω) (fun ω i => sums ε i ω) μ := by
  let F (e : ℕ → ℤ) (i : ℕ) := ∑ j ∈ Finset.range i, e j
  have m : Measurable F := Measurable.of_eval fun i =>
    Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j
  exact I.comp measurable_id m

end Line

section Cross

/-- Count a passage of the edge in either direction. -/
def through (x y : ℤ) : ℕ :=
  if x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 then 1 else 0

def passes (s : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range n, through (s i) (s (i+1))

lemma passes_succ (s : ℕ → ℤ) (n : ℕ) :
    passes s (n+1) = passes s n + through (s n) (s (n+1)) :=
  Finset.sum_range_succ _ _

lemma passes_front (x : ℤ) (s : ℕ → ℤ) (n : ℕ) :
    passes (front x s) (n+1) = passes s n + through x (s 0) := by
  unfold passes
  rw [Finset.sum_range_succ']
  rfl

lemma passes_le (s : ℕ → ℤ) (n : ℕ) : passes s n ≤ n := by
  induction n with
  | zero => simp [passes]
  | succ n ih =>
    rw [passes_succ]
    unfold through
    split <;> omega

lemma passes_congr {s t : ℕ → ℤ} {n : ℕ} (h : ∀ i ≤ n, s i = t i) :
    passes s n = passes t n := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [h i (by omega), h (i+1) (by omega)]

lemma distance (z : ℤ) :
    (fold z : ℝ) = |(z:ℝ) - 1/2| - 1/2 := by
  by_cases h : z ≤ 0
  · have h' : (z:ℝ) ≤ 0 := by exact_mod_cast h
    rw [fold, ite_eq_left h, Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos h', abs_of_nonpos (by linarith)]
    ring
  · have h' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    rw [fold, ite_eq_right h, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_one,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

abbrev Observed := ℤ × ℕ
abbrev Test := (ℕ → Observed) → ℝ

def seen (s t : ℕ → ℤ) (n : ℕ) : Observed := (t (passes s n), fold (s n))
def view (p : ℕ → V) (n : ℕ) : Observed := ((p n).1,ht (p n))

example : seen (fun i => if i = 1 then 1 else 0) (fun i => -(i:ℤ)) 2 = (-2,0) := by
  norm_num [seen,passes_succ,show passes (fun i => if i = 1 then 1 else 0) 0 = 0 by simp [passes],
    through,fold]

lemma seen_miss {z : ℤ} {s : ℕ → ℤ} (t : ℕ → ℤ) (e : through z (s 0) = 0) :
    seen (front z s) t = front (t 0,fold z) (seen s t) := by
  funext i
  cases i with
  | zero => simp [seen,front,passes]
  | succ i => simp only [seen,passes_front,e,add_zero,front]

lemma seen_hit {z : ℤ} {s : ℕ → ℤ} (t : ℕ → ℤ) (x : ℤ) (e : through z (s 0) = 1) :
    seen (front z s) (front x t) = front (x,fold z) (seen s t) := by
  funext i
  cases i with
  | zero => simp [seen,front,passes]
  | succ i => simp only [seen,passes_front,e,front]

lemma head_congr {α : Type} (R : Rule α) {f g : (ℕ → α) → ℝ} (n : ℕ) (x : α)
    (h : ∀ s, s 0 = x → f s = g s) :
    tree R n f x = tree R n g x := by
  cases n with
  | zero => exact h _ rfl
  | succ n =>
    rw [tree,tree,show (fun u => f (front x u)) = fun u => g (front x u) from
      funext fun _ => h _ rfl]

lemma fair_tree (n : ℕ) (f : (ℕ → ℤ) → ℝ) (x : ℤ) :
    tree S (n+1) f x = (tree S n (fun u => f (front x u)) (x+1) +
      tree S n (fun u => f (front x u)) (x-1)) / 2 := by
  rw [tree]
  exact fair 0 _ _

lemma split_tree (n : ℕ) (f g : (ℕ → ℤ) → ℝ) (x : ℤ) :
    tree S n (fun u => (f u + g u)/2) x = (tree S n f x + tree S n g x)/2 := by
  induction n generalizing f g x with
  | zero => rfl
  | succ n ih =>
    rw [fair_tree,fair_tree,fair_tree]
    simp only [ih (fun u => f (front x u)) (fun u => g (front x u))]
    ring

end Cross

end Arche.Lessons.Astra.ProbWalksChanceAndNets3.Shared
