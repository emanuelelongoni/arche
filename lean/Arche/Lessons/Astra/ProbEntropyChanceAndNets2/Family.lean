import Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Golden
import Arche.Lessons.FiniteChance.Entropy

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Family
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Shared
open Arche.Lessons.FiniteChance Space Entropy Finset Real
open scoped Classical

/- A bit is true for absence. Evaluating its conditional chance at the actual
   observation means that zero-mass observations are never divided by. -/
variable {Ω β γ : Type} [Fintype Ω] [Fintype β] [Fintype γ]
variable (p : Law Ω) (B : Ω → Bool) (Y : Ω → β)

lemma binary_sum : mass p B true + mass p B false = 1 := by
  simpa only [Fintype.sum_bool, law] using (law p B).total

lemma binary : H p B = bits (mass p B true) := by
  have h := Entropy.group p B (fun b => info (mass p B b))
  change _ = H p B at h
  rw [← h, Fintype.sum_bool,
    show mass p B false = 1 - mass p B true by linarith [binary_sum p B]]
  simp only [bits, binEntropy, info, log_inv]
  ring

def prob (i : Ω) : ℝ := mass (given p Y (Y i)) B true

omit [Fintype β] in
lemma unit_prob (i : Ω) : prob p B Y i ∈ Icc (0 : ℝ) 1 := by
  unfold prob
  exact ⟨nn _ _ _, (le_add_of_nonneg_right (nn _ _ false)).trans_eq (binary_sum _ _)⟩

lemma binary_step :
    C p B Y = E p (fun i => bits (prob p B Y i)) := by
  rw [splitH]
  simp only [binary]
  exact Entropy.group p Y (fun y => bits (mass (given p Y y) B true))

omit [Fintype β] in
lemma conditional_mass {y : β} (hy : 0 < mass p Y y) :
    mass (given p Y y) B true = mass p (pair B Y) (true, y) / mass p Y y := by
  rw [given, dite_eq_left hy]
  simp only [mass, pair, Prod.mk.injEq, sum_div]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

lemma mean_prob : E p (prob p B Y) = mass p B true := by
  have h := Entropy.group p Y (fun y => mass (given p Y y) B true)
  change _ = E p (prob p B Y) at h
  rw [← h]
  calc
    _ = ∑ y, mass p (pair B Y) (true, y) := by
      apply sum_congr rfl
      intro y _
      rcases (nn p Y y).eq_or_lt with hz | hp
      · rw [← hz, mul_zero]
        refine le_antisymm (nn _ _ _) ?_
        rw [hz]
        apply sum_le_sum
        intro i _
        simp only [pair, Prod.mk.injEq]
        split_ifs <;> first | exact le_rfl | exact p.pos i | grind
      · rw [conditional_mass p B Y hp, div_mul_cancel₀ _ hp.ne']
    _ = _ := by
      unfold mass
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [pair, ite_and]

/-- Two independent draws. -/
def draws : Law (Ω × Ω) where
  w z := p.w z.1 * p.w z.2
  pos z := mul_nonneg (p.pos _) (p.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, p.total, mul_one]

def jointObs (z : Ω × Ω) := (Y z.1, Y z.2)
def both (z : Ω × Ω) := B z.1 && B z.2

lemma independent_E (f g : Ω → ℝ) :
    E (draws p) (fun z => f z.1 * g z.2) = E p f * E p g := by
  simp only [E, draws, Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype β] in
lemma independent_obs (x y : β) :
    mass (draws p) (jointObs Y) (x,y) = mass p Y x * mass p Y y := by
  simp only [mass, draws, Fintype.sum_prod_type, jointObs, Prod.mk.injEq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> grind

omit [Fintype β] in
lemma independent_both (x y : β) :
    mass (draws p) (pair (both B) (jointObs Y)) (true, (x,y)) =
      mass p (pair B Y) (true,x) * mass p (pair B Y) (true,y) := by
  simp only [mass, draws, Fintype.sum_prod_type, jointObs, pair, both,
    Bool.and_eq_true, Prod.mk.injEq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> grind

omit [Fintype β] in
lemma conditional_product (hp : ∀ i, 0 < p.w i) (z : Ω × Ω) :
    prob (draws p) (both B) (jointObs Y) z = prob p B Y z.1 * prob p B Y z.2 := by
  have ha := atom p Y z.1 (hp _)
  have hb := atom p Y z.2 (hp _)
  have h := atom (draws p) (jointObs Y) z (mul_pos (hp _) (hp _))
  unfold prob
  rw [conditional_mass _ _ _ h, conditional_mass _ _ _ ha, conditional_mass _ _ _ hb]
  change mass _ _ (true,(Y z.1,Y z.2)) / mass _ _ (Y z.1,Y z.2) = _
  rw [independent_both, independent_obs, div_mul_div_comm]

lemma refine_step (Z : Ω → γ) (h : ∀ i j, Y i = Y j → Z i = Z j) :
    C p B Y ≤ C p B Z := by
  have e : C p B (pair Z Y) = C p B Y := by
    unfold C
    congr 1
    · apply same
      intro i j
      simp only [pair, Prod.mk.injEq]
      exact and_congr_right fun _ => ⟨And.right, fun e => ⟨h i j e, e⟩⟩
    · apply same
      intro i j
      simp only [pair, Prod.mk.injEq]
      exact ⟨And.right, fun e => ⟨h i j e, e⟩⟩
  exact e.symm.trans_le (more p B Z Y)
/-- Step 4, for one coordinate. The expected factor uses the unconditional
    chance of absence, rather than a lower bound at every prefix. -/
lemma gain (hp : ∀ i, 0 < p.w i) :
    (mass p B true / phi) * C p B Y ≤ C (draws p) (both B) (jointObs Y) := by
  let f := prob p B Y
  let g (i : Ω) := bits (f i)
  let c := 1 / (2 * phi)
  rw [binary_step, binary_step, ← mean_prob p B Y]
  calc
    _ = c * (E p f * E p g) + c * (E p g * E p f) := by
      change E p f / phi * E p g = _
      unfold c
      ring
    _ = E (draws p) (fun z => c * (f z.1 * g z.2) + c * (g z.1 * f z.2)) := by
      rw [← independent_E p f g, ← independent_E p g f]
      exact (Space.linear _ c c _ _).symm
    _ ≤ _ := by
      apply Space.mono
      intro z
      rw [conditional_product p B Y hp]
      apply le_trans _ (Golden.product (unit_prob p B Y z.1) (unit_prob p B Y z.2))
      apply le_of_eq
      unfold c g f
      ring

lemma compare_step (hp : ∀ i, 0 < p.w i) (hr : phi < mass p B true)
    (Z : Ω × Ω → γ) (determines : ∀ z w, jointObs Y z = jointObs Y w → Z z = Z w) :
    C p B Y ≤ C (draws p) (both B) Z ∧
    (0 < C p B Y → C p B Y < C (draws p) (both B) Z) := by
  have gt := (one_lt_div phi_pos).mpr hr
  have e := (gain p B Y hp).trans
    (refine_step (draws p) (both B) (jointObs Y) Z determines)
  exact ⟨le_trans (le_mul_of_one_le_left (joint p B Y).1 gt.le) e,
    fun hc => (lt_mul_of_one_lt_left hc gt).trans_le e⟩

/- Expose the elements in any order. A prefix is the vector indexed by an
   enumeration of the exposed set. No finiteness of the ambient type is used. -/
variable {α : Type*} [DecidableEq α]

def entry {δ : Type*} (T : Finset δ) (k : Fin T.card) : δ :=
  (T.equivFin.symm k).val

lemma entry_mem {δ : Type*} (T : Finset δ) (k : Fin T.card) : entry T k ∈ T :=
  (T.equivFin.symm k).property

lemma entry_at {δ : Type*} (T : Finset δ) {x : δ} (hx : x ∈ T) :
    entry T (T.equivFin ⟨x,hx⟩) = x := by simp [entry]

variable (A : Ω → Finset α)

def absent (i : α) (a : Ω) : Bool := decide (i ∉ A a)
def prefixAt (T : Finset α) (a : Ω) (k : Fin T.card) := absent A (entry T k) a
def unionDraw (z : Ω × Ω) := A z.1 ∪ A z.2

omit [Fintype Ω] in
lemma equal_prefix (T : Finset α) (a b : Ω) :
    prefixAt A T a = prefixAt A T b ↔ ∀ i ∈ T, absent A i a = absent A i b := by
  constructor
  · intro h i hi
    have e := congrFun h (T.equivFin ⟨i,hi⟩)
    simpa only [prefixAt, entry_at] using e
  · exact fun h => funext (fun k => h _ (entry_mem T k))

omit [Fintype Ω] in
lemma union_bit (i : α) :
    absent (unionDraw A) i = both (absent A i) := by
  funext z
  simp [absent, unionDraw, both, not_or]

omit [Fintype Ω] in
lemma union_prefix (T : Finset α) (z w : Ω × Ω)
    (h : jointObs (prefixAt A T) z = jointObs (prefixAt A T) w) :
    prefixAt (unionDraw A) T z = prefixAt (unionDraw A) T w := by
  simp only [jointObs, Prod.mk.injEq, equal_prefix] at h
  apply (equal_prefix _ _ _ _).mpr
  intro i hi
  rw [union_bit]
  simp only [both, h.1 i hi, h.2 i hi]

lemma start : H p (prefixAt A ∅) = 0 := by
  apply Eq.trans _ (trivialH p)
  apply same
  intro i j
  rw [equal_prefix]
  simp

lemma chain_step (i : α) (T : Finset α) :
    H p (prefixAt A (insert i T)) =
    C p (absent A i) (prefixAt A T) + H p (prefixAt A T) := by
  rw [C, sub_add_cancel]
  apply same
  intro a b
  simp only [pair, Prod.mk.injEq, equal_prefix, Finset.forall_mem_insert]

omit [Fintype Ω] in
lemma full (T : Finset α) (h : ∀ a, A a ⊆ T) (a b : Ω) :
    prefixAt A T a = prefixAt A T b ↔ A a = A b := by
  rw [equal_prefix]
  constructor
  · intro e
    ext i
    by_cases hi : i ∈ T
    · simpa [absent] using e i hi
    · exact iff_of_false (fun ha => hi (h a ha)) (fun hb => hi (h b hb))
  · intro e i _
    simp [absent, e]

/-- Steps 2–4 as a simultaneous telescoping induction. At each insertion the
    entropy increment is the mean of a binary entropy. If the total so far
    is positive, either it was positive already or the new increment is. -/
lemma telescope (hp : ∀ a, 0 < p.w a) (T : Finset α)
    (hr : ∀ i ∈ T, phi < mass p (absent A i) true) :
    H p (prefixAt A T) ≤ H (draws p) (prefixAt (unionDraw A) T) ∧
    (0 < H p (prefixAt A T) →
      H p (prefixAt A T) < H (draws p) (prefixAt (unionDraw A) T)) := by
  induction T using Finset.induction_on with
  | empty => rw [start p A, start (draws p) (unionDraw A)]; simp
  | @insert i T hi ih =>
    obtain ⟨prev, strict⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    obtain ⟨step, pos⟩ := compare_step p (absent A i) (prefixAt A T) hp
      (hr i (Finset.mem_insert_self _ _)) _ (union_prefix A T)
    rw [chain_step, chain_step, union_bit]
    refine ⟨add_le_add step prev, fun total => ?_⟩
    rcases lt_or_ge 0 (H p (prefixAt A T)) with h | h
    · exact add_lt_add_of_le_of_lt step (strict h)
    · exact add_lt_add_of_lt_of_le (pos (by linarith)) prev

variable (F : Finset (Finset α))

omit [DecidableEq α] in
lemma entries_injective : Injective (entry F) :=
  Subtype.val_injective.comp F.equivFin.symm.injective

lemma absence_frequency [Nonempty (Fin F.card)] (i : α) :
    mass (uniform (Fin F.card)) (absent (entry F) i) true =
      ((F.filter (fun S => i ∉ S)).card : ℝ) / F.card := by
  let f (S : Finset α) : ℝ := if i ∉ S then 1 else 0
  calc
    _ = E (uniform (Fin F.card)) (fun k => f (entry F k)) := by
      unfold mass E
      apply sum_congr rfl
      intro k _
      simp [absent, f, ite_mul]
    _ = _ := by
      rw [uniformE, Fintype.card_fin]
      congr 1
      calc
        _ = ∑ S : F, f S.val := F.equivFin.symm.sum_comp (fun S => f S.val)
        _ = ∑ S ∈ F, f S := (F.sum_subtype (fun _ => Iff.rfl) f).symm
        _ = _ := Finset.sum_boole (fun S => i ∉ S) F

lemma contains_all (a : Fin F.card) : entry F a ⊆ F.biUnion id :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨_, entry_mem F a, hi⟩

/-- Step 1 for the fair draw, via its bijection with the indices. -/
lemma fair [Nonempty (Fin F.card)] :
    H (uniform (Fin F.card)) (prefixAt (entry F) (F.biUnion id)) =
      log F.card / log 2 := by
  let p := uniform (Fin F.card)
  have he : H p (prefixAt (entry F) (F.biUnion id)) = H p id := by
    apply same
    intro a b
    rw [full _ _ (contains_all F)]
    exact (entries_injective F).eq_iff
  rw [he]
  have e := (Entropy.bounds p (id : Fin F.card → Fin F.card)).2.2
  rw [Fintype.card_fin] at e
  apply e.mpr
  funext k
  simp [mass, p, uniform]

/-- A union takes its values among the original indices. -/
lemma limited [Nonempty (Fin F.card)]
    (closed : ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) :
    H (draws (uniform (Fin F.card))) (prefixAt (unionDraw (entry F)) (F.biUnion id)) ≤
      log F.card / log 2 := by
  let p := draws (uniform (Fin F.card))
  have h (z : Fin F.card × Fin F.card) : unionDraw (entry F) z ∈ F :=
    closed _ (entry_mem F z.1) _ (entry_mem F z.2)
  let code (z : Fin F.card × Fin F.card) := F.equivFin ⟨_, h z⟩
  have hc : H p (prefixAt (unionDraw (entry F)) (F.biUnion id)) = H p code := by
    apply same
    intro a b
    rw [full (unionDraw (entry F)) (F.biUnion id) (fun z i hi => Finset.mem_biUnion.mpr ⟨_, h z, hi⟩)]
    simp only [code, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
  rw [hc]
  simpa only [Fintype.card_fin] using (Entropy.bounds p code).2.1

theorem frequent (some_set : ∃ S ∈ F, S.Nonempty)
    (closed : ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) :
    ∃ i : α, (3 - √5) / 2 * F.card ≤ ((F.filter (fun S => i ∈ S)).card : ℝ) := by
  obtain ⟨S,hS,i,hi⟩ := some_set
  have n := Finset.card_pos.mpr (show F.Nonempty from ⟨S,hS⟩)
  have factor : (3 - √5) / 2 = 1 - phi := by unfold phi; ring
  rcases Nat.eq_or_lt_of_le n with h | h
  · obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp h.symm
    rw [Finset.mem_singleton] at hS
    subst T
    refine ⟨i, ?_⟩
    rw [Finset.filter_singleton, ite_eq_left hi, factor]
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using sub_le_self (1 : ℝ) phi_pos.le
  let _ : Nonempty (Fin F.card) := ⟨⟨0,n⟩⟩
  by_contra! rare
  have hr : ∀ j ∈ F.biUnion id, phi < mass (uniform (Fin F.card)) (absent (entry F) j) true := by
    intro j _
    rw [absence_frequency, lt_div_iff₀ (by exact_mod_cast n : (0 : ℝ) < F.card)]
    have s : ((F.filter (fun S => j ∈ S)).card : ℝ) + (F.filter (fun S => j ∉ S)).card =
        F.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun S => j ∈ S)
    have r := rare j
    rw [factor] at r
    linarith
  have hp : ∀ k, 0 < (uniform (Fin F.card)).w k := by
    intro k
    simp only [uniform, Fintype.card_fin]
    positivity
  have hs := (telescope _ (entry F) hp _ hr).2
  rw [fair] at hs
  exact (hs (div_pos (log_pos (by exact_mod_cast h)) two)).not_ge (limited F closed)

/- The powerset comparison from the statement. Toggling i pairs the two halves. -/
lemma half {T : Finset α} {i : α} (hi : i ∈ T) :
    ((T.powerset.filter (fun S => i ∈ S)).card : ℝ) = (T.powerset.card : ℝ) / 2 := by
  have he : (T.powerset.filter (fun S => i ∈ S)).card =
      (T.powerset.filter (fun S => i ∉ S)).card := by
    refine Finset.card_bij' (fun S _ => S.erase i) (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro S h
      have hh := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hh), Finset.notMem_erase _ _⟩
    · intro S h
      have hh := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hi,hh⟩), Finset.mem_insert_self _ _⟩
    · exact fun S h => Finset.insert_erase (Finset.mem_filter.mp h).2
    · exact fun S h => Finset.erase_insert (Finset.mem_filter.mp h).2
  have h := Finset.card_filter_add_card_filter_not (s := T.powerset) (fun S => i ∈ S)
  rw [← he] at h
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by rw [mul_two]; exact_mod_cast h)

lemma powersets (T : Finset α) (ht : T.Nonempty) :
    (∃ S ∈ T.powerset, S.Nonempty) ∧
    (∀ S ∈ T.powerset, ∀ R ∈ T.powerset, S ∪ R ∈ T.powerset) ∧
    (∀ i ∈ T, ((T.powerset.filter (fun S => i ∈ S)).card : ℝ) = (T.powerset.card : ℝ) / 2) ∧
    (∀ c : ℝ, 1 / 2 < c → ∀ i : α,
      ((T.powerset.filter (fun S => i ∈ S)).card : ℝ) < c * T.powerset.card) := by
  refine ⟨⟨T, Finset.mem_powerset.mpr (Finset.Subset.refl _), ht⟩, ?_, fun _ hi => half hi, ?_⟩
  · intro S hS R hR
    exact Finset.mem_powerset.mpr (Finset.union_subset
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hR))
  intro c hc i
  have hp : (0 : ℝ) < T.powerset.card := by rw [Finset.card_powerset]; positivity
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hc hp)
  by_cases hi : i ∈ T
  · rw [half hi]
    linarith
  have e : T.powerset.filter (fun S => i ∈ S) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro S hS hiS
    exact hi (Finset.mem_powerset.mp hS hiS)
  rw [e, Finset.card_empty, Nat.cast_zero]
  positivity

theorem certificate :
    (∀ F : Finset (Finset α), (∃ S ∈ F, S.Nonempty) →
      (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) →
      ∃ i : α, (3 - √5) / 2 * F.card ≤ ((F.filter (fun S => i ∈ S)).card : ℝ)) ∧
    (∀ T : Finset α, T.Nonempty →
      (∃ S ∈ T.powerset, S.Nonempty) ∧
      (∀ S ∈ T.powerset, ∀ R ∈ T.powerset, S ∪ R ∈ T.powerset) ∧
      (∀ i ∈ T, ((T.powerset.filter (fun S => i ∈ S)).card : ℝ) = (T.powerset.card : ℝ) / 2) ∧
      (∀ c : ℝ, 1 / 2 < c → ∀ i : α,
        ((T.powerset.filter (fun S => i ∈ S)).card : ℝ) < c * T.powerset.card)) :=
  ⟨frequent, powersets⟩

end
end Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Family
