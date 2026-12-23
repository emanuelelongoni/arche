import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Arche.Lessons.HyperbolicDynamics.Zeta

namespace Arche.Lessons.HyperbolicDynamics.Horseshoe
open Function Filter Topology Set BoundedContinuousFunction
open Zeta (σ σ_iter)
noncomputable section

/-- Two-sided sequences of two symbols, with the product topology. -/
abbrev Seq := ℤ → Bool

/-- The strips `H₀` (`false`) and `H₁` (`true`). -/
def H (b : Bool) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ (if b then Icc (2/3) 1 else Icc 0 (1/3))

/-- The map of the horseshoe; its values off `H₀ ∪ H₁` are irrelevant. -/
def F (p : ℝ × ℝ) : ℝ × ℝ := if p.2 ≤ 1/3 then (p.1/3, 3*p.2) else (1 - p.1/3, 3 - 3*p.2)

/-- Whole orbits in `H₀ ∪ H₁`. -/
def Orbit (q : ℤ → ℝ × ℝ) : Prop := ∀ k, q k ∈ H false ∪ H true ∧ q (k+1) = F (q k)

/-- The points that have a whole orbit in `H₀ ∪ H₁`. -/
def Λ : Set (ℝ × ℝ) := {p | ∃ q, Orbit q ∧ q 0 = p}

/-- The orbits with the prescribed strips. -/
def Follows (s : Seq) (q : ℤ → ℝ × ℝ) : Prop := ∀ k, q k ∈ H (s k) ∧ q (k+1) = F (q k)

/-- The contractions `x/3` and `1 - x/3`, called `a` and `b` in the text. -/
def c (b : Bool) (t : ℝ) : ℝ := if b then 1 - t/3 else t/3

lemma c_dist (b : Bool) (t u : ℝ) : |c b t - c b u| = |t-u|/3 := by
  cases b
  · simp only [c, Bool.false_eq_true, ite_false, ← sub_div]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  · simp only [c, ite_true]
    rw [show 1 - t/3 - (1 - u/3) = (u-t)/3 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3),
      abs_sub_comm]

abbrev Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

lemma H_sub (b : Bool) : H b ⊆ Q := by
  cases b <;> simp only [H, Bool.false_eq_true, ite_false, ite_true] <;>
    exact prod_mono le_rfl (Icc_subset_Icc (by norm_num) (by norm_num))

/-- Step 1: one step of the orbit in the two coordinates. -/
lemma link {b : Bool} {p q : ℝ × ℝ} (hp : p ∈ Q) (hq : q ∈ Q) :
    (p ∈ H b ∧ q = F p) ↔ (q.1 = c b p.1 ∧ p.2 = c b q.2) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [mem_prod, mem_Icc] at hp hq
  cases b
  · simp only [H, c, F, mem_prod, mem_Icc, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨⟨_,h⟩,e⟩
      rw [ite_eq_left h.2] at e
      simp only [Prod.mk.injEq] at e
      exact ⟨e.1, by linarith [e.2]⟩
    · rintro ⟨e,f⟩
      have : y ≤ 1/3 := by linarith
      rw [ite_eq_left this]
      exact ⟨⟨hp.1,hp.2.1,this⟩, Prod.ext e (by simp only; linarith)⟩
  · simp only [H, c, F, mem_prod, mem_Icc, ite_true]
    constructor
    · rintro ⟨⟨_,h⟩,e⟩
      rw [ite_eq_right (by linarith)] at e
      simp only [Prod.mk.injEq] at e
      exact ⟨e.1, by linarith [e.2]⟩
    · rintro ⟨e,f⟩
      have : 2/3 ≤ y := by linarith
      rw [ite_eq_right (by linarith)]
      exact ⟨⟨hp.1,this,hp.2.2⟩, Prod.ext e (by simp only; linarith)⟩

lemma follows_iff {s : Seq} {q : ℤ → ℝ × ℝ} (hq : ∀ k, q k ∈ Q) : Follows s q ↔
    ∀ k, (q (k+1)).1 = c (s k) (q k).1 ∧ (q k).2 = c (s k) (q (k+1)).2 :=
  forall_congr' fun k => link (hq k) (hq (k+1))

lemma follows_mem {s : Seq} {q : ℤ → ℝ × ℝ} (h : Follows s q) (k : ℤ) : q k ∈ Q := H_sub _ (h k).1

abbrev I := unitInterval

def cI (b : Bool) (t : I) : I := ⟨c b t, by
  have := t.2.1; have := t.2.2
  cases b <;> simp only [c, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith⟩

/-- All sequences in the square, with the distance `sup_k max(|x_k - x_k'|, |y_k - y_k'|)`. -/
abbrev Y := ℤ →ᵇ I × I

/-- The map of step 1 whose fixed points are the orbits. -/
def T (s : Seq) (f : Y) : Y := BoundedContinuousFunction.mkOfDiscrete
  (fun k => (cI (s (k-1)) (f (k-1)).1, cI (s k) (f (k+1)).2)) 1 (fun j k => by
    have one (x y : I) : dist x y ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
    exact max_le (one _ _) (one _ _))

lemma contracts (s : Seq) : ContractingWith (1/3) (T s) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  have e : ((1/3 : NNReal) : ℝ) = 1/3 := by norm_num
  rw [e, dist_le (by positivity)]
  intro k
  have cd (b : Bool) (t u : I) : dist (cI b t) (cI b u) = 1/3 * dist t u := by
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact (c_dist b t u).trans (by ring)
  refine max_le ?_ ?_
  · change dist (cI _ _) (cI _ _) ≤ _
    rw [cd]
    gcongr
    exact (le_max_left _ _).trans (dist_coe_le_dist (k-1))
  · change dist (cI _ _) (cI _ _) ≤ _
    rw [cd]
    gcongr
    exact (le_max_right _ _).trans (dist_coe_le_dist (k+1))

/-- Step 1: for every sequence of symbols there is exactly one orbit. -/
theorem code (s : Seq) : ∃! q, Follows s q := by
  have : Nonempty Y := ⟨BoundedContinuousFunction.const _ (0,0)⟩
  let f := (contracts s).fixedPoint
  have hf : T s f = f := (contracts s).fixedPoint_isFixedPt
  have fk (k : ℤ) : f k = (cI (s (k-1)) (f (k-1)).1, cI (s k) (f (k+1)).2) :=
    (DFunLike.congr_fun hf k).symm
  let q (k : ℤ) : ℝ × ℝ := ((f k).1, (f k).2)
  refine ⟨q, (follows_iff fun k => ⟨(f k).1.2, (f k).2.2⟩).mpr fun k => ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (fun z : I × I => (z.1:ℝ)) (fk (k+1))
    simpa [q, cI] using this
  · exact congrArg (fun z : I × I => (z.2:ℝ)) (fk k)
  · intro r hr
    have rm := follows_mem hr
    let g : Y := BoundedContinuousFunction.mkOfDiscrete
      (fun k => (⟨(r k).1, (rm k).1⟩, ⟨(r k).2, (rm k).2⟩)) 1 (fun j k => by
        have one (x y : I) : dist x y ≤ 1 := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_le]
          constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
        exact max_le (one _ _) (one _ _))
    have h := (follows_iff rm).mp hr
    have hg : T s g = g := by
      ext k
      · change c (s (k-1)) (r (k-1)).1 = (r k).1
        have := (h (k-1)).1
        rw [sub_add_cancel] at this
        exact this.symm
      · exact (h k).2.symm
    have e : g = f := (contracts s).fixedPoint_unique hg
    funext k
    have := DFunLike.congr_fun e k
    exact Prod.ext (congrArg (fun z : I × I => (z.1:ℝ)) this)
      (congrArg (fun z : I × I => (z.2:ℝ)) this)

/-- The orbit `(p_k)` that belongs to `s`. -/
def orb (s : Seq) : ℤ → ℝ × ℝ := (code s).choose
lemma orb_follows (s : Seq) : Follows s (orb s) := (code s).choose_spec.1
lemma orb_unique {s : Seq} {q : ℤ → ℝ × ℝ} (h : Follows s q) : q = orb s :=
  (code s).choose_spec.2 q h

lemma orb_shift (s : Seq) : orb (σ s) = fun k => orb s (k+1) :=
  (orb_unique fun k => orb_follows s (k+1)).symm

lemma mem_strips {p : ℝ × ℝ} : p ∈ H false ∪ H true ↔ ∃ b, p ∈ H b := by simp

lemma orb_mem (s : Seq) : orb s 0 ∈ Λ :=
  ⟨orb s, fun k => ⟨mem_strips.mpr ⟨_, (orb_follows s k).1⟩, (orb_follows s k).2⟩, rfl⟩

lemma strips_disjoint {p : ℝ × ℝ} {a b : Bool} (ha : p ∈ H a) (hb : p ∈ H b) : a = b := by
  cases a <;> cases b <;> simp only [H, mem_prod, mem_Icc, Bool.false_eq_true, ite_false,
    ite_true] at ha hb ⊢ <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]

/-- Step 2: `F` is injective on the two strips, as the images are disjoint. -/
lemma F_inj {p q : ℝ × ℝ} {a b : Bool} (ha : p ∈ H a) (hb : q ∈ H b) (h : F p = F q) : p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  cases a <;> cases b <;> simp only [H, F, mem_prod, mem_Icc, Bool.false_eq_true, ite_false,
    ite_true] at ha hb h
  · rw [ite_eq_left ha.2.2, ite_eq_left hb.2.2] at h
    simp only [Prod.mk.injEq] at h ⊢; constructor <;> linarith [h.1, h.2]
  · rw [ite_eq_left ha.2.2, ite_eq_right (by linarith [hb.2.1])] at h
    simp only [Prod.mk.injEq] at h; linarith [h.1, ha.1.2, hb.1.2]
  · rw [ite_eq_right (by linarith [ha.2.1]), ite_eq_left hb.2.2] at h
    simp only [Prod.mk.injEq] at h; linarith [h.1, ha.1.2, hb.1.2]
  · rw [ite_eq_right (by linarith [ha.2.1]), ite_eq_right (by linarith [hb.2.1])] at h
    simp only [Prod.mk.injEq] at h ⊢; constructor <;> linarith [h.1, h.2]

lemma orb_inj {s t : Seq} (h : orb s 0 = orb t 0) : s = t := by
  have all (k : ℤ) : orb s k = orb t k := by
    induction k using Int.induction_on with
    | zero => exact h
    | succ k ih => rw [(orb_follows s k).2, (orb_follows t k).2, ih]
    | pred k ih =>
      have a := orb_follows s (-k-1)
      have b := orb_follows t (-k-1)
      rw [sub_add_cancel] at a b
      exact F_inj a.1 b.1 (by rw [← a.2, ← b.2, ih])
  funext k
  exact strips_disjoint (orb_follows s k).1 (all k ▸ (orb_follows t k).1)

/-- Step 2: the first coordinate is computed from the past. -/
lemma past {s t : Seq} (n : ℕ) (k : ℤ) (h : ∀ j, k-n ≤ j → j < k → s j = t j) :
    |(orb s k).1 - (orb t k).1| ≤ (1/3)^n := by
  induction n generalizing k with
  | zero =>
    have a := (follows_mem (orb_follows s) k).1
    have b := (follows_mem (orb_follows t) k).1
    rw [pow_zero, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  | succ n ih =>
    have a := ((follows_iff (follows_mem (orb_follows s))).mp (orb_follows s) (k-1)).1
    have b := ((follows_iff (follows_mem (orb_follows t))).mp (orb_follows t) (k-1)).1
    rw [sub_add_cancel] at a b
    push_cast at h
    rw [a, b, h (k-1) (by omega) (by omega), c_dist, pow_succ]
    have := ih (k-1) fun j h1 h2 => h j (by omega) (by omega)
    linarith

/-- Step 2: the second coordinate is computed from the future. -/
lemma future {s t : Seq} (n : ℕ) (k : ℤ) (h : ∀ j, k ≤ j → j < k+n → s j = t j) :
    |(orb s k).2 - (orb t k).2| ≤ (1/3)^n := by
  induction n generalizing k with
  | zero =>
    have a := (follows_mem (orb_follows s) k).2
    have b := (follows_mem (orb_follows t) k).2
    rw [pow_zero, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  | succ n ih =>
    have a := ((follows_iff (follows_mem (orb_follows s))).mp (orb_follows s) k).2
    have b := ((follows_iff (follows_mem (orb_follows t))).mp (orb_follows t) k).2
    push_cast at h
    rw [a, b, h k (by omega) (by omega), c_dist, pow_succ]
    have := ih (k+1) fun j h1 h2 => h j (by omega) (by omega)
    linarith

/-- Two sequences are close if they agree for all `|k| ≤ m` with a large `m`. -/
lemma near_iff {s : Seq} {U : Set Seq} :
    U ∈ 𝓝 s ↔ ∃ m : ℕ, {t : Seq | ∀ j : ℤ, |j| ≤ m → t j = s j} ⊆ U := by
  constructor
  · intro h
    rw [nhds_pi, Filter.mem_pi] at h
    obtain ⟨J,hJ,V,hV,sub⟩ := h
    obtain ⟨m,hm⟩ : ∃ m : ℕ, ∀ j ∈ J, |j| ≤ m := by
      obtain ⟨b,hb⟩ := (hJ.image fun j : ℤ => j.natAbs).bddAbove
      refine ⟨b, fun j hj => ?_⟩
      have := hb (mem_image_of_mem _ hj)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    refine ⟨m, fun t ht => sub fun j hj => ?_⟩
    rw [ht j (hm j hj)]
    exact mem_of_mem_nhds (hV j)
  · rintro ⟨m,hm⟩
    refine mem_of_superset ?_ hm
    have fin : (Icc (-(m:ℤ)) m).Finite := finite_Icc _ _
    refine mem_of_superset (set_pi_mem_nhds (s := fun j => {s j}) fin
      fun j _ => (isOpen_discrete _).mem_nhds rfl) ?_
    exact fun t ht j hj => ht j (abs_le.mp hj)

lemma orb_continuous : Continuous fun s => orb s 0 := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/3:ℝ) < 1)
  refine near_iff.mpr ⟨m, fun t ht => ?_⟩
  refine lt_of_le_of_lt (max_le ?_ ?_) hm
  · exact past m 0 fun j h1 h2 => ht j (abs_le.mpr ⟨by omega, by omega⟩)
  · exact future m 0 fun j h1 h2 => ht j (abs_le.mpr ⟨by omega, by omega⟩)

/-- Step 2: the coding is a homeomorphism from the sequences to `Λ`. -/
def π : Seq ≃ₜ Λ := Continuous.homeoOfEquivCompactToT2
  (f := Equiv.ofBijective (fun s => (⟨orb s 0, orb_mem s⟩ : Λ)) (by
    refine ⟨fun s t h => orb_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨p,q,hq,rfl⟩
    choose s hs using fun k => mem_strips.mp (hq k).1
    refine ⟨s, Subtype.ext ?_⟩
    exact (congrFun (orb_unique (s := s) fun k => ⟨hs k, (hq k).2⟩) 0).symm))
  (orb_continuous.subtype_mk _)

lemma π_apply (s : Seq) : (π s : ℝ × ℝ) = orb s 0 := rfl

lemma π_σ (s : Seq) : (π (σ s) : ℝ × ℝ) = F (π s) := by
  rw [π_apply, orb_shift, π_apply]
  exact (orb_follows s 0).2

lemma π_iter (k : ℕ) (s : Seq) : (π (σ^[k] s) : ℝ × ℝ) = F^[k] (π s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', π_σ, ih, iterate_succ_apply']

/-- The periodic continuation of a word. -/
def extend (k : ℕ) (hk : 1 ≤ k) (w : Fin k → Bool) : Seq := fun j => w ⟨(j % k).toNat, by
  have := Int.emod_lt_of_pos j (by omega : (0:ℤ) < k); omega⟩

lemma extend_period (k : ℕ) (hk : 1 ≤ k) (w : Fin k → Bool) : σ^[k] (extend k hk w) = extend k hk w := by
  funext j
  rw [σ_iter]
  simp [extend]

/-- Step 3: there are `2^k` sequences of period `k`. -/
lemma count (k : ℕ) (hk : 1 ≤ k) : {s : Seq | σ^[k] s = s}.ncard = 2^k := by
  have e : {s : Seq | σ^[k] s = s} = range (extend k hk) := by
    ext s
    constructor
    · intro h
      refine ⟨fun i => s i.val, funext fun j => ?_⟩
      have per : Periodic s (k:ℤ) := fun j => by rw [← σ_iter k s j, h]
      have h0 := Int.emod_nonneg j (by omega : (k:ℤ) ≠ 0)
      simp only [extend, Int.toNat_of_nonneg h0]
      rw [Int.emod_def, mul_comm]
      exact per.sub_int_mul_eq _
    · rintro ⟨w,rfl⟩; exact extend_period k hk w
  have inj : Injective (extend k hk) := by
    intro v w h
    funext i
    have := congrFun h i.val
    have red : ((i.val:ℤ) % k).toNat = i.val := by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)]; simp
    simpa only [extend, red] using this
  rw [e, ← image_univ, ncard_image_of_injective _ inj, ncard_univ]
  simp

/-- Step 3: periodic sequences are dense. -/
lemma periodic_dense : Dense {s : Seq | ∃ k, 1 ≤ k ∧ σ^[k] s = s} := by
  intro s
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨m,hm⟩ := near_iff.mp hU
  let k := 2*m+1
  let w : Fin k → Bool := fun i => s (if (i.val:ℤ) ≤ m then i.val else i.val - k)
  refine ⟨extend k (by omega) w, hm fun j hj => ?_, k, by omega, extend_period _ _ _⟩
  rw [abs_le] at hj
  have kk : (k:ℤ) = 2*m+1 := by simp [k]
  have : ((j % k).toNat : ℤ) = j % k := Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))
  simp only [extend, w, this]
  congr 1
  rcases le_or_gt 0 j with h|h
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left hj.2]
  · have : j % k = j + k := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this, ite_eq_right (by omega)]; ring

/-- Step 3: a sequence that contains every finite word. The block from `2^i` to `2^(i+1) - 1`
contains the word with the number `i.unpair.1`. -/
def t : Seq := fun j => if j < 0 then false else
  ((Encodable.decode (α := List Bool) (Nat.log 2 j.toNat).unpair.1).getD []).getD
    (j.toNat - 2^(Nat.log 2 j.toNat)) false

lemma words (l : List Bool) : ∃ i : ℕ, ∀ (n : ℕ) (hn : n < l.length), t ((i:ℤ)+n) = l[n] := by
  let e := Nat.pair (Encodable.encode l) l.length
  refine ⟨2^e, fun n hn => ?_⟩
  have big : l.length < 2^e := (Nat.right_le_pair _ _).trans_lt Nat.lt_two_pow_self
  have lg : Nat.log 2 (2^e+n) = e := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
    constructor
    · omega
    · rw [pow_succ]; omega
  have tn : (((2^e:ℕ):ℤ)+n).toNat = 2^e+n := by
    rw [← Nat.cast_add]; exact Int.toNat_natCast _
  unfold t
  rw [ite_eq_right (not_lt.mpr (by positivity)), tn, lg]
  simp [e, hn]

/-- Step 3: the orbit of `t` is dense. -/
lemma orbit_dense : Dense {s : Seq | ∃ k : ℕ, s = σ^[k] t} := by
  intro s
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨m,hm⟩ := near_iff.mp hU
  obtain ⟨i,hi⟩ := words (List.ofFn fun n : Fin (2*m+1) => s ((n.val:ℤ)-m))
  refine ⟨σ^[i+m] t, hm fun j hj => ?_, i+m, rfl⟩
  rw [abs_le] at hj
  have h0 : ((j+m).toNat : ℤ) = j+m := Int.toNat_of_nonneg (by omega)
  have := hi (j+m).toNat (by rw [List.length_ofFn]; omega)
  rw [σ_iter]
  simp only [List.getElem_ofFn, h0] at this
  rw [show j + ((i+m : ℕ):ℤ) = i + (j+m) by push_cast; ring, this]
  congr 1; ring

/-- top.hyperbolic-dynamics.horseshoe.proof. Part (a): one orbit for each sequence, and the coding
is a homeomorphism that carries the shift to `F`. Part (b): the number of periodic points, their
density, and a dense orbit. -/
theorem horseshoe :
    (∀ s : Seq, ∃! q : ℤ → ℝ × ℝ, ∀ k, q k ∈ H (s k) ∧ q (k+1) = F (q k)) ∧
    (∃ π : Seq ≃ₜ Λ,
      (∀ (s : Seq) (q : ℤ → ℝ × ℝ), (∀ k, q k ∈ H (s k) ∧ q (k+1) = F (q k)) → (π s : ℝ × ℝ) = q 0) ∧
      ∀ s, (π (σ s) : ℝ × ℝ) = F (π s)) ∧
    (∀ k, 1 ≤ k → {p ∈ Λ | F^[k] p = p}.ncard = 2^k) ∧
    Dense {p : Λ | ∃ k, 1 ≤ k ∧ F^[k] (p : ℝ × ℝ) = p} ∧
    ∃ p : Λ, Dense {y : Λ | ∃ k : ℕ, (y : ℝ × ℝ) = F^[k] (p : ℝ × ℝ)} := by
  refine ⟨code, ⟨π, fun s q h => ?_, π_σ⟩, fun k hk => ?_, ?_, π t, ?_⟩
  · rw [orb_unique h]; rfl
  · rw [← count k hk]
    refine (ncard_congr (fun s _ => (π s : ℝ × ℝ)) ?_ ?_ ?_).symm
    · intro s hs
      exact ⟨(π s).2, by rw [← π_iter, show σ^[k] s = s from hs]⟩
    · intro s r _ _ h
      exact π.injective (Subtype.ext h)
    · rintro p ⟨hp,h⟩
      refine ⟨π.symm ⟨p,hp⟩, ?_, by simp⟩
      apply π.injective
      apply Subtype.ext
      rw [π_iter]; simpa using h
  · refine (π.surjective.denseRange.dense_image π.continuous periodic_dense).mono ?_
    rintro _ ⟨s,⟨k,hk,h⟩,rfl⟩
    exact ⟨k, hk, by rw [← π_iter, h]⟩
  · refine (π.surjective.denseRange.dense_image π.continuous orbit_dense).mono ?_
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k, π_iter k t⟩

end
end Arche.Lessons.HyperbolicDynamics.Horseshoe
