import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Units, zero divisors and square roots of one among functions
-/

namespace Arche.Lessons.Next.N1Cancel.Functions

/-- A zero divisor is a nonzero element that a nonzero element kills from one side. -/
def ZeroDivisor {R : Type*} [Ring R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ (a * x = 0 ∨ x * a = 0)

theorem zeroDivisor_iff {R : Type*} [CommRing R] (a : R) :
    ZeroDivisor a ↔ a ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ a * x = 0 := by
  simp only [ZeroDivisor, mul_comm _ a, or_self]

/-! ## Which functions can be cancelled? -/

/-- Step 1, first case: a function without a zero is a unit of `F^X`. -/
theorem all_unit {X F : Type*} [Field F] (f : X → F) (hf : ∀ x, f x ≠ 0) : IsUnit f :=
  IsUnit.of_mul_eq_one (fun x => (f x)⁻¹) (funext fun x => mul_inv_cancel₀ (hf x))

/-- Step 1, second case: one zero makes a zero divisor of `F^X`. -/
theorem all_zeroDivisor {X F : Type*} [Field F] (f : X → F) (h0 : f ≠ 0) (hf : ∃ p, f p = 0) :
    ZeroDivisor f := by
  classical
  obtain ⟨p, hp⟩ := hf
  refine (zeroDivisor_iff f).mpr ⟨h0, fun x => if x = p then 1 else 0, fun h => ?_, ?_⟩
  · simpa using congrFun h p
  · funext x
    by_cases hx : x = p
    · simp [hx, hp]
    · simp [hx]

section Interval

variable {a b : ℝ}

/-- Step 2: a continuous function is a unit exactly if it has no zero. -/
theorem unit_iff (f : C(Set.Icc a b, ℝ)) : IsUnit f ↔ ∀ x, f x ≠ 0 := by
  constructor
  · intro hu p hp
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have h1 : f p * g p = 1 := DFunLike.congr_fun hg p
    rw [hp, zero_mul] at h1
    exact zero_ne_one h1
  · intro hf
    refine IsUnit.of_mul_eq_one ⟨fun x => (f x)⁻¹, f.continuous.inv₀ hf⟩ ?_
    ext x
    exact mul_inv_cancel₀ (hf x)

/-- Step 3: a function that is zero between `c` and `d` is killed by the bump
`max(0, (x - c)(d - x))`. -/
theorem bump (f : C(Set.Icc a b, ℝ)) {c d : ℝ} (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b)
    (hcd : c < d) (hf : ∀ x : Set.Icc a b, c < x → (x : ℝ) < d → f x = 0) :
    ∃ g : C(Set.Icc a b, ℝ), g ≠ 0 ∧ f * g = 0 := by
  let g : C(Set.Icc a b, ℝ) := ⟨fun x => max 0 (((x : ℝ) - c) * (d - x)), by fun_prop⟩
  have hpos : ∀ x : Set.Icc a b, c < x → (x : ℝ) < d → 0 < g x := fun x h1 h2 =>
    lt_max_of_lt_right (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
  have hzero : ∀ x : Set.Icc a b, ¬ (c < x ∧ (x : ℝ) < d) → g x = 0 := by
    intro x hx
    refine max_eq_left (?_ : ((x : ℝ) - c) * (d - x) ≤ 0)
    rcases le_or_gt (x : ℝ) c with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have h' : d ≤ x := not_lt.mp fun h2 => hx ⟨h, h2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  refine ⟨g, fun h0 => ?_, ?_⟩
  · have hm := hpos ⟨(c + d) / 2, by constructor <;> linarith [hc.1, hd.2]⟩
      (by change c < (c + d) / 2; linarith) (by change (c + d) / 2 < d; linarith)
    rw [h0] at hm
    exact lt_irrefl _ hm
  · ext x
    change f x * g x = 0
    by_cases hx : c < x ∧ (x : ℝ) < d
    · rw [hf x hx.1 hx.2, zero_mul]
    · rw [hzero x hx, mul_zero]

/-- Step 4: a function that is killed by a nonzero `g` is zero between two points. -/
theorem interval_of_killed (hab : a < b) (f g : C(Set.Icc a b, ℝ)) (hg : g ≠ 0) (hfg : f * g = 0) :
    ∃ c ∈ Set.Icc a b, ∃ d ∈ Set.Icc a b, c < d ∧
      ∀ x : Set.Icc a b, c < x → (x : ℝ) < d → f x = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, g p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (ContinuousMap.ext hall)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ x : Set.Icc a b, |(x : ℝ) - p| < δ → g x ≠ 0 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp g.continuous p |g p| (abs_pos.mpr hp)
    refine ⟨δ, hδ, fun x hx h0 => ?_⟩
    have := h x hx
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  have hpa := p.2.1
  have hpb := p.2.2
  refine ⟨max a (p - δ / 2), ⟨le_max_left _ _, max_le hab.le (by linarith)⟩,
    min b (p + δ / 2), ⟨le_min hab.le (by linarith), min_le_left _ _⟩, ?_, fun x h1 h2 => ?_⟩
  · exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
  · have h3 := lt_of_le_of_lt (le_max_right _ _) h1
    have h4 := lt_of_lt_of_le h2 (min_le_right _ _)
    have hx : g x ≠ 0 := hball x (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h0 : f x * g x = 0 := DFunLike.congr_fun hfg x
    exact (mul_eq_zero.mp h0).resolve_right hx

theorem zeroDivisor_interval (hab : a < b) (f : C(Set.Icc a b, ℝ)) (h0 : f ≠ 0) :
    ZeroDivisor f ↔ ∃ c ∈ Set.Icc a b, ∃ d ∈ Set.Icc a b, c < d ∧
      ∀ x : Set.Icc a b, c < x → (x : ℝ) < d → f x = 0 := by
  rw [zeroDivisor_iff]
  constructor
  · rintro ⟨-, g, hg, hfg⟩
    exact interval_of_killed hab f g hg hfg
  · rintro ⟨c, hc, d, hd, hcd, hf⟩
    exact ⟨h0, bump f hc hd hcd hf⟩

/-- The function `x ↦ x - m`. -/
def shift (a b m : ℝ) : C(Set.Icc a b, ℝ) := ⟨fun x => (x : ℝ) - m, by fun_prop⟩

/-- Step 5: `x ↦ x - m` has exactly one zero, and is neither a unit nor a zero divisor. -/
theorem shift_neither (hab : a < b) {m : ℝ} (hm : m ∈ Set.Icc a b) :
    ¬ IsUnit (shift a b m) ∧ ¬ ZeroDivisor (shift a b m) := by
  constructor
  · intro hu
    exact (unit_iff _).mp hu ⟨m, hm⟩ (sub_self m)
  · intro hz
    obtain ⟨c, hc, d, hd, hcd, hf⟩ := (zeroDivisor_interval hab _ hz.1).mp hz
    have key : ∀ y, c < y → y < d → y = m := fun y h1 h2 =>
      sub_eq_zero.mp (hf ⟨y, (hc.1.trans h1.le), (h2.le.trans hd.2)⟩ h1 h2)
    have h1 := key ((c + d) / 2) (by linarith) (by linarith)
    have h2 := key ((c + (c + d) / 2) / 2) (by linarith) (by linarith)
    linarith

end Interval

/-- `ring.cancel.function-divisors.proof`. (a) In `F^X` a nonzero function without a zero is a unit,
and one with a zero is a zero divisor. (b) For `a < b` a nonzero `f` in `C([a,b])` is a unit exactly
if it has no zero, and a zero divisor exactly if it vanishes between some `c < d` of `[a,b]`. So
`x ↦ x - m` with `m ∈ [a,b]` is neither. -/
theorem functionDivisors :
    (∀ (X F : Type*) [Field F] (f : X → F), f ≠ 0 →
      ((∀ x, f x ≠ 0) → IsUnit f) ∧ ((∃ x, f x = 0) → ZeroDivisor f)) ∧
    (∀ a b : ℝ, a < b →
      (∀ f : C(Set.Icc a b, ℝ), f ≠ 0 →
        (IsUnit f ↔ ∀ x, f x ≠ 0) ∧
        (ZeroDivisor f ↔ ∃ c ∈ Set.Icc a b, ∃ d ∈ Set.Icc a b, c < d ∧
          ∀ x : Set.Icc a b, c < x → (x : ℝ) < d → f x = 0)) ∧
      ∀ m ∈ Set.Icc a b, ¬ IsUnit (shift a b m) ∧ ¬ ZeroDivisor (shift a b m)) :=
  ⟨fun _ _ _ f h0 => ⟨all_unit f, all_zeroDivisor f h0⟩, fun _ _ hab =>
    ⟨fun f h0 => ⟨unit_iff f, zeroDivisor_interval hab f h0⟩, fun _ hm => shift_neither hab hm⟩⟩

/-! ## Can algebra count the pieces of a space? -/

section Pieces

variable {X : Type*} [TopologicalSpace X]

/-- The values of a solution are `1` and `-1`. -/
theorem values {f : C(X, ℝ)} (hf : f ^ 2 = 1) (x : X) : f x = 1 ∨ f x = -1 := by
  have h : f x ^ 2 = 1 := DFunLike.congr_fun hf x
  have h0 : (f x - 1) * (f x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Step 1: the set on which a solution is `1` is an inverse image of an open and of a closed set. -/
theorem isClopen_one {f : C(X, ℝ)} (hf : f ^ 2 = 1) : IsClopen {x | f x = 1} := by
  constructor
  · exact isClosed_singleton.preimage f.continuous
  · have h : {x | f x = 1} = f ⁻¹' Set.Ioi 0 := by
      ext x
      rcases values hf x with h | h
      · simp [h]
      · simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, h]; norm_num
    rw [h]
    exact isOpen_Ioi.preimage f.continuous

open Classical in
/-- Step 1, the converse: `1` on `U` and `-1` outside. The inverse image of any set is one of `∅`,
`U`, `X \ U` and `X`. -/
noncomputable def sign (U : Set X) (hU : IsClopen U) : C(X, ℝ) where
  toFun x := if x ∈ U then 1 else -1
  continuous_toFun := by
    refine continuous_def.mpr fun s _ => ?_
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s
    · convert isOpen_univ
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h2]
    · convert hU.isOpen
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h2]
    · convert hU.compl.isOpen
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h2]
    · convert isOpen_empty
      ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h2]

open Classical in
theorem sign_sq (U : Set X) (hU : IsClopen U) : sign U hU ^ 2 = 1 := by
  ext x
  change (if x ∈ U then (1 : ℝ) else -1) ^ 2 = 1
  split_ifs <;> norm_num

open Classical in
theorem sign_one (U : Set X) (hU : IsClopen U) : {x | sign U hU x = 1} = U := by
  ext x
  change (if x ∈ U then (1 : ℝ) else -1) = 1 ↔ x ∈ U
  by_cases hx : x ∈ U
  · simp [hx]
  · simp only [hx, ite_false, iff_false]; norm_num

/-- `f` is known once `U` is known. -/
theorem known {f g : C(X, ℝ)} (hf : f ^ 2 = 1) (hg : g ^ 2 = 1)
    (h : {x | f x = 1} = {x | g x = 1}) : f = g := by
  ext x
  have hx : f x = 1 ↔ g x = 1 := Set.ext_iff.mp h x
  rcases values hf x with h1 | h1
  · rw [h1, hx.mp h1]
  · rcases values hg x with h2 | h2
    · rw [h2, hx.mpr h2]
    · rw [h1, h2]

/-- Step 1: there are as many solutions as open and closed subsets. -/
theorem ncard_solutions : {f : C(X, ℝ) | f ^ 2 = 1}.ncard = {U : Set X | IsClopen U}.ncard :=
  Set.ncard_congr (fun f _ => {x | f x = 1}) (fun _ hf => isClopen_one hf)
    (fun _ _ hf hg h => known hf hg h) (fun U hU => ⟨sign U hU, sign_sq U hU, sign_one U hU⟩)

/-- Step 2, the last remark: a third open and closed set is a cut into two disjoint nonempty open
sets. -/
theorem connected_iff : ConnectedSpace X ↔
    Nonempty X ∧ ∀ U : Set X, IsClopen U → U = ∅ ∨ U = Set.univ := by
  constructor
  · intro hX
    refine ⟨hX.toNonempty, fun U hU => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨x, -, hx, hx'⟩ := isPreconnected_univ U Uᶜ hU.isOpen hU.compl.isOpen
      (by rw [Set.union_compl_self]) (by simpa using hne.1)
      (by simpa [Set.nonempty_compl] using hne.2)
    exact hx' hx
  · rintro ⟨hne, h⟩
    refine { isPreconnected_univ := ?_, toNonempty := hne }
    rintro U V hU hV hUV ⟨x, -, hx⟩ ⟨y, -, hy⟩
    by_contra hno
    have hVU : V = Uᶜ := by
      ext z
      refine ⟨fun hz hz' => hno ⟨z, trivial, hz', hz⟩, fun hz => ?_⟩
      exact (hUV (Set.mem_univ z)).resolve_left hz
    have hc : IsClopen U := ⟨⟨hVU ▸ hV⟩, hU⟩
    rcases h U hc with h0 | h1
    · rw [h0] at hx; exact hx
    · rw [hVU, h1] at hy; exact hy (Set.mem_univ y)

/-- Connected, as the problem defines it: not empty, and not the union of two disjoint nonempty open
subsets. -/
def Connected (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ¬ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
    U ∪ V = Set.univ

/-- The definition of the problem agrees with the one of Mathlib. -/
theorem connected_def : Connected X ↔ ConnectedSpace X := by
  rw [connected_iff]
  refine and_congr_right fun _ => ⟨fun h U hU => ?_, ?_⟩
  · by_contra hne
    push Not at hne
    exact h ⟨U, Uᶜ, hU.isOpen, hU.compl.isOpen, by simpa using hne.1,
      by simpa [Set.nonempty_compl] using hne.2, disjoint_compl_right, Set.union_compl_self U⟩
  · rintro h ⟨U, V, hU, hV, hUn, hVn, hd, hu⟩
    have hVU : V = Uᶜ := (IsCompl.of_eq hd.eq_bot hu).compl_eq.symm
    rcases h U ⟨⟨hVU ▸ hV⟩, hU⟩ with h0 | h1
    · exact hUn.ne_empty h0
    · exact hVn.ne_empty (by rw [hVU, h1, Set.compl_univ])

/-- Step 2: `X` is connected exactly if two subsets are open and closed. -/
theorem connected_iff_two : ConnectedSpace X ↔ {U : Set X | IsClopen U}.ncard = 2 := by
  rw [connected_iff]
  constructor
  · rintro ⟨hne, h⟩
    have : {U : Set X | IsClopen U} = {∅, Set.univ} := by
      ext U
      refine ⟨fun hU => h U hU, ?_⟩
      rintro (rfl | rfl)
      · exact isClopen_empty
      · exact isClopen_univ
    rw [this, Set.ncard_pair Set.empty_ne_univ]
  · intro h
    obtain ⟨A, B, hAB, hs⟩ := Set.ncard_eq_two.mp h
    have hne : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      exact hAB (Subsingleton.elim A B)
    refine ⟨hne, fun U hU => ?_⟩
    have h0 : (∅ : Set X) ∈ ({A, B} : Set (Set X)) := hs ▸ isClopen_empty
    have h1 : Set.univ ∈ ({A, B} : Set (Set X)) := hs ▸ isClopen_univ
    have h2 : U ∈ ({A, B} : Set (Set X)) := hs ▸ hU
    have h3 : (∅ : Set X) ≠ Set.univ := Set.empty_ne_univ
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      first
        | exact absurd (h0.trans h1.symm) h3
        | exact Or.inl (h2.trans h0.symm)
        | exact Or.inr (h2.trans h1.symm)

/-- Step 3: the open and closed sets are the unions of pieces, one for each choice. -/
theorem ncard_pieces {k : ℕ} (P : Fin k → Set X) (ho : ∀ i, IsOpen (P i))
    (hc : ∀ i, IsConnected (P i)) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hu : ⋃ i, P i = Set.univ) : {U : Set X | IsClopen U}.ncard = 2 ^ k := by
  have hin : ∀ (T : Set (Fin k)) (i) (x), x ∈ P i → ((x ∈ ⋃ j ∈ T, P j) ↔ i ∈ T) := by
    intro T i x hx
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨?_, fun hi => ⟨i, hi, hx⟩⟩
    rintro ⟨j, hj, hxj⟩
    by_contra hi
    exact Set.disjoint_left.mp (hd i j (fun h => hi (h ▸ hj))) hx hxj
  have hcover : ∀ x, ∃ i, x ∈ P i := fun x => Set.mem_iUnion.mp (hu ▸ Set.mem_univ x)
  have hunion : ∀ T : Set (Fin k), IsOpen (⋃ j ∈ T, P j) := fun T =>
    isOpen_biUnion fun i _ => ho i
  -- the complement is the union of the others
  have hcompl : ∀ T : Set (Fin k), (⋃ j ∈ T, P j)ᶜ = ⋃ j ∈ Tᶜ, P j := by
    intro T
    ext x
    obtain ⟨i, hi⟩ := hcover x
    rw [Set.mem_compl_iff, hin T i x hi, hin Tᶜ i x hi, Set.mem_compl_iff]
  have hcard : (Set.univ : Set (Set (Fin k))).ncard = {U : Set X | IsClopen U}.ncard := by
    refine Set.ncard_congr (fun T _ => ⋃ j ∈ T, P j) (fun T _ => ?_) (fun S T _ _ h => ?_)
      (fun U hU => ?_)
    · exact ⟨⟨by rw [hcompl]; exact hunion _⟩, hunion T⟩
    · ext i
      obtain ⟨x, hx⟩ := (hc i).nonempty
      have h' : (⋃ j ∈ S, P j) = ⋃ j ∈ T, P j := h
      rw [← hin S i x hx, ← hin T i x hx, h']
    · refine ⟨{i | (P i ∩ U).Nonempty}, trivial, ?_⟩
      -- `U` meets each piece in nothing or in all of it
      have hall : ∀ i, (P i ∩ U).Nonempty → P i ⊆ U := by
        intro i hi x hx
        by_contra hxU
        obtain ⟨y, -, hy, hy'⟩ := (hc i).isPreconnected U Uᶜ hU.isOpen hU.compl.isOpen
          (by rw [Set.union_compl_self]; exact Set.subset_univ _) hi ⟨x, hx, hxU⟩
        exact hy' hy
      ext x
      obtain ⟨i, hi⟩ := hcover x
      change x ∈ (⋃ j ∈ {i | (P i ∩ U).Nonempty}, P j) ↔ x ∈ U
      rw [hin _ i x hi]
      exact ⟨fun h => hall i h hi, fun h => ⟨x, hi, h⟩⟩
  rw [← hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

end Pieces

/-- `x.ring.cancel.connected.solution`. (a) If `f² = 1` then `U = {f = 1}` is open and closed, `f` is
`-1` outside, and each open and closed `U` comes from exactly one solution. (b) `X` is connected
exactly if there are exactly two solutions; the solutions `1` and `-1` belong to `X` and `∅`.
(c) If `X` is the union of `k` disjoint open connected subsets, there are `2^k` solutions.
`Connected` is the definition of the problem, for a subset as a space of its own. -/
theorem connectedPieces (X : Type*) [TopologicalSpace X] :
    ((∀ f : C(X, ℝ), f ^ 2 = 1 →
        IsOpen {x | f x = 1} ∧ IsClosed {x | f x = 1} ∧ ∀ x, f x ≠ 1 → f x = -1) ∧
      ∀ U : Set X, IsOpen U → IsClosed U → ∃! f : C(X, ℝ), f ^ 2 = 1 ∧ {x | f x = 1} = U) ∧
    ((Connected X ↔ {f : C(X, ℝ) | f ^ 2 = 1}.ncard = 2) ∧
      ((1 : C(X, ℝ)) ^ 2 = 1 ∧ {x | (1 : C(X, ℝ)) x = 1} = Set.univ) ∧
      ((-1 : C(X, ℝ)) ^ 2 = 1 ∧ {x | (-1 : C(X, ℝ)) x = 1} = ∅)) ∧
    (∀ (k : ℕ) (P : Fin k → Set X), (∀ i, IsOpen (P i)) → (∀ i, Connected (P i)) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → ⋃ i, P i = Set.univ →
      {f : C(X, ℝ) | f ^ 2 = 1}.ncard = 2 ^ k) := by
  refine ⟨⟨fun f hf => ⟨(isClopen_one hf).isOpen, (isClopen_one hf).isClosed,
    fun x hx => (values hf x).resolve_left hx⟩, fun U ho hc => ?_⟩, ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact ⟨sign U ⟨hc, ho⟩, ⟨sign_sq U _, sign_one U _⟩, fun g hg =>
      known hg.1 (sign_sq U _) (hg.2.trans (sign_one U _).symm)⟩
  · rw [ncard_solutions, connected_def]; exact connected_iff_two
  · exact one_pow 2
  · ext x; simp
  · exact neg_one_sq
  · ext x
    change (-1 : ℝ) = 1 ↔ False
    norm_num
  · intro k P ho hc hd hu
    rw [ncard_solutions]
    exact ncard_pieces P ho (fun i => isConnected_iff_connectedSpace.mpr (connected_def.mp (hc i)))
      hd hu

end Arche.Lessons.Next.N1Cancel.Functions
