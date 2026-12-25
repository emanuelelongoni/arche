import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Basic
import Arche.Lessons.Next.N14Orbits.WhatMapsKeep

/-! Counting returns decides a finite system without tails (`top.orbits.counts-decide`).
The least period of `x` is `Function.minimalPeriod T x`. -/

namespace Arche.Lessons.Next.N14Orbits.CountsDecide

open Function

variable {X Y : Type*} {T : X → X} {S : Y → Y}

/-- The number of points of the least period `n`: the `c_n` of the proof. -/
noncomputable def c (T : X → X) (n : ℕ) : ℕ := Nat.card {x // minimalPeriod T x = n}

/-- Step 1. A conjugacy matches the points that are back after `n` steps. -/
theorem step1 {h : X → Y} (hb : Bijective h) (hs : Semiconj h T S) (n : ℕ) :
    Nat.card {x // T^[n] x = x} = Nat.card {y // S^[n] y = y} :=
  Nat.card_congr (WhatMapsKeep.returns_bijOn hs hb n).equiv

/-- Step 2, the count: the points back after `n` steps are those whose least period divides `n`. -/
theorem card_returns [Finite X] (T : X → X) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {x // T^[n] x = x} = ∑ d ∈ n.divisors, c T d := by
  classical
  have := Fintype.ofFinite X
  have hiff : ∀ x, T^[n] x = x ↔ minimalPeriod T x ∣ n := fun x =>
    isPeriodicPt_iff_minimalPeriod_dvd
  simp only [c, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := minimalPeriod T) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun d hd => congrArg _ ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.dvd_of_mem_divisors hd, h⟩⟩
  · intro x hx
    have hx' : T^[n] x = x := by simpa using hx
    exact Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨(hiff x).1 hx', by omega⟩)

/-- Step 2. The numbers of returns determine the numbers `c_n`, by induction on `n`. -/
theorem step2 [Finite X] [Finite Y]
    (hc : ∀ n, 1 ≤ n → Nat.card {x // T^[n] x = x} = Nat.card {y // S^[n] y = y}) (n : ℕ)
    (hn : 1 ≤ n) : c T n = c S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := hc n hn
    rw [card_returns T hn, card_returns S hn, ← Nat.cons_self_properDivisors (by omega),
      Finset.sum_cons, Finset.sum_cons] at h
    have h2 : ∑ d ∈ n.properDivisors, c T d = ∑ d ∈ n.properDivisors, c S d :=
      Finset.sum_congr rfl fun d hd =>
        ih d (Nat.mem_properDivisors.1 hd).2 (Nat.pos_of_mem_properDivisors hd)
    omega

/-- Two times show the same point of a cycle exactly if they agree modulo its length. -/
theorem same_point {x : X} (hx : x ∈ periodicPts T) (i j : ℕ) :
    T^[i] x = T^[j] x ↔ i % minimalPeriod T x = j % minimalPeriod T x := by
  have hpos := minimalPeriod_pos_of_mem_periodicPts hx
  constructor
  · intro h
    rw [← iterate_mod_minimalPeriod_eq (n := i), ← iterate_mod_minimalPeriod_eq (n := j)] at h
    exact iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h
  · intro h
    rw [← iterate_mod_minimalPeriod_eq (n := i), h, iterate_mod_minimalPeriod_eq]

/-- Step 3. If every point is periodic, "`y` is on the orbit of `x`" is an equivalence relation: one
reaches every point of a cycle from every other. Its classes are the cycles. -/
def cycles (hT : ∀ x, x ∈ periodicPts T) : Setoid X where
  r x y := ∃ n, T^[n] x = y
  iseqv :=
    { refl := fun _ => ⟨0, rfl⟩
      symm := by
        rintro x _ ⟨n, rfl⟩
        refine ⟨n * minimalPeriod T x - n, ?_⟩
        have hle : n ≤ n * minimalPeriod T x :=
          Nat.le_mul_of_pos_right n (minimalPeriod_pos_of_mem_periodicPts (hT x))
        rw [← iterate_add_apply, Nat.sub_add_cancel hle]
        exact (isPeriodicPt_minimalPeriod T x).const_mul n
      trans := by
        rintro x _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨n + m, iterate_add_apply T n m x⟩ }

section Cycles

variable (hT : ∀ x, x ∈ periodicPts T)

/-- The length of a cycle, read off at its chosen point. -/
noncomputable def len (q : Quotient (cycles hT)) : ℕ := minimalPeriod T q.out

theorem len_pos (q : Quotient (cycles hT)) : 1 ≤ len hT q :=
  minimalPeriod_pos_of_mem_periodicPts (hT _)

/-- Every point is reached from the chosen point of its cycle. -/
theorem reached (x : X) : ∃ m, T^[m] (Quotient.mk (cycles hT) x).out = x :=
  Quotient.exact (s := cycles hT) (Quotient.out_eq _)

theorem mk_iterate (q : Quotient (cycles hT)) (m : ℕ) :
    Quotient.mk (cycles hT) (T^[m] q.out) = q := by
  have h : Quotient.mk (cycles hT) q.out = Quotient.mk (cycles hT) (T^[m] q.out) :=
    Quotient.sound (s := cycles hT) ⟨m, rfl⟩
  rw [← h, Quotient.out_eq]

/-- Step 4, the count: a cycle of length `n` has `n` points, all of the least period `n`. So there
are `c_n / n` cycles of length `n`. -/
theorem card_cycles (n : ℕ) : c T n = Nat.card {q // len hT q = n} * n := by
  have hbij : Bijective fun a : {q // len hT q = n} × Fin n =>
      (⟨T^[a.2.1] a.1.1.out, by
        rw [minimalPeriod_apply_iterate (hT _)]; exact a.1.2⟩ : {x // minimalPeriod T x = n}) := by
    constructor
    · rintro ⟨⟨q, hq⟩, k⟩ ⟨⟨q', hq'⟩, k'⟩ h
      have h1 : T^[k.1] q.out = T^[k'.1] q'.out := congrArg Subtype.val h
      obtain rfl : q = q' := by rw [← mk_iterate hT q k.1, h1, mk_iterate]
      have h2 := (same_point (hT _) _ _).1 h1
      change k.1 % len hT q = k'.1 % len hT q at h2
      rw [hq, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h2
      rw [Fin.ext h2]
    · rintro ⟨x, hx⟩
      obtain ⟨m, hm⟩ := reached hT x
      have hl : len hT (Quotient.mk _ x) = n := by
        rw [← hx, len]
        conv_rhs => rw [← hm, minimalPeriod_apply_iterate (hT _)]
      have hn : 0 < n := hl ▸ len_pos hT _
      refine ⟨(⟨Quotient.mk _ x, hl⟩, ⟨m % n, Nat.mod_lt _ hn⟩), Subtype.ext ?_⟩
      change T^[m % n] (Quotient.mk (cycles hT) x).out = x
      rw [← hl]
      exact iterate_mod_minimalPeriod_eq.trans hm
  rw [c, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod, Nat.card_fin]

end Cycles

/-- Step 4. Match the cycles of the same length, choose a point in each, and send `T^k(x)` to
`S^k(y)` for the chosen points `x`, `y` of matched cycles. -/
theorem step4 [Finite X] [Finite Y] (hT : ∀ x, x ∈ periodicPts T) (hS : ∀ y, y ∈ periodicPts S)
    (hc : ∀ n, 1 ≤ n → c T n = c S n) : ∃ h : X → Y, Bijective h ∧ Semiconj h T S := by
  -- the matching `E` of the cycles
  have hE : ∀ n, Nonempty ({q // len hT q = n} ≃ {r // len hS r = n}) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty {q // len hT q = 0} := ⟨fun q => by have := len_pos hT q.1; omega⟩
      have : IsEmpty {r // len hS r = 0} := ⟨fun r => by have := len_pos hS r.1; omega⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · have h := hc n hn
      rw [card_cycles hT, card_cycles hS] at h
      exact Finite.card_eq.1 (Nat.eq_of_mul_eq_mul_right hn h)
  let e := fun n => Classical.choice (hE n)
  let E := Equiv.ofFiberEquiv e
  have hlen : ∀ q, len hS (E q) = len hT q := Equiv.ofFiberEquiv_map e
  -- times that agree for `T` agree for `S`, and conversely
  have htimes : ∀ q i j, S^[i] (E q).out = S^[j] (E q).out ↔ T^[i] q.out = T^[j] q.out := by
    intro q i j
    rw [same_point (hS _), same_point (hT _)]
    change i % len hS (E q) = j % len hS (E q) ↔ i % len hT q = j % len hT q
    rw [hlen]
  choose k hk using reached hT
  let h : X → Y := fun x => S^[k x] (E (Quotient.mk _ x)).out
  have hval : ∀ q m, h (T^[m] q.out) = S^[m] (E q).out := by
    intro q m
    have h1 := hk (T^[m] q.out)
    change S^[k (T^[m] q.out)] (E (Quotient.mk _ (T^[m] q.out))).out = _
    rw [mk_iterate] at h1 ⊢
    exact (htimes q _ _).2 h1
  refine ⟨h, ⟨fun x x' hxx => ?_, fun y => ?_⟩, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := reached hT x
    obtain ⟨m', hm'⟩ := reached hT x'
    rw [← hm, ← hm', hval, hval] at hxx
    have hq : Quotient.mk (cycles hT) x = Quotient.mk (cycles hT) x' := by
      apply E.injective
      rw [← mk_iterate hS (E (Quotient.mk _ x)) m, hxx, mk_iterate]
    rw [← hq] at hxx hm'
    rw [← hm, ← hm']
    exact (htimes _ _ _).1 hxx
  · obtain ⟨m, hm⟩ := reached hS y
    refine ⟨T^[m] (E.symm (Quotient.mk _ y)).out, ?_⟩
    rw [hval, E.apply_symm_apply, hm]
  · obtain ⟨m, hm⟩ := reached hT x
    rw [← hm, ← iterate_succ_apply' T, hval, hval, iterate_succ_apply']

/-- `top.orbits.counts-decide.proof`: bijections `T`, `S` of finite sets are conjugate if and only
if for every `n ≥ 1` equally many points are back after `n` steps. -/
theorem counts_decide [Finite X] [Finite Y] (hT : Bijective T) (hS : Bijective S) :
    (∃ h : X → Y, Bijective h ∧ Semiconj h T S) ↔
      ∀ n, 1 ≤ n → Nat.card {x // T^[n] x = x} = Nat.card {y // S^[n] y = y} :=
  ⟨fun ⟨_, hb, hs⟩ n _ => step1 hb hs n, fun hc =>
    -- every point is periodic, by `top.orbits.no-tail`
    step4 hT.1.mem_periodicPts hS.1.mem_periodicPts (step2 hc)⟩

end Arche.Lessons.Next.N14Orbits.CountsDecide
