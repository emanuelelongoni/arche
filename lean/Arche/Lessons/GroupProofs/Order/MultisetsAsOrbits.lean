import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

/-!
# Multisets are tuples up to reordering

A multiset on `X` is a function `X → ℕ`, its multiplicity function; it has size `n` if its support is
finite and the multiplicities add up to `n`. The theorem is stated once, as `MultisetsAreOrbits`, and
proved twice: by matching fibres, with stars and bars for the count, and by sorting, with the shift
`c_j ↦ c_j + j` for the count. Positions and values are numbered from zero.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Order.MultisetsAsOrbits

open Equiv Finset

universe u

/-- The `n`-tuples of elements of `X`. -/
abbrev Tuple (X : Type*) (n : ℕ) := Fin n → X

/-- Permutations of the positions move the entries: the entry in position `i` moves to position
`σ i`. -/
abbrev reorder (X : Type*) (n : ℕ) : MulAction (Perm (Fin n)) (Tuple X n) where
  smul σ a := fun i => a (σ⁻¹ i)
  one_smul _ := rfl
  mul_smul σ ρ a := by
    funext i
    change a ((σ * ρ)⁻¹ i) = a (ρ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev]
    rfl

attribute [local instance] reorder

theorem inv_self {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : σ⁻¹ (σ i) = i := σ.symm_apply_apply i

theorem self_inv {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : σ (σ⁻¹ i) = i := σ.apply_symm_apply i

variable {X : Type*} {n : ℕ}

/-- The multiplicity function of a tuple: the number of positions with entry `x`. -/
noncomputable def mult (a : Tuple X n) (x : X) : ℕ := {i | a i = x}.ncard

/-- `m` is a multiset of size `n`. -/
def IsMultisetOfSize (n : ℕ) (m : X → ℕ) : Prop := m.support.Finite ∧ ∑ᶠ x, m x = n

/-- The theorem: the formula for the action, that it is a left action and moves the entry in position
`i` to position `σ i`; two tuples lie in one orbit exactly when they have the same multiplicities;
so the orbits correspond to the multisets of size `n`; and the count of these. -/
def MultisetsAreOrbits : Prop :=
  ∀ (X : Type u) (n : ℕ),
    ((∀ (σ : Perm (Fin n)) (a : Tuple X n) (i : Fin n), (σ • a) i = a (σ⁻¹ i)) ∧
      (∀ (σ : Perm (Fin n)) (a : Tuple X n) (i : Fin n), (σ • a) (σ i) = a i) ∧
      (∀ (σ ρ : Perm (Fin n)) (a : Tuple X n), σ • (ρ • a) = (σ * ρ) • a)) ∧
    (∀ a b : Tuple X n, a ∈ MulAction.orbit (Perm (Fin n)) b ↔ mult a = mult b) ∧
    (∃ Φ : Quotient (MulAction.orbitRel (Perm (Fin n)) (Tuple X n)) →
        {m : X → ℕ // IsMultisetOfSize n m},
      Function.Bijective Φ ∧ ∀ a : Tuple X n, (Φ (Quotient.mk _ a)).1 = mult a) ∧
    (∀ k ≥ 1, Nat.card X = k →
      Nat.card {m : X → ℕ // IsMultisetOfSize n m} = (n + k - 1).choose n)

/-! ## Facts used by both proofs -/

theorem smul_apply (σ : Perm (Fin n)) (a : Tuple X n) (i : Fin n) : (σ • a) i = a (σ⁻¹ i) := rfl

theorem action_facts (X : Type*) (n : ℕ) :
    (∀ (σ : Perm (Fin n)) (a : Tuple X n) (i : Fin n), (σ • a) i = a (σ⁻¹ i)) ∧
      (∀ (σ : Perm (Fin n)) (a : Tuple X n) (i : Fin n), (σ • a) (σ i) = a i) ∧
      (∀ (σ ρ : Perm (Fin n)) (a : Tuple X n), σ • (ρ • a) = (σ * ρ) • a) :=
  ⟨fun _ _ _ => rfl, fun σ a i => by rw [smul_apply, inv_self],
    fun σ ρ a => (mul_smul σ ρ a).symm⟩

/-- Reordering moves the fibre over `x` by `σ`, so it does not change its size. -/
theorem mult_smul (σ : Perm (Fin n)) (a : Tuple X n) : mult (σ • a) = mult a := by
  funext x
  have : {j | (σ • a) j = x} = σ '' {i | a i = x} := by
    ext j
    constructor
    · exact fun h => ⟨σ⁻¹ j, h, self_inv σ j⟩
    · rintro ⟨i, hi, rfl⟩
      change (σ • a) (σ i) = x
      rw [smul_apply, inv_self]
      exact hi
  unfold mult
  rw [this, Set.ncard_image_of_injective _ σ.injective]

theorem mult_eq_card [DecidableEq X] (a : Tuple X n) (x : X) :
    mult a x = (univ.filter fun i => a i = x).card := by
  unfold mult
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- The multiset of an `n`-tuple has size `n`. -/
theorem mult_size (a : Tuple X n) : IsMultisetOfSize n (mult a) := by
  classical
  have hsupp : (mult a).support ⊆ (univ.image a : Finset X) := by
    intro x hx
    rw [Function.mem_support, mult_eq_card] at hx
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hx
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, mem_univ i, (Finset.mem_filter.1 hi).2⟩)
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_congr rfl fun x _ => mult_eq_card a x,
    ← Finset.card_eq_sum_card_image a univ, Finset.card_univ, Fintype.card_fin]

/-- Every multiset of size `n` comes from an `n`-tuple: list the support as `v_1, …, v_r` and write
`m v_1` copies of `v_1`, then `m v_2` copies of `v_2`, and so on. -/
theorem exists_tuple {m : X → ℕ} (hm : IsMultisetOfSize n m) : ∃ a : Tuple X n, mult a = m := by
  classical
  obtain ⟨hfin, hsum⟩ := hm
  obtain ⟨r, v, hv, hrange⟩ := hfin.fin_param
  have hsum' : ∑ j, m (v j) = n := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range (f := m) hv, hrange, finsum_mem_support, hsum]
  subst hsum'
  let e : ((j : Fin r) × Fin (m (v j))) ≃ Fin (∑ j, m (v j)) := finSigmaFinEquiv
  refine ⟨fun i => v (e.symm i).1, ?_⟩
  funext x
  by_cases hx : x ∈ m.support
  · obtain ⟨j, rfl⟩ := hrange ▸ hx
    have : {i | v (e.symm i).1 = v j} = Set.range fun t : Fin (m (v j)) => e ⟨j, t⟩ := by
      ext i
      constructor
      · intro h
        have h' : (e.symm i).1 = j := hv h
        obtain ⟨⟨j', t⟩, rfl⟩ := e.surjective i
        rw [Equiv.symm_apply_apply] at h'
        subst h'
        exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        change v (e.symm (e ⟨j, t⟩)).1 = v j
        rw [Equiv.symm_apply_apply]
    change {i | v (e.symm i).1 = v j}.ncard = _
    rw [this, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro t t' h
    have := e.injective h
    simpa using this
  · have h0 : m x = 0 := Function.notMem_support.1 hx
    have : {i | v (e.symm i).1 = x} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hx (hrange ▸ ⟨_, rfl⟩)
    change {i | v (e.symm i).1 = x}.ncard = _
    rw [this, Set.ncard_empty, h0]

/-- Statement 2 follows from statement 1 and the preceding lemma. -/
theorem orbits_to_multisets
    (h : ∀ a b : Tuple X n, a ∈ MulAction.orbit (Perm (Fin n)) b ↔ mult a = mult b) :
    ∃ Φ : Quotient (MulAction.orbitRel (Perm (Fin n)) (Tuple X n)) →
        {m : X → ℕ // IsMultisetOfSize n m},
      Function.Bijective Φ ∧ ∀ a : Tuple X n, (Φ (Quotient.mk _ a)).1 = mult a := by
  refine ⟨Quotient.lift (s := MulAction.orbitRel (Perm (Fin n)) (Tuple X n))
    (fun a => ⟨mult a, mult_size a⟩) fun a b hab =>
      Subtype.ext ((h a b).1 (MulAction.orbitRel_apply.1 hab)), ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | _ a =>
    induction q using Quotient.inductionOn with
    | _ b =>
    exact fun hpq => Quotient.sound (MulAction.orbitRel_apply.2 ((h a b).2 (congrArg Subtype.val hpq)))
  · rintro ⟨m, hm⟩
    obtain ⟨a, ha⟩ := exists_tuple hm
    exact ⟨Quotient.mk _ a, Subtype.ext ha⟩

/-! ## Proof A: match the fibres -/

/-- Tuples with equal multiplicities lie in one orbit: choose a bijection from the fibre of `a` over
`x` to the fibre of `b` over `x`, for each `x`, and put the bijections together. -/
theorem orbit_by_fibres (a b : Tuple X n) :
    a ∈ MulAction.orbit (Perm (Fin n)) b ↔ mult a = mult b := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact mult_smul σ b
  · intro h
    have hβ : ∀ x, Nonempty ({i // b i = x} ≃ {i // a i = x}) := fun x =>
      Finite.card_eq.1 (congrFun h x).symm
    let β := fun x => Classical.choice (hβ x)
    let σ : Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv b).symm.trans ((Equiv.sigmaCongrRight β).trans (Equiv.sigmaFiberEquiv a))
    have hσ : ∀ i, a (σ i) = b i := fun i => (β (b i) ⟨i, rfl⟩).2
    refine ⟨σ, funext fun j => ?_⟩
    change b (σ⁻¹ j) = a j
    rw [← hσ, self_inv]

/-- The row of stars (`true`) and bars (`false`) of the numbers `m, t_1, t_2, …`: `m` stars, a bar,
`t_1` stars, a bar, and so on, ending with stars. -/
def row : ℕ → List ℕ → List Bool
  | m, [] => List.replicate m true
  | m, k :: t => List.replicate m true ++ false :: row k t

/-- Read the numbers back by counting the stars between consecutive bars. -/
def read : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | true :: r => ((read r).1 + 1, (read r).2)
  | false :: r => (0, (read r).1 :: (read r).2)

theorem row_succ (m : ℕ) (t : List ℕ) : row (m + 1) t = true :: row m t := by
  cases t <;> rfl

theorem read_row (t : List ℕ) : ∀ m, read (row m t) = (m, t) := by
  induction t with
  | nil =>
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [row_succ, read, ih]
  | cons k t iht =>
    intro m
    induction m with
    | zero =>
      change read (false :: row k t) = _
      rw [read, iht]
    | succ m ih => rw [row_succ, read, ih]

theorem row_read : ∀ r : List Bool, row (read r).1 (read r).2 = r
  | [] => rfl
  | true :: r => by rw [read, row_succ, row_read r]
  | false :: r => by
    change false :: row (read r).1 (read r).2 = _
    rw [row_read r]

theorem row_length (t : List ℕ) : ∀ m, (row m t).length = m + t.sum + t.length := by
  induction t with
  | nil => simp [row]
  | cons k t ih =>
    intro m
    simp only [row, List.length_append, List.length_replicate, List.length_cons, ih, List.sum_cons]
    omega

theorem row_stars (t : List ℕ) : ∀ m, (row m t).count true = m + t.sum := by
  induction t with
  | nil => simp [row]
  | cons k t ih =>
    intro m
    simp [row, ih]

/-- A row of `N` symbols with `n` stars is fixed by the `n` places of the stars. -/
theorem count_rows (N n : ℕ) :
    Nat.card {r : List Bool // r.length = N ∧ r.count true = n} = N.choose n := by
  have hcount : ∀ f : Fin N → Bool, (List.ofFn f).count true = (univ.filter fun i => f i = true).card := by
    intro f
    simp
  let F : {s : Finset (Fin N) // s.card = n} → {r : List Bool // r.length = N ∧ r.count true = n} :=
    fun s => ⟨List.ofFn fun i => decide (i ∈ s.1), List.length_ofFn, by
      rw [hcount]
      simpa using s.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro s s' h
      have h' := List.ofFn_injective (congrArg Subtype.val h)
      refine Subtype.ext (Finset.ext fun i => ?_)
      simpa using congrFun h' i
    · rintro ⟨r, rfl, hr⟩
      have hr' : (List.ofFn fun i : Fin r.length => r[i]) = r := List.ofFn_getElem
      refine ⟨⟨univ.filter fun i : Fin r.length => r[i] = true, ?_⟩, Subtype.ext ?_⟩
      · rw [← hcount fun i => r[i], hr', hr]
      · change (List.ofFn fun i => decide (i ∈ univ.filter fun i : Fin r.length => r[i] = true)) = r
        conv_rhs => rw [← hr']
        congr 1
        funext i
        simp
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Fintype.card_fin]

/-- Statement 3 by stars and bars. -/
theorem count_by_stars_and_bars (n k : ℕ) (hk : k ≥ 1) (hX : Nat.card X = k) :
    Nat.card {m : X → ℕ // IsMultisetOfSize n m} = (n + k - 1).choose n := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype X := Fintype.ofFinite X
  let e : Fin (k + 1) ≃ X := (Finite.equivFinOfCardEq hX).symm
  have hsum : ∀ m : X → ℕ, ∑ᶠ x, m x = m (e 0) + (List.ofFn fun j : Fin k => m (e j.succ)).sum := by
    intro m
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e, Fin.sum_univ_succ, List.sum_ofFn]
  let F : {m : X → ℕ // IsMultisetOfSize n m} →
      {r : List Bool // r.length = n + k ∧ r.count true = n} := fun m =>
    ⟨row (m.1 (e 0)) (List.ofFn fun j : Fin k => m.1 (e j.succ)), by
      rw [row_length, ← hsum, m.2.2, List.length_ofFn], by rw [row_stars, ← hsum, m.2.2]⟩
  have hF : Function.Bijective F := by
    constructor
    · intro m m' h
      have h1 := congrArg read (congrArg Subtype.val h)
      change read (row _ _) = read (row _ _) at h1
      rw [read_row, read_row] at h1
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      have h4 := List.ofFn_injective h3
      refine Subtype.ext (funext fun x => ?_)
      obtain ⟨j, rfl⟩ := e.surjective x
      refine Fin.cases h2 (fun j => congrFun h4 j) j
    · rintro ⟨r, hr, hs⟩
      have h1 := row_read r
      have h2 := row_length (read r).2 (read r).1
      have h3 := row_stars (read r).2 (read r).1
      rw [h1] at h2 h3
      have hlen : (read r).2.length = k := by omega
      generalize (read r).1 = h0 at *
      generalize (read r).2 = t at *
      subst hlen
      let g : Fin (t.length + 1) → ℕ := Fin.cons h0 fun j => t[j]
      have hg0 : g (e.symm (e 0)) = h0 := by rw [Equiv.symm_apply_apply]; rfl
      have hgs : (List.ofFn fun j : Fin t.length => g (e.symm (e j.succ))) = t := by
        have : (fun j : Fin t.length => g (e.symm (e j.succ))) = fun j => t[j] := by
          funext j
          rw [Equiv.symm_apply_apply]
          rfl
        rw [this]
        exact List.ofFn_getElem
      refine ⟨⟨fun x => g (e.symm x), Set.toFinite _, ?_⟩, Subtype.ext ?_⟩
      · rw [hsum, hg0, hgs]
        omega
      · change row (g (e.symm (e 0))) (List.ofFn fun j : Fin t.length => g (e.symm (e j.succ))) = r
        rw [hg0, hgs, h1]
  rw [Nat.card_congr (Equiv.ofBijective F hF), count_rows]
  rfl

/-- `grp.order.multiset-as-orbit.proof-match-the-fibres`. Equal multiplicities mean fibres of equal
sizes, and bijections between them, chosen value by value, give the reordering; the multisets on `k`
elements are counted by rows of `n` stars and `k - 1` bars. -/
theorem multisets_by_fibres : MultisetsAreOrbits.{u} := fun X n =>
  ⟨action_facts X n, orbit_by_fibres, orbits_to_multisets orbit_by_fibres,
    fun k hk hX => count_by_stars_and_bars n k hk hX⟩

/-! ## Proof B: sort to a canonical form -/

/-- In a sorted tuple the entries equal to the first value come first, then those equal to the second,
and so on: the entry in position `i` is smaller than `v` exactly when `i` is smaller than the number
of entries smaller than `v`, which is a sum of multiplicities. -/
theorem sorted_blocks {r : ℕ} (d : Tuple (Fin r) n) (hd : Monotone d) (v : Fin r) (i : Fin n) :
    d i < v ↔ (i : ℕ) < ∑ u ∈ Iio v, mult d u := by
  have hcard : ∑ u ∈ Iio v, mult d u = (univ.filter fun j => d j < v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := d) (t := Iio v) (fun j hj => by
      exact Finset.mem_coe.2 (Finset.mem_Iio.2 (Finset.mem_filter.1 hj).2))]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mult_eq_card, Finset.filter_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ Finset.mem_Iio.1 hu, h⟩, fun h => h.2⟩
  rw [hcard]
  constructor
  · intro h
    have : Iic i ⊆ univ.filter fun j => d j < v := fun j hj =>
      Finset.mem_filter.2 ⟨mem_univ j, (hd (Finset.mem_Iic.1 hj)).trans_lt h⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hv
    have : (univ.filter fun j => d j < v) ⊆ Iio i := fun j hj => by
      refine Finset.mem_Iio.2 (not_le.1 fun hij => hv ?_)
      exact (hd hij).trans_lt (Finset.mem_filter.1 hj).2
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- A sorted tuple is fixed by its multiplicities. -/
theorem sorted_unique {r : ℕ} {d d' : Tuple (Fin r) n} (hd : Monotone d) (hd' : Monotone d')
    (h : mult d = mult d') : d = d' := by
  have key : ∀ i v, d i < v ↔ d' i < v := fun i v => by
    rw [sorted_blocks d hd, sorted_blocks d' hd', h]
  funext i
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · exact absurd ((key i _).2 hlt) (lt_irrefl _)
  · exact absurd ((key i _).1 hlt) (lt_irrefl _)

/-- Each orbit contains a sorted tuple: list the positions holding the first value in increasing
order, then those holding the second, and so on; this is Mathlib's `Tuple.sort`. -/
theorem exists_sorted {r : ℕ} (c : Tuple (Fin r) n) :
    ∃ σ : Perm (Fin n), Monotone (σ • c : Tuple (Fin r) n) := by
  refine ⟨(_root_.Tuple.sort c)⁻¹, ?_⟩
  have : ((_root_.Tuple.sort c)⁻¹ • c : Tuple (Fin r) n) = c ∘ _root_.Tuple.sort c := by
    funext i
    rw [smul_apply, inv_inv]
    rfl
  rw [this]
  exact _root_.Tuple.monotone_sort c

/-- Listing the values by an injective map does not change the multiplicities. -/
theorem mult_comp {r : ℕ} (v : Fin r → X) (hv : Function.Injective v) (c : Tuple (Fin r) n)
    (j : Fin r) : mult (fun i => v (c i) : Tuple X n) (v j) = mult c j := by
  exact congrArg Set.ncard (Set.ext fun i => hv.eq_iff)

/-- Tuples with equal multiplicities lie in one orbit, because they have the same sorted form. -/
theorem orbit_by_sorting (a b : Tuple X n) :
    a ∈ MulAction.orbit (Perm (Fin n)) b ↔ mult a = mult b := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact mult_smul σ b
  · intro h
    -- list the finite set of the values of `a` and `b`
    obtain ⟨r, v, hv, hrange⟩ := ((Set.finite_range a).union (Set.finite_range b)).fin_param
    have ha : ∀ i, ∃ j, v j = a i := fun i => by
      have : a i ∈ Set.range v := hrange ▸ Or.inl ⟨i, rfl⟩
      exact this
    have hb : ∀ i, ∃ j, v j = b i := fun i => by
      have : b i ∈ Set.range v := hrange ▸ Or.inr ⟨i, rfl⟩
      exact this
    choose a' ha' using ha
    choose b' hb' using hb
    have ea : a = fun i => v (a' i) := funext fun i => (ha' i).symm
    have eb : b = fun i => v (b' i) := funext fun i => (hb' i).symm
    have h' : mult (a' : Tuple (Fin r) n) = mult (b' : Tuple (Fin r) n) := by
      funext j
      rw [← mult_comp v hv a' j, ← mult_comp v hv b' j, ← ea, ← eb, h]
    obtain ⟨σ, hσ⟩ := exists_sorted (a' : Tuple (Fin r) n)
    obtain ⟨τ, hτ⟩ := exists_sorted (b' : Tuple (Fin r) n)
    have hsort := sorted_unique hσ hτ (by rw [mult_smul, mult_smul, h'])
    have hab : σ • a = τ • b := by
      funext i
      rw [ea, eb]
      exact congrArg v (congrFun hsort i)
    refine ⟨σ⁻¹ * τ, ?_⟩
    change (σ⁻¹ * τ) • b = a
    rw [mul_smul, ← hab, inv_smul_smul]

/-- The consequence drawn in statement 2: each orbit of tuples of an ordered finite set contains
exactly one sorted tuple. -/
theorem one_sorted_in_each_orbit {r : ℕ} (c : Tuple (Fin r) n) :
    ∃! d : Tuple (Fin r) n, d ∈ MulAction.orbit (Perm (Fin n)) c ∧ Monotone d := by
  obtain ⟨σ, hσ⟩ := exists_sorted c
  refine ⟨σ • c, ⟨⟨σ, rfl⟩, hσ⟩, fun d hd => sorted_unique hd.2 hσ ?_⟩
  rw [(orbit_by_sorting d c).1 hd.1, mult_smul]

/-- In a strictly increasing sequence the entries grow at least as fast as the positions. -/
theorem gap {N : ℕ} (d : Fin n → Fin N) (hd : StrictMono d) :
    ∀ (t : ℕ) (i j : Fin n), (j : ℕ) = i + t → (d i : ℕ) + t ≤ d j
  | 0, i, j, h => by rw [show j = i from Fin.ext h]; exact le_rfl
  | t + 1, i, j, h => by
    have hj := j.2
    have h1 := gap d hd t i ⟨i + t, by omega⟩ rfl
    have h2 : d ⟨i + t, by omega⟩ < d j := hd (by
      change (i : ℕ) + t < j
      omega)
    have h3 : (d ⟨i + t, by omega⟩ : ℕ) < d j := h2
    omega

/-- The shift `d_j = c_j + j` turns the sorted tuples with `k + 1` values into the `n`-element subsets
of a set of `n + k` elements. -/
theorem count_sorted (n k : ℕ) :
    Nat.card {c : Tuple (Fin (k + 1)) n // Monotone c} = (n + k).choose n := by
  let shift : Tuple (Fin (k + 1)) n → Fin n → Fin (n + k) := fun c j =>
    ⟨c j + j, by have := (c j).2; have := j.2; omega⟩
  have hshift : ∀ c : Tuple (Fin (k + 1)) n, Monotone c → StrictMono (shift c) := by
    intro c hc i j hij
    have h1 : (c i : ℕ) ≤ c j := hc hij.le
    have h2 : (i : ℕ) < j := hij
    change (c i : ℕ) + i < c j + j
    omega
  let F : {c : Tuple (Fin (k + 1)) n // Monotone c} → {s : Finset (Fin (n + k)) // s.card = n} :=
    fun c => ⟨univ.image (shift c.1), by
      rw [Finset.card_image_of_injective _ (hshift c.1 c.2).injective, Finset.card_univ,
        Fintype.card_fin]⟩
  have hF : Function.Bijective F := by
    constructor
    · intro c c' h
      have h1 : Set.range (shift c.1) = Set.range (shift c'.1) := by
        have := congrArg (fun s : Finset (Fin (n + k)) => (s : Set (Fin (n + k))))
          (congrArg Subtype.val h)
        simpa [F] using this
      have h2 := (StrictMono.range_inj_of_wellFoundedLT (hshift _ c.2) (hshift _ c'.2)).1 h1
      refine Subtype.ext (funext fun j => Fin.ext ?_)
      have h3 : (c.1 j : ℕ) + j = c'.1 j + j := congrArg Fin.val (congrFun h2 j)
      omega
    · rintro ⟨s, hs⟩
      let d : Fin n → Fin (n + k) := s.orderEmbOfFin hs
      have hd : StrictMono d := (s.orderEmbOfFin hs).strictMono
      have hlow : ∀ j : Fin n, (j : ℕ) ≤ d j := fun j => by
        have hj := j.2
        have := gap d hd j ⟨0, by omega⟩ j (by simp)
        omega
      have hhigh : ∀ j : Fin n, (d j : ℕ) - j < k + 1 := fun j => by
        have hj := j.2
        have h1 := gap d hd (n - 1 - j) j ⟨n - 1, by omega⟩ (by
          change n - 1 = (j : ℕ) + (n - 1 - j)
          omega)
        have h2 := (d ⟨n - 1, by omega⟩).2
        omega
      let c : Tuple (Fin (k + 1)) n := fun j => ⟨d j - j, hhigh j⟩
      have hc : Monotone c := by
        intro i j hij
        have h1 : (i : ℕ) ≤ j := hij
        have h2 := gap d hd (j - i) i j (by omega)
        have h3 := hlow i
        change (d i : ℕ) - i ≤ d j - j
        omega
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      have hcd : shift c = d := by
        funext j
        refine Fin.ext ?_
        have := hlow j
        change (d j : ℕ) - j + j = d j
        omega
      change univ.image (shift c) = s
      rw [hcd]
      refine Finset.coe_injective ?_
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact Finset.range_orderEmbOfFin s hs
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]

/-- Statement 3 by sorting: the multisets correspond to the orbits, and these to the sorted tuples. -/
theorem count_by_sorting (n k : ℕ) (hk : k ≥ 1) (hX : Nat.card X = k) :
    Nat.card {m : X → ℕ // IsMultisetOfSize n m} = (n + k - 1).choose n := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  let e : Fin (k + 1) ≃ X := (Finite.equivFinOfCardEq hX).symm
  let F : {c : Tuple (Fin (k + 1)) n // Monotone c} → {m : X → ℕ // IsMultisetOfSize n m} :=
    fun c => ⟨mult (fun i => e (c.1 i) : Tuple X n), mult_size _⟩
  have hF : Function.Bijective F := by
    constructor
    · intro c c' h
      refine Subtype.ext (sorted_unique c.2 c'.2 (funext fun j => ?_))
      rw [← mult_comp e e.injective c.1 j, ← mult_comp e e.injective c'.1 j]
      exact congrFun (congrArg Subtype.val h) (e j)
    · rintro ⟨m, hm⟩
      obtain ⟨a, rfl⟩ := exists_tuple hm
      obtain ⟨c, ⟨hc, hmono⟩, _⟩ := one_sorted_in_each_orbit (fun i => e.symm (a i) : Tuple _ n)
      refine ⟨⟨c, hmono⟩, Subtype.ext (funext fun x => ?_)⟩
      obtain ⟨j, rfl⟩ := e.surjective x
      change mult (fun i => e (c i) : Tuple X n) (e j) = mult a (e j)
      rw [mult_comp e e.injective c j, (orbit_by_sorting _ _).1 hc, ← mult_comp e e.injective _ j]
      simp only [Equiv.apply_symm_apply]
  rw [← Nat.card_congr (Equiv.ofBijective F hF), count_sorted]
  rfl

/-- `grp.order.multiset-as-orbit.proof-sort-to-a-canonical-form`. Each orbit contains exactly one
sorted tuple, which is written down from the multiplicities; the sorted tuples are counted through
the shift `c_j ↦ c_j + j`. -/
theorem multisets_by_sorting : MultisetsAreOrbits.{u} := fun X n =>
  ⟨action_facts X n, orbit_by_sorting, orbits_to_multisets orbit_by_sorting,
    fun k hk hX => count_by_sorting n k hk hX⟩

end Arche.Lessons.GroupProofs.Order.MultisetsAsOrbits
