import Arche.Lessons.LinearOde.ConstantCoefficients
import Arche.Lessons.Next.N9Grid.Constants

/-!
# Sequences and smooth functions qualify

Certificate for `mod.grid.sequences-functions.proof`.  A linear map `T` of a space `V` makes `V` a
`K[t]`-module, on which `t` acts as `T`; in Mathlib this module is `Module.AEval' T`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Grid.SequencesFunctions

open Polynomial Module Constants Divisible
open LinearOde.ConstantCoefficients (smooth D)
open scoped ContDiff

section General
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In the module given by `T` a polynomial `p` acts as `p(T)`. -/
theorem poly_smul (T : End K V) (p : K[X]) (y : V) :
    p • AEval'.of T y = AEval'.of T (aeval T p y) := by
  rw [← (AEval'.of T).symm_apply_eq]
  exact AEval.of_symm_smul T p (AEval'.of T y)

/-- The two conditions in terms of the maps `p(T)`. -/
theorem qualifies_of (T : End K V) (onto : ∀ p : K[X], p ≠ 0 → Function.Surjective (aeval T p))
    (count : ∀ p : K[X], p ≠ 0 → Module.rank K (LinearMap.ker (aeval T p)) = p.natDegree) :
    Qualifies K (AEval' T) := by
  refine ⟨fun p hp f => ?_, fun p hp => ?_⟩
  · obtain ⟨y, hy⟩ := onto p hp ((AEval'.of T).symm f)
    exact ⟨AEval'.of T y, by rw [poly_smul, hy, LinearEquiv.apply_symm_apply]⟩
  · rw [← count p hp]
    refine ((AEval'.of T).ofSubmodules _ _ (le_antisymm ?_ ?_)).rank_eq.symm
    · rintro _ ⟨y, hy, rfl⟩
      change p • AEval'.of T y = 0
      rw [poly_smul, LinearMap.mem_ker.1 hy, map_zero]
    · intro z hz
      refine ⟨(AEval'.of T).symm z, ?_, LinearEquiv.apply_symm_apply _ _⟩
      change aeval T p _ = 0
      rw [← (AEval'.of T).map_eq_zero_iff, ← poly_smul, LinearEquiv.apply_symm_apply]
      exact hz

/-- A space that consists of the multiples of one vector `v ≠ 0` has dimension `1`. -/
theorem line_rank {W : Submodule K V} {v : V} (hv : v ∈ W) (h0 : v ≠ 0)
    (h : W ≤ Submodule.span K {v}) : Module.rank K W = 1 :=
  (rank_submodule_eq_one_iff W).2 ⟨v, hv, h0, h⟩

end General

section Sequences
variable {K : Type*} [Field K]

/-- The shift `(S x) j = x (j + 1)` of the sequences in `K`. -/
def shift (K : Type*) [Field K] : End K (ℕ → K) where
  toFun x j := x (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (x : ℕ → K) (j : ℕ) : shift K x j = x (j + 1) := rfl

theorem shift_pow (i : ℕ) (x : ℕ → K) (j : ℕ) : (shift K ^ i) x j = x (j + i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply, ih]
    congr 1
    omega

/-- The equation `p(S) y = f`, written out. -/
theorem equation (p : K[X]) (y : ℕ → K) (j : ℕ) :
    aeval (shift K) p y j =
      (∑ i ∈ Finset.range p.natDegree, p.coeff i * y (j + i)) + p.leadingCoeff * y (j + p.natDegree) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_range_succ]
  simp only [LinearMap.smul_apply, Pi.smul_apply, shift_pow, smul_eq_mul, coeff_natDegree]

/-- The first `deg p` terms are `v 0, v 1, ...`, and each later term is computed from the lower ones. -/
def solve (p : K[X]) (f v : ℕ → K) (n : ℕ) : K :=
  if n < p.natDegree then v n
  else p.leadingCoeff⁻¹ * (f (n - p.natDegree) -
    ∑ i : Fin p.natDegree, p.coeff i * solve p f v (n - p.natDegree + i))
termination_by n
decreasing_by
  have := i.isLt
  omega

theorem solve_low (p : K[X]) (f v : ℕ → K) {n : ℕ} (h : n < p.natDegree) : solve p f v n = v n := by
  rw [solve, ite_eq_left h]

theorem solve_equation {p : K[X]} (hp : p ≠ 0) (f v : ℕ → K) :
    aeval (shift K) p (solve p f v) = f := by
  funext j
  rw [equation, solve.eq_def p f v (j + p.natDegree), ite_eq_right (by omega), Nat.add_sub_cancel,
    mul_inv_cancel_left₀ (leadingCoeff_ne_zero.2 hp), Finset.sum_range]
  ring

/-- For the right side `0` the first `deg p` terms determine a solution. -/
theorem determined {p : K[X]} (hp : p ≠ 0) {y : ℕ → K} (hy : aeval (shift K) p y = 0)
    (low : ∀ i < p.natDegree, y i = 0) : y = 0 := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < p.natDegree
    · exact low n h
    · have e := congrFun hy (n - p.natDegree)
      rw [equation, Finset.sum_eq_zero, zero_add, Nat.sub_add_cancel (not_lt.1 h)] at e
      · exact (mul_eq_zero.1 e).resolve_left (leadingCoeff_ne_zero.2 hp)
      · intro i hi
        have := Finset.mem_range.1 hi
        rw [ih _ (by omega), Pi.zero_apply, mul_zero]

/-- Step 1. Part (a) holds. -/
theorem sequences (K : Type*) [Field K] : Qualifies K (AEval' (shift K)) := by
  refine qualifies_of _ (fun p hp f => ⟨solve p f 0, solve_equation hp f 0⟩) fun p hp => ?_
  -- the first terms of a solution
  let first : LinearMap.ker (aeval (shift K) p) →ₗ[K] (Fin p.natDegree → K) :=
    { toFun := fun y i => y.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective first := by
    refine ⟨(injective_iff_map_eq_zero first).2 fun y hy => ?_, fun v => ?_⟩
    · exact Subtype.ext (determined hp y.2 fun i hi => congrFun hy ⟨i, hi⟩)
    · refine ⟨⟨solve p 0 fun n => if h : n < p.natDegree then v ⟨n, h⟩ else 0,
        solve_equation hp _ _⟩, funext fun i => ?_⟩
      change solve p 0 _ i.val = v i
      rw [solve_low _ _ _ i.isLt, dite_eq_left i.isLt]
  have : Module.Finite K (LinearMap.ker (aeval (shift K) p)) :=
    Module.Finite.of_injective first bij.1
  rw [← finrank_eq_rank, (LinearEquiv.ofBijective first bij).finrank_eq, finrank_fin_fun]

end Sequences

section Functions

theorem smooth_mem (u : smooth) : ContDiff ℝ ∞ u.1 := u.2

theorem has_deriv (u : smooth) (s : ℝ) : HasDerivAt u.1 ((D u).1 s) s :=
  (((smooth_mem u).differentiable (by simp)) s).hasDerivAt

theorem exp_deriv (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (c * Complex.exp (c * s)) s := by
  have := ((hasDerivAt_id' s).ofReal_comp.const_mul c).cexp
  simpa [mul_comm] using this

theorem exp_smooth (c : ℂ) : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (c * s) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Step 2. The map `D - c` is onto, by the formula with the integral. -/
theorem linear_onto (c : ℂ) : Function.Surjective (D - algebraMap ℂ (End ℂ smooth) c) := by
  intro f
  let h : ℝ → ℂ := fun r => Complex.exp (-c * r) * f.1 r
  have hh : ContDiff ℝ ∞ h := (exp_smooth (-c)).mul (smooth_mem f)
  have hI (s : ℝ) : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, h r) (h s) s :=
    (hh.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have I : ContDiff ℝ ∞ fun s : ℝ => ∫ r in (0 : ℝ)..s, h r := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hI s).differentiableAt, ?_⟩
    rwa [show deriv (fun s : ℝ => ∫ r in (0 : ℝ)..s, h r) = h from funext fun s => (hI s).deriv]
  let y : smooth := ⟨fun s => Complex.exp (c * s) * ∫ r in (0 : ℝ)..s, h r, (exp_smooth c).mul I⟩
  refine ⟨y, Subtype.ext (funext fun s => ?_)⟩
  have dy : (D y).1 s = _ := ((has_deriv y s).unique ((exp_deriv c s).mul (hI s)))
  change (D y).1 s - c * y.1 s = f.1 s
  rw [dy]
  have one : Complex.exp (c * s) * h s = f.1 s := by
    simp only [h]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  rw [one]
  simp only [y]
  ring

/-- Step 2. The kernel of `D - c` consists of the multiples of `exp (c s)`. -/
theorem linear_kernel (c : ℂ) :
    Module.rank ℂ (LinearMap.ker (D - algebraMap ℂ (End ℂ smooth) c)) = 1 := by
  let e : smooth := ⟨fun s => Complex.exp (c * s), exp_smooth c⟩
  refine line_rank (v := e) ?_ ?_ ?_
  · refine Subtype.ext (funext fun s => ?_)
    change (D e).1 s - c * e.1 s = 0
    rw [(has_deriv e s).unique (exp_deriv c s), sub_self]
  · intro h
    have := congrFun (congrArg Subtype.val h) 0
    exact Complex.exp_ne_zero _ this
  · intro y hy
    have eq (s : ℝ) : (D y).1 s = c * y.1 s :=
      sub_eq_zero.1 (congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hy)) s)
    -- `(exp (-c s) y)' = 0`
    have der (s : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (-c * s) * y.1 s) 0 s := by
      have := (exp_deriv (-c) s).mul (has_deriv y s)
      rw [eq] at this
      convert this using 1
      ring
    have const (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
      (fun s => (der s).deriv) s 0
    refine Submodule.mem_span_singleton.2 ⟨y.1 0, Subtype.ext (funext fun s => ?_)⟩
    change y.1 0 * Complex.exp (c * s) = y.1 s
    have h := const s
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
    rw [← h, mul_right_comm, ← Complex.exp_add]
    simp

/-- Step 3. If `T` and `T'` are onto, then `T'` maps the kernel of `T T'` onto the kernel of `T`, with
the kernel of `T'` as its kernel.  So the dimensions add up. -/
theorem kernels_add {V : Type*} [AddCommGroup V] [Module ℂ V] (T T' : End ℂ V)
    (onto : Function.Surjective T') :
    Module.rank ℂ (LinearMap.ker (T * T')) =
      Module.rank ℂ (LinearMap.ker T) + Module.rank ℂ (LinearMap.ker T') := by
  let g : LinearMap.ker (T * T') →ₗ[ℂ] LinearMap.ker T := T'.restrict fun _ hx => hx
  have hg : Function.Surjective g := fun z => by
    obtain ⟨y, hy⟩ := onto z.1
    exact ⟨⟨y, by change T (T' y) = 0; rw [hy]; exact z.2⟩, Subtype.ext hy⟩
  let e : LinearMap.ker g ≃ₗ[ℂ] LinearMap.ker T' :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, by change T (T' x.1) = 0; rw [x.2, map_zero]⟩, Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.rank_eq]
  exact LinearMap.rank_eq_of_surjective hg

/-- Step 3. A product of `d` linear factors in `D` is onto and has a kernel of dimension `d`. -/
theorem factors (s : Multiset ℂ) :
    Function.Surjective (aeval D (s.map fun c => X - C c).prod) ∧
      Module.rank ℂ (LinearMap.ker (aeval D (s.map fun c => X - C c).prod)) = s.card := by
  induction s using Multiset.induction with
  | empty =>
    have e : aeval D ((0 : Multiset ℂ).map fun c => X - C c).prod = LinearMap.id := by
      rw [Multiset.map_zero, Multiset.prod_zero, map_one, End.one_eq_id]
    rw [e, LinearMap.ker_id, rank_bot, Multiset.card_zero, Nat.cast_zero]
    exact ⟨Function.surjective_id, rfl⟩
  | cons c s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
    refine ⟨(linear_onto c).comp ih.1, ?_⟩
    rw [kernels_add _ _ ih.1, linear_kernel, ih.2, Multiset.card_cons, Nat.cast_succ, add_comm]

/-- Step 3. Part (b) holds: over `ℂ` every `p ≠ 0` is a constant times a product of linear factors. -/
theorem functions : Qualifies ℂ (AEval' D) := by
  have split (p : ℂ[X]) (hp : p ≠ 0) : Function.Surjective (aeval D p) ∧
      Module.rank ℂ (LinearMap.ker (aeval D p)) = p.natDegree := by
    have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp
    have hs : p.Splits := IsAlgClosed.splits p
    have e : aeval D p = p.leadingCoeff • aeval D (p.roots.map fun c => X - C c).prod := by
      conv_lhs => rw [hs.eq_prod_roots, map_mul, aeval_C, ← Algebra.smul_def]
    have card : p.roots.card = p.natDegree := hs.natDegree_eq_card_roots.symm
    obtain ⟨onto, count⟩ := factors p.roots
    rw [e, LinearMap.ker_smul _ _ hc, count, card]
    refine ⟨fun f => ?_, rfl⟩
    obtain ⟨y, hy⟩ := onto (p.leadingCoeff⁻¹ • f)
    exact ⟨y, by rw [LinearMap.smul_apply, hy, smul_inv_smul₀ hc]⟩
  exact qualifies_of D (fun p hp => (split p hp).1) fun p hp => (split p hp).2

end Functions

/-- `mod.grid.sequences-functions.proof`.  (a) The space of all sequences in a field `K`, on which `t` acts
as the shift, and (b) the space of all smooth functions `ℝ → ℂ`, on which `t` acts as the derivative, are
divisible `K[t]`-modules in which the solutions of `p y = 0` form a space of dimension `deg p`, for every
`p ≠ 0`. -/
theorem sequences_functions :
    (∀ (K : Type*) [Field K], Qualifies K (AEval' (shift K))) ∧ Qualifies ℂ (AEval' D) :=
  ⟨fun K _ => sequences K, functions⟩

section Systems
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m n : ℕ}

/-- The matrix `A` in the module given by `T` is the system with the maps `A i j (T)`. -/
theorem act_of (T : End K V) (A : Matrix (Fin m) (Fin n) K[X]) (y : Fin n → V) (i : Fin m) :
    act A (fun j => AEval'.of T (y j)) i = AEval'.of T (∑ j, aeval T (A i j) (y j)) := by
  simp only [act_apply, poly_smul, map_sum]

/-- The solutions of a system in `V` and those in the module given by `T` are the same space. -/
def solutionsEquiv (T : End K V) (A : Matrix (Fin m) (Fin n) K[X]) (W : Submodule K (Fin n → V))
    (hW : ∀ y, y ∈ W ↔ ∀ i, ∑ j, aeval T (A i j) (y j) = 0) : W ≃ₗ[K] solutions K (AEval' T) A :=
  (LinearEquiv.piCongrRight fun _ : Fin n => AEval'.of T).ofSubmodules _ _ (by
    have key (y : Fin n → V) : y ∈ W ↔ act A (fun j => AEval'.of T (y j)) = 0 := by
      rw [hW, funext_iff]
      exact forall_congr' fun i => by rw [act_of, Pi.zero_apply, LinearEquiv.map_eq_zero_iff]
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (key y).1 hy
    · exact ⟨fun j => (AEval'.of T).symm (z j), (key _).2 hz, rfl⟩)

/-- The same for two equations in a pair of unknowns. -/
def pairsEquiv (T : End K V) (A : Matrix (Fin 2) (Fin 2) K[X]) (W : Submodule K (V × V))
    (hW : ∀ x y, (x, y) ∈ W ↔ ∀ i, aeval T (A i 0) x + aeval T (A i 1) y = 0) :
    W ≃ₗ[K] solutions K (AEval' T) A :=
  ((LinearEquiv.finTwoArrow K V).symm.submoduleMap W).trans <| solutionsEquiv T A _ fun y => by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    simp only [Fin.sum_univ_two]
    exact hW (y 0) (y 1)

end Systems

end Arche.Lessons.Next.N9Grid.SequencesFunctions
