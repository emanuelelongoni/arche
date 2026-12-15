import Arche.Lessons.Actions.TwoPointAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Arche.Lessons.Linear.BasisExtension
import Arche.Lessons.Actions.OrbitCounting
import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.Finite.Basic

/-! The grid diagonal, then an independent rank computation. -/
noncomputable section
namespace Arche.OrbitTrace
open MulAction Module
open scoped Classical

variable {V : Type*} [AddCommGroup V]
variable (G X K : Type*) [Group G] [MulAction G X] [Field K]

/-- The coefficient arriving at y came from g⁻¹y. -/
def move (g : G) : Module.End K (X → K) where
  toFun v y := v (g⁻¹ • y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype G] [Fintype X]

omit [Fintype G] in
theorem moveBasis (g : G) (x : X) :
    move G X K g (Pi.basisFun K X x) = Pi.basisFun K X (g • x) := by
  ext y
  change Pi.basisFun K X x (g⁻¹ • y) = _
  simp [Pi.basisFun_apply, Pi.single_apply, inv_smul_eq_iff]

-- Proof C checks both laws on point vectors, hence on the entire space.
omit [Fintype G] in
theorem moveOne : move G X K 1 = 1 := by
  apply BasisExtension.agree (Pi.basisFun K X)
  intro x
  rw [moveBasis, one_smul, one_apply_eq_self]

omit [Fintype G] in
theorem moveMul (g h : G) : move G X K (g * h) = move G X K g * move G X K h := by
  apply BasisExtension.agree (Pi.basisFun K X)
  intro x
  rw [mul_apply_eq_comp, moveBasis, moveBasis, moveBasis, mul_smul]

def perm : G →* Module.End K (X → K) where
  toFun := move G X K
  map_one' := moveOne G X K
  map_mul' := moveMul G X K

omit [Fintype G] in
theorem inverseMoves (g : G) :
    perm G X K g * perm G X K g⁻¹ = 1 ∧ perm G X K g⁻¹ * perm G X K g = 1 := by
  rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one]
  exact ⟨rfl, rfl⟩

omit [Fintype G] in
theorem column (g : G) (x : X) :
    perm G X K g (Pi.basisFun K X x) = Pi.basisFun K X (g • x) :=
  moveBasis G X K g x

omit [Fintype G] in
theorem mark (g : G) (x : X) :
    perm G X K g (Pi.basisFun K X x) x = if g • x = x then 1 else 0 := by
  rw [column]
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem traceInBasis {I : Type*} [Fintype I] [Module K V]
    (b : Basis I K V) (f : Module.End K V) :
    LinearMap.trace K V f = ∑ i : I, b.repr (f (b i)) i := by
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  simp [LinearMap.toMatrix_apply, Matrix.diag]

omit [Fintype G] in
theorem row (g : G) :
    LinearMap.trace K _ (perm G X K g) = (Nat.card (fixedBy X g) : K) := by
  rw [traceInBasis K (Pi.basisFun K X)]
  simp_rw [Pi.basisFun_repr, mark]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

section
variable {G K} [Module K V] (ρ : G →* Module.End K V)
def average (_ : (Nat.card G : K) ≠ 0) : Module.End K V :=
  (Nat.card G : K)⁻¹ • ∑ g, ρ g

theorem traceAverage (h : (Nat.card G : K) ≠ 0) :
    LinearMap.trace K V (average ρ h) =
      (1 / (Nat.card G : K)) * ∑ g, LinearMap.trace K V (ρ g) := by
  rw [average, map_smul, map_sum, smul_eq_mul, one_div]
end

theorem rows (h : (Nat.card G : K) ≠ 0) :
    LinearMap.trace K _ (average (perm G X K) h) =
      (1 / (Nat.card G : K)) * ∑ g : G, (Nat.card (fixedBy X g) : K) := by
  rw [traceAverage]
  simp_rw [row]

theorem diagonal (h : (Nat.card G : K) ≠ 0) (x : X) :
    average (perm G X K) h (Pi.basisFun K X x) x =
      (Nat.card (stabilizer G x) : K) / Nat.card G := by
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply]
  simp_rw [mark]
  rw [smul_eq_mul, Finset.sum_boole, div_eq_mul_inv, mul_comm, Nat.card_eq_fintype_card
    (α := ↥(stabilizer G x)), Fintype.card_subtype]
  rfl

-- Only this route uses orbit–stabiliser.
theorem byColumns :
    (Nat.card (orbitRel.Quotient G X) : ℚ) =
      (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) := by
  have h : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← rows G X ℚ h, traceInBasis ℚ (Pi.basisFun ℚ X), ← OrbitCounting.totalWeight G X]
  apply Finset.sum_congr rfl
  intro x _
  rw [Pi.basisFun_repr, diagonal, OrbitCounting.columnSize, div_right_comm, div_self h]

section Projection

variable {G K} [Module K V] (ρ : G →* Module.End K V)

def fixed : Submodule K V where
  carrier := { v | ∀ g, ρ g v = v }
  zero_mem' := fun g => map_zero (ρ g)
  add_mem' := fun {v w} hv hw g => by rw [map_add, hv g, hw g]
  smul_mem' := fun c v hv g => by rw [map_smul, hv g]

variable (h : (Nat.card G : K) ≠ 0)

theorem absorb (v : V) (a : G) : ρ a (average ρ h v) = average ρ h v := by
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => by
    change ρ a (ρ g v) = ρ (a * g) v
    rw [map_mul]; rfl

theorem onFixed (v : V) (hv : v ∈ fixed ρ) : average ρ h v = v := by
  change ∀ g, ρ g v = v at hv
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem project :
    LinearMap.range (average ρ h) = fixed ρ ∧
    ∀ v, average ρ h (average ρ h v) = average ρ h v := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact absorb ρ h v
    · exact fun v hv => ⟨v, onFixed ρ h v hv⟩
  · exact fun v => onFixed ρ h _ (absorb ρ h v)

theorem splitSpace : IsCompl (fixed ρ) (LinearMap.ker (average ρ h)) := by
  constructor
  · exact Submodule.disjoint_def.mpr fun v hv h0 => (onFixed ρ h v hv).symm.trans h0
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨average ρ h v, absorb ρ h v, v - average ρ h v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, (project ρ h).2, sub_self]

variable [FiniteDimensional K V]

/-- Keep the supplied fixed family on the left of the joined basis. -/
theorem adaptedTrace {I : Type*} [Fintype I] (u : Basis I K (fixed ρ)) :
    let W := LinearMap.ker (average ρ h)
    ∃ w : Basis (Fin (finrank K W)) K W, ∃ B : Basis (I ⊕ Fin (finrank K W)) K V,
      (∀ i, B (.inl i) = ↑(u i)) ∧ (∀ j, B (.inr j) = ↑(w j)) ∧
      LinearMap.trace K V (average ρ h) = (finrank K (fixed ρ) : K) := by
  let W := LinearMap.ker (average ρ h)
  obtain ⟨b, left, right⟩ := BasisExtension.concatenate (splitSpace ρ h) u (finBasis K W)
  refine ⟨finBasis K W, b, left, right, ?_⟩
  have ones (i : I) : average ρ h (b (.inl i)) = b (.inl i) := by
    rw [left]
    exact onFixed ρ h _ (u i).property
  have zeros (j : Fin (finrank K W)) : average ρ h (b (.inr j)) = 0 := by
    rw [right]
    exact (finBasis K W j).property
  rw [traceInBasis K b, Fintype.sum_sum_type, finrank_eq_card_basis u]
  simp [ones, zeros]

theorem fixedSpaceTrace :
    (LinearMap.range (average ρ h) = fixed ρ ∧ ∀ v, average ρ h (average ρ h v) = average ρ h v) ∧
    LinearMap.trace K V (average ρ h) = (finrank K (fixed ρ) : K) ∧
    (finrank K (fixed ρ) : K) = (1 / (Nat.card G : K)) * ∑ g, LinearMap.trace K V (ρ g) := by
  obtain ⟨_, _, _, _, tr⟩ := adaptedTrace ρ h (finBasis K (fixed ρ))
  exact ⟨project ρ h, tr, tr.symm.trans (traceAverage ρ h)⟩
end Projection

local notation "Ω" => orbitRel.Quotient G X

section OrbitSums
omit [Fintype G]

theorem constantOnOrbits (v : X → K) :
    v ∈ fixed (perm G X K) ↔ ∀ x y : X, (⟦x⟧ : Ω) = ⟦y⟧ → v x = v y := by
  constructor
  · intro hv x y hxy
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp (Quotient.exact hxy)
    have h : v (g⁻¹⁻¹ • y) = v y := congrFun (hv g⁻¹) y
    simpa using h
  · intro hv g
    funext y
    exact hv _ _ orbitRel.Quotient.quotient_smul_eq

/-- Each column is supported on a single class. -/
def indicator (ω : Ω) : fixed (perm G X K) :=
  ⟨fun x => if (⟦x⟧ : Ω) = ω then 1 else 0,
    (constantOnOrbits G X K _).mpr fun x y h => by rw [h]⟩

theorem asSum (ω : Ω) :
    (indicator G X K ω).val =
      ∑ y ∈ (Finset.univ.filter fun y : X => (⟦y⟧ : Ω) = ω), Pi.basisFun K X y := by
  funext x
  simp [indicator, Finset.sum_apply, Pi.single_apply]

theorem readCoordinate (c : Ω → K) (x : X) :
    (∑ ω, c ω • indicator G X K ω).val x = c ⟦x⟧ := by
  let eval := (LinearMap.proj x : (X → K) →ₗ[K] K).comp (fixed (perm G X K)).subtype
  change eval (∑ ω, c ω • indicator G X K ω) = _
  rw [map_sum]
  simp [eval, indicator]

theorem orbitBasis :
    ∃ b : Basis Ω K (fixed (perm G X K)),
      (∀ ω, (b ω).val = ∑ y ∈ (Finset.univ.filter fun y : X => (⟦y⟧ : Ω) = ω),
        Pi.basisFun K X y) ∧ finrank K (fixed (perm G X K)) = Nat.card Ω := by
  have independent : LinearIndependent K (indicator G X K) := by
    refine Fintype.linearIndependent_iff.mpr fun c hz ω => ?_
    have e := readCoordinate G X K c ω.out
    rw [hz, Quotient.out_eq] at e
    exact e.symm
  have spans : ⊤ ≤ Submodule.span K (Set.range (indicator G X K)) := by
    intro v _
    let c : Ω → K := fun ω => v.val ω.out
    have expand : ∑ ω, c ω • indicator G X K ω = v := by
      apply Subtype.ext
      funext x
      rw [readCoordinate]
      exact (constantOnOrbits G X K v.val).mp v.property _ _ (Quotient.out_eq _)
    rw [← expand]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self ω))
  let b := Basis.mk independent spans
  exact ⟨b, fun ω => by rw [show b ω = indicator G X K ω from Basis.mk_apply _ _ _, asSum],
    (finrank_eq_card_basis b).trans Nat.card_eq_fintype_card.symm⟩
end OrbitSums

theorem byRank (h : (Nat.card G : K) ≠ 0) :
    (Nat.card Ω : K) =
      (1 / (Nat.card G : K)) * ∑ g : G, (Nat.card (fixedBy X g) : K) := by
  obtain ⟨sums, _, rank⟩ := orbitBasis G X K
  obtain ⟨_, _, _, _, tr⟩ := adaptedTrace (perm G X K) h sums
  calc
    _ = (finrank K (fixed (perm G X K)) : K) := by rw [rank]
    _ = LinearMap.trace K _ (average (perm G X K) h) := tr.symm
    _ = _ := rows G X K h

theorem byProjection :
    (Nat.card Ω : ℚ) =
      (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) :=
  byRank G X ℚ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

-- Comparing a residue and an integer uses two different bounds.
theorem modular (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ Nat.card G) :
    Nat.card G * Nat.card Ω ≡ ∑ g : G, Nat.card (fixedBy X g) [MOD p] := by
  have hn := mt (ZMod.natCast_eq_zero_iff (Nat.card G) p).mp h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sum, byRank G X (ZMod p) hn,
    ← mul_assoc, one_div, mul_inv_cancel₀ hn, one_mul]

omit [Fintype G] in
theorem countBound : Nat.card Ω ≤ Nat.card X :=
  Nat.card_le_card_of_surjective (Quotient.mk (orbitRel G X)) Quotient.mk_surjective

omit [Fintype G] in
theorem uniqueSmall (p n : ℕ) (large : Nat.card X < p) (small : n ≤ Nat.card X)
    (same : Nat.card Ω ≡ n [MOD p]) : Nat.card Ω = n :=
  same.eq_of_lt_of_lt ((countBound G X).trans_lt large) (small.trans_lt large)

theorem recover (p : ℕ) [Fact p.Prime] (h : ¬ p ∣ Nat.card G)
    (bound : Nat.card G * Nat.card X < p) :
    Nat.card G * Nat.card Ω = ∑ g : G, Nat.card (fixedBy X g) := by
  apply (modular G X p h).eq_of_lt_of_lt
  · exact (Nat.mul_le_mul_left _ (countBound G X)).trans_lt bound
  · calc
      _ ≤ ∑ _g : G, Nat.card X :=
        Finset.sum_le_sum fun g _ => Nat.card_le_card_of_injective
          (Subtype.val : fixedBy X g → X) Subtype.val_injective
      _ = Nat.card G * Nat.card X := by simp [Nat.card_eq_fintype_card]
      _ < p := bound

open Arche.TwoPointAction

theorem sumSwitch {A : Type*} [AddCommMonoid A] (f : Switch → A) :
    ∑ g, f g = f 1 + f press := by
  have all : Finset.univ = ({1, press} : Finset Switch) := by
    ext x; simp [toggle.1 x]
  rw [all, Finset.sum_pair (Ne.symm toggle.2.1)]

theorem orderSwitch : Nat.card Switch = 2 := by
  simp [Nat.card_eq_fintype_card]

/-- The switch exchanges positions 0 and 1 while leaving 2 and 3 alone. -/
local instance counterAction : MulAction Switch (Fin 4) where
  smul g x := if g = 1 then x else Equiv.swap 0 1 x
  one_smul := by intro x; rfl
  mul_smul := by
    intro g h x
    rcases toggle.1 g with rfl | rfl <;> rcases toggle.1 h with rfl | rfl <;> fin_cases x <;> rfl

theorem counterRows :
    Nat.card (fixedBy (Fin 4) (1 : Switch)) = 4 ∧
    Nat.card (fixedBy (Fin 4) press) = 2 ∧
    (∀ x : Fin 4, press • x = x ↔ x = 2 ∨ x = 3) := by
  have marks : ∀ x : Fin 4, press • x = x ↔ x = 2 ∨ x = 3 := by decide
  refine ⟨?_, ?_, marks⟩
  · simp [fixedBy_one_eq_univ]
  · have eq : fixedBy (Fin 4) press = {x | x = 2 ∨ x = 3} := Set.ext marks
    rw [eq]
    change Nat.card {x : Fin 4 // x = 2 ∨ x = 3} = 2
    rw [Nat.card_eq_fintype_card]
    decide

theorem fourCounters :
    Nat.card (orbitRel.Quotient Switch (Fin 4)) = 3 ∧
    ∀ v : Fin 4 → ℚ,
      average (perm Switch (Fin 4) ℚ) (by rw [orderSwitch]; norm_num) v =
        ![(v 0 + v 1)/2, (v 0 + v 1)/2, v 2, v 3] := by
  constructor
  · apply Nat.cast_injective (R := ℚ)
    rw [byProjection, sumSwitch, counterRows.1, counterRows.2.1, orderSwitch]
    norm_num
  · intro v
    rw [average, sumSwitch, LinearMap.smul_apply, LinearMap.add_apply]
    have swap : perm Switch (Fin 4) ℚ press v = ![v 1, v 0, v 2, v 3] := by
      funext i; fin_cases i <;> rfl
    rw [map_one, one_apply_eq_self, swap]
    simp only [orderSwitch]
    funext i
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

theorem counterFreedom (a c d : ℚ) :
    average (perm Switch (Fin 4) ℚ) (by rw [orderSwitch]; norm_num) ![a, a, c, d] = ![a, a, c, d] := by
  rw [fourCounters.2]
  simp [show (a + a) / 2 = a by ring]

/-- The three orbits give three vectors over every field, including characteristic two. -/
theorem counterDimension : finrank K (fixed (perm Switch (Fin 4) K)) = 3 := by
  obtain ⟨_, _, rank⟩ := orbitBasis Switch (Fin 4) K
  exact rank.trans fourCounters.1

theorem counterRank (h : (Nat.card Switch : K) ≠ 0) :
    finrank K (LinearMap.range (average (perm Switch (Fin 4) K) h)) = 3 := by
  rw [(project _ h).1, counterDimension]

/-- Count rows inside K. No orbit count enters the trace calculation. -/
theorem counterTrace (h : (Nat.card Switch : K) ≠ 0) :
    LinearMap.trace K _ (average (perm Switch (Fin 4) K) h) = (4 + 2 : K) / 2 := by
  rw [rows, sumSwitch, counterRows.1, counterRows.2.1, orderSwitch]
  push_cast
  ring

local instance three : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance five : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem changeField :
    (Nat.card Switch : ZMod 2) = 0 ∧
    finrank (ZMod 2) (fixed (perm Switch (Fin 4) (ZMod 2))) = 3 ∧
    ∃ (h₃ : (Nat.card Switch : ZMod 3) ≠ 0) (h₅ : (Nat.card Switch : ZMod 5) ≠ 0),
      let P₃ := average (perm Switch (Fin 4) (ZMod 3)) h₃
      let P₅ := average (perm Switch (Fin 4) (ZMod 5)) h₅
      LinearMap.trace (ZMod 3) _ P₃ = 0 ∧
      finrank (ZMod 3) (LinearMap.range P₃) = 3 ∧
      (3 : ZMod 3) = 0 ∧
      LinearMap.trace (ZMod 5) _ P₅ = 3 ∧
      finrank (ZMod 5) (LinearMap.range P₅) = 3 ∧
      ∀ n : ℕ, n ≤ 4 → (n : ZMod 5) = LinearMap.trace (ZMod 5) _ P₅ → n = 3 := by
  have h₃ : (Nat.card Switch : ZMod 3) ≠ 0 := by rw [orderSwitch]; decide
  have h₅ : (Nat.card Switch : ZMod 5) ≠ 0 := by rw [orderSwitch]; decide
  have mod3 : LinearMap.trace (ZMod 3) _ (average (perm Switch (Fin 4) (ZMod 3)) h₃) = 0 := by
    rw [counterTrace, show (4 + 2 : ZMod 3) = 0 by decide, zero_div]
  have mod5 : LinearMap.trace (ZMod 5) _ (average (perm Switch (Fin 4) (ZMod 5)) h₅) = 3 := by
    rw [counterTrace, div_eq_iff (by decide : (2 : ZMod 5) ≠ 0)]
    decide
  refine ⟨by rw [orderSwitch]; decide, counterDimension (ZMod 2), h₃, h₅, mod3,
    counterRank _ h₃, by decide, mod5, counterRank _ h₅, ?_⟩
  intro n hn he
  rw [mod5] at he
  have eq : (3 : ℕ) ≡ n [MOD 5] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he.symm)
  exact (eq.eq_of_lt_of_lt (by decide) (by omega)).symm

/-- An action whose nonidentity trace cannot count points. -/
def signRep : Switch →* Module.End ℚ ℚ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro g h
    rcases toggle.1 g with rfl | rfl <;> rcases toggle.1 h with rfl | rfl <;>
      simp [toggle.2.1, toggle.2.2.1]

theorem signLine :
    LinearMap.trace ℚ ℚ (signRep 1) = 1 ∧
    LinearMap.trace ℚ ℚ (signRep press) = -1 ∧
    (∀ m : ℕ, LinearMap.trace ℚ ℚ (signRep press) ≠ m) ∧
    finrank ℚ (fixed signRep) = 0 ∧ (∀ t, t ∈ fixed signRep ↔ t = 0) := by
  have minus : signRep press = -1 := by simp [signRep, toggle.2.1]
  have a : LinearMap.trace ℚ ℚ (signRep 1) = 1 := by simp [LinearMap.trace_one]
  have b : LinearMap.trace ℚ ℚ (signRep press) = -1 := by rw [minus, map_neg]; simp [LinearMap.trace_one]
  refine ⟨a, b, fun m => ?_, ?_, fun t => ?_⟩
  · rw [b]; exact ne_of_lt (lt_of_lt_of_le (by norm_num : (-1 : ℚ) < 0) (Nat.cast_nonneg _))
  · have d := (fixedSpaceTrace signRep (by rw [orderSwitch]; norm_num)).2.2
    rw [sumSwitch, a, b] at d
    simpa using d
  · constructor
    · intro ht
      have neg : signRep press t = t := ht press
      rw [minus, LinearMap.neg_apply, one_apply_eq_self] at neg
      linarith
    · rintro rfl; exact Submodule.zero_mem _

/-- On the trivial group's p points, each point is its own orbit. -/
theorem trivialCollision (p : ℕ) [Fact p.Prime] :
    Nat.card (orbitRel.Quotient Unit (Fin p)) = p ∧
    (Nat.card (orbitRel.Quotient Unit (Fin p)) : ZMod p) = 0 := by
  let q := Quotient.mk (orbitRel Unit (Fin p))
  have injective : Function.Injective q := by
    intro x y he
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact he)
    change g • y = x at hg
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact hg.symm
  have count := (Nat.card_eq_of_bijective q ⟨injective, Quotient.mk_surjective⟩).symm
  rw [Nat.card_fin] at count
  exact ⟨count, by rw [count, ZMod.natCast_self]⟩

theorem swapModuloFive : Nat.card (orbitRel.Quotient Switch Switch) = 1 := by
  have idle : Nat.card (fixedBy Switch (1 : Switch)) = 2 := by
    rw [fixedBy_one_eq_univ, Nat.card_univ, orderSwitch]
  have swap : Nat.card (fixedBy Switch press) = 0 := by
    have empty : fixedBy Switch press = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun x hx =>
        toggle.2.1 (mul_right_cancel (show press * x = 1 * x from
          (show press * x = x from hx).trans (one_mul x).symm))
    simp [empty]
  have congr := byRank Switch Switch (ZMod 5) (by rw [orderSwitch]; decide)
  rw [sumSwitch, idle, swap, orderSwitch] at congr
  apply uniqueSmall Switch Switch 5 1 (by rw [orderSwitch]; decide) (by rw [orderSwitch]; decide)
  rw [← ZMod.natCast_eq_natCast_iff, congr, Nat.cast_zero, add_zero,
    div_mul_cancel₀ _ (by decide : ((2 : ℕ) : ZMod 5) ≠ 0), Nat.cast_one]

end Arche.OrbitTrace
