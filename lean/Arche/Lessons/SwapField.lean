import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.CharP.Two

/-! M074. The swap in the Maschke witness, in Frobenius coordinates. -/
noncomputable section
namespace Arche.SwapField

abbrev k := ZMod 2
abbrev V := k × k
abbrev K := GaloisField 2 2

def D : Submodule k V where
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  add_mem' {p q} hp hq := congrArg₂ (· + ·) (show p.1 = p.2 from hp) (show q.1 = q.2 from hq)
  smul_mem' r p hp := congrArg (r * ·) (show p.1 = p.2 from hp)

def A : Submodule k V := LinearMap.ker (LinearMap.snd k k k)

theorem bit : ∀ a : k, a = 0 ∨ a = 1 := by decide

theorem swap (p : V) :
    (LinearEquiv.prodComm k k k) p = p.swap ∧ p.swap.swap = p ∧ (p ∈ D ↔ p.swap = p) := by
  refine ⟨rfl, rfl, ?_⟩
  change p.1 = p.2 ↔ _
  rw [Prod.ext_iff]
  simp [eq_comm]

-- A line over two scalars has only one possible nonzero vector.
theorem oneVector (v x : V) :
    x ∈ Submodule.span k {v} ↔ x = 0 ∨ x = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases bit c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

theorem three (v : V) (h : v ≠ 0) :
    v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by
  revert v
  decide

theorem split (a b : k) : (b,b) + (a+b,0) = ((a,b) : V) := by
  rw [Prod.mk_add_mk, add_zero, add_comm a, CharTwo.add_cancel_left]

-- Any nonzero member of a stable complement would bring its swap as well.
theorem lines : IsCompl D A ∧ ¬ ∃ U : Submodule k V,
    IsCompl D U ∧ ∀ p ∈ U, Prod.swap p ∈ U := by
  constructor
  · constructor
    · rw [Submodule.disjoint_def]
      intro p hp hA
      change p.1 = p.2 at hp
      change p.2 = 0 at hA
      exact Prod.ext (hp.trans hA) hA
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a,b⟩ _
      exact Submodule.mem_sup.mpr ⟨(b,b), rfl, (a+b,0), rfl, split a b⟩
  · rintro ⟨U, hU, stable⟩
    have d : ((1,1) : V) ∉ U := fun h =>
      (by decide : ((1,1) : V) ≠ 0) (Submodule.disjoint_def.mp hU.disjoint (1,1) rfl h)
    have h : ((1,0) : V) ∈ D ⊔ U := by rw [hU.sup_eq_top]; trivial
    obtain ⟨w, hw, v, hv, he⟩ := Submodule.mem_sup.mp h
    have nz : v ≠ 0 := by
      rintro rfl
      rw [add_zero] at he
      subst w
      exact one_ne_zero (show (1 : k) = 0 from hw)
    apply d
    rcases three v nz with rfl | rfl | rfl
    · simpa using U.add_mem hv (stable _ hv)
    · simpa using U.add_mem hv (stable _ hv)
    · exact hv

theorem four : Nat.card K = 4 := GaloisField.card 2 2 (by decide)

theorem outside : ∃ z : K, z ≠ 0 ∧ z ≠ 1 :=
  ENat.exists_ne_ne_of_three_le (by rw [ENat.card_eq_coe_natCard, four]; decide) 0 1

def ω : K := outside.choose

theorem fourth (z : K) : z^4 = z := by
  let _ := Fintype.ofFinite K
  have h : Fintype.card K = 4 := (Fintype.card_eq_nat_card).trans four
  simpa only [h] using FiniteField.pow_card z

def F : K ≃ₐ[k] K := FiniteField.frobeniusAlgEquivOfAlgebraic k K

theorem squares (z : K) : F z = z^2 := by
  change z ^ Fintype.card k = z^2
  rw [ZMod.card]

theorem roots (z : K) : z^2 = z ↔ z = 0 ∨ z = 1 := by
  rw [← sub_eq_zero, sq, ← mul_sub_one, mul_eq_zero, sub_eq_zero]

theorem moves : ω^2 ≠ ω :=
  fun h => (roots ω |>.mp h).elim outside.choose_spec.1 outside.choose_spec.2

theorem back (z : K) : (z^2)^2 = z := by rw [← pow_mul]; exact fourth z

theorem pairSum : ω + ω^2 = 1 := by
  have fix : (ω + ω^2)^2 = ω + ω^2 := by rw [CharTwo.add_sq, back, add_comm]
  exact ((roots _).mp fix).resolve_left (fun h => moves (CharTwo.add_eq_zero.mp h).symm)

def assemble : V →ₗ[k] K where
  toFun p := p.1 • ω + p.2 • (ω^2)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c p := by simp [smul_add, mul_smul]

theorem table : assemble (0,0) = 0 ∧ assemble (1,0) = ω ∧
    assemble (0,1) = ω^2 ∧ assemble (1,1) = 1 := by
  simp [assemble, pairSum]

theorem bijection : Function.Bijective assemble := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
  · intro p h
    by_contra hp
    rcases three p hp with rfl | rfl | rfl
    · exact outside.choose_spec.1 (table.2.1.symm.trans h)
    · exact pow_ne_zero 2 outside.choose_spec.1 (table.2.2.1.symm.trans h)
    · exact one_ne_zero (table.2.2.2.symm.trans h)
  · rw [four, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

def Φ : V ≃ₗ[k] K := LinearEquiv.ofBijective assemble bijection

theorem square (p : V) :
    Φ p = p.1 • ω + p.2 • (ω^2) ∧ (Φ p)^2 = Φ p.swap ∧
    (p ∈ D ↔ (Φ p)^2 = Φ p) := by
  have coeff (a : k) (z : K) : (a • z)^2 = a • z^2 := by
    rcases bit a with rfl | rfl <;> simp
  have eq : (Φ p)^2 = Φ p.swap := by
    change (p.1 • ω + p.2 • (ω^2))^2 = p.2 • ω + p.1 • (ω^2)
    rw [CharTwo.add_sq, coeff, coeff, back, add_comm]
  exact ⟨rfl, eq, by rw [eq, Φ.injective.eq_iff, (swap p).2.2]⟩

def fixed := D.map Φ.toLinearMap
def movingLine := A.map Φ.toLinearMap

theorem transport : IsCompl fixed movingLine ∧
    ¬ ∃ U : Submodule k K, IsCompl fixed U ∧ ∀ z ∈ U, z^2 ∈ U := by
  refine ⟨Submodule.isCompl_map Φ lines.1, ?_⟩
  rintro ⟨U, hU, stable⟩
  let e := Submodule.orderIsoMapComap Φ
  have h : IsCompl D (e.symm U) := e.isCompl_iff.mpr (by rw [e.apply_symm_apply]; exact hU)
  refine lines.2 ⟨_, h, fun p hp => ?_⟩
  change Φ p.swap ∈ U
  rw [← (square p).2.1]
  exact stable _ hp

open Polynomial

theorem derivativeOne : derivative (X^4 - X : k[X]) = 1 := by
  rw [derivative_sub, derivative_X_pow, derivative_X, C_eq_natCast,
    (CharP.cast_eq_zero_iff k[X] 2 _).mpr (by decide : 2 ∣ 4), zero_mul, zero_sub, CharTwo.neg_one_eq_one]

theorem separate : Algebra.IsSeparable k K := by
  have sep : (X^4 - X : k[X]).Separable :=
    ⟨0,1, by rw [derivativeOne, zero_mul, zero_add, one_mul]⟩
  constructor
  intro z
  exact sep.of_dvd (minpoly.dvd k z (by rw [map_sub, map_pow, aeval_X, fourth, sub_self]))


-- Read the two actual subsets off the square and the table.
theorem fieldLines (z : K) :
    (z ∈ fixed ↔ z = 0 ∨ z = 1) ∧ (z ∈ movingLine ↔ z = 0 ∨ z = ω) := by
  constructor
  · rw [← roots]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (square p).2.2.mp hp
    · obtain ⟨p,rfl⟩ := Φ.surjective z
      exact fun h => ⟨p,(square p).2.2.mpr h,rfl⟩
  · constructor
    · rintro ⟨⟨a,b⟩,hp,rfl⟩
      change b = 0 at hp
      subst b
      rcases bit a with rfl | rfl
      · exact Or.inl table.1
      · exact Or.inr table.2.1
    · rintro (rfl | rfl)
      · exact movingLine.zero_mem
      · exact ⟨(1,0),rfl,table.2.1⟩

-- Use the field trace with the scalars embedded back into K.
def T : K →ₗ[k] K := (Algebra.linearMap k K).comp (Algebra.trace k K)

theorem traceFormula (z : K) :
    T z = algebraMap k K (Algebra.trace k K z) ∧ T z = z + z^2 := by
  refine ⟨rfl, ?_⟩
  change algebraMap k K (Algebra.trace k K z) = _
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by decide),
    Nat.card_eq_fintype_card, ZMod.card, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem plain : (∀ z, (T z)^2 = T z ∧ T (z^2) = T z ∧ T (T z) = 0) ∧
    T ω = 1 ∧ T 1 = 0 := by
  have fix (z) : (T z)^2 = T z := by
    rw [(traceFormula z).2, CharTwo.add_sq, back, add_comm]
  refine ⟨fun z => ⟨fix z, ?_, ?_⟩, ?_, ?_⟩
  · rw [(traceFormula (z^2)).2, back, add_comm, (traceFormula z).2]
  · rw [(traceFormula (T z)).2, fix, CharTwo.add_self_eq_zero]
  · rw [(traceFormula ω).2, pairSum]
  · rw [(traceFormula 1).2, one_pow, CharTwo.add_self_eq_zero]

def P : K →ₗ[k] K := T.comp (LinearMap.mul k K ω)

theorem cube : ω^3 = 1 := by
  apply mul_right_cancel₀ (show ω ≠ 0 from outside.choose_spec.1)
  rw [← pow_succ, fourth, one_mul]

theorem weighted : (∀ z, P z = T (ω*z) ∧ (P z)^2 = P z ∧ P (P z) = P z) ∧
    P 1 = 1 ∧ P ω = 1 ∧ P (ω^2) = 0 ∧ P (ω^2) ≠ (P ω)^2 := by
  have fix (z) : (P z)^2 = P z := (plain.1 (ω*z)).1
  have one : P 1 = 1 := by change T (ω*1) = 1; rw [mul_one, plain.2.1]
  have proj (z) (h : z^2 = z) : P z = z := by
    rcases (roots z).mp h with rfl | rfl
    · exact map_zero P
    · exact one
  have first : P ω = 1 := by
    change T (ω*ω) = _
    rw [← sq, (plain.1 ω).2.1, plain.2.1]
  have second : P (ω^2) = 0 := by
    change T (ω*ω^2) = _
    rw [← pow_succ', cube, plain.2.2]
  exact ⟨fun z => ⟨rfl, fix z, proj _ (fix z)⟩, one, first, second,
    by rw [first, second, one_pow]; exact zero_ne_one⟩

-- The return concerns Roman's formula, not all conceivable bijections.
theorem collapse (Q : K →ₗ[k] K) (z : K) : Q z + Q z - z = z := by
  rw [CharTwo.add_self_eq_zero, zero_sub, CharTwo.neg_eq]

/-- lin.swap.recipe.witness and x.lin.swap.involution, in the endomorphism ring. -/
theorem recipe :
    Module.finrank k K = 2 ∧ (F.toLinearMap : Module.End k K)^2 = 1 ∧
    (∀ Q : Module.End k K, (2 : k) • Q - 1 = 1) ∧
    ∀ Q : Module.End k K, Q^2 = Q → (2 : k) • Q - 1 ≠ F.toLinearMap := by
  have invol : (F.toLinearMap : Module.End k K)^2 = 1 := by
    rw [sq]
    apply LinearMap.ext
    intro z
    change F (F z) = z
    rw [squares, squares, back]
  have constant (Q : Module.End k K) : (2 : k) • Q - 1 = 1 := by
    apply LinearMap.ext
    intro z
    change (2 : k) • Q z - z = z
    rw [two_smul]
    exact collapse Q z
  refine ⟨GaloisField.finrank 2 (by decide), invol, constant, ?_⟩
  intro Q _ h
  have eq := LinearMap.congr_fun (h.symm.trans (constant Q)) ω
  exact moves ((squares ω).symm.trans eq)

def project : V →ₗ[k] V := (LinearMap.snd k k k).prod (LinearMap.snd k k k)

theorem conjugates (p : V) :
    project p ∈ D ∧ (p ∈ D → project p = p) ∧
    (project p.swap).swap = (p.1,p.1) ∧
    project p + (project p.swap).swap = (p.1+p.2,p.1+p.2) := by
  refine ⟨rfl, fun h => Prod.ext (Eq.symm h) rfl, rfl, ?_⟩
  exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem numerator (p : V) :
    Φ (p.1+p.2,p.1+p.2) = (Φ p)^2 + Φ p ∧
    ((Φ p)^2 + Φ p = 0 ↔ p ∈ D) := by
  have sum : (p.1+p.2,p.1+p.2) = p.swap + p :=
    Prod.ext (add_comm _ _) rfl
  rw [sum, map_add, ← (square p).2.1, CharTwo.add_eq_zero, (square p).2.2]
  exact ⟨rfl, Iff.rfl⟩

theorem imageKernel : Set.range T = (fixed : Set K) ∧ LinearMap.ker T = fixed := by
  constructor
  · ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact (fieldLines _).1.mpr ((roots _).mp (plain.1 y).1)
    · intro hz
      rcases (fieldLines z).1.mp hz with rfl | rfl
      · exact ⟨0,map_zero T⟩
      · exact ⟨ω,plain.2.1⟩
  · ext z
    rw [LinearMap.mem_ker, (traceFormula z).2, CharTwo.add_eq_zero,
      (fieldLines z).1, ← roots, eq_comm]

end Arche.SwapField
