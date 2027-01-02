import Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic

/-!
`grp.rows.coefficient`: the coefficients of an element of the group algebra, read off from its traces.

`Complete τ` says that `τ` is a list of the irreducible complex representations, one from each isomorphism
class. A sum over the irreducible characters is a sum over such a list. `words` is the form in which the
formula is used to count solutions of equations.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.Coefficient
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters2
open scoped Classical

/-- A list with exactly one irreducible complex representation from each isomorphism class. (Every
representation of finite dimension is isomorphic to one on a space `ℂ^d`.) -/
structure Complete {G ι : Type*} [Group G] {X : ι → Type*} [∀ j, AddCommGroup (X j)]
    [∀ j, Module ℂ (X j)] (τ : ∀ j, Representation ℂ G (X j)) : Prop where
  /-- The members are irreducible. -/
  irr : ∀ j, IsIrreducible (τ j)
  /-- Two members at different places are not isomorphic. -/
  sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j
  /-- Every irreducible representation is isomorphic to a member. -/
  all : ∀ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)), IsIrreducible σ → ∃ j, Nonempty (σ.Equiv (τ j))

variable {G : Type*} [Group G] [Fintype G]

/-- There is such a list. -/
lemma exists_complete : ∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
    Complete τ := by
  obtain ⟨r, d, τ, irr, sep, all⟩ := (PermutationCharacter.permutation_character.{_, 0, 0, 0} G).2.2.2.2
  exact ⟨r, d, τ, irr, sep, all⟩

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, FiniteDimensional ℂ (X j)] {τ : ∀ j, Representation ℂ G (X j)}

/-- The cited values of the regular character: `R(g) = ∑ χ(e) χ(g)` is `|G|` at `e` and `0` elsewhere. -/
lemma regular (h : Complete τ) (g : G) :
    ∑ j, (τ j).character 1 * (τ j).character g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  let e := (Fintype.equivFin ι).symm
  have := PermutationCharacter.regular_expansion (fun j => τ (e j)) (fun j => h.irr _)
    (fun i j k => e.injective (h.sep _ _ k)) (fun d σ hσ => by
      obtain ⟨j, hj⟩ := h.all d σ hσ
      exact ⟨e.symm j, by rwa [e.apply_symm_apply]⟩) g
  simp_rw [char_one]
  rw [← Equiv.sum_comp e, ← this]
  split_ifs with hg
  · rw [hg, (PermutationCharacter.regular_values G).1, Nat.card_eq_fintype_card]
  · exact (PermutationCharacter.regular_values G).2 g hg

/-- The sum of the squares of the degrees. -/
lemma squares (h : Complete τ) : ∑ j, finrank ℂ (X j) ^ 2 = Nat.card G := by
  have := regular h 1
  simp only [char_one, ite_true, ← sq] at this
  exact_mod_cast this

omit [Fintype G] [Fintype ι] in
lemma degree_ne (h : Complete τ) (j : ι) : (τ j).character 1 ≠ 0 := by
  have := h.irr j
  have : Nontrivial (X j) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (τ j).asModule
  rw [char_one]
  exact_mod_cast finrank_pos.ne'

omit [Fintype ι] [∀ j, FiniteDimensional ℂ (X j)] in
/-- The trace of `ρ(h⁻¹ z)` is `∑ a_g χ(h⁻¹ g)`. -/
lemma trace_shift (z : MonoidAlgebra ℂ G) (h : G) (j : ι) :
    LinearMap.trace ℂ (X j) ((τ j).asAlgebraHom (MonoidAlgebra.single h⁻¹ 1 * z)) =
      ∑ g, z.coeff g * (τ j).character (h⁻¹ * g) := by
  have e : MonoidAlgebra.single h⁻¹ 1 * z = ∑ g, z.coeff g • MonoidAlgebra.single (h⁻¹ * g) (1 : ℂ) := by
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      rw [sum_eq_single g] <;> simp +contextual [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
        MonoidAlgebra.single_mul_single, eq_comm]
    | add x y hx hy => simp [mul_add, hx, hy, add_smul, sum_add_distrib]
    | smul r x hx => simp [hx, smul_sum, mul_smul]
  rw [e, map_sum, map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul, map_smul, asAlgebraHom_single, one_smul, smul_eq_mul]; rfl

/-- Certifies `grp.rows.coefficient.proof`. The coefficient of `h` in `z`, read off from the traces of
`h⁻¹ z` in the irreducible representations. -/
theorem coefficient (H : Complete τ) (z : MonoidAlgebra ℂ G) (h : G) :
    z.coeff h = (Nat.card G : ℂ)⁻¹ *
      ∑ j, (τ j).character 1 *
        LinearMap.trace ℂ (X j) ((τ j).asAlgebraHom (MonoidAlgebra.single h⁻¹ 1 * z)) := by
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have step : ∑ j, (τ j).character 1 *
        LinearMap.trace ℂ (X j) ((τ j).asAlgebraHom (MonoidAlgebra.single h⁻¹ 1 * z)) =
      Nat.card G * z.coeff h := by
    calc
      _ = ∑ j, ∑ g, z.coeff g * ((τ j).character 1 * (τ j).character (h⁻¹ * g)) :=
        sum_congr rfl fun j _ => by
          rw [trace_shift, mul_sum]; exact sum_congr rfl fun g _ => by ring
      _ = ∑ g, z.coeff g * ∑ j, (τ j).character 1 * (τ j).character (h⁻¹ * g) := by
        rw [sum_comm]; exact sum_congr rfl fun g _ => (mul_sum _ _ _).symm
      _ = ∑ g, z.coeff g * if h⁻¹ * g = 1 then (Nat.card G : ℂ) else 0 :=
        sum_congr rfl fun g _ => by rw [regular H]
      _ = _ := by simp [inv_mul_eq_one, mul_comm]
  rw [step, inv_mul_cancel_left₀ ne]

/-! ### Counting with the formula -/

/-- A product of sums is the sum over all choices. -/
lemma prod_sum {A P : Type*} [Semiring A] (f : P → A) {k : ℕ} (s : Fin k → Finset P) :
    (List.ofFn fun i => ∑ p ∈ s i, f p).prod =
      ∑ x ∈ Fintype.piFinset s, (List.ofFn fun i => f (x i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i => s i.succ, sum_mul_sum, ← sum_product']
    refine sum_nbij' (fun p => Fin.cons p.1 p.2) (fun x => (x 0, Fin.tail x)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
      exact Fin.cases hp.1 hp.2
    · intro x hx
      simp only [mem_product, Fintype.mem_piFinset] at hx ⊢
      exact ⟨hx 0, fun i => hx i.succ⟩
    · simp
    · simp
    · intro p _
      simp [List.ofFn_succ]

/-- If the sum of `w(p)` over `p ∈ s i` acts on each irreducible representation as a number, then the number
of choices with the product `h` is a sum over the irreducible characters. -/
theorem words (H : Complete τ) {P : Type*} (w : P → G) {k : ℕ} (s : Fin k → Finset P)
    (c : ι → Fin k → ℂ) (hc : ∀ j i, ∑ p ∈ s i, τ j (w p) = c j i • (1 : End ℂ (X j))) (h : G) :
    (((Fintype.piFinset s).filter fun x => (List.ofFn fun i => w (x i)).prod = h).card : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ j, (τ j).character 1 * ((∏ i, c j i) * (τ j).character h⁻¹) := by
  let f (p : P) : MonoidAlgebra ℂ G := MonoidAlgebra.of ℂ G (w p)
  let z : MonoidAlgebra ℂ G := (List.ofFn fun i => ∑ p ∈ s i, f p).prod
  have hz : z.coeff h = ((Fintype.piFinset s).filter fun x => (List.ofFn fun i => w (x i)).prod = h).card := by
    have e (x : Fin k → P) : (List.ofFn fun i => f (x i)).prod =
        MonoidAlgebra.single (List.ofFn fun i => w (x i)).prod 1 := by
      rw [← MonoidAlgebra.of_apply, map_list_prod, List.map_ofFn]; rfl
    unfold z
    rw [prod_sum, sum_congr rfl fun x _ => e x]
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
  have act (j : ι) : (τ j).asAlgebraHom z = (∏ i, c j i) • 1 := by
    have e (i : Fin k) : (τ j).asAlgebraHom (∑ p ∈ s i, f p) = algebraMap ℂ (End ℂ (X j)) (c j i) := by
      rw [map_sum, Algebra.algebraMap_eq_smul_one, ← hc]
      exact sum_congr rfl fun p _ => asAlgebraHom_of _ _
    unfold z
    rw [map_list_prod, List.map_ofFn, ← Algebra.algebraMap_eq_smul_one, ← List.prod_ofFn, map_list_prod,
      List.map_ofFn]
    exact congrArg (fun u => (List.ofFn u).prod) (funext e)
  rw [← hz, coefficient H]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, act, mul_smul_comm, mul_one, asAlgebraHom_single, one_smul, map_smul, smul_eq_mul]; rfl

end Arche.Lessons.Next.N11Rows.Coefficient
