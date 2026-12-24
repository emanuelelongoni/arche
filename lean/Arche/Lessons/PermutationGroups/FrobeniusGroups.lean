import Arche.Lessons.PermutationGroups.Derangements
import Arche.Lessons.PermutationGroups.Multiply
import Arche.Lessons.Induction.FrobeniusKernel

/-!
# Frobenius groups (`grp.permutation-groups.frobenius-groups`)
-/
noncomputable section
namespace Arche.Lessons.PermutationGroups.FrobeniusGroups
open MulAction SharedB Derangements
open Arche.Lessons.Induction (FrobeniusKernel.mem_conj FrobeniusKernel.N FrobeniusKernel.kernel)
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable (G X : Type*) [Group G] [MulAction G X]

/-- The set `N`: `1` and the elements that fix no point. -/
def N : Set G := {g | g = 1 ∨ ∀ y : X, g • y ≠ y}

variable [Finite G] [Finite X] [IsPretransitive G X]

/-- Step 1. `|N| = n`, by the case of equality in the theorem on derangements. -/
lemma card_N (hn : 2 ≤ Nat.card X) (two : TwoPoints G X) : Nat.card (N G X) = Nat.card X := by
  have d := (main G X hn).2.2.2.mpr two
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
  have e : N G X = insert 1 {g : G | ∀ y : X, g • y ≠ y} := rfl
  have d' : ({g : G | ∀ y : X, g • y ≠ y}).ncard = delta G X := rfl
  rw [Nat.card_coe_set_eq, e, Set.ncard_insert_of_notMem
    (fun h : ∀ y : X, (1 : G) • y ≠ y => h (Classical.arbitrary X) (one_smul _ _)) (Set.toFinite _), d', d]
  omega

omit [IsPretransitive G X] in
/-- Step 1. `X \ {x}` is a union of orbits with `|G_x|` elements, so `|G_x|` divides `n - 1`. -/
lemma card_dvd (two : TwoPoints G X) (x : X) :
    Nat.card (stabilizer G x) ∣ Nat.card X - 1 := by
  rw [card_union G X x, Nat.add_sub_cancel]
  exact Finset.dvd_sum fun ω _ => (orbits_full G X two x ω).symm ▸ dvd_rfl

omit [Finite X] in
/-- Step 2. The theorem of Frobenius applies to `H = G_x`, and its kernel is `N`. -/
lemma kernel (two : TwoPoints G X) (x : X) : ∃ K : Subgroup G, (K : Set G) = N G X ∧ K.Normal ∧
    (∀ g : G, ∃ n ∈ K, ∃ h ∈ stabilizer G x, g = n * h) ∧ K ⊓ stabilizer G x = ⊥ := by
  -- `g H g⁻¹` is the stabiliser of `g x`
  have conj (g y : G) :
      y ∈ (stabilizer G x).map (MulAut.conj g).toMonoidHom ↔ y • g • x = g • x := by
    rw [FrobeniusKernel.mem_conj, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  obtain ⟨K, hK, nK, prod, bot⟩ := FrobeniusKernel.kernel (stabilizer G x) fun g hg =>
    (Subgroup.eq_bot_iff_forall _).mpr fun y hy =>
      two y x (g • x) (fun e => hg e.symm) hy.1 ((conj g y).mp hy.2)
  refine ⟨K, hK.trans ?_, nK, prod, bot⟩
  -- an element fixes a point exactly if it lies in some `g H g⁻¹`
  ext y
  refine or_congr Iff.rfl ⟨fun h z e => ?_, fun h g hg => h _ ((conj g y).mp hg)⟩
  obtain ⟨g, rfl⟩ := exists_smul_eq G x z
  exact h g ((conj g y).mpr e)

omit [Finite G] [Finite X] in
/-- Step 2. `N` is regular: `N x = N G_x x = X`, and only `1` in `N` fixes a point. -/
lemma regular (x : X) (K : Subgroup G) (hK : (K : Set G) = N G X)
    (prod : ∀ g : G, ∃ n ∈ K, ∃ h ∈ stabilizer G x, g = n * h) : Regular K X := by
  have onto (y : X) : ∃ n : K, n • x = y := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    obtain ⟨n, hn, h, hh, rfl⟩ := prod g
    exact ⟨⟨n, hn⟩, by rw [mul_smul, mem_stabilizer_iff.mp hh]; rfl⟩
  have free (n : K) (y : X) (h : n • y = y) : n = 1 := by
    have : (n : G) ∈ N G X := hK ▸ n.2
    exact Subtype.ext (this.resolve_right fun d => d y h)
  intro y z
  obtain ⟨a, rfl⟩ := onto y
  obtain ⟨b, rfl⟩ := onto z
  refine ⟨b * a⁻¹, by simp [mul_smul], fun c hc => ?_⟩
  have : a⁻¹ * (c * a) = a⁻¹ * b := by
    have := free (b⁻¹ * (c * a)) x (by rw [mul_smul, mul_smul, hc, inv_smul_smul])
    rw [← eq_of_inv_mul_eq_one (a := b) (b := c * a) this]
  rw [eq_mul_inv_iff_mul_eq]
  exact mul_left_cancel this

/-- Step 3. If `G` is `2`-transitive, then `|G| = n (n - 1)`. -/
lemma order (hn : 2 ≤ Nat.card X) (two : TwoPoints G X) (x : X)
    (tr : IsMultiplyPretransitive G X 2) : Nat.card G = Nat.card X * (Nat.card X - 1) := by
  -- `G_x` is transitive on `X \ {x}`
  have t1 : IsPretransitive (stabilizer G x) (SubMulAction.ofStabilizer G x) :=
    is_one_pretransitive_iff.mp (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp tr)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne x
  let y' : SubMulAction.ofStabilizer G x := ⟨y, hy⟩
  have c := (orbit_eq_iff_free G X x y').mpr fun g h1 h2 => two g x y hy.symm h1 h2
  rw [orbit_eq_univ, Nat.card_congr (Equiv.Set.univ _), SubMulAction.nat_card_ofStabilizer_eq] at c
  rw [c, ← index_stabilizer_of_transitive G x]
  exact (Subgroup.index_mul_card _).symm

/-- `grp.permutation-groups.frobenius-groups.proof`. Parts (a), (b) and (c). (The hypothesis
`G_x ≠ 1` belongs to the definition of a Frobenius group.) -/
theorem frobenius (hn : 2 ≤ Nat.card X) (x : X) (_hx : stabilizer G x ≠ ⊥)
    (two : ∀ (g : G) (a b : X), a ≠ b → g • a = a → g • b = b → g = 1) :
    (Nat.card (N G X) = Nat.card X ∧ Nat.card (stabilizer G x) ∣ Nat.card X - 1) ∧
    ∃ K : Subgroup G, (K : Set G) = N G X ∧
      (K.Normal ∧ Regular K X ∧ (∀ g : G, ∃ n ∈ K, ∃ h ∈ stabilizer G x, g = n * h) ∧
        K ⊓ stabilizer G x = ⊥) ∧
      (IsMultiplyPretransitive G X 2 →
        (∃ p : ℕ, p.Prime ∧ (∀ a b : K, a * b = b * a) ∧ (∀ a : K, a ^ p = 1) ∧
          ∃ m, 1 ≤ m ∧ Nat.card X = p ^ m) ∧
        Nat.card G = Nat.card X * (Nat.card X - 1)) := by
  refine ⟨⟨card_N G X hn two, card_dvd G X two x⟩, ?_⟩
  obtain ⟨K, hK, nK, prod, bot⟩ := kernel G X two x
  have reg := regular G X x K hK prod
  refine ⟨K, hK, ⟨nK, reg, prod, bot⟩, fun tr => ⟨?_, order G X hn two x tr⟩⟩
  obtain ⟨p, hp, h, -⟩ := Multiply.main K reg le_rfl hn tr
  exact ⟨p, hp, h⟩
end Arche.Lessons.PermutationGroups.FrobeniusGroups
