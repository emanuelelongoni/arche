import Arche.Lessons.PermutationGroups.SharedB
import Mathlib.GroupTheory.Sylow

/-!
# Regular normal subgroups of multiply transitive groups (`grp.permutation-groups.multiply`)
-/
namespace Arche.Lessons.PermutationGroups.Multiply
open MulAction SharedB

variable {G X : Type*} [Group G] [MulAction G X] (N : Subgroup G) [nN : N.Normal] (x : X)

/-- `G_x` acts on `N \ {1}` by conjugation. -/
instance conjugation : MulAction (stabilizer G x) {n : N // n ≠ 1} where
  smul h n := ⟨⟨h * n.1 * (h : G)⁻¹, nN.conj_mem _ n.1.2 _⟩, fun e => n.2 (by
    have := congrArg Subtype.val e
    exact Subtype.ext (conj_eq_one_iff.mp this))⟩
  one_smul n := by
    apply Subtype.ext; apply Subtype.ext
    change ((1 : stabilizer G x) : G) * n.1 * ((1 : stabilizer G x) : G)⁻¹ = n.1
    simp
  mul_smul h h' n := by
    apply Subtype.ext; apply Subtype.ext
    change ((h * h' : stabilizer G x) : G) * n.1 * ((h * h' : stabilizer G x) : G)⁻¹ =
      h * (h' * n.1 * (h' : G)⁻¹) * (h : G)⁻¹
    simp [mul_assoc]

lemma conjugation_val (h : stabilizer G x) (n : {n : N // n ≠ 1}) :
    ((h • n).1 : G) = h * n.1 * (h : G)⁻¹ := rfl

variable (reg : Regular N X)
include reg

omit nN in
/-- An element of `N` that fixes a point is `1`. -/
lemma free (n : N) (y : X) (h : n • y = y) : n = 1 :=
  (reg y y).unique h (one_smul _ _)

/-- The bijection `n ↦ n x` from `N \ {1}` to `X \ {x}`; it carries conjugation by `h ∈ G_x` to
the action of `h`. -/
def toPoints : {n : N // n ≠ 1} →ₑ[@id (stabilizer G x)] SubMulAction.ofStabilizer G x where
  toFun n := ⟨n.1 • x, fun e => n.2 (free N reg n.1 x e)⟩
  map_smul' h n := by
    apply Subtype.ext
    change (h * n.1 * (h : G)⁻¹ : G) • x = (h : G) • ((n.1 : G) • x)
    have hx : (h : G)⁻¹ • x = x := inv_smul_eq_iff.mpr (mem_stabilizer_iff.mp h.2).symm
    rw [mul_smul, mul_smul, hx]

lemma toPoints_bijective : Function.Bijective (toPoints N x reg) := by
  constructor
  · intro a b h
    have h' : a.1 • x = b.1 • x := congrArg Subtype.val h
    exact Subtype.ext ((reg x (b.1 • x)).unique h' rfl)
  · intro y
    obtain ⟨n, hn, -⟩ := reg x y.1
    refine ⟨⟨n, fun e => y.2 ?_⟩, Subtype.ext hn⟩
    rw [← hn, e, one_smul]; rfl

/-- Step 1. `G_x` acts `(k-1)`-transitively on `N \ {1}` by conjugation. -/
lemma step1 {k : ℕ} [IsPretransitive G X] (tr : IsMultiplyPretransitive G X (k + 1)) :
    IsMultiplyPretransitive (stabilizer G x) {n : N // n ≠ 1} k :=
  (IsPretransitive.of_embedding_congr Function.surjective_id (toPoints_bijective N x reg)).mpr
    (SubMulAction.ofStabilizer.isMultiplyPretransitive.mp tr)

omit nN in
lemma card_eq (x : X) : Nat.card N = Nat.card X :=
  Nat.card_congr (Equiv.ofBijective (fun n : N => n • x)
    ⟨fun _ b h => (reg x (b • x)).unique h rfl, fun y => (reg x y).exists⟩)

omit reg in
/-- Step 2. If any two elements of `N \ {1}` are conjugate under `G_x`, then `N` is an elementary
abelian `p`-group. -/
lemma step2 [Finite N] [Nontrivial N]
    (conj : ∀ a b : {n : N // n ≠ 1}, ∃ h : stabilizer G x, h • a = b) :
    ∃ p : ℕ, p.Prime ∧ (∀ a b : N, a * b = b * a) ∧ ∀ a : N, a ^ p = 1 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := N)).ne'
  have := Fact.mk hp
  -- Cauchy: an element of order `p`, and so all have order `p`
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
  have a1 : a ≠ 1 := by rintro rfl; rw [orderOf_one] at ha; exact hp.one_lt.ne ha
  have pow (b : N) : b ^ p = 1 := by
    by_cases b1 : b = 1
    · rw [b1, one_pow]
    obtain ⟨h, e⟩ := conj ⟨a, a1⟩ ⟨b, b1⟩
    have e' : (h * a * (h : G)⁻¹ : G) = b := by rw [← conjugation_val N x h ⟨a, a1⟩, e]
    apply Subtype.ext
    have ap : (a : G) ^ p = 1 := by
      have := pow_orderOf_eq_one a
      rw [ha] at this
      exact_mod_cast congrArg Subtype.val this
    rw [Subgroup.coe_pow, ← e', conj_pow, ap]
    simp
  -- `N` is a `p`-group, and its centre is not trivial
  have pg : IsPGroup p N := fun b => ⟨1, by rw [pow_one]; exact pow b⟩
  have := pg.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center N)
  have z1 : z.1 ≠ 1 := fun e => hz (Subtype.ext e)
  -- the centre is preserved by conjugation, so it is all of `N`
  refine ⟨p, hp, fun b c => ?_, pow⟩
  by_cases b1 : b = 1
  · rw [b1, one_mul, mul_one]
  obtain ⟨h, e⟩ := conj ⟨z, z1⟩ ⟨b, b1⟩
  have e' : (h * z.1 * (h : G)⁻¹ : G) = b := by rw [← conjugation_val N x h ⟨z, z1⟩, e]
  let c' : N := ⟨(h : G)⁻¹ * c * h, by simpa using nN.conj_mem _ c.2 (h : G)⁻¹⟩
  have hc : (c' : G) * z.1 = z.1 * c' :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 c')
  apply Subtype.ext
  change (b : G) * c = c * b
  have ec : (c : G) = h * c' * (h : G)⁻¹ := by simp [c', mul_assoc]
  calc (b : G) * c = h * (z.1 * c') * (h : G)⁻¹ := by rw [← e', ec]; group
    _ = h * (c' * z.1) * (h : G)⁻¹ := by rw [hc]
    _ = c * b := by rw [← e', ec]; group

omit reg in
/-- Step 3. If `G_x` is `2`-transitive on `N \ {1}` and some `n⁻¹ ≠ n`, then `N = {1, n, n⁻¹}`. -/
lemma step3 (two : IsMultiplyPretransitive (stabilizer G x) {n : N // n ≠ 1} 2)
    (n : N) (n1 : n ≠ 1) (hn : n⁻¹ ≠ n) (m : N) : m = 1 ∨ m = n ∨ m = n⁻¹ := by
  by_contra hm
  push Not at hm
  obtain ⟨m1, mn, mi⟩ := hm
  rw [is_two_pretransitive_iff] at two
  obtain ⟨h, h1, h2⟩ := two (a := ⟨n, n1⟩) (b := ⟨n⁻¹, inv_ne_one.mpr n1⟩) (c := ⟨n, n1⟩)
    (d := ⟨m, m1⟩) (fun e => hn (congrArg Subtype.val e).symm)
    (fun e => mn (congrArg Subtype.val e).symm)
  have e1 : (h * n * (h : G)⁻¹ : G) = n := by rw [← conjugation_val N x h ⟨n, n1⟩, h1]
  have e2 : (h * (n⁻¹ : N) * (h : G)⁻¹ : G) = m := by
    rw [← conjugation_val N x h ⟨n⁻¹, inv_ne_one.mpr n1⟩, h2]
  apply mi
  apply Subtype.ext
  rw [← e2, Subgroup.coe_inv, ← conj_inv, e1]

omit reg in
/-- Step 4. If `G_x` is `3`-transitive on `N \ {1}` and `N` has exponent `2`, then
`N = {1, n, m, n m}` for all different `n, m ≠ 1`. -/
lemma step4 (thr : IsMultiplyPretransitive (stabilizer G x) {n : N // n ≠ 1} 3)
    (sq : ∀ a : N, a ^ 2 = 1) (n m : N) (n1 : n ≠ 1) (m1 : m ≠ 1) (nm : n ≠ m) (l : N) :
    l = 1 ∨ l = n ∨ l = m ∨ l = n * m := by
  by_contra hl
  push Not at hl
  obtain ⟨l1, ln, lm, lp⟩ := hl
  -- `n m` is different from `1`, `n` and `m`
  have p1 : n * m ≠ 1 := fun e => nm (by
    have h2 := sq m
    rw [pow_two] at h2
    exact mul_right_cancel (e.trans h2.symm))
  have pn : n ≠ n * m := fun e => m1 (left_eq_mul.mp e)
  have pm : m ≠ n * m := fun e => n1 (right_eq_mul.mp e)
  obtain ⟨h, h1, h2, h3⟩ := three thr (a := ⟨n, n1⟩) (b := ⟨m, m1⟩) (c := ⟨n * m, p1⟩)
    (a' := ⟨n, n1⟩) (b' := ⟨m, m1⟩) (c' := ⟨l, l1⟩)
    (fun e => nm (congrArg Subtype.val e)) (fun e => pn (congrArg Subtype.val e))
    (fun e => pm (congrArg Subtype.val e)) (fun e => nm (congrArg Subtype.val e))
    (fun e => ln (congrArg Subtype.val e).symm) (fun e => lm (congrArg Subtype.val e).symm)
  have e1 : (h * n * (h : G)⁻¹ : G) = n := by rw [← conjugation_val N x h ⟨n, n1⟩, h1]
  have e2 : (h * m * (h : G)⁻¹ : G) = m := by rw [← conjugation_val N x h ⟨m, m1⟩, h2]
  have e3 : (h * (n * m : N) * (h : G)⁻¹ : G) = l := by
    rw [← conjugation_val N x h ⟨n * m, p1⟩, h3]
  apply lp
  apply Subtype.ext
  rw [← e3, Subgroup.coe_mul, ← conj_mul, e1, e2]

/-- `grp.permutation-groups.multiply.proof`. Parts (a), (b) and (c). -/
theorem main [Finite X] {k : ℕ} (hk : 2 ≤ k) (card : k ≤ Nat.card X)
    (tr : IsMultiplyPretransitive G X k) :
    ∃ p : ℕ, p.Prime ∧
      ((∀ a b : N, a * b = b * a) ∧ (∀ a : N, a ^ p = 1) ∧ ∃ m, 1 ≤ m ∧ Nat.card X = p ^ m) ∧
      (3 ≤ k → p = 2 ∨ Nat.card X = 3) ∧
      (4 ≤ k → k = 4 ∧ Nat.card X = 4 ∧ Function.Surjective (toPermHom G X)) := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have cN := card_eq N reg x
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have less {j : ℕ} (h : j ≤ k) : IsMultiplyPretransitive G X j :=
    isMultiplyPretransitive_of_le h card
  have : IsPretransitive G X := is_one_pretransitive_iff.mp (less (by omega))
  have t1 := is_one_pretransitive_iff.mp (step1 N x reg (k := 1) (less hk))
  obtain ⟨p, hp, comm, pow⟩ := step2 N x t1.exists_smul_eq
  have := Fact.mk hp
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p)).mp
    (fun b : N => ⟨1, by rw [pow_one]; exact pow b⟩)
  have m1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [pow_zero] at hm; omega
    · exact h
  have b : 3 ≤ k → p = 2 ∨ Nat.card X = 3 := by
    intro h3
    refine or_iff_not_imp_left.mpr fun p2 => ?_
    obtain ⟨n, n1⟩ := exists_ne (1 : N)
    have hn : n⁻¹ ≠ n := fun e => by
      have h2 : n ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← e]; exact inv_mul_cancel n
      have h' := (Nat.coprime_primes hp Nat.prime_two).mpr p2
      exact n1 (by simpa [h'] using pow_gcd_eq_one.mpr ⟨pow n, h2⟩)
    have all := step3 N x (step1 N x reg (k := 2) (less h3)) n n1 hn
    refine le_antisymm ?_ (h3.trans card)
    classical
    rw [← cN, ← Set.ncard_univ]
    refine (Set.ncard_le_ncard (t := ↑({1, n, n⁻¹} : Finset N)) (fun l _ => ?_)
      (Finset.finite_toSet _)).trans ?_
    · simpa using all l
    · rw [Set.ncard_coe_finset]; exact Finset.card_le_three
  refine ⟨p, hp, ⟨comm, pow, m, m1, cN ▸ hm⟩, b, fun h4 => ?_⟩
  have p2 : p = 2 := (b (by omega)).resolve_right (by omega)
  subst p2
  obtain ⟨n, n1⟩ := exists_ne (1 : N)
  obtain ⟨l, hl⟩ : ∃ l : N, l ∉ ({1, n} : Set N) := by
    by_contra hall
    push Not at hall
    have : Nat.card N ≤ 2 := by
      rw [← Set.ncard_univ]
      exact (Set.ncard_le_ncard (fun a _ => hall a) (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
  have all := step4 N x (step1 N x reg (k := 3) (less h4)) pow n l n1 hl.1 (Ne.symm hl.2)
  have four : Nat.card X = 4 := by
    refine le_antisymm ?_ (h4.trans card)
    classical
    rw [← cN, ← Set.ncard_univ]
    refine (Set.ncard_le_ncard (t := ↑({1, n, l, n * l} : Finset N)) (fun l _ => ?_)
      (Finset.finite_toSet _)).trans ?_
    · simpa using all l
    · rw [Set.ncard_coe_finset]; exact Finset.card_le_four
  have k4 : k = 4 := by omega
  subst k4
  refine ⟨rfl, four, fun σ => ?_⟩
  -- a list of all four points can be carried to its image under `σ`
  let e : Fin 4 ≃ X := (finCongr four.symm).trans (Finite.equivFin X).symm
  obtain ⟨g, hg⟩ := lists_iff.mp tr e (fun i => σ (e i)) e.injective (σ.injective.comp e.injective)
  refine ⟨g, Equiv.ext fun y => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective y
  exact hg i
end Arche.Lessons.PermutationGroups.Multiply
