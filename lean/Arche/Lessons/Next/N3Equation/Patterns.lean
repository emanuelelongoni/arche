import Arche.Lessons.Next.N3Equation.SharedE
import Arche.Lessons.InverseGalois.Resolvent
import Arche.Lessons.Galois.Cubic
/-!
x.fld.equation.patterns.solution: which degrees the irreducible factors modulo a prime can have, for
`x³ - 7x + 7`, for `x⁴ + 8x + 12` and for `x⁴ + x + 1`.
-/
namespace Arche.Lessons.Next.N3Equation.Patterns
noncomputable section
open Polynomial Module Equiv Equiv.Perm SharedE UniqueFactorizationMonoid
open Arche.Lessons.InverseGalois.Shared Arche.Lessons.InverseGalois.Discriminant

/-! ### Part (a) -/

/-- The cubic over the integers. -/
def f : ℤ[X] := X^3 - 7 * X + 7

lemma f_monic : f.Monic := by unfold f; monicity!
lemma f_overQ : overQ f = X^3 - 7 * X + 7 := by simp [overQ, f]
lemma f_modulo (p : ℕ) : modulo f p = X^3 - 7 * X + 7 := by simp [modulo, f]
lemma f_degree (p : ℕ) [Fact p.Prime] : (modulo f p).natDegree = 3 := by
  rw [f_modulo]; compute_degree!

/-- Only `±1` and `±7` can be rational roots, and they are not. -/
lemma f_irreducible : Irreducible (overQ f) := by
  have deg : (overQ f).natDegree = 3 := by rw [f_overQ]; compute_degree!
  refine irreducible_of_no_root (by omega) deg.le fun x hx => ?_
  obtain ⟨m, rfl, dvd⟩ := exists_integer_of_is_root_of_monic f_monic (r := x) (by
    rw [aeval_def, ← eval_map]; exact hx)
  have e : m^3 - 7 * m + 7 = 0 := by
    rw [f_overQ] at hx
    have : (m:ℚ)^3 - 7 * m + 7 = 0 := by simpa using hx
    exact_mod_cast this
  have c0 : f.coeff 0 = 7 := by simp [f]
  rw [c0, ← Int.natAbs_dvd_natAbs] at dvd
  rcases (Nat.dvd_prime (by norm_num)).mp dvd with h | h
  · rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> norm_num at e
  · rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> norm_num at e

/-- Modulo a prime different from 7 the discriminant `49` is not 0, so there is no multiple root. -/
lemma f_separable (p : ℕ) [Fact p.Prime] (ne : p ≠ 7) : (modulo f p).Separable := by
  have u : (49 : ZMod p) ≠ 0 := by
    intro h
    have : ((49 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have dvd := (ZMod.natCast_eq_zero_iff 49 p).mp this
    exact ne ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 7^2 by norm_num; exact dvd)))
  have d : derivative (modulo f p) = 3 * X^2 - 7 := by
    rw [f_modulo]
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_ofNat,
      derivative_X, Nat.cast_ofNat, map_ofNat]
    ring
  have inv : (C (49⁻¹ : ZMod p)) * 49 = 1 := by
    rw [show (49 : (ZMod p)[X]) = C 49 from (map_ofNat C 49).symm, ← C_mul, inv_mul_cancel₀ u, C_1]
  rw [separable_def']
  refine ⟨C 49⁻¹ * (-126 * X - 189), C 49⁻¹ * (42 * X^2 + 63 * X - 196), ?_⟩
  rw [d, f_modulo]
  linear_combination inv

section Cubic
variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (overQ f)] {α : Fin 3 → L}

/-- The discriminant is 49, so the group is `A₃`. -/
lemma f_group (h : Roots (overQ f) α) :
    delta α ^ 2 = 49 ∧ group h = alternatingGroup (Fin 3) := by
  have root : ∀ i, α i ^ 3 + (-7) * α i + 7 = 0 := fun i => by
    have := (mem_rootSet.mp (h.mem i)).2
    rw [f_overQ] at this
    simp [map_ofNat] at this
    linear_combination this
  have disc : delta α ^ 2 = 49 := by
    have := Arche.Lessons.Galois.Cubic.formula (α 0) (α 1) (α 2) (-7) 7
      (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide)) (root 0) (root 1) (root 2)
    have e3 : delta α = (α 0 - α 1) * (α 0 - α 2) * (α 1 - α 2) := by
      simp [delta, Fin.prod_univ_three, show Finset.Ioi (0:Fin 3) = {1,2} by decide,
        show Finset.Ioi (1:Fin 3) = {2} by decide, show Finset.Ioi (2:Fin 3) = ∅ by decide]
    rw [e3]
    unfold Arche.Lessons.Galois.Cubic.disc at this
    rw [this]; norm_num
  have le : group h ≤ alternatingGroup (Fin 3) :=
    (square_iff f_irreducible.separable h two_ne_zero (D := 49) (by rw [disc, map_ofNat])).mp
      ⟨7, by norm_num⟩
  have := pretransitive h f_monic f_irreducible
  refine ⟨disc, Subgroup.eq_of_le_of_card_ge le ?_⟩
  rw [nat_card_alternatingGroup]
  exact Nat.le_of_dvd Nat.card_pos (by simpa [Nat.factorial] using dvd_card (G := group h))
end Cubic

/-- The identity has the cycles `1, 1, 1`, the two others have one cycle of length 3. -/
lemma three : ∀ π : Perm (Fin 3), sign π = 1 →
    π.partition.parts = {1,1,1} ∨ π.partition.parts = {3} := by decide +kernel

/-- The factors of a polynomial without multiple roots, as different monic polynomials. -/
lemma normalized {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} (mon : g.Monic) :
    (∀ q ∈ normalizedFactors g, q.Monic ∧ Irreducible q) ∧ (normalizedFactors g).prod = g := by
  have m : ∀ q ∈ normalizedFactors g, q.Monic := fun q hq =>
    normalize_normalized_factor q hq ▸
      monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  refine ⟨fun q hq => ⟨m q hq, irreducible_of_normalized_factor q hq⟩, ?_⟩
  exact eq_of_monic_of_associated (by
    simpa using monic_multiset_prod_of_monic _ id m) mon (prod_normalizedFactors mon.ne_zero)

/-- Part (a): modulo a prime different from 7 there is no root or there are three. -/
lemma partA (p : ℕ) [Fact p.Prime] (ne : p ≠ 7) :
    Nat.card {x : ZMod p // x^3 - 7 * x + 7 = 0} = 0 ∨
    Nat.card {x : ZMod p // x^3 - 7 * x + 7 = 0} = 3 := by
  let g := modulo f p
  have mon : g.Monic := f_monic.map _
  have sep : g.Separable := f_separable p ne
  obtain ⟨hs, hp⟩ := normalized mon
  set s := normalizedFactors g
  have ev : ∀ x : ZMod p, x^3 - 7 * x + 7 = 0 ↔ eval x g = 0 := fun x => by
    simp only [g, f_modulo]; simp
  -- The degrees are the lengths of the cycles of an element of the group.
  obtain ⟨α, h⟩ := numbering (L := (overQ f).SplittingField) (overQ f) f_irreducible.separable
    (n := 3) (by rw [f_overQ]; compute_degree!)
  obtain ⟨π, hπ, parts, -⟩ := element f_monic h f_irreducible.separable p s hs
    (nodup_of_separable (fun q hq => (hs q hq).2) (hp ▸ sep)) hp
  rw [(f_group h).2, mem_alternatingGroup] at hπ
  rcases three π hπ with e | e
  · -- Three factors of degree 1.
    right
    have spl : g.Splits := by
      rw [← hp]
      refine Splits.multisetProd fun q hq => Splits.of_natDegree_eq_one ?_
      have : q.natDegree ∈ s.map natDegree := Multiset.mem_map_of_mem _ hq
      rw [← parts, e] at this
      simpa using this
    have card : g.roots.toFinset.card = 3 := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), ← spl.natDegree_eq_card_roots]
      exact f_degree p
    refine Eq.trans ?_ card
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [Multiset.mem_toFinset, mem_roots mon.ne_zero, IsRoot.def, ev])
  · -- One factor of degree 3.
    left
    have one : s.card = 1 := by
      have := congrArg Multiset.card (parts.symm.trans e)
      simpa using this
    obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp one
    have irr : Irreducible g := by
      have := (hs q (by rw [hq]; simp)).2
      rwa [show q = g by rw [← hp, hq, Multiset.prod_singleton]] at this
    have := isEmpty_subtype _ |>.mpr fun x hx => by
      exact irr.not_isRoot_of_natDegree_ne_one (by rw [f_degree p]; norm_num) ((ev x).mp hx)
    exact Nat.card_of_isEmpty

/-! ### Part (b) -/

/-- The quartic over the integers. -/
def q : ℤ[X] := X^4 + 8 * X + 12

lemma q_monic : q.Monic := by unfold q; monicity!
lemma q_overQ : overQ q = X^4 + 8 * X + 12 := by simp [overQ, q]
lemma q_modulo (p : ℕ) : modulo q p = X^4 + 8 * X + 12 := by simp [modulo, q]
lemma q_degree : q.natDegree = 4 := by unfold q; compute_degree!

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma factors5 : (X^4 + 8 * X + 12 : (ZMod 5)[X]) = (X + 1) * (X^3 + 4 * X^2 + X + 2) := by
  have five : (5 : (ZMod 5)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 5)[X] 5
  linear_combination -(X^3 + X^2 - X - 2) * five

lemma cubic5_degree : (X^3 + 4 * X^2 + X + 2 : (ZMod 5)[X]).natDegree = 3 := by compute_degree!

lemma cubic5_irreducible : Irreducible (X^3 + 4 * X^2 + X + 2 : (ZMod 5)[X]) :=
  irreducible_of_no_root (by rw [cubic5_degree]; norm_num) cubic5_degree.le fun x => by
    simpa using (by decide : ∀ x : ZMod 5, x^3 + 4 * x^2 + x + 2 ≠ 0) x

/-- The quartic is irreducible over `ℚ`: its values are positive, and a factor of degree 2 would
show modulo 5. -/
lemma q_irreducible : Irreducible (overQ q) := by
  refine (q_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ?_
  rw [q_monic.irreducible_iff_lt_natDegree_lt (fun h => by
    have := q_degree; rw [h, natDegree_one] at this; omega), q_degree]
  intro g mg dg dvd
  have dg' : g.natDegree = 1 ∨ g.natDegree = 2 := by
    rw [Finset.mem_Ioc] at dg; omega
  rcases dg' with d | d
  · have root : eval (-g.coeff 0) g = 0 := by
      conv_lhs => rw [mg.eq_X_add_C d]
      simp
    have val := eval_eq_zero_of_dvd_of_eval_eq_zero dvd root
    generalize -g.coeff 0 = x at val
    have : x^4 + 8 * x + 12 = 0 := by simpa [q] using val
    nlinarith [sq_nonneg (x^2 - 2), sq_nonneg (2 * x + 2)]
  · set r := g.map (Int.castRingHom (ZMod 5))
    have dr : r.natDegree = 2 := (mg.natDegree_map _).trans d
    have dvd5 : r ∣ (X + 1) * (X^3 + 4 * X^2 + X + 2) := by
      rw [← factors5, ← q_modulo]; exact Polynomial.map_dvd _ dvd
    have cop : IsCoprime r (X^3 + 4 * X^2 + X + 2) := by
      refine (cubic5_irreducible.coprime_iff_not_dvd.mpr fun h => ?_).symm
      have := natDegree_le_of_dvd h (mg.map _).ne_zero
      rw [cubic5_degree, dr] at this; omega
    have := natDegree_le_of_dvd (cop.dvd_of_dvd_mul_right dvd5) (monic_X_add_C (1 : ZMod 5)).ne_zero
    rw [dr] at this
    have := this.trans (natDegree_X_add_C (1 : ZMod 5)).le
    omega

section Quartic
variable {L : Type*} [Field L] [Algebra ℚ L] {α : Fin 4 → L}

/-- The discriminant is `331776 = 576²`. -/
lemma q_discriminant [IsSplittingField ℚ L (overQ q)] (h : Roots (overQ q) α) :
    delta α ^ 2 = 331776 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have fac := factorisation h (q_monic.map _) q_irreducible.separable
  have val : ∀ x : L, x^4 + 8 * x + 12 = ∏ i, (x - α i) := fun x => by
    have := congrArg (eval x) fac
    rw [q_overQ] at this
    simpa [eval_prod] using this
  have p0 : ∏ i, α i = 12 := by
    have := val 0
    simp only [Fin.prod_univ_four] at this ⊢
    linear_combination -this
  have p2 : ∏ i, (α i + 2) = 12 := by
    have := val (-2)
    simp only [Fin.prod_univ_four] at this ⊢
    linear_combination -this
  have der : ∀ i, α i * aeval (α i) (derivative (overQ q)) = -24 * (α i + 2) := fun i => by
    have root : α i ^ 4 + 8 * α i + 12 = 0 := by
      simpa [q_overQ, map_ofNat] using (mem_rootSet.mp (h.mem i)).2
    have d : aeval (α i) (derivative (overQ q)) = 4 * α i ^ 3 + 8 := by
      rw [q_overQ]; simp [map_ofNat]; norm_num
    rw [d]
    linear_combination 4 * root
  have key : 12 * delta α ^ 2 = (-24)^4 * 12 := by
    rw [delta_four fac]
    nth_rw 1 [← p0]
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => der i,
      Finset.prod_mul_distrib, p2]
    simp
  linear_combination key / 12

/-- Modulo 5 there is a factor of degree 1 and one of degree 3. -/
lemma q_element [IsSplittingField ℚ L (overQ q)] (h : Roots (overQ q) α) :
    ∃ π ∈ group h, π.cycleType = {3} := by
  have e1 : (X + 1 : (ZMod 5)[X]) = X + C 1 := rfl
  obtain ⟨π, hp, -, ct⟩ := element q_monic h q_irreducible.separable 5
    {X + C 1, X^3 + 4 * X^2 + X + 2}
    (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        forall_eq_or_imp, forall_eq]
      exact ⟨⟨monic_X_add_C _, irreducible_of_degree_eq_one (degree_X_add_C _)⟩,
        by monicity!, cubic5_irreducible⟩)
    (by
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, and_true]
      intro e
      have := congrArg natDegree e
      rw [cubic5_degree, natDegree_X_add_C] at this; omega)
    (by rw [q_modulo, factors5, e1]; simp)
  refine ⟨π, hp, ?_⟩
  rw [ct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, natDegree_X_add_C,
    cubic5_degree]
  decide

/-- An element of order 3 and transitivity make the order divisible by 12. -/
lemma twelve_dvd {G : Subgroup (Perm (Fin 4))} (four : 4 ∣ Nat.card G) {π : Perm (Fin 4)}
    (hp : π ∈ G) (ct : π.cycleType = {3}) : 12 ∣ Nat.card G := by
  have o : orderOf π = 3 := by rw [← lcm_cycleType, ct]; rfl
  have : 3 ∣ Nat.card G := o ▸ Subgroup.orderOf_dvd_natCard G hp
  omega

lemma q_group [IsSplittingField ℚ L (overQ q)] (h : Roots (overQ q) α) :
    group h = alternatingGroup (Fin 4) := by
  have le : group h ≤ alternatingGroup (Fin 4) :=
    (square_iff q_irreducible.separable h two_ne_zero (D := 331776)
      (by rw [q_discriminant h, map_ofNat])).mp ⟨576, by norm_num⟩
  have := pretransitive h q_monic q_irreducible
  obtain ⟨π, hp, ct⟩ := q_element h
  refine Subgroup.eq_of_le_of_card_ge le ?_
  rw [nat_card_alternatingGroup]
  exact Nat.le_of_dvd Nat.card_pos (by
    simpa [Nat.factorial] using twelve_dvd (dvd_card (G := group h)) hp ct)
end Quartic

/-- The elements of `A₄`: the identity, three products of two disjoint exchanges and eight cycles of
length 3. -/
lemma alternating_four : (∀ π : Perm (Fin 4), sign π = 1 → π.partition.parts = {1,1,1,1} ∨
      π.partition.parts = {2,2} ∨ π.partition.parts = {1,3}) ∧
    (Finset.univ.filter fun π : Perm (Fin 4) =>
      sign π = 1 ∧ π.partition.parts = {1,1,1,1}).card = 1 ∧
    (Finset.univ.filter fun π : Perm (Fin 4) => sign π = 1 ∧ π.partition.parts = {2,2}).card = 3 ∧
    (Finset.univ.filter fun π : Perm (Fin 4) => sign π = 1 ∧ π.partition.parts = {1,3}).card = 8 := by
  decide +kernel

/-- Part (b): the degrees modulo a prime without multiple roots. -/
lemma partB (p : ℕ) [Fact p.Prime] (sep : (modulo q p).Separable) (s : Multiset (ZMod p)[X])
    (hs : ∀ g ∈ s, g.Monic ∧ Irreducible g) (hp : s.prod = modulo q p) :
    s.map natDegree = {1,1,1,1} ∨ s.map natDegree = {2,2} ∨ s.map natDegree = {1,3} := by
  obtain ⟨α, h⟩ := numbering (L := (overQ q).SplittingField) (overQ q) q_irreducible.separable
    (n := 4) (by rw [q_overQ]; compute_degree!)
  obtain ⟨π, hπ, parts, -⟩ := element q_monic h q_irreducible.separable p s hs
    (nodup_of_separable (fun g hg => (hs g hg).2) (hp ▸ sep)) hp
  rw [q_group h, mem_alternatingGroup] at hπ
  rw [← parts]
  exact alternating_four.1 π hπ

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩

/-- The patterns `2, 2` and `1, 1, 1, 1` occur modulo 17 and modulo 71. -/
lemma other_patterns :
    ((X^4 + 8 * X + 12 : (ZMod 17)[X]) = (X^2 + 4 * X + 7) * (X^2 + 13 * X + 9) ∧
      Irreducible (X^2 + 4 * X + 7 : (ZMod 17)[X]) ∧
      Irreducible (X^2 + 13 * X + 9 : (ZMod 17)[X]) ∧
      (X^4 + 8 * X + 12 : (ZMod 17)[X]).Separable) ∧
    (X^4 + 8 * X + 12 : (ZMod 71)[X]) = (X + 23) * (X + 38) * (X + 40) * (X + 41) ∧
      (X^4 + 8 * X + 12 : (ZMod 71)[X]).Separable := by
  -- With the discriminant 331776 = 2¹² 3⁴ as a combination of the polynomial and its derivative.
  have sep : ∀ (p : ℕ) [Fact p.Prime], (331776 : ZMod p) ≠ 0 →
      (X^4 + 8 * X + 12 : (ZMod p)[X]).Separable := by
    intro p _ u
    have inv : (C (331776⁻¹ : ZMod p)) * 331776 = 1 := by
      rw [show (331776 : (ZMod p)[X]) = C 331776 from (map_ofNat C 331776).symm, ← C_mul,
        inv_mul_cancel₀ u, C_1]
    have d : derivative (X^4 + 8 * X + 12 : (ZMod p)[X]) = 4 * X^3 + 8 := by
      simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_ofNat,
        derivative_X, Nat.cast_ofNat, map_ofNat]
      ring
    rw [separable_def']
    refine ⟨C 331776⁻¹ * (9216 * X^2 - 18432 * X + 36864), C 331776⁻¹ * (-2304 * X^3 + 4608 * X^2 - 9216 * X - 13824), ?_⟩
    rw [d]
    linear_combination inv
  have h17 : (17 : (ZMod 17)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 17)[X] 17
  have h71 : (71 : (ZMod 71)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 71)[X] 71
  have d1 : (X^2 + 4 * X + 7 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
  have d2 : (X^2 + 13 * X + 9 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
  refine ⟨⟨by linear_combination -(X^3 + 4 * X^2 + 7 * X + 3) * h17,
    irreducible_of_no_root d1.ge (by omega) fun x => by
      simpa using (by decide : ∀ x : ZMod 17, x^2 + 4 * x + 7 ≠ 0) x,
    irreducible_of_no_root d2.ge (by omega) fun x => by
      simpa using (by decide : ∀ x : ZMod 17, x^2 + 13 * x + 9 ≠ 0) x, sep 17 (by decide)⟩,
    by linear_combination -(2 * X^3 + 105 * X^2 + 2406 * X + 20188) * h71, sep 71 (by decide)⟩

/-! ### Part (c) -/

/-- The second quartic over the integers. -/
def r : ℤ[X] := X^4 + X + 1

lemma r_monic : r.Monic := by unfold r; monicity!
lemma r_overQ : overQ r = X^4 + X + 1 := by simp [overQ, r]
lemma r_modulo (p : ℕ) : modulo r p = X^4 + X + 1 := by simp [modulo, r]
lemma r_degree2 : (X^4 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!

/-- The only polynomial of degree 2 without roots modulo 2 is `x² + x + 1`. -/
lemma only_quadratic {g : (ZMod 2)[X]} (mon : g.Monic) (d : g.natDegree = 2)
    (none : ∀ x, eval x g ≠ 0) : g = X^2 + X + 1 := by
  have e : g = X^2 + (C (g.coeff 1) * X + C (g.coeff 0)) := by
    conv_lhs => rw [mon.as_sum, d]
    simp [Finset.sum_range_succ]; ring
  have n0 := none 0
  have n1 := none 1
  rw [e] at n0 n1
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at n0 n1
  have : ∀ b c : ZMod 2, 0^2 + (b * 0 + c) ≠ 0 → 1^2 + (b * 1 + c) ≠ 0 → b = 1 ∧ c = 1 := by decide
  obtain ⟨h1, h0⟩ := this _ _ n0 n1
  rw [e, h1, h0]; simp; ring

/-- Modulo 2 there is no root, and the polynomial is not `(x² + x + 1)² = x⁴ + x² + 1`. -/
lemma r_irreducible2 : Irreducible (X^4 + X + 1 : (ZMod 2)[X]) := by
  have mon : (X^4 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have root : ∀ x : ZMod 2, eval x (X^4 + X + 1 : (ZMod 2)[X]) ≠ 0 := fun x => by
    simpa using (by decide : ∀ x : ZMod 2, x^4 + x + 1 ≠ 0) x
  rw [mon.irreducible_iff_lt_natDegree_lt (fun h => by
    have := r_degree2; rw [h, natDegree_one] at this; omega), r_degree2]
  rintro g mg dg ⟨k, hk⟩
  have dg' : g.natDegree = 1 ∨ g.natDegree = 2 := by
    rw [Finset.mem_Ioc] at dg; omega
  have ng : ∀ x, eval x g ≠ 0 := fun x h => root x (by rw [hk, eval_mul, h, zero_mul])
  have nk : ∀ x, eval x k ≠ 0 := fun x h => root x (by rw [hk, eval_mul, h, mul_zero])
  rcases dg' with d | d
  · refine ng (-g.coeff 0) ?_
    conv_lhs => rw [mg.eq_X_add_C d]
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add, eval_add, eval_X, eval_C]
    exact neg_add_cancel _
  · have mk : k.Monic := mg.of_mul_monic_left (hk ▸ mon)
    have dk : k.natDegree = 2 := by
      have := congrArg natDegree hk
      rw [r_degree2, mg.natDegree_mul mk, d] at this; omega
    rw [only_quadratic mg d ng, only_quadratic mk dk nk] at hk
    have two : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
    have e : (X : (ZMod 2)[X]) = X^2 := by linear_combination hk + (X^3 + X^2 + X) * two
    have := congrArg natDegree e
    rw [natDegree_X, natDegree_X_pow] at this; omega

lemma factors3 : (X^4 + X + 1 : (ZMod 3)[X]) = (X + 2) * (X^3 + X^2 + X + 2) := by
  have three : (3 : (ZMod 3)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  linear_combination -(X^3 + X^2 + X + 1) * three

lemma cubic3_degree : (X^3 + X^2 + X + 2 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!

lemma cubic3_irreducible : Irreducible (X^3 + X^2 + X + 2 : (ZMod 3)[X]) :=
  irreducible_of_no_root (by rw [cubic3_degree]; norm_num) cubic3_degree.le fun x => by
    simpa using (by decide : ∀ x : ZMod 3, x^3 + x^2 + x + 2 ≠ 0) x

lemma r_irreducible : Irreducible (overQ r) :=
  irreducibleQ r_monic 2 (by rw [r_modulo]; exact r_irreducible2)

section Full
variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (overQ r)] {α : Fin 4 → L}

lemma r_four (h : Roots (overQ r) α) : ∃ π ∈ group h, π.cycleType = {4} := by
  obtain ⟨π, hp, -, ct⟩ := element r_monic h r_irreducible.separable 2 {X^4 + X + 1}
    (by simp only [Multiset.mem_singleton, forall_eq]; exact ⟨by monicity!, r_irreducible2⟩)
    (Multiset.nodup_singleton _) (by rw [Multiset.prod_singleton, r_modulo])
  refine ⟨π, hp, ?_⟩
  rw [ct, Multiset.map_singleton, r_degree2]
  decide

lemma r_three (h : Roots (overQ r) α) : ∃ π ∈ group h, π.cycleType = {3} := by
  have e2 : (X + 2 : (ZMod 3)[X]) = X + C 2 := rfl
  obtain ⟨π, hp, -, ct⟩ := element r_monic h r_irreducible.separable 3
    {X + C 2, X^3 + X^2 + X + 2}
    (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        forall_eq_or_imp, forall_eq]
      exact ⟨⟨monic_X_add_C _, irreducible_of_degree_eq_one (degree_X_add_C _)⟩,
        by monicity!, cubic3_irreducible⟩)
    (by
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, and_true]
      intro e
      have := congrArg natDegree e
      rw [cubic3_degree, natDegree_X_add_C] at this; omega)
    (by rw [r_modulo, factors3, e2]; simp)
  refine ⟨π, hp, ?_⟩
  rw [ct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, natDegree_X_add_C,
    cubic3_degree]
  decide

/-- Part (c). The order is divisible by 12. With 12 elements the group would be `A₄`, but a cycle of
length 4 is odd. -/
lemma r_group (h : Roots (overQ r) α) : group h = ⊤ := by
  obtain ⟨c, hc, ct⟩ := r_four h
  obtain ⟨π, hp, pt⟩ := r_three h
  have o : orderOf c = 4 := by rw [← lcm_cycleType, ct]; rfl
  have four := Subgroup.orderOf_dvd_natCard _ hc
  rw [o] at four
  have dv := twelve_dvd four hp pt
  have dv' : Nat.card (group h) ∣ 24 :=
    Arche.Lessons.InverseGalois.Resolvent.card_four ▸ Subgroup.card_subgroup_dvd_card (group h)
  have ne : Nat.card (group h) ≠ 12 := fun e => by
    have alt := Arche.Lessons.InverseGalois.Resolvent.alternating_of_card _ e
    rw [alt, mem_alternatingGroup, sign_of_cycleType, ct] at hc
    exact absurd hc (by decide)
  have : Nat.card (group h) = 24 := by
    obtain ⟨k, hk⟩ := dv
    have := Nat.le_of_dvd (by norm_num) dv'
    have := Nat.card_pos (α := group h)
    omega
  exact Subgroup.eq_top_of_card_eq _
    (this.trans Arche.Lessons.InverseGalois.Resolvent.card_four.symm)
end Full

/-- **x.fld.equation.patterns**, with `x.fld.equation.patterns.solution`. -/
theorem main :
    -- (a) No root or three roots modulo `p`
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 7 →
      Nat.card {x : ZMod p // x^3 - 7 * x + 7 = 0} = 0 ∨
      Nat.card {x : ZMod p // x^3 - 7 * x + 7 = 0} = 3) ∧
    -- because the group is `A₃`
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X^3 - 7 * X + 7 : ℚ[X])]
      (α : Fin 3 → L) (h : Roots (X^3 - 7 * X + 7 : ℚ[X]) α),
      delta α ^ 2 = 49 ∧ group h = alternatingGroup (Fin 3)) ∧
    -- (b) The degrees of the irreducible factors modulo `p`, if there is no multiple root
    (∀ (p : ℕ) [Fact p.Prime], (X^4 + 8 * X + 12 : (ZMod p)[X]).Separable →
      ∀ s : Multiset (ZMod p)[X], (∀ g ∈ s, g.Monic ∧ Irreducible g) →
        s.prod = X^4 + 8 * X + 12 →
        s.map natDegree = {1,1,1,1} ∨ s.map natDegree = {2,2} ∨ s.map natDegree = {1,3}) ∧
    -- because the group is `A₄`, in which these three patterns, and no others, occur
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X^4 + 8 * X + 12 : ℚ[X])]
      (α : Fin 4 → L) (h : Roots (X^4 + 8 * X + 12 : ℚ[X]) α),
      group h = alternatingGroup (Fin 4) ∧
      (∀ π ∈ group h, π.partition.parts = {1,1,1,1} ∨ π.partition.parts = {2,2} ∨
        π.partition.parts = {1,3}) ∧
      Nat.card {π // π ∈ group h ∧ π.partition.parts = {1,1,1,1}} = 1 ∧
      Nat.card {π // π ∈ group h ∧ π.partition.parts = {2,2}} = 3 ∧
      Nat.card {π // π ∈ group h ∧ π.partition.parts = {1,3}} = 8) ∧
    (X^4 + 8 * X + 12 : (ZMod 5)[X]) = (X + 1) * (X^3 + 4 * X^2 + X + 2) ∧
    Irreducible (X^3 + 4 * X^2 + X + 2 : (ZMod 5)[X]) ∧
    -- the two other patterns occur modulo 17 and modulo 71, where there is no multiple root
    (((X^4 + 8 * X + 12 : (ZMod 17)[X]) = (X^2 + 4 * X + 7) * (X^2 + 13 * X + 9) ∧
      Irreducible (X^2 + 4 * X + 7 : (ZMod 17)[X]) ∧
      Irreducible (X^2 + 13 * X + 9 : (ZMod 17)[X]) ∧
      (X^4 + 8 * X + 12 : (ZMod 17)[X]).Separable) ∧
    (X^4 + 8 * X + 12 : (ZMod 71)[X]) = (X + 23) * (X + 38) * (X + 40) * (X + 41) ∧
      (X^4 + 8 * X + 12 : (ZMod 71)[X]).Separable) ∧
    -- (c) The group of `x⁴ + x + 1` is `S₄`
    Irreducible (X^4 + X + 1 : (ZMod 2)[X]) ∧
    (X^4 + X + 1 : (ZMod 3)[X]) = (X + 2) * (X^3 + X^2 + X + 2) ∧
    Irreducible (X^3 + X^2 + X + 2 : (ZMod 3)[X]) ∧
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X^4 + X + 1 : ℚ[X])],
      Nonempty ((L ≃ₐ[ℚ] L) ≃* Perm (Fin 4)) ∧
      ∀ (α : Fin 4 → L) (h : Roots (X^4 + X + 1 : ℚ[X]) α), group h = ⊤) := by
  refine ⟨fun p _ ne => partA p ne, ?_, fun p _ sep s hs hp => ?_, ?_, factors5,
    cubic5_irreducible, other_patterns, r_irreducible2, factors3, cubic3_irreducible, ?_⟩
  · rw [← f_overQ]
    intro L _ _ _ α h
    exact f_group h
  · rw [← q_modulo] at sep hp
    exact partB p sep s hs hp
  · rw [← q_overQ]
    intro L _ _ _ α h
    have count : ∀ P : Perm (Fin 4) → Prop, ∀ [DecidablePred P],
        Nat.card {π // π ∈ group h ∧ P π} =
          (Finset.univ.filter fun π : Perm (Fin 4) => sign π = 1 ∧ P π).card := by
      intro P _
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun π => by
        rw [q_group h, mem_alternatingGroup]; simp)
    refine ⟨q_group h, fun π hπ => ?_, ?_, ?_, ?_⟩
    · rw [q_group h, mem_alternatingGroup] at hπ
      exact alternating_four.1 π hπ
    · rw [count]; exact alternating_four.2.1
    · rw [count]; exact alternating_four.2.2.1
    · rw [count]; exact alternating_four.2.2.2
  · rw [← r_overQ]
    intro L _ _ _
    obtain ⟨α, h⟩ := numbering (L := L) (overQ r) r_irreducible.separable (n := 4)
      (by rw [r_overQ]; compute_degree!)
    exact ⟨⟨(groupEquiv h).trans
      ((MulEquiv.subgroupCongr (r_group h)).trans Subgroup.topEquiv)⟩, fun α h => r_group h⟩

end
end Arche.Lessons.Next.N3Equation.Patterns
