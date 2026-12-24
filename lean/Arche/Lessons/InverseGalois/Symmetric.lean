import Arche.Lessons.InverseGalois.FrobeniusCycles
import Arche.Lessons.Galois.Correspondence
import Arche.Lessons.Permutations.Cayley
namespace Arche.Lessons.InverseGalois.Symmetric
noncomputable section
open Polynomial IntermediateField Module Equiv
open FrobeniusCycles (overQ modulo)

/-- There are irreducible polynomials of every degree over the field with `q` elements: take the
minimal polynomial of an element that generates the field with `q^k` elements. -/
lemma exists_irreducible (q : ℕ) [Fact q.Prime] (k : ℕ) (hk : 1 ≤ k) :
    ∃ g : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = k := by
  let E := GaloisField q k
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod q) E
  have int : IsIntegral (ZMod q) x := IsIntegral.of_finite _ x
  refine ⟨minpoly (ZMod q) x, minpoly.monic int, minpoly.irreducible int, ?_⟩
  rw [← adjoin.finrank int, hx, finrank_top', GaloisField.finrank q (by omega)]

/-- An integer with given remainders modulo `2`, `3` and `p`. -/
lemma remainders (p : ℕ) [NeZero p] (cop : Nat.Coprime 6 p) (a : ZMod 2) (b : ZMod 3) (c : ZMod p) :
    ∃ z : ℤ, (z : ZMod 2) = a ∧ (z : ZMod 3) = b ∧ (z : ZMod p) = c := by
  obtain ⟨x, hx2, hx3⟩ := Nat.chineseRemainder (show Nat.Coprime 2 3 by decide) a.val b.val
  obtain ⟨y, hy6, hyp⟩ := Nat.chineseRemainder cop x c.val
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((hy6.of_dvd (by decide : 2 ∣ 6)).trans hx2), ZMod.natCast_zmod_val]
  · rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((hy6.of_dvd (by decide : 3 ∣ 6)).trans hx3), ZMod.natCast_zmod_val]
  · rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hyp, ZMod.natCast_zmod_val]

/-- The coefficients can be prescribed modulo three primes. -/
lemma prescribe (n p : ℕ) [Fact p.Prime] (cop : Nat.Coprime 6 p) (f2 : (ZMod 2)[X])
    (f3 : (ZMod 3)[X]) (fp : (ZMod p)[X]) (m2 : f2.Monic) (m3 : f3.Monic) (mp : fp.Monic)
    (d2 : f2.natDegree = n) (d3 : f3.natDegree = n) (dp : fp.natDegree = n) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧ modulo f 2 = f2 ∧ modulo f 3 = f3 ∧
      modulo f p = fp := by
  choose z h2 h3 hp using fun i => remainders p cop (f2.coeff i) (f3.coeff i) (fp.coeff i)
  let f : ℤ[X] := X^n + ∑ i ∈ Finset.range n, C (z i) * X^i
  have mon : f.Monic := monic_X_pow_add
    (by simp_rw [← Fin.sum_univ_eq_sum_range (fun i => C (z i) * X^i), degree_sum_fin_lt])
  have key (m : ℕ) (g : (ZMod m)[X]) (mg : g.Monic) (dg : g.natDegree = n)
      (h : ∀ i, (z i : ZMod m) = g.coeff i) : modulo f m = g := by
    conv_rhs => rw [mg.as_sum, dg]
    simp only [modulo, f, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ← h i]
    rfl
  have e2 := key 2 f2 m2 d2 h2
  exact ⟨f, mon, by rw [← mon.natDegree_map (Int.castRingHom (ZMod 2)), ← d2, ← e2], e2,
    key 3 f3 m3 d3 h3, key p fp mp dp hp⟩

/-- fld.inverse-galois.symmetric.proof, step 1. -/
theorem choice (n : ℕ) (hn : 2 ≤ n) : ∃ (f : ℤ[X]) (p : ℕ), f.Monic ∧ f.natDegree = n ∧
    p.Prime ∧ 3 < p ∧ n ≤ p ∧ Irreducible (modulo f 2) ∧
    (∃ g : (ZMod 3)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = n-1 ∧ g ≠ X ∧
      modulo f 3 = X * g) ∧
    ∃ h : (ZMod p)[X], h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      modulo f p = h * ∏ j ∈ Finset.range (n-2), (X - C (j : ZMod p)) := by
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (n+4)
  have : Fact p.Prime := ⟨hp⟩
  have cop : Nat.Coprime 6 p := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_).symm
    have : p = 6 := le_antisymm (Nat.le_of_dvd (by decide) h) (by omega)
    subst this
    exact absurd hp (by decide)
  obtain ⟨f2, m2, i2, d2⟩ := exists_irreducible 2 n (by omega)
  obtain ⟨g, mg, ig, dg, gX⟩ : ∃ g : (ZMod 3)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = n-1 ∧
      g ≠ X := by
    by_cases h : n = 2
    · refine ⟨X - C 1, monic_X_sub_C _, irreducible_X_sub_C _, by rw [natDegree_X_sub_C, h], ?_⟩
      intro e
      have := congrArg (eval 0) e
      simp at this
    · obtain ⟨g, mg, ig, dg⟩ := exists_irreducible 3 (n-1) (by omega)
      exact ⟨g, mg, ig, dg, by rintro rfl; rw [natDegree_X] at dg; omega⟩
  obtain ⟨h, mh, ih, dh⟩ := exists_irreducible p 2 (by decide)
  have mprod : (∏ j ∈ Finset.range (n-2), (X - C (j : ZMod p))).Monic :=
    monic_prod_X_sub_C _ _
  have dprod : (∏ j ∈ Finset.range (n-2), (X - C (j : ZMod p))).natDegree = n-2 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _),
      Finset.sum_congr rfl (fun _ _ => natDegree_X_sub_C _)]
    simp
  obtain ⟨f, mf, df, e2, e3, ep⟩ := prescribe n p cop f2 (X*g)
    (h * ∏ j ∈ Finset.range (n-2), (X - C (j : ZMod p))) m2 (monic_X.mul mg) (mh.mul mprod) d2
    (by rw [monic_X.natDegree_mul mg, natDegree_X, dg]; omega)
    (by rw [mh.natDegree_mul mprod, dh, dprod]; omega)
  exact ⟨f, p, mf, df, hp, by omega, by omega, e2 ▸ i2, ⟨g, mg, ig, dg, gX, e3⟩, h, mh, ih, dh, ep⟩

/-- Step 3: a transitive group of permutations with a cycle through all points but one and a
transposition contains all permutations. For two points the cycle is the identity. -/
theorem all_permutations {α : Type*} [Finite α] [DecidableEq α] (G : Subgroup (Perm α))
    (trans : ∀ x y, ∃ g ∈ G, g x = y) (σ : Perm α) (hσ : σ ∈ G) (z : α) (hz : σ z = z)
    (cyc : ∀ c c', c ≠ z → c' ≠ z → ∃ i : ℕ, (σ^i) c = c') (a b : α) (ab : a ≠ b)
    (hab : swap a b ∈ G) : G = ⊤ := by
  obtain ⟨g, hg, ga⟩ := trans a z
  let c := g b
  have cz : c ≠ z := by rw [← ga]; exact fun h => ab (g.injective h).symm
  have zc : swap z c ∈ G := by
    rw [← ga, swap_apply_apply]
    exact G.mul_mem (G.mul_mem hg hab) (G.inv_mem hg)
  have star (c') (h : c' ≠ z) : swap z c' ∈ G := by
    obtain ⟨i, hi⟩ := cyc c c' cz h
    have fix : (σ^i) z = z := by
      rw [Perm.coe_pow]; exact Function.iterate_fixed hz i
    rw [← hi]
    nth_rw 1 [← fix]
    rw [swap_apply_apply]
    exact G.mul_mem (G.mul_mem (G.pow_mem hσ i) zc) (G.inv_mem (G.pow_mem hσ i))
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨x, y, xy, rfl⟩
  by_cases hx : x = z
  · subst hx; exact star y xy.symm
  by_cases hy : y = z
  · subst hy; rw [swap_comm]; exact star x hx
  have three : swap x y = swap z x * swap z y * swap z x := by
    have h := swap_apply_apply (swap z x) z y
    rw [swap_apply_left, swap_apply_of_ne_of_ne hy xy.symm, swap_inv] at h
    exact h
  rw [three]
  exact G.mul_mem (G.mul_mem (star x hx) (star y hy)) (star x hx)

section Permutations
variable (f : ℤ[X]) (mon : f.Monic)

/-- The splitting field and the set of roots in it. -/
abbrev N := (overQ f).SplittingField
abbrev Ω := (overQ f).rootSet (N f)
/-- The Galois group as a group of permutations of the roots. -/
abbrev Γ : Subgroup (Perm (Ω f)) := (MulAction.toPermHom (overQ f).Gal (Ω f)).range

include mon

/-- Step 2: no multiple root, because a square factor would remain modulo `p`. -/
lemma squarefree (p : ℕ) [Fact p.Prime] (sf : Squarefree (modulo f p)) :
    (overQ f).Separable := by
  apply PerfectField.separable_iff_squarefree.mpr
  intro u hu
  have u0 : u ≠ 0 := by
    rintro rfl
    exact (mon.map (Int.castRingHom ℚ)).ne_zero (by simpa using hu)
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mon ((dvd_mul_right u u).trans hu)
  have lc : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u0
  have hv' : v.map (algebraMap ℤ ℚ) = u * C u.leadingCoeff⁻¹ := by
    conv_rhs => enter [1]; rw [← hv]
    rw [mul_assoc, ← C_mul, mul_inv_cancel₀ lc, C_1, mul_one]
  have mv : v.Monic := by
    have : (v.map (algebraMap ℤ ℚ)).Monic := by rw [hv']; exact monic_mul_leadingCoeff_inv u0
    exact monic_of_injective (algebraMap ℤ ℚ).injective_int this
  -- the square of an integer polynomial divides `f`
  have dv : v*v ∣ f := by
    apply (map_dvd_map (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (mv.mul mv)).mp
    refine dvd_trans ?_ hu
    rw [Polynomial.map_mul, ← hv, mul_mul_mul_comm]
    exact dvd_mul_right _ _
  have dvp : modulo v p * modulo v p ∣ modulo f p := by
    rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ dv
  have deg : v.natDegree = 0 := by
    rw [← mv.natDegree_map (Int.castRingHom (ZMod p))]
    exact natDegree_eq_zero_of_isUnit (sf _ dvp)
  rw [mv.natDegree_eq_zero.mp deg, Polynomial.map_one, one_mul] at hv
  rw [← hv]
  exact isUnit_C.mpr lc.isUnit

/-- Step 2: irreducible modulo `2`, hence irreducible, hence transitive. -/
lemma irreducibleQ (irr : Irreducible (modulo f 2)) : Irreducible (overQ f) :=
  (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) f irr)

omit mon in
lemma transitive (irr : Irreducible (overQ f)) (x y : Ω f) : ∃ g ∈ Γ f, g x = y := by
  have hx := minpoly.eq_of_irreducible irr (mem_rootSet.mp x.property).2
  have hy := minpoly.eq_of_irreducible irr (mem_rootSet.mp y.property).2
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (N f)).mp (hy.symm.trans hx)
  exact ⟨_, ⟨τ, rfl⟩, Subtype.ext hτ⟩

omit mon in
/-- Powers of the permutation given by the Frobenius element. -/
lemma powers (p : ℕ) (κ : Type) [Field κ] [Algebra (ZMod p) κ] (σ : (overQ f).Gal)
    (ρ : Ω f ≃ (modulo f p).rootSet κ) (h : ∀ r, (ρ (σ • r) : κ) = (ρ r : κ)^p) (i : ℕ) (r : Ω f) :
    (ρ ((MulAction.toPermHom _ (Ω f) σ ^ i) r) : κ) = (ρ r : κ)^(p^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    refine (h _).trans ?_
    rw [ih, ← pow_mul, ← pow_succ]

/-- Step 2, the prime `3`: a permutation with one fixed point that moves the other roots in one
cycle. -/
lemma long_cycle (g : (ZMod 3)[X]) (mg : g.Monic) (ig : Irreducible g) (gX : g ≠ X)
    (fac : modulo f 3 = X * g) : ∃ σ ∈ Γ f, ∃ z, σ z = z ∧
      ∀ c c', c ≠ z → c' ≠ z → ∃ i : ℕ, (σ^i) c = c' := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cop : IsCoprime (X : (ZMod 3)[X]) g := by
    refine irreducible_X.coprime_iff_not_dvd.mpr fun d => gX ?_
    exact (eq_of_monic_of_associated monic_X mg (irreducible_X.associated_of_dvd ig d)).symm
  have sep : (modulo f 3).Separable := by
    rw [fac]; exact separable_X.mul (PerfectField.separable_of_irreducible ig) cop
  obtain ⟨κ, _, _, _, σ, ρ, h⟩ := FrobeniusCycles.frobenius f mon 3 sep
  have n0 : modulo f 3 ≠ 0 := (mon.map _).ne_zero
  have root (x : κ) : x ∈ (modulo f 3).rootSet κ ↔ x = 0 ∨ aeval x g = 0 := by
    rw [mem_rootSet_of_ne n0, fac, map_mul, aeval_X, mul_eq_zero]
  let z := ρ.symm ⟨0, (root 0).mpr (Or.inl rfl)⟩
  have ρz : (ρ z : κ) = 0 := by simp [z]
  have other (c) (hc : c ≠ z) : aeval (ρ c : κ) g = 0 := by
    refine ((root _).mp (ρ c).property).resolve_left fun e => hc (ρ.injective (Subtype.ext ?_))
    rw [e, ρz]
  refine ⟨_, ⟨σ, rfl⟩, z, ρ.injective (Subtype.ext ?_), fun c c' hc hc' => ?_⟩
  · refine (h z).trans ?_
    rw [ρz]; exact zero_pow (by decide)
  · obtain ⟨i, hi⟩ := FrobeniusCycles.one_cycle 3 κ g ig _ _ (other c hc) (other c' hc')
    exact ⟨i, ρ.injective (Subtype.ext ((powers f 3 κ σ ρ h i c).trans hi))⟩

/-- Step 2, the prime `p`: a transposition. -/
lemma transposition [DecidableEq (Ω f)] (n p : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (deg : f.natDegree = n) (sepQ : (overQ f).Separable) (g : (ZMod p)[X]) (mg : g.Monic)
    (ig : Irreducible g) (dg : g.natDegree = 2) (sep : (modulo f p).Separable)
    (fac : modulo f p = g * ∏ j ∈ Finset.range (n-2), (X - C (j : ZMod p))) :
    ∃ a b : Ω f, a ≠ b ∧ swap a b ∈ Γ f := by
  classical
  obtain ⟨κ, _, _, _, σ, ρ, h⟩ := FrobeniusCycles.frobenius f mon p sep
  have n0 : modulo f p ≠ 0 := (mon.map _).ne_zero
  have root (x : κ) : x ∈ (modulo f p).rootSet κ ↔
      aeval x g = 0 ∨ ∃ j ∈ Finset.range (n-2), algebraMap (ZMod p) κ j = x := by
    rw [mem_rootSet_of_ne n0, fac, map_mul, mul_eq_zero, map_prod, Finset.prod_eq_zero_iff]
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero]
    simp only [eq_comm (a := x)]
  -- some root belongs to the quadratic factor
  obtain ⟨a, ha⟩ : ∃ a, aeval (ρ a : κ) g = 0 := by
    by_contra none
    have sub : (Finset.univ : Finset (Ω f)).image (fun r => (ρ r : κ)) ⊆
        (Finset.range (n-2)).image (fun j : ℕ => algebraMap (ZMod p) κ j) := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr (((root _).mp (ρ r).property).resolve_left fun e => none ⟨r, e⟩)
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun r => (ρ r : κ)) from
        Subtype.val_injective.comp ρ.injective),
      Finset.card_univ, Finset.card_range,
      card_rootSet_eq_natDegree sepQ (SplittingField.splits _), mon.natDegree_map, deg] at le
    omega
  -- it is not fixed, because the quadratic factor has no root in the field with `p` elements
  have moved (x : κ) (hx : aeval x g = 0) : x^p ≠ x := by
    intro e
    obtain ⟨c, rfl⟩ := FrobeniusCycles.in_base p κ x e
    have hc : g.IsRoot c := by
      rw [aeval_algebraMap_apply] at hx
      simpa using hx
    have := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root ig hc)
    rw [dg] at this
    exact absurd this (by decide)
  have frobroot (x : κ) (hx : aeval x g = 0) : aeval (x^p) g = 0 := by
    have e := aeval_algHom_apply (FiniteField.frobeniusAlgHom (ZMod p) κ) x g
    rw [hx, map_zero, FiniteField.frobeniusAlgHom_apply, ZMod.card] at e
    exact e
  let b := σ • a
  have hb : (ρ b : κ) = (ρ a : κ)^p := h a
  have hb' : aeval (ρ b : κ) g = 0 := by rw [hb]; exact frobroot _ ha
  have ab : a ≠ b := fun e => moved _ ha (by rw [← hb, ← e])
  -- the quadratic factor has no third root
  have only (c) (hc : aeval (ρ c : κ) g = 0) : c = a ∨ c = b := by
    by_contra no
    push Not at no
    have sub : ({(ρ a : κ), (ρ b : κ), (ρ c : κ)} : Finset κ) ⊆ (g.aroots κ).toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_aroots]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨mg.ne_zero, ha⟩
      · exact ⟨mg.ne_zero, hb'⟩
      · exact ⟨mg.ne_zero, hc⟩
    have inj {x y : Ω f} (e : (ρ x : κ) = ρ y) : x = y := ρ.injective (Subtype.ext e)
    have three : ({(ρ a : κ), (ρ b : κ), (ρ c : κ)} : Finset κ).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, fun e => ab (inj e), fun e => no.1 (inj e).symm,
        fun e => no.2 (inj e).symm, rfl⟩
    have le := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
      (card_roots' (g.map (algebraMap (ZMod p) κ))))
    rw [three, natDegree_map, dg] at le
    omega
  refine ⟨a, b, ab, σ, ?_⟩
  apply Equiv.ext
  intro c
  change σ • c = swap a b c
  by_cases ca : c = a
  · rw [ca, swap_apply_left]
  by_cases cb : c = b
  · rw [cb, swap_apply_right]
    refine (only (σ • b) (by rw [h b]; exact frobroot _ hb')).resolve_right fun e => ?_
    exact moved _ hb' (by rw [← h b, e])
  · rw [swap_apply_of_ne_of_ne ca cb]
    apply ρ.injective
    apply Subtype.ext
    rw [h c]
    obtain ⟨j, _, hj⟩ := ((root _).mp (ρ c).property).resolve_left fun e => (only c e).elim ca cb
    rw [← hj, ← map_pow, ZMod.pow_card]

end Permutations

/-- Steps 1 to 3: a monic integer polynomial of each degree whose Galois group consists of all
permutations of its roots. -/
theorem realise (n : ℕ) (hn : 1 ≤ n) : ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧
    (overQ f).Separable ∧ Γ f = ⊤ := by
  classical
  by_cases h1 : n = 1
  · -- one root
    have sep : (overQ X).Separable := by
      rw [show overQ X = X from map_X _]; exact separable_X
    refine ⟨X, monic_X, by rw [natDegree_X, h1], sep, ?_⟩
    have card : Fintype.card (Ω X) = 1 := by
      rw [card_rootSet_eq_natDegree sep (SplittingField.splits _), monic_X.natDegree_map,
        natDegree_X]
    have : Subsingleton (Ω X) := Fintype.card_le_one_iff_subsingleton.mp card.le
    exact Subsingleton.elim _ _
  obtain ⟨f, p, mon, deg, hp, -, np, irr2, ⟨g, mg, ig, -, gX, fac3⟩, h, mh, ih, dh, facp⟩ :=
    choice n (by omega)
  have : Fact p.Prime := ⟨hp⟩
  -- the factors modulo `p` are different
  have sepp : (modulo f p).Separable := by
    rw [facp]
    refine (PerfectField.separable_of_irreducible ih).mul (separable_prod_X_sub_C_iff'.mpr ?_) ?_
    · intro i hi j hj e
      rw [Finset.mem_range] at hi hj
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp e
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · refine IsCoprime.prod_right fun j _ => ih.coprime_iff_not_dvd.mpr fun d => ?_
      have := natDegree_le_of_dvd d (X_sub_C_ne_zero _)
      rw [dh, natDegree_X_sub_C] at this
      omega
  have sepQ := squarefree f mon p sepp.squarefree
  obtain ⟨σ, hσ, z, hz, cyc⟩ := long_cycle f mon g mg ig gX fac3
  obtain ⟨a, b, ab, sw⟩ := transposition f mon n p (by omega) deg sepQ h mh ih dh sepp facp
  exact ⟨f, mon, deg, sepQ, all_permutations (Γ f)
    (transitive f (irreducibleQ f mon irr2)) σ hσ z hz cyc a b ab sw⟩

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- fld.inverse-galois.symmetric.proof, part (a), for the roots in the complex numbers. -/
theorem partA (n : ℕ) (hn : 1 ≤ n) : ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧
    Nat.card ((overQ f).rootSet ℂ) = n ∧
    Function.Bijective (Gal.galActionHom (overQ f) ℂ) := by
  classical
  obtain ⟨f, mon, deg, sep, full⟩ := realise n hn
  refine ⟨f, mon, deg, ?_, Gal.galActionHom_injective _ _, fun π => ?_⟩
  · rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree sep (IsAlgClosed.splits _),
      mon.natDegree_map, deg]
  · let e := Gal.rootsEquivRootsAux (overQ f) ℂ
    have mem : (e.trans π).trans e.symm ∈ Γ f := by rw [full]; trivial
    obtain ⟨τ, hτ⟩ := mem
    refine ⟨τ, Equiv.ext fun x => ?_⟩
    change e (τ • e.symm x) = π x
    have := DFunLike.congr_fun hτ (e.symm x)
    change τ • e.symm x = e.symm (π (e (e.symm x))) at this
    rw [this, e.apply_symm_apply, e.apply_symm_apply]

/-- fld.inverse-galois.symmetric.proof, step 4, which is part (b). The field `E` is given as a
field between `ℚ` and `L`. -/
theorem partB (H : Type*) [Group H] [Finite H] :
    ∃ (L : IntermediateField ℚ ℂ) (E : IntermediateField ℚ L), FiniteDimensional ℚ L ∧
      IsGalois E L ∧ Nonempty ((L ≃ₐ[E] L) ≃* H) := by
  classical
  obtain ⟨f, mon, deg, card, bij⟩ := partA (Nat.card H) Nat.card_pos
  let L := adjoin ℚ ((overQ f).rootSet ℂ)
  have sp : IsSplittingField ℚ L (overQ f) := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have fd : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L (overQ f)
  have nor : Normal ℚ L := Normal.of_isSplittingField (overQ f)
  have gal : IsGalois ℚ L := ⟨⟩
  -- the group of `L` is the group of all permutations
  let ψ : (L ≃ₐ[ℚ] L) ≃* Perm (Fin (Nat.card H)) :=
    ((IsSplittingField.algEquiv L (overQ f)).autCongr.trans (MulEquiv.ofBijective _ bij)).trans
      (Finite.equivFinOfCardEq card).permCongrHom
  obtain ⟨H', ⟨c⟩⟩ := (Permutations.Cayley.left_multiplication H).2.2.2 (Nat.card H) inferInstance rfl
  let U : Subgroup (L ≃ₐ[ℚ] L) := H'.map (ψ.symm : _ →* _)
  let E := fixedField U
  obtain ⟨left, -, -, -, facts⟩ := Galois.Correspondence.correspondence (K := ℚ) (L := L)
  have eU : E.fixingSubgroup = U := left U
  have toH : U ≃* H' := (ψ.symm.subgroupMap H').symm
  exact ⟨L, E, fd, (facts U).1, ⟨((fixingSubgroupEquiv E).symm.trans
    (MulEquiv.subgroupCongr eU)).trans (toH.trans c.symm)⟩⟩

/-- fld.inverse-galois.symmetric.proof. Both parts together; the group of `f` is also given as an
isomorphic copy of the symmetric group on `n` letters. -/
theorem symmetric :
    (∀ n : ℕ, 1 ≤ n → ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧
      Nat.card ((overQ f).rootSet ℂ) = n ∧
      Function.Bijective (Gal.galActionHom (overQ f) ℂ) ∧
      Nonempty ((overQ f).Gal ≃* Perm (Fin n))) ∧
    ∀ (H : Type*) [Group H] [Finite H],
      ∃ (L : IntermediateField ℚ ℂ) (E : IntermediateField ℚ L), FiniteDimensional ℚ L ∧
        IsGalois E L ∧ Nonempty ((L ≃ₐ[E] L) ≃* H) := by
  refine ⟨fun n hn => ?_, fun H _ _ => partB H⟩
  obtain ⟨f, mon, deg, card, bij⟩ := partA n hn
  exact ⟨f, mon, deg, card, bij, ⟨(MulEquiv.ofBijective _ bij).trans
    (Finite.equivFinOfCardEq card).permCongrHom⟩⟩

end
end Arche.Lessons.InverseGalois.Symmetric
