import Arche.Lessons.Next.N3Finite.SharedC

/-! A polynomial irreducible over a finite field falls apart over a larger finite field into `gcd(m, n)`
factors of one degree. -/

namespace Arche.Lessons.Next.N3Finite.LargerBase

open Polynomial Finset OrbitPolynomial SharedC

/-- The multiples of `m` modulo `n` are the multiples of `g = gcd(m, n)`: a step of `φ ^ m` can lead
from the root number `i` to the root number `j` only if `i` and `j` agree modulo `g`. -/
lemma same_class {m n i j k : ℕ} (h : j ≡ i + m * k [MOD n]) : j ≡ i [MOD m.gcd n] := by
  have h1 : j ≡ i + m * k [MOD m.gcd n] := h.of_dvd (Nat.gcd_dvd_right m n)
  have h2 : i + m * k ≡ i + 0 [MOD m.gcd n] :=
    Nat.ModEq.add_left i (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left m n).mul_right k))
  exact h1.trans h2

/-- `φ ^ m` returns to the root number `j` for the first time after `n / g` steps. -/
lemma period {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] {q m n : ℕ}
    (hF : Nat.card F = q) {x : K} (hd : IsPeriod q x n) (j : ℕ) :
    IsPeriod (q ^ m) (x ^ q ^ j) (n / m.gcd n) := by
  have n0 : 0 < n := hd.1.1
  have g0 : 0 < m.gcd n := Nat.gcd_pos_of_pos_right m n0
  have step : ∀ e : ℕ, (x ^ q ^ j) ^ (q ^ m) ^ e = x ^ q ^ j ↔ n / m.gcd n ∣ e := by
    intro e
    rw [← pow_mul q m e, ← pow_step, orbit_modEq hF hd]
    constructor
    · intro h
      have h1 : n ∣ m * e := Nat.modEq_zero_iff_dvd.mp
        (Nat.ModEq.add_left_cancel' j (by simpa using h))
      have h2 : n / m.gcd n ∣ m / m.gcd n * e := by
        obtain ⟨c, hc⟩ := h1
        refine ⟨c, Nat.eq_of_mul_eq_mul_left g0 ?_⟩
        rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right m n), hc]
      exact (Nat.coprime_div_gcd_div_gcd g0).symm.dvd_of_dvd_mul_left h2
    · rintro ⟨c, rfl⟩
      have : n ∣ m * (n / m.gcd n * c) := by
        refine ⟨m / m.gcd n * c, ?_⟩
        rw [← mul_assoc, ← mul_assoc, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right m n),
          ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left m n), mul_comm m n]
      simpa using Nat.ModEq.add_left j (Nat.modEq_zero_iff_dvd.mpr this)
  exact ⟨⟨Nat.div_pos (Nat.le_of_dvd n0 (Nat.gcd_dvd_right m n)) g0, (step _).mpr dvd_rfl⟩,
    fun e he => Nat.le_of_dvd he.1 ((step e).mp he.2)⟩

/-- The factorisation, by the three steps of the prose. -/
lemma factors {F F' : Type*} [Field F] [Field F'] [Finite F'] [Algebra F F'] {q m n : ℕ}
    (hF : Nat.card F = q) (hF' : Nat.card F' = q ^ m) {f : F[X]} (mon : f.Monic)
    (irr : Irreducible f) (deg : f.natDegree = n) :
    ∃ s : Finset F'[X], s.card = m.gcd n ∧
      (∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = n / m.gcd n) ∧
      f.map (algebraMap F F') = ∏ p ∈ s, p := by
  classical
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  have n0 : 0 < n := deg ▸ irr.natDegree_pos
  have g0 : 0 < m.gcd n := Nat.gcd_pos_of_pos_right m n0
  -- Step 1. The field `K`.
  obtain ⟨K, _, _, _, hK'⟩ := exists_extension F' n0.ne'
  rw [hF'] at hK'
  have hK : Nat.card K = q ^ (m * n) := by rw [hK', pow_mul]
  let _ : Algebra F K := ((algebraMap F' K).comp (algebraMap F F')).toAlgebra
  have : IsScalarTower F F' K := .of_algebraMap_eq fun _ => rfl
  -- Step 2. The roots of `f` form one orbit, of length `n`.
  obtain ⟨x, hx⟩ := exists_root (K := K) hF hK irr (deg ▸ dvd_mul_left n m)
  have fx : f = minpoly F x := minpoly.eq_of_irreducible_of_monic irr hx mon
  have hd : IsPeriod q x n := by
    have := isPeriod_degree hF hK x
    rwa [← fx, deg] at this
  -- Step 3. The orbits of `φ ^ m` on the roots, one for each number below `g`.
  let p : ℕ → F'[X] := fun j => minpoly F' (x ^ q ^ j)
  have int : ∀ j, IsIntegral F' (x ^ q ^ j) := fun j => .of_finite F' _
  have pdeg : ∀ j, (p j).natDegree = n / m.gcd n := fun j =>
    period_degree hF' (period hF hd j)
  have inj : Set.InjOn p (range (m.gcd n)) := by
    intro i hi j hj h
    obtain ⟨k, hk⟩ := (minpoly_eq_iff hF' hK' _ _).mp h
    rw [← pow_mul q m k, ← pow_step, orbit_modEq hF hd] at hk
    have := same_class hk
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hj), Nat.mod_eq_of_lt (mem_range.mp hi)] at this
    exact this.symm
  refine ⟨(range (m.gcd n)).image p, by rw [card_image_of_injOn inj, card_range], ?_, ?_⟩
  · intro P hP
    obtain ⟨j, -, rfl⟩ := mem_image.mp hP
    exact ⟨minpoly.monic (int j), minpoly.irreducible (int j), pdeg j⟩
  · rw [prod_image inj]
    have pm : (∏ j ∈ range (m.gcd n), p j).Monic :=
      monic_prod_of_monic _ _ fun j _ => minpoly.monic (int j)
    -- different factors have no common root, and every root of a factor is a root of `f`
    have dv : ∏ j ∈ range (m.gcd n), p j ∣ f.map (algebraMap F F') := by
      refine Finset.prod_dvd_of_coprime ?_ fun j _ => ?_
      · intro i hi j hj ne
        refine (minpoly.irreducible (int i)).coprime_iff_not_dvd.mpr fun h => ne (inj hi hj ?_)
        exact eq_of_monic_of_associated (minpoly.monic (int i)) (minpoly.monic (int j))
          ((minpoly.irreducible (int i)).associated_of_dvd (minpoly.irreducible (int j)) h)
      · refine minpoly.dvd F' _ ?_
        rw [aeval_map_algebraMap]
        exact root_orbit hF hx j
    -- both sides are monic and have `n` roots
    refine (eq_of_monic_of_dvd_of_natDegree_le pm (mon.map _) dv ?_)
    rw [natDegree_map, deg, natDegree_prod_of_monic _ _ fun j _ => minpoly.monic (int j)]
    simp only [show ∀ j, (minpoly F' (x ^ q ^ j)).natDegree = n / m.gcd n from pdeg, sum_const,
      card_range, smul_eq_mul]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).ge

/-- Certifies `fld.power.larger-base.proof`. `F ⊆ F'` are finite fields with `q` and `q ^ m` elements,
and `f` is monic and irreducible of degree `n` over `F`. The set `s` holds the different factors. -/
theorem main {F F' : Type*} [Field F] [Field F'] [Finite F'] [Algebra F F'] {q m n : ℕ}
    (hF : Nat.card F = q) (hF' : Nat.card F' = q ^ m) {f : F[X]} (mon : f.Monic)
    (irr : Irreducible f) (deg : f.natDegree = n) :
    (∃ s : Finset F'[X], s.card = m.gcd n ∧
      (∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = n / m.gcd n) ∧
      f.map (algebraMap F F') = ∏ p ∈ s, p) ∧
    (Irreducible (f.map (algebraMap F F')) ↔ m.Coprime n) ∧
    ((f.map (algebraMap F F')).Splits ↔ n ∣ m) := by
  obtain ⟨s, card, each, prod⟩ := factors hF hF' mon irr deg
  have n0 : 0 < n := deg ▸ irr.natDegree_pos
  have g0 : 0 < m.gcd n := Nat.gcd_pos_of_pos_right m n0
  have gn := Nat.gcd_dvd_right m n
  obtain ⟨p, hp⟩ := card_pos.mp (card ▸ g0)
  have pf : p ∣ f.map (algebraMap F F') := prod ▸ dvd_prod_of_mem _ hp
  have f0 : f.map (algebraMap F F') ≠ 0 := (mon.map _).ne_zero
  refine ⟨⟨s, card, each, prod⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e := natDegree_eq_of_degree_eq
      (degree_eq_degree_of_associated ((each p hp).2.1.associated_of_dvd h pf))
    rw [natDegree_map, deg, (each p hp).2.2] at e
    exact Nat.eq_of_mul_eq_mul_right n0
      (by rw [one_mul]; nth_rw 2 [← e]; exact Nat.mul_div_cancel' gn)
  · obtain ⟨p', rfl⟩ := card_eq_one.mp (card.trans h)
    rw [prod, prod_singleton]
    exact (each p' (mem_singleton_self _)).2.1
  · have e := (h.of_dvd f0 pf).natDegree_eq_one_of_irreducible (each p hp).2.1
    rw [(each p hp).2.2] at e
    have : m.gcd n = n := by simpa [e] using Nat.mul_div_cancel' gn
    exact this ▸ Nat.gcd_dvd_left m n
  · rw [prod]
    refine Splits.prod fun p hp => Splits.of_natDegree_eq_one ?_
    rw [(each p hp).2.2, Nat.gcd_eq_right h, Nat.div_self n0]

end Arche.Lessons.Next.N3Finite.LargerBase
