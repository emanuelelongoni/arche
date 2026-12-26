import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Arche.Lessons.InverseGalois.Resolvent
import Arche.Lessons.Rings.ReductionTests

/-!
# Four roots with two signs

Certifies `x.fld.equation.biquadratic.solution`. The group of `f` is `group h`, a group of permutations
of the numbers `0, 1, 2, 3` of the roots `u, -u, v, -v`, and `V` consists of the identity and the three
products of two disjoint exchanges.
-/

namespace Arche.Lessons.Next.N3Equation.Biquadratic

open Polynomial Module Equiv IntermediateField Arche.Lessons.InverseGalois
open Arche.Lessons.InverseGalois.Shared
open Arche.Lessons.InverseGalois.Resolvent (V mem_V card_V four_dvd)

noncomputable section

/-- The polynomial `x⁴ + bx² + d`. -/
def poly {R : Type*} [CommRing R] (b d : R) : R[X] := X ^ 4 + C b * X ^ 2 + C d

/-- The roots of `f` in `L` are `u, -u, v, -v`. -/
def HasRoots {K L : Type*} [Field K] [Field L] [Algebra K L] (f : K[X]) (u v : L) : Prop :=
  f.map (algebraMap K L) = (X - C u) * (X + C u) * (X - C v) * (X + C v)

/-- The numbered roots. -/
abbrev α {L : Type*} [Field L] (u v : L) : Fin 4 → L := ![u, -u, v, -v]

theorem poly_monic {R : Type*} [CommRing R] [Nontrivial R] (b d : R) : (poly b d).Monic := by
  unfold poly; monicity!

theorem poly_degree {R : Type*} [CommRing R] [Nontrivial R] (b d : R) :
    (poly b d).natDegree = 4 := by
  unfold poly; compute_degree!

theorem map_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (b d : R) :
    (poly b d).map φ = poly (φ b) (φ d) := by simp [poly]

theorem coeff_two {R : Type*} [CommRing R] (b d : R) : (poly b d).coeff 2 = b := by
  simp [poly, coeff_X_pow]

theorem coeff_zero {R : Type*} [CommRing R] (b d : R) : (poly b d).coeff 0 = d := by
  simp [poly]

/-- The exchange of `u` with `-u` and of `v` with `-v`. -/
def ν : Perm (Fin 4) := swap 0 1 * swap 2 3

/-! ### Permutations of four numbers that respect the signs -/

/-- There are 4 possibilities for the image of `u`, and then 2 for the image of `v`. -/
theorem count : (Finset.univ.filter fun π : Perm (Fin 4) =>
    π 1 = ν (π 0) ∧ π 3 = ν (π 2)).card = 8 := by decide +kernel

theorem in_V : ∀ π : Perm (Fin 4), π 1 = ν (π 0) → π 3 = ν (π 2) → (π 0 = 0 → π 2 = 2) →
    (π 0 = 1 → π 2 = 3) → (π 0 = 2 → π 2 = 0) → (π 0 = 3 → π 2 = 1) → π ∈ V := by
  decide +kernel

theorem two_left : ∀ π : Perm (Fin 4), π 1 = ν (π 0) → π 3 = ν (π 2) →
    (π 0 = 2 → π 2 = 0 ∨ π 2 = 1) ∧ (π 0 = 1 → π 2 = 2 ∨ π 2 = 3) := by decide +kernel

/-- The powers send `u` to `v, -u, -v, u`. -/
theorem cycle : ∀ π : Perm (Fin 4), π 1 = ν (π 0) → π 3 = ν (π 2) → π 0 = 2 → π 2 = 1 →
    π 2 = 1 ∧ π 1 = 3 ∧ π 3 = 0 ∧ π ^ 2 ≠ 1 ∧ π ^ 4 = 1 := by
  have h : ∀ π : Perm (Fin 4), π 0 = 2 ∧ π 2 = 1 ∧ π 1 = 3 ∧ π 3 = 0 → π ^ 2 ≠ 1 ∧ π ^ 4 = 1 := by
    decide +kernel
  intro π h1 h3 h0 h2
  have e1 : π 1 = 3 := by rw [h1, h0]; decide
  have e3 : π 3 = 0 := by rw [h3, h2]; decide
  exact ⟨h2, e1, e3, h π ⟨h0, h2, e1, e3⟩⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {b d : K} {u v : L}

/-! ### The numbers `s = uv` and `t = u² - v²` -/

/-- `u²` and `v²` are the roots of `y² + by + d`. -/
theorem vieta (hr : HasRoots (poly b d) u v) :
    algebraMap K L b = -(u ^ 2 + v ^ 2) ∧ algebraMap K L d = (u * v) ^ 2 := by
  have e : (X - C u) * (X + C u) * (X - C v) * (X + C v) =
      poly (-(u ^ 2 + v ^ 2)) ((u * v) ^ 2) := by
    simp only [poly, C_neg, C_add, C_pow, C_mul]; ring
  have m := map_poly (algebraMap K L) b d
  have h : poly (algebraMap K L b) (algebraMap K L d) = _ := m.symm.trans (hr.trans e)
  exact ⟨by simpa only [coeff_two] using congrArg (fun q : L[X] => q.coeff 2) h,
    by simpa only [coeff_zero] using congrArg (fun q : L[X] => q.coeff 0) h⟩

theorem d_ne (irr : Irreducible (poly b d)) : d ≠ 0 := by
  rintro rfl
  have e : poly b 0 = X * (X * (X ^ 2 + C b)) := by simp only [poly, C_0]; ring
  rcases (e ▸ irr).isUnit_or_isUnit rfl with h | h
  · exact not_isUnit_X h
  · exact not_isUnit_X (isUnit_of_mul_isUnit_left h)

/-- `b² - 4d` is not a square. -/
theorem disc_ne (two : (2 : K) ≠ 0) (irr : Irreducible (poly b d)) : ¬ IsSquare (b ^ 2 - 4 * d) := by
  rintro ⟨e, he⟩
  have hd : d = 2⁻¹ * (b - e) * (2⁻¹ * (b + e)) := by
    field_simp; linear_combination -he
  have hb : b = 2⁻¹ * (b - e) + 2⁻¹ * (b + e) := by field_simp; ring
  have fac : poly b d = (X ^ 2 + C (2⁻¹ * (b - e))) * (X ^ 2 + C (2⁻¹ * (b + e))) := by
    have e (p q : K) : poly (p + q) (p * q) = (X ^ 2 + C p) * (X ^ 2 + C q) := by
      simp only [poly, C_add, C_mul]; ring
    rw [← e, ← hd, ← hb]
  have nu (c : K) : ¬ IsUnit (X ^ 2 + C c) := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_pow_add_C] at this
    omega
  exact (irr.isUnit_or_isUnit fac).elim (nu _) (nu _)

theorem t_sq (hr : HasRoots (poly b d) u v) :
    (u ^ 2 - v ^ 2) ^ 2 = algebraMap K L (b ^ 2 - 4 * d) := by
  obtain ⟨hb, hd⟩ := vieta hr
  rw [map_sub, map_mul, map_pow, map_ofNat, hb, hd]; ring

theorem t_ne (two : (2 : K) ≠ 0) (irr : Irreducible (poly b d)) (hr : HasRoots (poly b d) u v) :
    u ^ 2 - v ^ 2 ≠ 0 := fun h => by
  have := t_sq hr
  rw [h, zero_pow two_ne_zero] at this
  refine disc_ne two irr ⟨0, ?_⟩
  rw [mul_zero]
  exact (algebraMap K L).injective (by rw [← this, map_zero])

theorem s_ne (irr : Irreducible (poly b d)) (hr : HasRoots (poly b d) u v) : u * v ≠ 0 := fun h => by
  have := (vieta hr).2
  rw [h, zero_pow two_ne_zero] at this
  exact d_ne irr ((algebraMap K L).injective (by rw [this, map_zero]))

/-- An element of `K` that is a square in `K` has all its square roots in `K`. -/
theorem root_mem {x : L} {a : K} (hx : x ^ 2 = algebraMap K L a) (ha : IsSquare a) :
    ∃ c : K, algebraMap K L c = x := by
  obtain ⟨e, rfl⟩ := ha
  rw [map_mul, ← sq] at hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h | h
  · exact ⟨e, h.symm⟩
  · exact ⟨-e, by rw [map_neg, h]⟩

/-- The four roots are different. -/
theorem numbered (two : (2 : K) ≠ 0) (irr : Irreducible (poly b d)) (hr : HasRoots (poly b d) u v) :
    Roots (poly b d) (α u v) := by
  have t := t_ne two irr hr
  have s := s_ne irr hr
  have two' : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K L)).mpr two
  have hu : u ≠ 0 := left_ne_zero_of_mul s
  have hv : v ≠ 0 := right_ne_zero_of_mul s
  have uu : u ≠ -u := fun h => mul_ne_zero two' hu (by linear_combination h)
  have vv : v ≠ -v := fun h => mul_ne_zero two' hv (by linear_combination h)
  have uv : u ≠ v := fun h => t (by rw [h]; ring)
  have uv' : u ≠ -v := fun h => t (by rw [h]; ring)
  have vu' : v ≠ -u := fun h => t (by rw [h]; ring)
  constructor
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp [α] at e ⊢ <;>
      first | exact uu e | exact uu e.symm | exact vv e | exact vv e.symm | exact uv e
            | exact uv e.symm | exact uv' e | exact uv' e.symm | exact vu' e | exact vu' e.symm
  · ext x
    rw [mem_rootSet, and_iff_right irr.ne_zero, ← eval_map_algebraMap, hr]
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg, Set.mem_range, Fin.exists_fin_succ, α]
    simp [eq_comm, or_assoc]

/-- The splitting field contains two such numbers `u` and `v`. -/
theorem exist (b d : K) [IsSplittingField K L (poly b d)] : ∃ u v : L, HasRoots (poly b d) u v := by
  have sp := IsSplittingField.splits L (poly b d)
  have mon := (poly_monic b d).map (algebraMap K L)
  have deg : ((poly b d).map (algebraMap K L)).natDegree = 4 := by
    rw [natDegree_map, poly_degree]
  obtain ⟨u, hu⟩ := sp.exists_eval_eq_zero (by
    rw [degree_eq_natDegree mon.ne_zero, deg]; decide)
  have hu : u ^ 4 + algebraMap K L b * u ^ 2 + algebraMap K L d = 0 := by simpa [poly] using hu
  have fac : (poly b d).map (algebraMap K L) =
      (X ^ 2 - C (u ^ 2)) * (X ^ 2 - C (-(algebraMap K L b + u ^ 2))) := by
    have hd : algebraMap K L d = -(u ^ 4 + algebraMap K L b * u ^ 2) := by linear_combination hu
    simp only [poly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, hd,
      C_neg, C_add, C_mul, C_pow]
    ring
  obtain ⟨v, hv⟩ := (sp.of_dvd mon.ne_zero ⟨_, fac.trans (mul_comm _ _)⟩).exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C (by norm_num)]; decide)
  have hv : v ^ 2 = -(algebraMap K L b + u ^ 2) := by simpa [sub_eq_zero] using hv
  refine ⟨u, v, fac.trans ?_⟩
  rw [← hv]
  simp only [C_pow]
  ring

/-! ### The action on the four roots -/

section Action

variable (h : Roots (poly b d) (α u v)) (σ : L ≃ₐ[K] L)

theorem opposite (i : Fin 4) : α u v (ν i) = -α u v i := by
  fin_cases i <;> simp [α, ν, Equiv.swap_apply_def]

/-- `σ(-u) = -σ(u)` and `σ(-v) = -σ(v)`. -/
theorem signs : toPerm h σ 1 = ν (toPerm h σ 0) ∧ toPerm h σ 3 = ν (toPerm h σ 2) := by
  constructor <;> apply h.inj <;> rw [opposite, acts h, acts h]
  · exact map_neg σ u
  · exact map_neg σ v

theorem at_u (i : Fin 4) : toPerm h σ 0 = i ↔ σ u = α u v i := by
  rw [← h.inj.eq_iff, acts h]; rfl

theorem at_v (i : Fin 4) : toPerm h σ 2 = i ↔ σ v = α u v i := by
  rw [← h.inj.eq_iff, acts h]; rfl

/-- Step 2. If `σ` fixes `uv`, it is the identity or a product of two disjoint exchanges. -/
theorem fixes_s (hs : u * v ≠ 0) (fix : σ (u * v) = u * v) : toPerm h σ ∈ V := by
  have hu : u ≠ 0 := left_ne_zero_of_mul hs
  have hv : v ≠ 0 := right_ne_zero_of_mul hs
  rw [map_mul] at fix
  refine in_V _ (signs h σ).1 (signs h σ).2 ?_ ?_ ?_ ?_ <;> rw [at_u, at_v] <;> intro e <;>
    rw [e] at fix
  · exact mul_left_cancel₀ hu fix
  · exact mul_left_cancel₀ (neg_ne_zero.mpr hu) (fix.trans (neg_mul_neg u v).symm)
  · exact mul_left_cancel₀ hv (fix.trans (mul_comm u v))
  · exact mul_left_cancel₀ (neg_ne_zero.mpr hv)
      (fix.trans ((mul_comm u v).trans (neg_mul_neg v u).symm))

include h in
/-- If `σ(u) = v`, then `σ(v) = ±u` and `σ(t) = -t`. -/
theorem turns (e : σ u = v) : (σ v = u ∨ σ v = -u) ∧ σ (u ^ 2 - v ^ 2) = -(u ^ 2 - v ^ 2) := by
  have h2 : σ v = u ∨ σ v = -u := by
    have := (two_left _ (signs h σ).1 (signs h σ).2).1 ((at_u h σ 2).mpr e)
    rwa [at_v, at_v] at this
  refine ⟨h2, ?_⟩
  rw [map_sub, map_pow, map_pow, e]
  rcases h2 with h2 | h2 <;> rw [h2] <;> ring

end Action

section Group

variable [IsSplittingField K L (poly b d)] (two : (2 : K) ≠ 0) (irr : Irreducible (poly b d))
  (h : Roots (poly b d) (α u v))

omit [IsSplittingField K L (poly b d)] in
include two irr in
theorem sep (L : Type*) [Field L] [Algebra K L] [IsSplittingField K L (poly b d)] :
    (poly b d).Separable := by
  obtain ⟨u, v, hr⟩ := exist (L := L) b d
  have h := numbered two irr hr
  classical
  refine (card_rootSet_eq_natDegree_iff_of_splits irr.ne_zero (IsSplittingField.splits L _)).mp ?_
  rw [poly_degree, ← Nat.card_eq_fintype_card, ← h.range, Nat.card_range_of_injective h.inj,
    Nat.card_fin]

include two irr in
theorem transitive (i j : Fin 4) : ∃ σ : L ≃ₐ[K] L, toPerm h σ i = j := by
  obtain ⟨σ, hσ⟩ := (Discriminant.irreducible_iff h (poly_monic b d) (sep two irr L)).mp irr i j
  exact ⟨σ, h.inj ((acts h σ i).trans hσ)⟩

include two irr in
theorem four : 4 ∣ Nat.card (group h) :=
  ⟨_, four_dvd _ fun i j => (transitive two irr h i j).imp' (toPerm h) fun σ e => ⟨⟨σ, rfl⟩, e⟩⟩

include two irr in
/-- Step 1. -/
theorem step1 : Nat.card (group h) = 4 ∨ Nat.card (group h) = 8 := by
  have le : Nat.card (group h) ≤ 8 := by
    rw [← count, ← Nat.card_eq_finsetCard]
    refine Nat.card_mono (Finset.finite_toSet _) ?_
    rintro _ ⟨σ, rfl⟩
    simpa using signs h σ
  have pos : 0 < Nat.card (group h) := Nat.card_pos
  have := four two irr h
  omega

include two irr in
/-- If the group has 4 elements, only the identity fixes a root; so an element is determined by the
image of one root. -/
theorem determined (card : Nat.card (group h) = 4) (i : Fin 4) {σ τ : L ≃ₐ[K] L}
    (e : toPerm h σ i = toPerm h τ i) : σ = τ := by
  have c : Nat.card (L ≃ₐ[K] L) = Nat.card (Fin 4) := by
    rw [Nat.card_congr (groupEquiv h).toEquiv, card, Nat.card_fin]
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero (by rw [c, Nat.card_fin]; decide)
  exact ((Nat.bijective_iff_surjective_and_card (fun σ : L ≃ₐ[K] L => toPerm h σ i)).mpr
    ⟨transitive two irr h i, c⟩).1 e

include two irr in
/-- Step 2. -/
theorem step2 (hr : HasRoots (poly b d) u v) (sq : IsSquare d) : group h = V := by
  obtain ⟨c, hc⟩ := root_mem (vieta hr).2.symm sq
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    exact fixes_s h σ (s_ne irr hr) (by rw [← hc, σ.commutes])
  · rw [card_V]; exact Nat.le_of_dvd Nat.card_pos (four two irr h)

include two irr in
/-- Step 3. -/
theorem step3 (hr : HasRoots (poly b d) u v) (sq : IsSquare (d * (b ^ 2 - 4 * d))) :
    IsCyclic (group h) ∧ Nat.card (group h) = 4 := by
  have ht := t_ne two irr hr
  have hs := s_ne irr hr
  have hu : u ≠ 0 := left_ne_zero_of_mul hs
  have hv : v ≠ 0 := right_ne_zero_of_mul hs
  -- `st` lies in `K`
  obtain ⟨c, hc⟩ : ∃ c : K, algebraMap K L c = u * v * (u ^ 2 - v ^ 2) := by
    refine root_mem ?_ sq
    rw [mul_pow, map_mul, t_sq hr, (vieta hr).2]
  -- `t`, `s` and `v` lie in `K(u)`
  have mu : u ∈ K⟮u⟯ := mem_adjoin_simple_self K u
  have mt : u ^ 2 - v ^ 2 ∈ K⟮u⟯ := by
    have e : u ^ 2 - v ^ 2 = u ^ 2 + u ^ 2 + algebraMap K L b := by rw [(vieta hr).1]; ring
    rw [e]
    exact add_mem (add_mem (pow_mem mu 2) (pow_mem mu 2)) (K⟮u⟯.algebraMap_mem b)
  have ms : u * v ∈ K⟮u⟯ := by
    have := div_mem (K⟮u⟯.algebraMap_mem c) mt
    rwa [hc, mul_div_cancel_right₀ _ ht] at this
  have mv : v ∈ K⟮u⟯ := by
    have := div_mem ms mu
    rwa [mul_div_cancel_left₀ _ hu] at this
  have top : K⟮u⟯ = ⊤ := by
    have gen := (isSplittingField_iff_intermediateField (K := K) (L := L)
      (p := poly b d)).mp inferInstance |>.2
    rw [← top_le_iff, ← gen, adjoin_le_iff, ← h.range]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [mu, neg_mem mu, mv, neg_mem mv]
  have root : Polynomial.aeval u (poly b d) = 0 := (mem_rootSet.mp (h.mem 0)).2
  have := IsSplittingField.finiteDimensional L (poly b d)
  have : IsGalois K L := IsGalois.of_separable_splitting_field (sep two irr L)
  have card : Nat.card (group h) = 4 := by
    rw [← Nat.card_congr (groupEquiv h).toEquiv, IsGalois.card_aut_eq_finrank, ← finrank_top', ← top,
      adjoin.finrank (Algebra.IsIntegral.isIntegral u),
      ← minpoly.eq_of_irreducible_of_monic irr root (poly_monic b d), poly_degree]
  -- the automorphism with `σ(u) = v`
  obtain ⟨σ, h0⟩ := transitive two irr h 0 2
  have e : σ u = v := (at_u h σ 2).mp h0
  have st : σ (u * v) = -(u * v) := by
    have fix : σ (u * v) * σ (u ^ 2 - v ^ 2) = u * v * (u ^ 2 - v ^ 2) := by
      rw [← map_mul, ← hc, σ.commutes]
    rw [(turns h σ e).2] at fix
    exact mul_right_cancel₀ ht (by linear_combination -fix)
  have e' : σ v = -u := by
    rw [map_mul, e] at st
    exact mul_left_cancel₀ hv (by linear_combination st)
  obtain ⟨-, -, -, c2, c4⟩ := cycle _ (signs h σ).1 (signs h σ).2 h0 ((at_v h σ 1).mpr e')
  have ord : orderOf (toPerm h σ) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using c2) (by simpa using c4)
  have mem : toPerm h σ ∈ group h := ⟨σ, rfl⟩
  exact ⟨isCyclic_of_orderOf_eq_card (⟨_, mem⟩ : group h) (by rw [Subgroup.orderOf_mk, ord, card]),
    card⟩

include two irr in
/-- Step 4. -/
theorem step4 (hr : HasRoots (poly b d) u v) (card : Nat.card (group h) = 4) :
    IsSquare d ∨ IsSquare (d * (b ^ 2 - 4 * d)) := by
  have := IsSplittingField.finiteDimensional L (poly b d)
  have : IsGalois K L := IsGalois.of_separable_splitting_field (sep two irr L)
  -- `ρ(u) = -u`, so `ρ(v) = -v`
  obtain ⟨ρ, r0⟩ := transitive two irr h 0 1
  have ru : ρ u = -u := (at_u h ρ 1).mp r0
  have rv : ρ v = -v := by
    rcases (two_left _ (signs h ρ).1 (signs h ρ).2).2 r0 with r2 | r2
    · have := determined two irr h card 2 (σ := ρ) (τ := 1) (by rw [r2, map_one]; rfl)
      rw [this, map_one] at r0
      exact absurd r0 (by decide)
    · exact (at_v h ρ 3).mp r2
  obtain ⟨σ, s0⟩ := transitive two irr h 0 2
  have su : σ u = v := (at_u h σ 2).mp s0
  obtain ⟨sv, st⟩ := turns h σ su
  -- the group consists of `1, ρ, σ, ρσ`
  have all (τ : L ≃ₐ[K] L) : τ = 1 ∨ τ = ρ ∨ τ = σ ∨ τ = ρ * σ := by
    have key {τ' : L ≃ₐ[K] L} {i : Fin 4} (h1 : toPerm h τ 0 = i) (h2 : τ' u = α u v i) : τ = τ' :=
      determined two irr h card 0 (h1.trans ((at_u h τ' i).mpr h2).symm)
    have : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases this (toPerm h τ 0) with e | e | e | e
    · exact Or.inl (key e rfl)
    · exact Or.inr (Or.inl (key e ru))
    · exact Or.inr (Or.inr (Or.inl (key e su)))
    · exact Or.inr (Or.inr (Or.inr (key e ((congrArg ρ su).trans rv))))
  -- what `ρ` and `σ` fix lies in `K`, and its square is a square in `K`
  have descend {x : L} {a : K} (hx : x ^ 2 = algebraMap K L a) (h1 : ρ x = x) (h2 : σ x = x) :
      IsSquare a := by
    obtain ⟨c, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr fun τ => by
      rcases all τ with rfl | rfl | rfl | rfl
      · rfl
      · exact h1
      · exact h2
      · exact (congrArg ρ h2).trans h1
    exact ⟨c, (algebraMap K L).injective (by rw [← hx, map_mul, sq])⟩
  have rs : ρ (u * v) = u * v := by rw [map_mul, ru, rv, neg_mul_neg]
  have rt : ρ (u ^ 2 - v ^ 2) = u ^ 2 - v ^ 2 := by
    rw [map_sub, map_pow, map_pow, ru, rv, neg_sq, neg_sq]
  rcases sv with sv | sv
  · exact Or.inl (descend (vieta hr).2.symm rs (by rw [map_mul, su, sv, mul_comm]))
  · refine Or.inr (descend (x := u * v * (u ^ 2 - v ^ 2)) ?_ (by rw [map_mul, rs, rt]) ?_)
    · rw [mul_pow, map_mul, t_sq hr, (vieta hr).2]
    · rw [map_mul, st, map_mul, su, sv]; ring

end Group

/-! ### Step 5 -/

/-- Eisenstein's criterion for monic polynomials of degree 4 over `ℤ`, and the passage to `ℚ`. -/
theorem eisenstein {p : ℕ} (hp : p.Prime) (f : ℤ[X]) (mon : f.Monic) (deg : f.natDegree = 4)
    (h : ∀ i < 4, (p : ℤ) ∣ f.coeff i) (h0 : ¬ (p : ℤ) ^ 2 ∣ f.coeff 0) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine (mon.irreducible_iff_irreducible_map_fraction_map).mp ?_
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(p : ℤ)})
  · exact (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  · rw [mon.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => prime.not_isUnit (isUnit_of_dvd_one h)
  · intro i hi
    rw [Ideal.mem_span_singleton]
    exact h i (by rw [← deg]; exact coe_lt_degree.mp hi)
  · rw [← natDegree_pos_iff_degree_pos, deg]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h0
  · exact mon.isPrimitive

theorem irreducible_one : Irreducible (poly (-5 : ℚ) 5) := by
  have := eisenstein (p := 5) (by norm_num) (poly (-5) 5) (poly_monic _ _) (poly_degree _ _)
    (by intro i hi; interval_cases i <;> simp [poly, coeff_X_pow])
    (by simp [poly])
  simpa only [map_poly, map_neg, map_ofNat, map_zero] using this

theorem irreducible_two : Irreducible (poly (0 : ℚ) (-2)) := by
  have := eisenstein (p := 2) (by norm_num) (poly 0 (-2)) (poly_monic _ _) (poly_degree _ _)
    (by intro i hi; interval_cases i <;> simp [poly, coeff_X_pow])
    (by simp [poly])
  simpa only [map_poly, map_neg, map_ofNat, map_zero] using this

/-- Here `x` is replaced by `x + 1`. -/
theorem irreducible_three : Irreducible (poly (0 : ℚ) 1) := by
  rw [ReductionTests.shift _ 1]
  have e : (poly (0 : ℚ) 1).comp (X + C 1) =
      (X ^ 4 + C 4 * X ^ 3 + C 6 * X ^ 2 + C 4 * X + C 2 : ℤ[X]).map (algebraMap ℤ ℚ) := by
    simp [poly]; ring
  rw [e]
  refine eisenstein (p := 2) (by norm_num) _ (by monicity!) (by compute_degree!) ?_ ?_
  · intro i hi
    interval_cases i <;> simp [coeff_X_pow, coeff_X, coeff_C, -eq_intCast]
  · simp [-eq_intCast]

/-- Parts (a) and (b). -/
theorem general (two : (2 : K) ≠ 0) (irr : Irreducible (poly b d))
    [IsSplittingField K L (poly b d)] (h : Roots (poly b d) (α u v)) (hr : HasRoots (poly b d) u v) :
    (Nat.card (group h) = 4 ∨ Nat.card (group h) = 8) ∧
    (IsSquare d → group h = V) ∧
    (IsSquare (d * (b ^ 2 - 4 * d)) → IsCyclic (group h) ∧ Nat.card (group h) = 4) ∧
    (¬ IsSquare d → ¬ IsSquare (d * (b ^ 2 - 4 * d)) → Nat.card (group h) = 8) :=
  ⟨step1 two irr h, step2 two irr h hr, step3 two irr h hr, fun h1 h2 =>
    (step1 two irr h).resolve_left fun card => (step4 two irr h hr card).elim h1 h2⟩

/-- `x.fld.equation.biquadratic.solution`. -/
theorem main :
    -- (a) and (b)
    (∀ {K L : Type*} [Field K] [Field L] [Algebra K L] (b d : K), (2 : K) ≠ 0 →
      Irreducible (poly b d) → ∀ [IsSplittingField K L (poly b d)],
      (∃ u v : L, HasRoots (poly b d) u v) ∧ ∀ u v : L, HasRoots (poly b d) u v →
        ∃ h : Roots (poly b d) ![u, -u, v, -v],
          (Nat.card (group h) = 4 ∨ Nat.card (group h) = 8) ∧
          (IsSquare d → ∀ π, π ∈ group h ↔ π = 1 ∨ π = swap 0 1 * swap 2 3 ∨
            π = swap 0 2 * swap 1 3 ∨ π = swap 0 3 * swap 1 2) ∧
          (IsSquare (d * (b ^ 2 - 4 * d)) → IsCyclic (group h) ∧ Nat.card (group h) = 4) ∧
          (¬ IsSquare d → ¬ IsSquare (d * (b ^ 2 - 4 * d)) → Nat.card (group h) = 8)) ∧
    -- (c)
    (∀ {L : Type*} [Field L] [Algebra ℚ L] (u v : L),
      (Irreducible (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]) ∧
        ∀ [IsSplittingField ℚ L (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X])],
          HasRoots (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]) u v →
          ∃ h : Roots (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]) ![u, -u, v, -v],
            IsCyclic (group h) ∧ Nat.card (group h) = 4) ∧
      (Irreducible (X ^ 4 - 2 : ℚ[X]) ∧ ∀ [IsSplittingField ℚ L (X ^ 4 - 2 : ℚ[X])],
          HasRoots (X ^ 4 - 2 : ℚ[X]) u v →
          ∃ h : Roots (X ^ 4 - 2 : ℚ[X]) ![u, -u, v, -v], Nat.card (group h) = 8) ∧
      (Irreducible (X ^ 4 + 1 : ℚ[X]) ∧ ∀ [IsSplittingField ℚ L (X ^ 4 + 1 : ℚ[X])],
          HasRoots (X ^ 4 + 1 : ℚ[X]) u v →
          ∃ h : Roots (X ^ 4 + 1 : ℚ[X]) ![u, -u, v, -v],
            ∀ π, π ∈ group h ↔ π = 1 ∨ π = swap 0 1 * swap 2 3 ∨
              π = swap 0 2 * swap 1 3 ∨ π = swap 0 3 * swap 1 2)) := by
  refine ⟨fun {K L} _ _ _ b d two irr _ => ⟨exist b d, fun u v hr => ?_⟩, fun {L} _ _ u v => ?_⟩
  · have h := numbered two irr hr
    obtain ⟨h1, h2, h3, h4⟩ := general two irr h hr
    exact ⟨h, h1, fun sq π => by exact h2 sq ▸ mem_V, h3, h4⟩
  · have e1 : (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]) = poly (-5) 5 := by simp only [poly, C_neg, C_ofNat]; ring
    have e2 : (X ^ 4 - 2 : ℚ[X]) = poly 0 (-2) := by simp only [poly, C_neg, C_ofNat, C_0]; ring
    have e3 : (X ^ 4 + 1 : ℚ[X]) = poly 0 1 := by simp [poly]
    rw [e1, e2, e3]
    have neg {x : ℚ} (hx : x < 0) : ¬ IsSquare x := fun ⟨y, hy⟩ => by nlinarith [mul_self_nonneg y]
    refine ⟨⟨irreducible_one, fun hr => ?_⟩, ⟨irreducible_two, fun hr => ?_⟩,
      ⟨irreducible_three, fun hr => ?_⟩⟩
    · have h := numbered two_ne_zero irreducible_one hr
      exact ⟨h, (general two_ne_zero irreducible_one h hr).2.2.1 ⟨5, by norm_num⟩⟩
    · have h := numbered two_ne_zero irreducible_two hr
      exact ⟨h, (general two_ne_zero irreducible_two h hr).2.2.2 (neg (by norm_num))
        (neg (by norm_num))⟩
    · have h := numbered two_ne_zero irreducible_three hr
      exact ⟨h, fun π =>
        (general two_ne_zero irreducible_three h hr).2.1 ⟨1, by norm_num⟩ ▸ mem_V⟩

end

end Arche.Lessons.Next.N3Equation.Biquadratic
