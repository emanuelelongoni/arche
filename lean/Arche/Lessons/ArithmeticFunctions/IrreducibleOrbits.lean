import Mathlib

noncomputable section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
namespace Arche.Lessons.ArithmeticFunctions.IrreducibleOrbits

variable (F : Type*) [Field F] [Fintype F]
local notation "q" => Fintype.card F

def M (d : ℕ) : Finset F[X] :=
  let e := (monicEquivDegreeLT (R := F) d).trans (degreeLTEquiv F d).toEquiv
  letI := Fintype.ofEquiv _ e.symm
  univ.map (Function.Embedding.subtype (fun P : F[X] => P.Monic ∧ P.natDegree = d))

@[simp] lemma memM (d : ℕ) (P : F[X]) : P ∈ M F d ↔ P.Monic ∧ P.natDegree = d := by
  simp [M]

lemma cardM (d : ℕ) : (M F d).card = q ^ d := by
  let := Fintype.ofEquiv _ ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv).symm
  unfold M
  rw [card_map, card_univ, Fintype.card_congr
    ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv)]
  simp

def I (d : ℕ) := (M F d).filter Irreducible
def N (d : ℕ) := (I F d).card

@[simp] lemma memI (d : ℕ) (P : F[X]) :
    P ∈ I F d ↔ (P.Monic ∧ P.natDegree = d) ∧ Irreducible P := by simp [I]

lemma finiteI (d : ℕ) :
    {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P}.Finite ∧
    N F d = Set.ncard {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P} := by
  have h : {P : F[X] | (P.Monic ∧ P.natDegree = d) ∧ Irreducible P} = ↑(I F d) :=
    Set.ext fun P => (memI F d P).symm
  rw [h, Set.ncard_coe_finset]
  exact ⟨(I F d).finite_toSet, rfl⟩

open Function IntermediateField
local notation "Ω" => AlgebraicClosure F
local notation "ι" => algebraMap F Ω
def S := FiniteField.frobeniusAlgHom F Ω
def D (x : Ω) := minimalPeriod (S F) x
def K (n : ℕ) := (X ^ q ^ n - X : Polynomial Ω).roots.toFinset

lemma iterateS (x : Ω) (n : ℕ) : (S F)^[n] x = x ^ q ^ n := by
  rw [show ⇑(S F) = (· ^ q) from rfl, pow_iterate]

lemma memK {n : ℕ} (hn : 0 < n) (x : Ω) :
    x ∈ K F n ↔ (S F)^[n] x = x := by
  rw [K, Multiset.mem_toFinset, mem_roots (X_pow_sub_X_ne_zero
    (one_lt_pow₀ Fintype.one_lt_card hn.ne')), IsRoot, eval_sub, eval_pow, eval_X,
    sub_eq_zero, iterateS]

lemma cardK {n : ℕ} (hn : 0 < n) : (K F n).card = q ^ n := by
  have zero : (q : Ω) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg ι (Nat.cast_card_eq_zero F)
  have sep : (X ^ q ^ n - X : Polynomial Ω).Separable := by
    simp [separable_def, derivative_pow, zero, zero_pow hn.ne']
    exact ⟨0, -1, by simp⟩
  rw [K, Multiset.toFinset_card_of_nodup (nodup_roots sep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_X_pow_sub_X (one_lt_pow₀ Fintype.one_lt_card hn.ne')]

-- Step 1. Locate x in the finite simple extension, then take its least return time.
lemma positive (x : Ω) : 0 < D F x := by
  let E := F⟮x⟯
  let : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let := Module.finite_of_finite F (M := E)
  let := Fintype.ofFinite E
  let y : E := ⟨x, mem_adjoin_simple_self F x⟩
  apply IsPeriodicPt.minimalPeriod_pos (Module.finrank_pos (R := F) (M := E))
  change (S F)^[Module.finrank F E] x = x
  rw [iterateS, ← Module.card_eq_pow_finrank]
  exact congrArg (fun z : E => (z : Ω)) (FiniteField.pow_card y)

lemma returns (x : Ω) (n : ℕ) : (S F)^[n] x = x ↔ D F x ∣ n := by
  constructor
  · intro h
    rw [← iterate_mod_minimalPeriod_eq] at h
    exact Nat.dvd_of_mod_eq_zero (IsPeriodicPt.eq_zero_of_lt_minimalPeriod h
      (Nat.mod_lt n (positive F x)))
  · rintro ⟨j, rfl⟩
    exact (isPeriodicPt_minimalPeriod (S F) x).mul_const j

def orbit (x : Ω) := (Finset.range (D F x)).image (fun i => (S F)^[i] x)

lemma cardOrbit (x : Ω) : (orbit F x).card = D F x := by
  rw [orbit, card_image_of_injOn, card_range]
  intro i hi j hj eq
  have cancel (a b : ℕ) (lt : a < b) (hb : b < D F x)
      (e : (S F)^[a] x = (S F)^[b] x) : False := by
    have r : (S F)^[b-a] x = x := by
      apply (show Injective (S F) from (S F).injective).iterate a
      rw [← iterate_add_apply, Nat.add_sub_of_le lt.le, e]
    exact (not_le_of_gt (show b-a < D F x by omega))
      (Nat.le_of_dvd (by omega) ((returns F x _).mp r))
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun h => cancel j i h a eq.symm)
    (le_of_not_gt fun h => cancel i j h b eq)

lemma inOrbit (x : Ω) (i : ℕ) : (S F)^[i] x ∈ orbit F x :=
  mem_image.mpr ⟨i % D F x, mem_range.mpr (Nat.mod_lt _ (positive F x)),
    iterate_mod_minimalPeriod_eq⟩

-- Step 2. Frobenius permutes the factors, hence fixes all coefficients.
lemma fixed (c : Ω) (hc : S F c = c) : c ∈ Set.range ι := by
  have sub : univ.image ι ⊆ K F 1 := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    rw [memK F (by decide), iterate_one]
    exact (S F).commutes a
  have eq := eq_of_subset_of_card_le sub (by
    rw [cardK F (by decide), card_image_of_injective _ (ι).injective, card_univ, pow_one])
  have h : c ∈ K F 1 := (memK F (by decide) _).mpr hc
  rw [← eq] at h
  obtain ⟨a, _, ha⟩ := mem_image.mp h
  exact ⟨a, ha⟩

def B (x : Ω) : Polynomial Ω := ∏ y ∈ orbit F x, (X - C y)

lemma descend (x : Ω) : ∃ P : F[X], P.map ι = B F x := by
  have perm : (orbit F x).image (S F) = orbit F x := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      simpa only [iterate_succ_apply'] using inOrbit F x (i+1)
    · rw [card_image_of_injective _ (show Injective (S F) from (S F).injective)]
  have e : (B F x).map (S F).toRingHom = B F x := by
    unfold B
    rw [Polynomial.map_prod]
    conv => rhs; arg 1; rw [← perm]
    rw [prod_image (show Injective (S F) from (S F).injective).injOn]
    simp
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  apply fixed
  simpa only [coeff_map] using! congrArg (fun p : Polynomial Ω => p.coeff n) e

def px (x : Ω) := (descend F x).choose
lemma spec (x : Ω) : (px F x).map ι = B F x := (descend F x).choose_spec
lemma monic (x : Ω) : (px F x).Monic := by
  rw [← monic_map_iff (f := ι), spec]
  exact monic_prod_X_sub_C id _
lemma deg (x : Ω) : (px F x).natDegree = D F x := by
  rw [← natDegree_map (f := ι), spec, B, natDegree_prod_of_monic]
  · simp [cardOrbit]
  · exact fun _ _ => monic_X_sub_C _
lemma rootsPx (x y : Ω) : aeval y (px F x) = 0 ↔ y ∈ orbit F x := by
  rw [aeval_def, ← eval_map, spec, B, eval_prod]
  simp [prod_eq_zero_iff, sub_eq_zero]

lemma propagate (P : F[X]) (y : Ω) (hy : aeval y P = 0) (i : ℕ) :
    aeval ((S F)^[i] y) P = 0 := by
  induction i with
  | zero => exact hy
  | succ i ih => rw [iterate_succ_apply', aeval_algHom_apply, ih, map_zero]

lemma irr (x : Ω) : Irreducible (px F x) := by
  rw [(monic F x).irreducible_iff_natDegree]
  refine ⟨fun e => ?_, fun A B ha hb e => ?_⟩
  · have h := positive F x
    rw [← deg, e, natDegree_one] at h
    omega
  by_cases az : A.natDegree = 0
  · exact Or.inl az
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero Ω A
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero az)).ne'
  have hyx : y ∈ orbit F x := (rootsPx F x y).mp (by rw [← e, map_mul, hy, zero_mul])
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hyx
  have hx := propagate F A _ hy (D F x - i)
  rw [← iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi).le,
    show (S F)^[D F x] x = x from iterate_minimalPeriod] at hx
  have bound := card_le_degree_of_subset_roots (p := A.map ι) (Z := orbit F x) fun z hz => by
    change z ∈ orbit F x at hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    rw [mem_roots (map_ne_zero ha.ne_zero), IsRoot, eval_map, ← aeval_def]
    exact propagate F A x hx j
  rw [cardOrbit, natDegree_map] at bound
  have sum := deg F x
  rw [← e, natDegree_mul ha.ne_zero hb.ne_zero] at sum
  omega

-- Step 3. Monic irreducibles with a common root coincide.
lemma identify {P : F[X]} (hm : P.Monic) (hi : Irreducible P) (x : Ω)
    (hx : aeval x P = 0) : P = px F x := by
  have self : aeval x (px F x) = 0 := (rootsPx F x x).mpr (inOrbit F x 0)
  exact (minpoly.eq_of_irreducible_of_monic hi hx hm).trans
    (minpoly.eq_of_irreducible_of_monic (irr F x) self (monic F x)).symm

lemma fiber {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    #{x ∈ K F n | D F x = d} = d * N F d := by
  let T := (K F n).filter (fun x => D F x = d)
  have maps (x) (hx : x ∈ T) : px F x ∈ I F d :=
    (memI F _ _).mpr ⟨⟨monic F x, (deg F x).trans (mem_filter.mp hx).2⟩, irr F x⟩
  have each (P) (hp : P ∈ I F d) : #{x ∈ T | px F x = P} = d := by
    obtain ⟨⟨hm, he⟩, hi⟩ := (memI F _ _).mp hp
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P (degree_pos_of_irreducible hi).ne'
    have eq := identify F hm hi y hy
    have dy : D F y = d := by rw [← deg, ← eq, he]
    have seteq : T.filter (fun x => px F x = P) = orbit F y := by
      ext x
      rw [mem_filter]
      constructor
      · rintro ⟨_, hx⟩
        rw [← rootsPx, ← eq, ← hx]
        exact (rootsPx F x x).mpr (inOrbit F x 0)
      · intro hx
        have root : aeval x P = 0 := by rw [eq, rootsPx]; exact hx
        have ex := identify F hm hi x root
        have dx : D F x = d := by rw [← deg, ← ex, he]
        exact ⟨mem_filter.mpr ⟨(memK F hn x).mpr ((returns F x n).mpr (dx.symm ▸ hd)), dx⟩,
          ex.symm⟩
    rw [seteq, cardOrbit, dy]
  have e := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at e
  rw [← show (∑ P ∈ I F d, #{x ∈ T | px F x = P}) = T.card from e,
    sum_congr rfl each]
  simp [N, mul_comm]

lemma divisorCount (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * N F d) = q ^ n := by
  have maps (x) (hx : x ∈ K F n) : D F x ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨(returns F x n).mp ((memK F hn x).mp hx), hn.ne'⟩
  have e := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, cardK F hn] at e
  exact (sum_congr rfl fun _ hd => (fiber F hn (Nat.mem_divisors.mp hd).1).symm).trans e

/-- nt.functions.irreducible-count.proof-orbits-of-roots. Divisor count, integer inversion and rational formula. -/
theorem formula (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * N F d) = q ^ n ∧
    (n : ℤ) * N F n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (q : ℤ) ^ (n / d) ∧
    (N F n : ℚ) = 1 / (n : ℚ) *
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (q : ℚ) ^ (n / d) := by
  have h : ∀ m : ℕ, m > 0 → (m.divisors.sum (fun d : ℕ => (d : ℤ) * N F d)) = (q : ℤ) ^ m := by
    intro m hm
    exact_mod_cast divisorCount F m hm
  have e := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h n hn
  simp only [Int.cast_id] at e
  rw [Nat.sum_divisorsAntidiagonal (fun d j => ArithmeticFunction.moebius d * (q : ℤ) ^ j)] at e
  refine ⟨divisorCount F n hn, e.symm, ?_⟩
  rw [one_div, ← div_eq_inv_mul, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast e.symm

end Arche.Lessons.ArithmeticFunctions.IrreducibleOrbits



