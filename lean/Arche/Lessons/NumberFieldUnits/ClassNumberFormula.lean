import Arche.Lessons.NumberFieldUnits.ClassNumberJacobi
import Arche.Lessons.NumberFieldUnits.ClassNumberSeries
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.Tactic

/-! nt.units.class-number-formula.proof. The steps are in the files `ClassNumberLattice` and
`ClassNumberIdeals` (step 1), `ClassNumberDivisors` (step 2), `ClassNumberSeries` (step 3 and the
convergence in step 4) and `ClassNumberJacobi` (the arithmetic of step 4). -/

open Filter Topology NumberField Real Ideal
open scoped NumberTheorySymbols
noncomputable section
namespace Arche.Lessons.NumberFieldUnits.ClassNumberFormula
open ClassNumberDivisors (IsSplitting)
open ClassNumberIdeals (idealCount)

/-! ### The function `χ` -/

lemma primeMap {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {P : Ideal A} (h : P.IsPrime) :
    (P.map (e : A →+* B)).IsPrime := by
  rw [Ideal.map_comap_of_equiv]
  exact h.comap _

/-- `χ` depends only on the ring up to isomorphism. -/
lemma transfer {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {χ : ℕ → ℤ}
    (h : IsSplitting A χ) : IsSplitting B χ := by
  have sp (p : ℕ) : span {(p : A)} = (span {(p : B)}).map (e.symm : B →+* A) := by
    rw [map_span, Set.image_singleton, map_natCast]
  refine ⟨h.one, h.mul, fun p hp => ?_, fun p hp hP => ?_, fun p hp => ?_⟩
  · rintro ⟨P, Q, hP, hQ, ne, eq⟩
    refine h.split p hp ⟨P.map (e.symm : B →+* A), Q.map (e.symm : B →+* A), primeMap e.symm ‹_›,
      primeMap e.symm ‹_›, fun c => ne ?_, by rw [sp, eq, Ideal.map_mul]⟩
    have := congrArg (Ideal.map (e : A →+* B)) c
    simpa [Ideal.map_map] using this
  · exact h.inert p hp (by rw [sp]; exact primeMap e.symm ‹_›)
  · rintro ⟨P, hP, eq⟩
    exact h.ramified p hp ⟨P.map (e.symm : B →+* A), primeMap e.symm ‹_›, by rw [sp, eq, Ideal.map_pow]⟩

section
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Module.Free ℤ A] [Module.Finite ℤ A]

lemma chi_bound (rk : Module.finrank ℤ A = 2) {χ : ℕ → ℤ} (h : IsSplitting A χ) {n : ℕ}
    (hn : n ≠ 0) : |χ n| ≤ 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => rw [h.one]; decide
  | prime p hp =>
    rcases ClassNumberDivisors.cases (A := A) rk hp with ⟨P, Q, hP, hQ, ne, e, -, -⟩ | hP | ⟨P, hP, e, -⟩
    · rw [h.split p hp ⟨P, Q, hP, hQ, ne, e⟩]; decide
    · rw [h.inert p hp hP]; decide
    · rw [h.ramified p hp ⟨P, hP, e⟩]; decide
  | mul x y hx hy =>
    rw [h.mul, abs_mul]
    have h1 := hx (left_ne_zero_of_mul hn)
    have h2 := hy (right_ne_zero_of_mul hn)
    nlinarith [abs_nonneg (χ x), abs_nonneg (χ y)]

/-- There is such a function `χ`: the three cases at a prime exclude one another. -/
lemma chi_exists (rk : Module.finrank ℤ A = 2) : ∃ χ : ℕ → ℤ, IsSplitting A χ := by
  classical
  let v : ℕ → ℤ := fun p => if (span {(p : A)}).IsPrime then -1 else
    if ∃ P : Ideal A, P.IsPrime ∧ span {(p : A)} = P^2 then 0 else 1
  have p0 {p : ℕ} (hp : p.Prime) : span {(p : A)} ≠ 0 := by
    intro h
    have := ClassNumberDivisors.norm_natCast (A := A) rk p
    rw [h, zero_eq_bot, absNorm_bot] at this
    exact pow_ne_zero 2 hp.ne_zero this.symm
  -- a product of two prime ideals is not prime
  have np {p : ℕ} (hp : p.Prime) {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime)
      (e : span {(p : A)} = P*Q) : ¬ (span {(p : A)}).IsPrime := by
    intro h
    have irr := (Ideal.prime_of_isPrime (p0 hp) h).irreducible
    rw [e] at irr
    rcases irr.isUnit_or_isUnit rfl with u | u
    · exact hP.ne_top (isUnit_iff.mp u)
    · exact hQ.ne_top (isUnit_iff.mp u)
  refine ⟨fun n => if n = 0 then 0 else (n.primeFactorsList.map v).prod, by simp, ?_, ?_, ?_, ?_⟩
  · intro m n
    by_cases m0 : m = 0
    · simp [m0]
    by_cases n0 : n = 0
    · simp [n0]
    simp only [m0, n0, mul_eq_zero, or_self, ite_false]
    rw [((Nat.perm_primeFactorsList_mul m0 n0).map v).prod_eq, List.map_append, List.prod_append]
  · rintro p hp ⟨P, Q, hP, hQ, ne, e⟩
    have n2 : ¬ ∃ P' : Ideal A, P'.IsPrime ∧ span {(p : A)} = P'^2 := by
      rintro ⟨P', hP', e'⟩
      have P0 : P ≠ 0 := by rintro rfl; exact p0 hp (by rw [e, zero_mul])
      have Q0 : Q ≠ 0 := by rintro rfl; exact p0 hp (by rw [e, mul_zero])
      have P0' : P' ≠ 0 := by rintro rfl; exact p0 hp (by rw [e']; simp)
      have irr' := (Ideal.prime_of_isPrime P0' hP').irreducible
      have aux {X : Ideal A} (X0 : X ≠ 0) (hX : X.IsPrime) (d : X ∣ P'^2) : X = P' := by
        have pX := Ideal.prime_of_isPrime X0 hX
        exact associated_iff_eq.mp ((pX.irreducible.dvd_irreducible_iff_associated irr').mp
          (pX.dvd_of_dvd_pow d))
      exact ne ((aux P0 hP (by rw [← e', e]; exact dvd_mul_right _ _)).trans
        (aux Q0 hQ (by rw [← e', e]; exact dvd_mul_left _ _)).symm)
    simp [hp.ne_zero, Nat.primeFactorsList_prime hp, v, np hp hP hQ e, n2]
  · intro p hp hP
    simp [hp.ne_zero, Nat.primeFactorsList_prime hp, v, hP]
  · rintro p hp ⟨P, hP, e⟩
    have n1 := np hp hP hP (by rw [e, sq])
    have ex : ∃ P : Ideal A, P.IsPrime ∧ span {(p : A)} = P^2 := ⟨P, hP, e⟩
    simp only [hp.ne_zero, ite_false, Nat.primeFactorsList_prime hp, v, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, n1, ex, ite_true, mul_one]
end

/-! ### The formula for the ring `ℤ[ω]` -/
section ring
variable {a D : ℤ} [IsDedekindDomain (QuadraticAlgebra ℤ a D)]
local notation "R" => QuadraticAlgebra ℤ a D

/-- The number of units: `4` for `D = -4`, `6` for `D = -3`, and `2` otherwise. -/
lemma unitCount (h : D^2 + 4*a = D) (neg : D < 0) :
    Nat.card Rˣ = if D = -4 then 4 else if D = -3 then 6 else 2 := by
  classical
  have unit (x : R) : IsUnit x ↔ (2*x.re + D*x.im)^2 - D*x.im^2 = 4 := by
    have n4 : 4*QuadraticAlgebra.norm x = (2*x.re + D*x.im)^2 - D*x.im^2 := by
      rw [QuadraticAlgebra.norm_def]; linear_combination (-x.im^2)*h
    have := ClassNumberIdeals.norm_nonneg (a := a) (b := D) (by rw [h]; exact neg) x
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff, ← n4]
    omega
  have eq : Nat.card Rˣ = Nat.card {x : R // IsUnit x} := by
    refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨u, u.isUnit⟩) ⟨fun u v h => ?_, fun x => ?_⟩)
    · exact Units.ext (congrArg Subtype.val h)
    · obtain ⟨u, hu⟩ := x.2
      exact ⟨u, Subtype.ext hu⟩
  have D3 : D ≤ -3 := by
    have : D^2 % 4 = 0 ∨ D^2 % 4 = 1 := by
      rcases Int.emod_two_eq_zero_or_one D with e | e
      · left; rw [show D = 2*(D/2) by omega, mul_pow]; norm_num
      · right; rw [show D = 2*(D/2)+1 by omega]; ring_nf; omega
    omega
  rw [eq]
  split_ifs with h4 h3
  · subst h4
    refine (Nat.subtype_card ({⟨1, 0⟩, ⟨-1, 0⟩, ⟨2, 1⟩, ⟨-2, -1⟩} :
      Finset (QuadraticAlgebra ℤ a (-4)))
      (fun x => ?_)).trans ?_
    · rw [unit]
      simp only [Finset.mem_insert, Finset.mem_singleton, QuadraticAlgebra.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> norm_num
      · obtain ⟨z, y⟩ := x
        intro e
        simp only at e ⊢
        have b1 : y ≤ 1 := by nlinarith [sq_nonneg (2*z + -4*y)]
        have b2 : -1 ≤ y := by nlinarith [sq_nonneg (2*z + -4*y)]
        have c1 : z ≤ 4 := by nlinarith
        have c2 : -4 ≤ z := by nlinarith
        interval_cases y <;> interval_cases z <;> simp_all
    · rfl
  · subst h3
    refine (Nat.subtype_card ({⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨-1, -1⟩, ⟨-2, -1⟩} :
      Finset (QuadraticAlgebra ℤ a (-3)))
      (fun x => ?_)).trans ?_
    · rw [unit]
      simp only [Finset.mem_insert, Finset.mem_singleton, QuadraticAlgebra.ext_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          rw [h1, h2] <;> norm_num
      · obtain ⟨z, y⟩ := x
        intro e
        simp only at e ⊢
        have b1 : y ≤ 1 := by nlinarith [sq_nonneg (2*z + -3*y)]
        have b2 : -1 ≤ y := by nlinarith [sq_nonneg (2*z + -3*y)]
        have c1 : z ≤ 4 := by nlinarith
        have c2 : -4 ≤ z := by nlinarith
        interval_cases y <;> interval_cases z <;> simp_all
    · rfl
  · rw [Nat.subtype_card ({1, -1} : Finset R) (fun x => ?_)]
    · rw [Finset.card_pair]
      intro e
      have := congrArg QuadraticAlgebra.re e
      rw [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at this
      omega
    · rw [QuadraticAlgebra.Int.isUnit_iff_eq_one_or_neg_one
        (by change D^2 + 4*a < -4; omega)]
      simp

/-- Steps 1 to 3: `∑ χ(n) n^(-s) → 2πh/(w√|D|)`. -/
lemma ringLimit [Fintype (ClassGroup R)] (h : D^2 + 4*a = D) (neg : D < 0) {χ : ℕ → ℤ}
    (hχ : IsSplitting R χ) :
    (∀ s : ℝ, 1 < s → Summable fun n : ℕ => (χ n : ℝ)/(n:ℝ)^s) ∧
    Tendsto (fun s : ℝ => ∑' n : ℕ, (χ n : ℝ)/(n:ℝ)^s) (𝓝[>] 1)
      (𝓝 (2*π*Fintype.card (ClassGroup R)/(Nat.card Rˣ*√|(D:ℝ)|))) := by
  have rk := QuadraticAlgebra.finrank_eq_two a D
  -- the value at `0` plays no role
  let f : ℕ → ℂ := fun n => if n = 0 then 0 else (χ n : ℂ)
  have fb (n : ℕ) : ‖f n‖ ≤ 1 := by
    by_cases n0 : n = 0
    · simp [f, n0]
    · have := chi_bound rk hχ n0
      simp only [f, n0, ite_false, Complex.norm_intCast]
      exact_mod_cast this
  have term (s : ℝ) (hs : 1 < s) (n : ℕ) :
      LSeries.term f s n = (((χ n : ℝ)/(n:ℝ)^s : ℝ) : ℂ) := by
    by_cases n0 : n = 0
    · simp [n0, Real.zero_rpow (by linarith : s ≠ 0)]
    · rw [LSeries.term_of_ne_zero n0]
      simp only [f, n0, ite_false]
      push_cast
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
  have ev (s : ℝ) (hs : 1 < s) :
      LSeries f s = ((∑' n : ℕ, (χ n : ℝ)/(n:ℝ)^s : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr (term s hs)
  constructor
  · intro s hs
    have := LSeriesSummable_of_bounded_of_one_lt_re (f := f) (m := 1) (s := s) (fun n _ => fb n)
      (by simpa using hs)
    rw [LSeriesSummable, show LSeries.term f s = fun n => (((χ n : ℝ)/(n:ℝ)^s : ℝ) : ℂ) from
      funext (term s hs)] at this
    exact Complex.summable_ofReal.mp this
  obtain ⟨C, hC⟩ := ClassNumberIdeals.idealSum (a := a) (b := D) (by rw [h]; exact neg)
  rw [h, show (-(D:ℝ)) = |(D:ℝ)| from
    (abs_of_neg (by exact_mod_cast neg)).symm] at hC
  set c : ℝ := 2*π*Fintype.card (ClassGroup R)/(Nat.card Rˣ*√|(D:ℝ)|) with hc
  have lim := ClassNumberSeries.limit (fun n => (idealCount R n : ℂ)) f c C fb (fun n n0 => by
      have := ClassNumberDivisors.divisorSum rk hχ n0
      have := congrArg (Int.cast : ℤ → ℂ) this
      push_cast at this
      rw [this]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp [f, (Nat.pos_of_mem_divisors hd).ne'])
    (fun N => by
      have := hC N
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at this
      push_cast at this ⊢
      exact this)
  rw [← tendsto_ofReal_iff ]
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using ev s hs
end ring

/-! ### The statement for a number field -/

/-- nt.units.class-number-formula.proof. Let `K` be an imaginary quadratic field with discriminant
`D`, class number `h` and `w` roots of unity, and let `χ` be the multiplicative function whose value
at a prime is given by its splitting. Then `∑ χ(n) n^(-s) → 2πh/(w√|D|)` for `s → 1`, `s > 1`. For
odd `D` we have `χ(n) = (n/|D|)` and `∑ (n/|D|)/n = 2πh/(w√|D|)`. -/
theorem classNumberFormula (K : Type) [Field K] [NumberField K] (deg : Module.finrank ℚ K = 2)
    (neg : discr K < 0) :
    (Units.torsionOrder K = if discr K = -4 then 4 else if discr K = -3 then 6 else 2) ∧
    (∃ χ : ℕ → ℤ, IsSplitting (𝓞 K) χ) ∧
    ∀ χ : ℕ → ℤ, IsSplitting (𝓞 K) χ →
      ((∀ s : ℝ, 1 < s → Summable fun n : ℕ => (χ n : ℝ)/(n:ℝ)^s) ∧
        Tendsto (fun s : ℝ => ∑' n : ℕ, (χ n : ℝ)/(n:ℝ)^s) (𝓝[>] 1)
          (𝓝 (2*π*classNumber K/(Units.torsionOrder K*√|(discr K:ℝ)|)))) ∧
      (Odd (discr K) → (∀ n : ℕ, 1 ≤ n → χ n = J(n | (discr K).natAbs)) ∧
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (J(n | (discr K).natAbs) : ℝ)/n) atTop
          (𝓝 (2*π*classNumber K/(Units.torsionOrder K*√|(discr K:ℝ)|)))) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨deg⟩
  have fund := QuadraticField.isFundamentalDiscr_discr K
  obtain ⟨e₁⟩ := QuadraticField.nonempty_algEquiv_quadraticAlgebra_int K
  set D := discr K with hD
  -- the ring of integers is `ℤ[ω]` with `ω² = Dω - (D²-D)/4`
  obtain ⟨a, h⟩ : ∃ a : ℤ, D^2 + 4*a = D := by
    refine ⟨-((D^2 - D)/4), ?_⟩
    have : (D^2 - D) % 4 = 0 := by
      rw [show D^2 - D = D*(D-1) by ring, Int.mul_emod, Int.sub_emod]
      rcases fund.emod_four_eq_zero_or_one with e | e <;> rw [e] <;> decide
    omega
  have dis : QuadraticAlgebra.discr a D = D := h
  have e₂ := QuadraticAlgebra.algEquivEdivEmod a D
  rw [dis] at e₂
  let e : 𝓞 K ≃+* QuadraticAlgebra ℤ a D := (e₁.trans e₂.symm).toRingEquiv
  have : IsDedekindDomain (QuadraticAlgebra ℤ a D) := by
    have : IsDomain (QuadraticAlgebra ℤ a D) := e.symm.toMulEquiv.isDomain _
    have : IsIntegrallyClosed (QuadraticAlgebra ℤ a D) := .of_equiv e
    have : Ring.DimensionLEOne (QuadraticAlgebra ℤ a D) := .of_isIntegral ℤ _
    have : IsNoetherianRing (QuadraticAlgebra ℤ a D) := .of_finite ℤ _
    exact {}
  let ce := ClassGroup.mulEquiv e
  let : Fintype (ClassGroup (QuadraticAlgebra ℤ a D)) := Fintype.ofEquiv _ ce.toEquiv
  have hcl : Fintype.card (ClassGroup (QuadraticAlgebra ℤ a D)) = classNumber K :=
    (Fintype.card_congr ce.toEquiv).symm
  have fin := ClassNumberIdeals.units_finite (a := a) (b := D) (by rw [h]; exact neg)
  have finK : Finite (𝓞 K)ˣ := Finite.of_equiv _ (Units.mapEquiv e.toMulEquiv).symm.toEquiv
  -- all units are roots of unity
  have hw : Units.torsionOrder K = Nat.card (QuadraticAlgebra ℤ a D)ˣ := by
    have top : Units.torsion K = ⊤ := by
      rw [eq_top_iff]
      intro u _
      exact (CommGroup.mem_torsion _).mpr (isOfFinOrder_of_finite u)
    rw [Units.torsionOrder, ← Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv, top]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have rk := (QuadraticAlgebra.finrank_eq_two (R := ℤ) a D)
  refine ⟨by rw [hw, unitCount h neg], ?_, fun χ hχ => ?_⟩
  · obtain ⟨χ, hχ⟩ := chi_exists (A := QuadraticAlgebra ℤ a D) rk
    exact ⟨χ, transfer e.symm hχ⟩
  have hR := transfer e hχ
  obtain ⟨sum, lim⟩ := ringLimit h neg hR
  rw [hcl, ← hw] at lim
  refine ⟨⟨sum, lim⟩, fun odd => ?_⟩
  -- Step 4
  have d4 : D % 4 = 1 := by
    have := Int.odd_iff.mp odd
    rcases fund.emod_four_eq_zero_or_one with e | e <;> omega
  have val (n : ℕ) (hn : 1 ≤ n) : χ n = J(n | D.natAbs) :=
    ClassNumberJacobi.allValues hχ.one hχ.mul (fun p hp =>
      ClassNumberJacobi.primeValue neg d4 hp
        (ClassNumberJacobi.splittingLaw h (by omega) hR hp)) (by omega)
  refine ⟨val, ?_⟩
  have sf : Squarefree D.natAbs := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp fund with ⟨-, s⟩ | ⟨e, -⟩
    · exact Int.squarefree_natAbs.mpr s
    · omega
  have oddm : Odd D.natAbs := Int.natAbs_odd.mpr odd
  have m1 : D.natAbs ≠ 1 := by omega
  have bd := ClassNumberJacobi.boundedSums sf oddm m1
  have z0 : J((0:ℕ) | D.natAbs) = 0 := by
    rw [Nat.cast_zero]; exact jacobiSym.zero_left (by omega)
  have res := ClassNumberSeries.valueAtOne (fun n => (J(n | D.natAbs) : ℝ)) D.natAbs _ (fun n => by
      have := bd (n+1)
      rw [Finset.sum_range_succ', z0, add_zero] at this
      exact (by exact_mod_cast this : ((|∑ k ∈ Finset.range n, J(((k+1:ℕ):ℤ) | D.natAbs)| : ℤ) : ℝ)
        ≤ ((D.natAbs : ℤ) : ℝ)) |> fun h => by simpa using h)
    (fun s hs => by
      refine ((summable_nat_add_iff 1).mpr (sum s hs)).congr fun n => ?_
      rw [val (n+1) (by omega)])
    (lim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : 1 < s := hs
      rw [(sum s hs).tsum_eq_zero_add]
      rw [Nat.cast_zero, Real.zero_rpow (by linarith), div_zero, zero_add]
      exact tsum_congr fun n => by rw [val (n+1) (by omega)]))
  refine res.congr fun N => ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr (by simp) fun n _ => by rw [add_comm 1 n]
end Arche.Lessons.NumberFieldUnits.ClassNumberFormula
