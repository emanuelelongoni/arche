import Mathlib

noncomputable section
open Polynomial Module LinearMap Finset
namespace Arche.Lessons.Operator.Coprime

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (T : End K V)

lemma intertwine {W : Type*} [AddCommGroup W] [Module K W]
    (S : End K W) (u : V →ₗ[K] W) (h : ∀ x, u (T x) = S (u x))
    (p : K[X]) (x : V) : u (aeval T p x) = aeval S p (u x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval S), aeval_X, aeval_X,
      mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

lemma polyComm {S : End K V} (h : Commute S T) (p : K[X]) :
    Commute S (aeval T p) :=
  LinearMap.ext (intertwine T T S (fun x => DFunLike.congr_fun h.eq x) p)

abbrev piece (p : K[X]) := ker (aeval T p)

lemma stable (p : K[X]) : ∀ x ∈ piece T p, T x ∈ piece T p := by
  intro x hx
  change aeval T p x = 0 at hx
  change aeval T p (T x) = 0
  rw [← mul_apply_eq_comp, ← (polyComm T (Commute.refl T) p).eq, mul_apply_eq_comp, hx, map_zero]

lemma multiple {p q : K[X]} (h : p ∣ q) : piece T p ≤ piece T q := by
  obtain ⟨r, rfl⟩ := h
  intro x hx
  change aeval T p x = 0 at hx
  change aeval T (p*r) x = 0
  rw [mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]

/-- lin.operator.coprime-kernels.proof -/
theorem splitTwo {f g : K[X]} (hc : IsCoprime f g) :
    piece T (f*g) = piece T f ⊔ piece T g ∧ Disjoint (piece T f) (piece T g) ∧
    ∀ p : K[X], ∀ x ∈ piece T p, T x ∈ piece T p := by
  obtain ⟨a,b,h⟩ := hc
  have bez (x : V) : aeval T a (aeval T f x) + aeval T b (aeval T g x) = x := by
    simp only [← mul_apply_eq_comp, ← LinearMap.add_apply, ← map_mul, ← map_add, h, map_one,
      one_apply_eq_self]
  refine ⟨le_antisymm ?_ (sup_le (multiple T (dvd_mul_right _ _))
    (multiple T (dvd_mul_left _ _))), ?_, stable T⟩
  · intro x hx
    change aeval T (f*g) x = 0 at hx
    refine Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, (add_comm _ _).trans (bez x)⟩
    · change aeval T f (aeval T b (aeval T g x)) = 0
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        show f*b*g = b*(f*g) by ring, map_mul, mul_apply_eq_comp, hx, map_zero]
    · change aeval T g (aeval T a (aeval T f x)) = 0
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        show g*a*f = a*(f*g) by ring, map_mul, mul_apply_eq_comp, hx, map_zero]
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    simpa [mem_ker.mp hx, mem_ker.mp hy] using (bez x).symm

variable {ι : Type*}

lemma splitMany (s : Finset ι) (q : ι → K[X])
    (h : ∀ i j, i ≠ j → IsCoprime (q i) (q j)) :
    piece T (∏ i ∈ s, q i) = s.sup (fun i => piece T (q i)) ∧
    s.SupIndep (fun i => piece T (q i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piece, show (1 : End K V) = LinearMap.id by rfl, ker_id]
  | @insert i s hi ih =>
    have c := splitTwo T (IsCoprime.prod_right (t := s) (s := q)
      (fun j hj => h i j (by rintro rfl; contradiction)))
    rw [ih.1] at c
    rw [prod_insert hi, sup_insert, c.1]
    exact ⟨rfl, ih.2.insert c.2.1⟩

lemma restricted (U : Submodule K V) (hu : ∀ x ∈ U, T x ∈ U) (p : K[X]) (x : U) :
    (aeval (T.restrict hu) p x : V) = aeval T p x :=
  intertwine (T.restrict hu) T U.subtype (fun _ => rfl) p x


variable [FiniteDimensional K V] [Fintype ι]

/-- lin.operator.primary.proof -/
theorem primary (p : ι → K[X]) (e : ι → ℕ) (hin : Function.Injective p)
    (hm : ∀ i, (p i).Monic) (hi : ∀ i, Irreducible (p i)) (he : ∀ i, 0 < e i)
    (hz : aeval T (∏ i, p i ^ e i) = 0) :
    let q := fun i => p i ^ e i
    let U := fun i => piece T (q i)
    univ.sup U = ⊤ ∧ univ.SupIndep U ∧ (∀ i, ∀ x ∈ U i, T x ∈ U i) ∧
    (minpoly K T = ∏ i, q i → ∀ i,
      minpoly K (T.restrict (stable T (q i))) = q i ∧ U i ≠ ⊥) := by
  classical
  let q := fun i => p i ^ e i
  let U := fun i => piece T (q i)
  have hc (i j : ι) (h : i ≠ j) : IsCoprime (q i) (q j) := by
    apply IsCoprime.pow
    exact (hi i).coprime_iff_not_dvd.mpr fun d => h (hin
      (eq_of_monic_of_associated (hm i) (hm j)
        (((hi i).dvd_irreducible_iff_associated (hi j)).mp d)))
  have split := splitMany T univ q hc
  have full : univ.sup U = ⊤ := split.1.symm.trans (ker_eq_top.mpr hz)
  refine ⟨full, split.2, fun i => stable T (q i), ?_⟩
  intro hmin
  let R := fun i => T.restrict (stable T (q i))
  let m := fun i => minpoly K (R i)
  have small (i : ι) : m i ∣ q i := by
    apply minpoly.dvd
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [restricted]
    exact x.property
  have powers (i : ι) : ∃ d ≤ e i, m i = p i ^ d := by
    obtain ⟨d,hd,ha⟩ := (dvd_prime_pow (hi i).prime (e i)).mp (small i)
    exact ⟨d,hd,eq_of_monic_of_associated (minpoly.monic
      (Algebra.IsIntegral.isIntegral (R i))) ((hm i).pow d) ha⟩
  have kills : aeval T (∏ i, m i) = 0 := by
    apply ker_eq_top.mp
    apply top_unique
    rw [← full]
    refine Finset.sup_le fun i _ => le_trans ?_ (multiple T (dvd_prod_of_mem m (mem_univ i)))
    intro x hx
    change aeval T (m i) x = 0
    rw [← restricted T (U i) (stable T (q i)) (m i) ⟨x,hx⟩]
    simp [m, R, minpoly.aeval]
  have div := minpoly.dvd K T kills
  rw [hmin] at div
  intro i
  have rev : q i ∣ m i := by
    have d := dvd_trans (dvd_prod_of_mem q (mem_univ i)) div
    rw [← mul_prod_erase _ m (mem_univ i)] at d
    exact (IsCoprime.prod_right (s := m) (t := univ.erase i)
      (fun j hj => (hc i j (mem_erase.mp hj).1.symm).of_isCoprime_of_dvd_right
        (small j))).dvd_of_dvd_mul_right d
  obtain ⟨d,_,hd⟩ := powers i
  have eq : m i = q i := eq_of_monic_of_associated (hd.symm ▸ (hm i).pow d)
    ((hm i).pow _) (associated_of_dvd_dvd (small i) rev)
  refine ⟨eq, fun hbot => ?_⟩
  have one : m i ∣ 1 := by
    apply minpoly.dvd
    apply LinearMap.ext
    intro x
    have hx : (x : V) ∈ (⊥ : Submodule K V) := hbot ▸ (show (x : V) ∈ U i from x.property)
    have xx : x = 0 := Subtype.ext (by simpa using hx)
    simp [xx]
  exact (hi i).not_isUnit (isUnit_of_dvd_one
    ((dvd_pow_self (p i) (he i).ne').trans (rev.trans one)))


-- The Chinese remainder observation after the primary decomposition.
lemma prescribe (q r : ι → K[X]) (hc : ∀ i j, i ≠ j → IsCoprime (q i) (q j)) :
    ∃ d : K[X], ∀ i, q i ∣ d - r i := by
  classical
  let g := fun i => ∏ j ∈ univ.erase i, q j
  have cop (i) : IsCoprime (q i) (g i) := IsCoprime.prod_right
    fun j hj => hc i j (mem_erase.mp hj).1.symm
  have bez (i) : ∃ a b, a * q i + b * g i = 1 := cop i
  choose a b hab using bez
  let term := fun i => r i * b i * g i
  refine ⟨∑ j, term j, fun i => ?_⟩
  rw [← add_sum_erase _ term (mem_univ i),add_sub_right_comm]
  apply dvd_add
  · refine ⟨-(r i * a i), ?_⟩
    unfold term
    linear_combination r i * hab i
  · apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem q
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ i⟩)) _

omit [FiniteDimensional K V] in
lemma residue {q d r : K[X]} (h : q ∣ d-r) (x : V) (hx : x ∈ piece T q) :
    aeval T d x = aeval T r x := by
  have z := mem_ker.mp (multiple T h hx)
  rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at z
