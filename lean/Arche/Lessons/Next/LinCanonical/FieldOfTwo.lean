import Arche.Lessons.Next.LinCanonical.SizeThree
import Arche.Lessons.Operator.Commutant

/-! The conjugacy classes of the invertible matrices of size three over the field with two elements. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.LinCanonical.FieldOfTwo
open Polynomial Matrix Module
open Arche.Lessons.ModulesPid.RationalForm
open SizeThree
open Arche.Lessons.Operator.Commutant (Cyclic commutant)

section General
variable {K : Type*} [Field K]

/-! ### Every admissible list belongs to a matrix -/

lemma exists_of_list {n : ℕ} {l : List K[X]} (h : ∀ f ∈ l, f.Monic ∧ 0 < f.natDegree)
    (c : l.Pairwise (· ∣ ·)) (deg : (l.map natDegree).sum = n) :
    ∃ A : Matrix (Fin n) (Fin n) K, HasList A l := by
  let s : Factors K := ⟨l.length, fun i => (l.get i).natDegree, l.get, fun _ => rfl,
    fun i => (h _ (l.get_mem i)).2, fun i => (h _ (l.get_mem i)).1, fun i j hij => by
      rcases hij.eq_or_lt with rfl | hij
      · exact dvd_rfl
      · exact List.pairwise_iff_get.mp c i j hij⟩
  have card : Fintype.card (Idx s) = n := by
    rw [Fintype.card_sigma, ← deg, ← Fin.sum_univ_fun_getElem]
    simp [s]
  let e : Idx s ≃ Fin n := Fintype.equivFinOfCardEq card
  refine ⟨(normal s).submatrix e.symm e.symm, s, ?_, List.ofFn_get l⟩
  refine ⟨(1 : Matrix (Idx s) (Idx s) K).submatrix e.symm id,
    (1 : Matrix (Idx s) (Idx s) K).submatrix id e.symm, ?_, ?_, ?_⟩
  · simpa using submatrix_mul_equiv (1 : Matrix (Idx s) (Idx s) K) (1 : Matrix (Idx s) (Idx s) K)
      e.symm (Equiv.refl _) e.symm
  · simp
  · have h1 := submatrix_mul_equiv (normal s) (1 : Matrix (Idx s) (Idx s) K) e.symm e.symm id
    have h2 := submatrix_mul_equiv (1 : Matrix (Idx s) (Idx s) K) (normal s) e.symm (Equiv.refl _) id
    rw [h1, mul_one]
    simpa using h2.symm

/-! ### Polynomials in a matrix -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of `p` at `A` is invertible exactly if `p` is coprime to the minimal polynomial. -/
lemma unit_iff_coprime (A : Mat ι K) (p : K[X]) :
    IsUnit (aeval A p) ↔ IsCoprime p (minpoly K A) := by
  classical
  have comm (f g : K[X]) : Commute (aeval A f) (aeval A g) := (Commute.all f g).map (aeval A)
  constructor
  · intro h
    rw [← EuclideanDomain.gcd_isUnit_iff]
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p (minpoly K A)
    obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right p (minpoly K A)
    set g := EuclideanDomain.gcd p (minpoly K A)
    have ug : IsUnit (aeval A g) := by
      rw [hq, map_mul] at h
      exact ((comm g q).isUnit_mul_iff.mp h).1
    have zero : aeval A r = 0 := by
      have := minpoly.aeval K A
      rw [hr, map_mul] at this
      exact ug.mul_right_eq_zero.mp this
    have hm : minpoly K A ≠ 0 := minpoly.ne_zero A.isIntegral
    have r0 : r ≠ 0 := by rintro rfl; exact hm (by rw [hr, mul_zero])
    obtain ⟨t, ht⟩ := minpoly.dvd K A zero
    refine IsUnit.of_mul_eq_one t (mul_right_cancel₀ r0 ?_)
    calc g * t * r = g * r * t := by ring
      _ = 1 * r := by rw [← hr, ← ht, one_mul]
  · rintro ⟨a, b, h⟩
    have := congrArg (aeval A) h
    rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, add_zero, map_one] at this
    exact IsUnit.of_mul_eq_one (aeval A a) ((comm p a).eq.trans this)

/-- A matrix is invertible exactly if the last polynomial of its list is not zero at `0`. -/
lemma unit_iff_last [Nonempty ι] {A : Mat ι K} {l : List K[X]} (h : HasList A l) {f : K[X]}
    (hf : l.getLast? = some f) : IsUnit A ↔ f.eval 0 ≠ 0 := by
  obtain ⟨as, rfl, _⟩ := list_polys h
  obtain rfl : minpoly K A = f := by simpa using hf
  have := unit_iff_coprime A X
  rw [aeval_X] at this
  rw [this, irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]

/-! ### One polynomial of degree three -/

/-- The polynomial `c₀ + c₁ t + c₂ t²`. -/
def quad (c : Fin 3 → K) : K[X] := C (c 0) + C (c 1) * X + C (c 2) * X ^ 2

lemma quad_degree (c : Fin 3 → K) : (quad c).natDegree < 3 := by
  unfold quad; compute_degree!

lemma quad_surj {p : K[X]} (h : p.natDegree < 3) : ∃ c, p = quad c :=
  ⟨fun i => p.coeff i, by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' p h]
    simp [quad, Finset.sum_range_succ]⟩

lemma quad_inj : Function.Injective (quad : (Fin 3 → K) → K[X]) := by
  intro c d h
  funext i
  have := congrArg (fun p => p.coeff i) h
  fin_cases i <;> simpa [quad, coeff_X, coeff_C, coeff_X_pow] using this

lemma aeval_quad (A : Mat ι K) (c : Fin 3 → K) :
    aeval A (quad c) = c 0 • 1 + c 1 • A + c 2 • A ^ 2 := by
  simp [quad, Algebra.algebraMap_eq_smul_one]

variable {A : Matrix (Fin 3) (Fin 3) K} {f : K[X]}

lemma single_polys (h : HasList A [f]) : f.Monic ∧ f.natDegree = 3 ∧ minpoly K A = f := by
  obtain ⟨as, e, p⟩ := list_polys h
  have hm := ((list_members h).1 f (by simp)).1
  rcases as with _ | ⟨a, as⟩
  · have : f = minpoly K A := by simpa using e
    refine ⟨hm, ?_, this.symm⟩
    have := congrArg natDegree p
    rw [← e] at this
    simpa [charpoly_natDegree_eq_dim] using this
  · exact absurd (congrArg List.length e) (by simp)

/-- The matrix of the text for the list `f`. -/
lemma block_polys (hm : f.Monic) (hd : f.natDegree = 3) : minpoly K (block f 3) = f := by
  let s : Factors K := ⟨1, fun _ => 3, fun _ => f, fun _ => hd, fun _ => by norm_num, fun _ => hm,
    fun _ _ _ => dvd_rfl⟩
  exact (oneBlock s 0).1

lemma block_list (hm : f.Monic) (hd : f.natDegree = 3) : HasList (block f 3) [f] := by
  obtain ⟨l, hl, _⟩ := list_unique (block f 3)
  obtain ⟨as, rfl, hc⟩ := list_polys hl
  have hmem := list_members hl
  rw [block_polys hm hd] at hc hl hmem
  have dv := (List.pairwise_append.mp hmem.2).2.2
  rcases before le_rfl hm (by omega) (as := as) (fun g hg =>
    ⟨(hmem.1 g (by simp [hg])).1, (hmem.1 g (by simp [hg])).2, dv g hg f (by simp)⟩)
    (by rw [hc, charpoly_natDegree_eq_dim]; rfl) with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact hl
  · omega
  · omega

/-- A matrix with one polynomial in its list has a cyclic vector. -/
lemma cyclic_vector (h : HasList A [f]) : ∃ v, Cyclic A.mulVecLin v := by
  obtain ⟨hm, hd, _⟩ := single_polys h
  obtain ⟨P, Q, l, r, e⟩ := similar_of_list h (block_list hm hd)
  set B := block f 3 with hB
  have b0 : B *ᵥ Pi.single 0 1 = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [hB, block]
  have b1 : B *ᵥ Pi.single 1 1 = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [hB, block]
  let v := P *ᵥ Pi.single 0 1
  have v1 : A *ᵥ v = P *ᵥ Pi.single 1 1 := by rw [mulVec_mulVec, e, ← mulVec_mulVec, b0]
  have v2 : A *ᵥ A *ᵥ v = P *ᵥ Pi.single 2 1 := by
    rw [v1, mulVec_mulVec, e, ← mulVec_mulVec, b1]
  refine ⟨v, ?_⟩
  rw [Cyclic, eq_top_iff]
  rintro x -
  let y := Q *ᵥ x
  have hx : x = y 0 • v + y 1 • (A *ᵥ v) + y 2 • (A *ᵥ A *ᵥ v) := by
    rw [v2, v1, ← mulVec_smul, ← mulVec_smul, ← mulVec_smul, ← mulVec_add, ← mulVec_add]
    have : y 0 • (Pi.single 0 1 : Fin 3 → K) + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 = y := by
      ext i; fin_cases i <;> simp
    rw [this, mulVec_mulVec, l, one_mulVec]
  have mem (n : ℕ) : (A.mulVecLin ^ n) v ∈
      Submodule.span K (Set.range fun n : ℕ => (A.mulVecLin ^ n) v) :=
    Submodule.subset_span ⟨n, rfl⟩
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem 0))
    (Submodule.smul_mem _ _ (mem 1))) (Submodule.smul_mem _ _ (mem 2))

/-- What commutes with `A` are the values at `A` of the polynomials of degree at most two. -/
lemma commuting (h : HasList A [f]) :
    {B | B * A = A * B} = Set.range fun c : Fin 3 → K => aeval A (quad c) := by
  obtain ⟨hm, hd, hp⟩ := single_polys h
  obtain ⟨v, hv⟩ := cyclic_vector h
  ext B
  constructor
  · intro hB
    have cm : Commute B.mulVecLin A.mulVecLin := by
      refine LinearMap.ext fun x => ?_
      change B *ᵥ A *ᵥ x = A *ᵥ B *ᵥ x
      rw [mulVec_mulVec, mulVec_mulVec, show B * A = A * B from hB]
    obtain ⟨g, hg⟩ := (commutant _ _ hv).1 _ cm
    have hB' : B = aeval A g := by
      apply Matrix.toLinAlgEquiv'.injective
      rw [← Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := Fin 3)) A g]
      exact hg
    obtain ⟨c, hc⟩ := quad_surj (p := g %ₘ f) (by
      rw [← hd]; exact natDegree_modByMonic_lt g hm (by rintro rfl; simp at hd))
    refine ⟨c, ?_⟩
    change aeval A (quad c) = B
    rw [← hc, hB', ← hp]
    conv_rhs => rw [← modByMonic_add_div g (minpoly K A)]
    rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
  · rintro ⟨c, rfl⟩
    have := (Commute.all (quad c) X).map (aeval A)
    rw [aeval_X] at this
    exact this.eq

lemma values_inj (h : HasList A [f]) :
    Function.Injective fun c : Fin 3 → K => aeval A (quad c) := by
  obtain ⟨hm, hd, hp⟩ := single_polys h
  intro c d e
  apply quad_inj
  rw [← sub_eq_zero]
  by_contra ne
  have dv := minpoly.dvd K A (p := quad c - quad d) (by rw [map_sub, sub_eq_zero]; exact e)
  have := natDegree_le_of_dvd dv ne
  have := natDegree_sub_le (quad c) (quad d)
  have := quad_degree c
  have := quad_degree d
  rw [hp, hd] at *
  omega

lemma units_commuting (h : HasList A [f]) : {B | B * A = A * B ∧ IsUnit B} =
    (fun c : Fin 3 → K => aeval A (quad c)) '' {c | IsCoprime (quad c) f} := by
  obtain ⟨hm, hd, hp⟩ := single_polys h
  ext B
  have := Set.ext_iff.mp (commuting h) B
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := this.mp h1
    exact ⟨c, by rw [← hp]; exact (unit_iff_coprime _ _).mp h2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨this.mpr ⟨c, rfl⟩, (unit_iff_coprime _ _).mpr (by rw [hp]; exact hc)⟩

/-! ### Orbits -/

/-- The class of `A` and the invertible matrices that commute with `A`. -/
lemma orbit_count (hA : IsUnit A) :
    {B : Matrix (Fin 3) (Fin 3) K | B * A = A * B ∧ IsUnit B}.ncard *
      {B : Matrix (Fin 3) (Fin 3) K | Similar A B}.ncard = Nat.card (GL (Fin 3) K) := by
  obtain ⟨a, rfl⟩ := hA
  have h1 : {B : Matrix (Fin 3) (Fin 3) K | B * a.val = a.val * B ∧ IsUnit B} =
      Units.val '' (Subgroup.centralizer {a} : Set (GL (Fin 3) K)) := by
    ext B
    constructor
    · rintro ⟨h, b, rfl⟩
      exact ⟨b, Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext h), rfl⟩
    · rintro ⟨b, h, rfl⟩
      exact ⟨congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp h), b.isUnit⟩
  have h2 : {B : Matrix (Fin 3) (Fin 3) K | Similar a.val B} =
      Units.val '' (MulAction.orbit (ConjAct (GL (Fin 3) K)) a) := by
    ext B
    rw [Set.mem_ofPred_eq, similar_iff]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨P⁻¹ * a * P, ConjAct.mem_orbit_conjAct.mpr
        (isConj_iff.mpr ⟨P, by group⟩), by simp⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨P, hP⟩ := isConj_iff.mp (ConjAct.mem_orbit_conjAct.mp hb)
      refine ⟨P, ?_⟩
      rw [← hP]; simp [mul_assoc]
  rw [h1, h2, Set.ncard_image_of_injective _ Units.val_injective,
    Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer]
  change Nat.card (Subgroup.centralizer {a}) * _ = _
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer, Subgroup.card_mul_index]
  rfl

end General

/-! ### The field with two elements -/

/-- The field, the matrices of size three, and the class that belongs to a list. -/
abbrev F := ZMod 2
abbrev M := Matrix (Fin 3) (Fin 3) F
def cls (l : List F[X]) : Set M := {A | HasList A l}

lemma two_cases (a : F) : a = 0 ∨ a = 1 := by revert a; decide

/-- The four polynomials of degree three, and `s = t + 1`. -/
def f₁ : F[X] := X ^ 3 + X + 1
def f₂ : F[X] := X ^ 3 + X ^ 2 + 1
def f₃ : F[X] := X ^ 3 + 1
def f₄ : F[X] := X ^ 3 + X ^ 2 + X + 1
def s : F[X] := X + 1

lemma two_zero : (2 : F[X]) = 0 := by
  rw [show (2 : F[X]) = C 2 from rfl, show (2 : F) = 0 from rfl, C_0]

lemma f₄_eq : f₄ = s ^ 3 := by
  unfold f₄ s; linear_combination (-X ^ 2 - X : F[X]) * two_zero

lemma s_sq : s ^ 2 = X ^ 2 + 1 := by unfold s; linear_combination (X : F[X]) * two_zero

lemma s_monic : s.Monic := by unfold s; monicity!
lemma s_deg : s.natDegree = 1 := by unfold s; compute_degree!

lemma cubic (f : F[X]) : (f.Monic ∧ f.natDegree = 3 ∧ f.eval 0 = 1) ↔
    f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄ := by
  constructor
  · rintro ⟨hm, hd, h0⟩
    have h3 : f.coeff 3 = 1 := by rw [← hd]; exact hm
    rw [← coeff_zero_eq_eval_zero] at h0
    have e := f.as_sum_range_C_mul_X_pow
    rw [hd] at e
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h3] at e
    rcases two_cases (f.coeff 1) with h1 | h1 <;> rcases two_cases (f.coeff 2) with h2 | h2 <;>
      simp only [h1, h2, C_0, C_1, zero_mul, one_mul, pow_zero, pow_one, zero_add, add_zero] at e
    · right; right; left; rw [e, f₃]; ring
    · right; left; rw [e, f₂]; ring
    · left; rw [e, f₁]; ring
    · right; right; right; rw [e, f₄]; ring
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by unfold f₁; monicity!, by unfold f₁; compute_degree!, by simp [f₁]⟩
    · exact ⟨by unfold f₂; monicity!, by unfold f₂; compute_degree!, by simp [f₂]⟩
    · exact ⟨by unfold f₃; monicity!, by unfold f₃; compute_degree!, by simp [f₃]⟩
    · exact ⟨by unfold f₄; monicity!, by unfold f₄; compute_degree!, by simp [f₄]⟩

lemma linear {f : F[X]} (hm : f.Monic) (hd : f.natDegree = 1) (h0 : f.eval 0 = 1) : f = s := by
  rw [hm.eq_X_add_C hd, coeff_zero_eq_eval_zero, h0, C_1, s]

/-- A multiple of `t + 1` of degree two that is not zero at `0`. -/
lemma quadratic {f : F[X]} (hm : f.Monic) (hd : f.natDegree = 2) (h0 : f.eval 0 = 1)
    (dv : s ∣ f) : f = s ^ 2 := by
  obtain ⟨g, rfl⟩ := dv
  have gm : g.Monic := s_monic.of_mul_monic_left hm
  rw [s_monic.natDegree_mul gm, s_deg] at hd
  rw [linear gm (by omega) (by simpa [s] using h0), pow_two]

/-- The admissible lists: monic polynomials of positive degree, each dividing the next, with the
degrees adding up to three, and the last one equal to `1` at `0`. -/
def Admissible (l : List F[X]) : Prop :=
  (∀ f ∈ l, f.Monic ∧ 0 < f.natDegree) ∧ l.Pairwise (· ∣ ·) ∧ (l.map natDegree).sum = 3 ∧
    ∀ f, l.getLast? = some f → f.eval 0 = 1

lemma unit_iff_one {A : M} {l : List F[X]} (h : HasList A l) :
    IsUnit A ↔ ∀ f, l.getLast? = some f → f.eval 0 = 1 := by
  obtain ⟨as, e, _⟩ := list_polys h
  have last : l.getLast? = some (minpoly F A) := by rw [e]; simp
  rw [unit_iff_last h last]
  constructor
  · intro h0 f hf
    rw [last, Option.some.injEq] at hf
    exact hf ▸ (two_cases _).resolve_left h0
  · intro h1
    rw [h1 _ last]; exact one_ne_zero

/-- The lists of the invertible matrices are the admissible lists. -/
lemma admissible_iff (l : List F[X]) : (∃ A : M, IsUnit A ∧ HasList A l) ↔ Admissible l := by
  constructor
  · rintro ⟨A, hA, h⟩
    refine ⟨(list_members h).1, (list_members h).2, ?_, (unit_iff_one h).mp hA⟩
    obtain ⟨as, e, p⟩ := list_polys h
    rw [← e] at p
    have := natDegree_multiset_prod_of_monic (l : Multiset F[X]) fun f hf =>
      ((list_members h).1 f hf).1
    have d := congrArg natDegree p
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at d
    rw [← d]
    simpa using this.symm
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨A, hA⟩ := exists_of_list h1 h2 h3
    exact ⟨A, (unit_iff_one hA).mpr h4, hA⟩

/-- There are six admissible lists. -/
lemma six (l : List F[X]) : Admissible l ↔
    l = [f₁] ∨ l = [f₂] ∨ l = [f₃] ∨ l = [f₄] ∨ l = [s, s ^ 2] ∨ l = [s, s, s] := by
  have s0 : s.eval 0 = 1 := by simp [s]
  have sd : (s ^ 2).natDegree = 2 := by rw [s_monic.natDegree_pow, s_deg]
  have single {f : F[X]} (h : f.Monic ∧ f.natDegree = 3 ∧ f.eval 0 = 1) : Admissible [f] :=
    ⟨by simp [h.1, h.2.1], by simp, by simp [h.2.1], by simp [h.2.2]⟩
  constructor
  · rintro ⟨h, c, d, e⟩
    have at0 {f g : F[X]} (dv : f ∣ g) (hg : g.eval 0 = 1) : f.eval 0 = 1 := by
      obtain ⟨q, rfl⟩ := dv
      refine (two_cases _).resolve_left fun z => ?_
      rw [eval_mul, z, zero_mul] at hg
      exact zero_ne_one hg
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨g, _ | ⟨u, l⟩⟩⟩⟩
    · simp at d
    · have := (cubic a).mp ⟨(h a (by simp)).1, by simpa using d, e a (by simp)⟩
      simpa [or_assoc] using this.imp id (Or.imp id (Or.imp id id))
    · obtain ⟨ma, pa⟩ := h a (by simp)
      obtain ⟨mb, pb⟩ := h b (by simp)
      have dv : a ∣ b := by simpa using c
      have le := natDegree_le_of_dvd dv mb.ne_zero
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at d
      have eb := e b (by simp)
      have ha := linear ma (by omega) (at0 dv eb)
      subst ha
      have hb := quadratic mb (by omega) eb dv
      subst hb
      simp
    · obtain ⟨ma, pa⟩ := h a (by simp)
      obtain ⟨mb, pb⟩ := h b (by simp)
      obtain ⟨mg, pg⟩ := h g (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at d
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at c
      have eg := e g (by simp)
      have ha := linear ma (by omega) (at0 c.1.2 eg)
      have hb := linear mb (by omega) (at0 c.2.1 eg)
      have hg := linear mg (by omega) eg
      subst ha hb hg
      simp
    · have := (h a (by simp)).2
      have := (h b (by simp)).2
      have := (h g (by simp)).2
      have := (h u (by simp)).2
      simp only [List.map_cons, List.sum_cons] at d
      omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact single ((cubic _).mpr (by simp))
    · exact single ((cubic _).mpr (by simp))
    · exact single ((cubic _).mpr (by simp))
    · exact single ((cubic _).mpr (by simp))
    · exact ⟨by simp [s_monic, s_deg, s_monic.pow 2], by simp [pow_two], by simp [s_deg],
        by simp [s0]⟩
    · exact ⟨by simp [s_monic, s_deg], by simp, by simp [s_deg], by simp [s0]⟩

lemma group_card : Nat.card (GL (Fin 3) F) = (8 - 1) * (8 - 2) * (8 - 4) := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_three, ZMod.card]

/-! ### The classes with one polynomial -/

/-- The block `C(f)` for `f = t³ + c t² + b t + a`; signs do not matter here. -/
def frob (a b c : F) : M := !![0, 0, a; 1, 0, b; 0, 1, c]

lemma block_eq (f : F[X]) : block f 3 = frob (f.coeff 0) (f.coeff 1) (f.coeff 2) := by
  have neg (a : F) : -a = a := by revert a; decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, frob, neg]

/-- The number of invertible matrices among the eight that commute, and with it the size of the
class. -/
lemma single_class {f : F[X]} (hf : f.Monic ∧ f.natDegree = 3 ∧ f.eval 0 = 1) (m : ℕ)
    (count : (Finset.univ.filter fun c : Fin 3 → F => (c 0 • (1 : M) +
      c 1 • frob (f.coeff 0) (f.coeff 1) (f.coeff 2) +
      c 2 • frob (f.coeff 0) (f.coeff 1) (f.coeff 2) ^ 2).det ≠ 0).card = m) :
    {c : Fin 3 → F | IsCoprime (quad c) f}.ncard = m ∧
    (∀ A : M, HasList A [f] → {B : M | B * A = A * B}.ncard = 8 ∧
      {B : M | B * A = A * B ∧ IsUnit B}.ncard = m) ∧ m * (cls [f]).ncard = 168 := by
  have cop : {c : Fin 3 → F | IsCoprime (quad c) f}.ncard = m := by
    rw [← count, ← Set.ncard_coe_finset]
    congr 1
    ext c
    rw [Set.mem_ofPred_eq, Finset.coe_filter, Set.mem_ofPred_eq, ← block_eq, ← aeval_quad,
      ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, unit_iff_coprime, block_polys hf.1 hf.2.1]
    simp
  have comm (A : M) (h : HasList A [f]) : {B : M | B * A = A * B}.ncard = 8 ∧
      {B : M | B * A = A * B ∧ IsUnit B}.ncard = m := by
    constructor
    · rw [commuting h, ← Set.image_univ, Set.ncard_image_of_injective _ (values_inj h),
        Set.ncard_univ, Nat.card_eq_fintype_card]
      rfl
    · rw [units_commuting h, Set.ncard_image_of_injective _ (values_inj h), cop]
  refine ⟨cop, comm, ?_⟩
  have hB := block_list hf.1 hf.2.1
  have unit : IsUnit (block f 3) := (unit_iff_one hB).mpr (by simp [hf.2.2])
  have := orbit_count unit
  rw [(comm _ hB).2, group_card] at this
  have eq : cls [f] = {B | Similar (block f 3) B} := by
    ext B
    exact ⟨fun h => similar_of_list hB h, fun h => list_of_similar h.symm hB⟩
  rw [eq, this]

lemma coeffs : ((f₁.coeff 0, f₁.coeff 1, f₁.coeff 2) = (1, 1, 0) ∧
    (f₂.coeff 0, f₂.coeff 1, f₂.coeff 2) = (1, 0, 1)) ∧
    (f₃.coeff 0, f₃.coeff 1, f₃.coeff 2) = (1, 0, 0) ∧
    (f₄.coeff 0, f₄.coeff 1, f₄.coeff 2) = (1, 1, 1) := by
  simp [f₁, f₂, f₃, f₄, coeff_X, coeff_one, coeff_X_pow]

/-! ### The two remaining classes -/

lemma scalar_class : cls [s, s, s] = {1} := by
  ext A
  rw [Set.mem_singleton_iff]
  have hm {B : M} (h : HasList B [s, s, s]) : B = 1 := by
    obtain ⟨as, e, _⟩ := list_polys h
    have : s = minpoly F B := by
      have := congrArg List.getLast? e
      simpa using this
    have z := minpoly.aeval F B
    rw [← this, s, map_add, aeval_X, map_one] at z
    rw [eq_neg_of_add_eq_zero_left z]
    decide
  constructor
  · exact hm
  · rintro rfl
    obtain ⟨B, _, hB⟩ := (admissible_iff [s, s, s]).mpr ((six _).mpr (by simp))
    exact hm hB ▸ hB

/-- The list `t+1, (t+1)²` belongs to the matrices `I + N` with `N² = 0` and `N ≠ 0`. -/
lemma double_iff (N : M) : 1 + N ∈ cls [s, s ^ 2] ↔ N ^ 2 = 0 ∧ N ≠ 0 := by
  have two : (2 : M) = 0 := by decide
  have val : aeval (1 + N) s = N := by
    rw [s, map_add, aeval_X, map_one]
    calc 1 + N + 1 = 2 + N := by
          rw [show (2 : M) = 1 + 1 from one_add_one_eq_two.symm]; abel
      _ = N := by rw [two, zero_add]
  have last {l : List F[X]} (h : HasList (1 + N) l) : l.getLast? = some (minpoly F (1 + N)) := by
    obtain ⟨as, e, _⟩ := list_polys h
    rw [e]; simp
  constructor
  · intro h
    have hm : minpoly F (1 + N) = s ^ 2 := by simpa using (last h).symm
    have z := minpoly.aeval F (1 + N)
    rw [hm, map_pow, val] at z
    refine ⟨z, ?_⟩
    rintro rfl
    have := natDegree_le_of_dvd (minpoly.dvd F (1 + 0 : M) val) s_monic.ne_zero
    rw [hm, s_monic.natDegree_pow, s_deg] at this
    omega
  · rintro ⟨sq, ne⟩
    obtain ⟨l, hl, _⟩ := list_unique (1 + N)
    have dv : minpoly F (1 + N) ∣ s ^ 2 := minpoly.dvd _ _ (by rw [map_pow, val, sq])
    have le := natDegree_le_of_dvd dv (s_monic.pow 2).ne_zero
    rw [s_monic.natDegree_pow, s_deg] at le
    have unit : IsUnit (1 + N) := by
      refine IsUnit.of_mul_eq_one (1 + N) ?_
      calc (1 + N) * (1 + N) = 1 + 2 * N + N ^ 2 := by noncomm_ring
        _ = 1 := by rw [sq, two]; simp
    have big {f : F[X]} (hf : f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄) (h : l = [f]) : False := by
      have e := last hl
      rw [h] at e
      have : f = minpoly F (1 + N) := by simpa using e
      have := ((cubic f).mpr hf).2.1
      simp_all
    rcases (six l).mp ((admissible_iff l).mp ⟨_, unit, hl⟩) with h | h | h | h | h | h
    · exact (big (by simp) h).elim
    · exact (big (by simp) h).elim
    · exact (big (by simp) h).elim
    · exact (big (by simp) h).elim
    · exact h ▸ hl
    · have : 1 + N ∈ cls [s, s, s] := h ▸ hl
      rw [scalar_class, Set.mem_singleton_iff] at this
      exact (ne (by simpa using this)).elim

/-- For size three `N² = 0` and `N ≠ 0` give rank one. -/
lemma nilpotent_rank (N : M) : (N ^ 2 = 0 ∧ N ≠ 0) ↔ N ^ 2 = 0 ∧ N.rank = 1 := by
  refine and_congr_right fun sq => ?_
  have rk := rank_add_rank_le_card_of_mul_eq_zero (A := N) (B := N) (by rw [← pow_two, sq])
  rw [Fintype.card_fin] at rk
  constructor
  · intro h
    have : N.rank ≠ 0 := by
      intro h'
      rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero,
        LinearMap.range_eq_bot] at h'
      exact h (Matrix.ext_of_mulVec_single fun i => by
        simpa using LinearMap.congr_fun h' (Pi.single i 1))
    omega
  · rintro h rfl
    simp at h

/-- Such an `N` is the map `x ↦ φ(x) u` with `φ(u) = 0`. -/
lemma nilpotent_iff (N : M) : (N ^ 2 = 0 ∧ N ≠ 0) ↔
    ∃ u φ : Fin 3 → F, u ≠ 0 ∧ φ ≠ 0 ∧ φ ⬝ᵥ u = 0 ∧ N = vecMulVec u φ := by
  constructor
  · rintro ⟨sq, ne⟩
    obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
      by_contra h; push Not at h; exact ne (Matrix.ext h)
    have col (k : Fin 3) : N.col k ∈ LinearMap.range N.mulVecLin :=
      ⟨Pi.single k 1, by simp⟩
    let u : LinearMap.range N.mulVecLin := ⟨N.col j, col j⟩
    have u0 : u ≠ 0 := fun h => hij (congrFun (congrArg Subtype.val h) i)
    have one : finrank F (LinearMap.range N.mulVecLin) = 1 := by
      have := ((nilpotent_rank N).mp ⟨sq, ne⟩).2
      rwa [← Matrix.finrank_range_mulVecLin] at this
    choose φ hφ using fun k => (finrank_eq_one_iff_of_ne_zero' u u0).mp one ⟨N.col k, col k⟩
    have eq : N = vecMulVec u.1 φ := by
      ext a b
      have := congrFun (congrArg Subtype.val (hφ b)) a
      change φ b * u.1 a = N a b at this
      rw [vecMulVec_apply, ← this, mul_comm]
    refine ⟨u.1, φ, fun h => u0 (Subtype.ext h), ?_, ?_, eq⟩
    · intro h; apply ne; rw [eq, h]; ext a b; simp [vecMulVec_apply]
    · rw [eq, pow_two, vecMulVec_mul_vecMulVec] at sq
      by_contra h
      rw [(two_cases _).resolve_left h] at sq
      exact ne (by rw [eq]; simpa using sq)
  · rintro ⟨u, φ, hu, hφ, h0, rfl⟩
    refine ⟨by rw [pow_two, vecMulVec_mul_vecMulVec, h0]; simp, fun h => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hφ
    exact mul_ne_zero hi hj (congrFun (congrFun h i) j)

lemma vecMulVec_inj {u v φ ψ : Fin 3 → F} (hu : u ≠ 0) (hφ : φ ≠ 0)
    (h : vecMulVec u φ = vecMulVec v ψ) : u = v ∧ φ = ψ := by
  have e (i j) : u i * φ j = v i * ψ j := congrFun (congrFun h i) j
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hφ
  have ui := (two_cases (u i)).resolve_left hi
  have pj := (two_cases (φ j)).resolve_left hj
  have key : v i = 1 ∧ ψ j = 1 := by
    have := e i j
    rw [ui, pj] at this
    revert this
    generalize v i = a
    generalize ψ j = b
    revert a b
    decide
  exact ⟨funext fun k => by simpa [pj, key.2] using e k j,
    funext fun k => by simpa [ui, key.1] using e i k⟩

/-- The pairs `(u, φ)` of the text. -/
def pairs : Finset ((Fin 3 → F) × (Fin 3 → F)) :=
  Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0

lemma pairs_card : pairs.card = 21 := by decide +kernel

lemma pairs_choice : (Finset.univ.filter fun u : Fin 3 → F => u ≠ 0).card = 7 ∧
    ∀ u : Fin 3 → F, u ≠ 0 →
      (Finset.univ.filter fun φ : Fin 3 → F => φ ≠ 0 ∧ φ ⬝ᵥ u = 0).card = 3 := by
  decide +kernel

lemma double_card : (cls [s, s ^ 2]).ncard = 21 := by
  have : cls [s, s ^ 2] = (fun p : (Fin 3 → F) × (Fin 3 → F) => (1 : M) + vecMulVec p.1 p.2) ''
      (pairs : Set _) := by
    ext A
    obtain ⟨N, rfl⟩ : ∃ N, A = 1 + N := ⟨A - 1, by simp⟩
    rw [double_iff, nilpotent_iff]
    constructor
    · rintro ⟨u, φ, hu, hφ, h, rfl⟩
      exact ⟨(u, φ), by simp [pairs, hu, hφ, h], rfl⟩
    · rintro ⟨⟨u, φ⟩, h, e⟩
      simp only [pairs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h
      exact ⟨u, φ, h.1, h.2.1, h.2.2, (add_left_cancel e).symm⟩
  rw [this, Set.InjOn.ncard_image, Set.ncard_coe_finset, pairs_card]
  rintro ⟨u, φ⟩ h ⟨v, ψ⟩ _ e
  simp only [pairs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h
  have := vecMulVec_inj h.1 h.2.1 (add_left_cancel e)
  rw [this.1, this.2]

/-- lin.canonical.eg-field-of-two: the six lists, what commutes with a matrix whose list has one
member, and the sizes of the six classes. The lists are `[f₁]`, `[f₂]`, `[f₃]`, `[f₄]`,
`[t+1, (t+1)²]`, `[t+1, t+1, t+1]`, and `cls l` is the set of the matrices with the list `l`. -/
theorem fieldOfTwo :
    -- the invertible matrices
    ((∀ A : M, IsUnit A ↔ LinearIndependent F A.col) ∧
      Nat.card (GL (Fin 3) F) = (8 - 1) * (8 - 2) * (8 - 4) ∧ {A : M | IsUnit A}.ncard = 168) ∧
    -- classes are lists, and the last member decides whether the matrices are invertible
    ((∀ A : M, ∃! l, A ∈ cls l) ∧
      (∀ (A : M) l, A ∈ cls l → ∀ B : M, (∃ P : GL (Fin 3) F, B = P⁻¹.val * A * P.val) ↔ B ∈ cls l) ∧
      (∀ (A : M) l, A ∈ cls l → (IsUnit A ↔ ∀ f, l.getLast? = some f → f.eval 0 = 1))) ∧
    -- the lists
    ((∀ f : F[X], (f.Monic ∧ f.natDegree = 3 ∧ f.eval 0 = 1) ↔
        f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄) ∧ f₄ = (X + 1) ^ 3 ∧
      (∀ l, (∃ A : M, IsUnit A ∧ A ∈ cls l) ↔ Admissible l) ∧
      {l | Admissible l} = {[f₁], [f₂], [f₃], [f₄], [s, s ^ 2], [s, s, s]} ∧
      {l | Admissible l}.ncard = 6) ∧
    -- one member: cyclic vector, and what commutes
    (∀ (A : M) f, A ∈ cls [f] → (∃ v, Cyclic A.mulVecLin v) ∧
      {B : M | B * A = A * B} = (Set.range fun c : Fin 3 → F => aeval A (quad c)) ∧
      {B : M | B * A = A * B}.ncard = 8 ∧
      ∀ p : F[X], IsUnit (aeval A p) ↔ IsCoprime p f) ∧
    (∀ A : M, (A ∈ cls [f₁] → {B : M | B * A = A * B ∧ IsUnit B}.ncard = 7) ∧
      (A ∈ cls [f₂] → {B : M | B * A = A * B ∧ IsUnit B}.ncard = 7) ∧
      (A ∈ cls [f₃] → {B : M | B * A = A * B ∧ IsUnit B}.ncard = 3) ∧
      (A ∈ cls [f₄] → {B : M | B * A = A * B ∧ IsUnit B}.ncard = 4)) ∧
    -- the class with two members
    (cls [s, s ^ 2] = {A | ∃ N : M, A = 1 + N ∧ N ^ 2 = 0 ∧ N.rank = 1} ∧
      (∀ N : M, (N ^ 2 = 0 ∧ N.rank = 1) ↔
        ∃! p : (Fin 3 → F) × (Fin 3 → F), p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0 ∧
          N = vecMulVec p.1 p.2) ∧
      (Finset.univ.filter fun u : Fin 3 → F => u ≠ 0).card = 7 ∧
      ∀ u : Fin 3 → F, u ≠ 0 →
        (Finset.univ.filter fun φ : Fin 3 → F => φ ≠ 0 ∧ φ ⬝ᵥ u = 0).card = 3) ∧
    cls [s, s, s] = {1} ∧
    -- the sizes
    (cls [f₁]).ncard = 24 ∧ (cls [f₂]).ncard = 24 ∧ (cls [f₃]).ncard = 56 ∧
    (cls [f₄]).ncard = 42 ∧ (cls [s, s ^ 2]).ncard = 21 ∧ (cls [s, s, s]).ncard = 1 ∧
    1 + 21 + 42 + 56 + 24 + 24 = 168 := by
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := coeffs
  simp only [Prod.mk.injEq] at c1 c2 c3 c4
  have k1 := single_class ((cubic f₁).mpr (by simp)) 7
    (by rw [c1.1, c1.2.1, c1.2.2]; decide +kernel)
  have k2 := single_class ((cubic f₂).mpr (by simp)) 7
    (by rw [c2.1, c2.2.1, c2.2.2]; decide +kernel)
  have k3 := single_class ((cubic f₃).mpr (by simp)) 3
    (by rw [c3.1, c3.2.1, c3.2.2]; decide +kernel)
  have k4 := single_class ((cubic f₄).mpr (by simp)) 4
    (by rw [c4.1, c4.2.1, c4.2.2]; decide +kernel)
  have group168 : {A : M | IsUnit A}.ncard = 168 := by
    have : {A : M | IsUnit A} = Units.val '' (Set.univ : Set (GL (Fin 3) F)) := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.image_univ]
      rfl
    rw [this, Set.ncard_image_of_injective _ Units.val_injective, Set.ncard_univ, group_card]
  have lists : {l | Admissible l} = {[f₁], [f₂], [f₃], [f₄], [s, s ^ 2], [s, s, s]} :=
    Set.ext six
  have count : {l | Admissible l}.ncard = 6 := by
    have d1 : [f₁, f₂, f₃, f₄].Nodup := by
      have ne {f g : F[X]} (h : (f.coeff 0, f.coeff 1, f.coeff 2) ≠
          (g.coeff 0, g.coeff 1, g.coeff 2)) : f ≠ g := fun e => h (by rw [e])
      have := coeffs
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨ne ?_, ne ?_, ne ?_⟩, ⟨ne ?_, ne ?_⟩, ne ?_⟩ <;>
        simp only [this.1.1, this.1.2, this.2.1, this.2.2] <;> decide
    rw [lists]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at d1
    obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, g⟩ := d1
    rw [Set.ncard_insert_of_notMem (by simp [a, b, c]), Set.ncard_insert_of_notMem (by simp [d, e]),
      Set.ncard_insert_of_notMem (by simp [g]), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_pair (by simp)]
  refine ⟨⟨fun A => ?_, group_card, group168⟩, ⟨list_unique, fun A l h B => ?_, fun A l h =>
    unit_iff_one h⟩, ⟨cubic, f₄_eq, admissible_iff, lists, count⟩, fun A f h =>
    ⟨cyclic_vector h, commuting h, ?_, fun p => ?_⟩, fun A => ⟨fun h => (k1.2.1 A h).2,
      fun h => (k2.2.1 A h).2, fun h => (k3.2.1 A h).2, fun h => (k4.2.1 A h).2⟩,
    ⟨?_, fun N => ?_, pairs_choice⟩, scalar_class, by have := k1.2.2; omega,
    by have := k2.2.2; omega, by have := k3.2.2; omega, by have := k4.2.2; omega, double_card,
    by rw [scalar_class, Set.ncard_singleton], rfl⟩
  · exact Matrix.linearIndependent_col_iff_isUnit.symm
  · rw [← similar_iff]
    exact ⟨fun k => list_of_similar k.symm h, fun k => similar_of_list h k⟩
  · rw [commuting h, ← Set.image_univ, Set.ncard_image_of_injective _ (values_inj h),
      Set.ncard_univ, Nat.card_eq_fintype_card]
    rfl
  · rw [unit_iff_coprime, (single_polys h).2.2]
  · ext A
    constructor
    · intro h
      have e : A = 1 + (A - 1) := by simp
      rw [e] at h
      exact ⟨A - 1, e, (nilpotent_rank _).mp ((double_iff _).mp h)⟩
    · rintro ⟨N, rfl, h⟩
      exact (double_iff N).mpr ((nilpotent_rank N).mpr h)
  · rw [← nilpotent_rank, nilpotent_iff]
    constructor
    · rintro ⟨u, φ, hu, hφ, h, rfl⟩
      refine ⟨(u, φ), ⟨hu, hφ, h, rfl⟩, ?_⟩
      rintro ⟨v, ψ⟩ ⟨hv, hψ, _, e⟩
      have := vecMulVec_inj hv hψ e.symm
      exact Prod.ext this.1 this.2
    · rintro ⟨p, h, _⟩
      exact ⟨p.1, p.2, h⟩

end Arche.Lessons.Next.LinCanonical.FieldOfTwo
