import Arche.Lessons.Homological.SyzygyVariables
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # Counting with a resolution -/

noncomputable section

namespace Arche.Lessons.Homological.HilbertSeries

open Function MvPolynomial SharedB Koszul Finset

universe u v

variable {k : Type u} [Field k] {n : ℕ}

/-! ### Dimensions of the parts -/

section Parts
variable {M : Type*} [AddCommGroup M] [Module (Poly k n) M] [Module k M]
  [IsScalarTower k (Poly k n) M]
variable {M' : Type*} [AddCommGroup M'] [Module (Poly k n) M'] [Module k M']
  [IsScalarTower k (Poly k n) M']

lemma C_smul (c : k) (m : M) : (C c : Poly k n) • m = c • m := by
  rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]

/-- The vector space of the homogeneous elements of degree `a`. -/
def part (G : Grading k n M) (a : ℕ) : Submodule k M where
  carrier := {m | G.P a m = m}
  add_mem' h h' := by
    change G.P a _ = _
    rw [map_add, h, h']
  zero_mem' := map_zero _
  smul_mem' c m h := by
    change G.P a _ = _
    rw [← C_smul (n := n), G.const, h]

/-- A map that preserves degrees, in the degree `a`. -/
def atDeg (G : Grading k n M) (G' : Grading k n M') (f : M →ₗ[Poly k n] M')
    (hf : ∀ a m, f (G.P a m) = G'.P a (f m)) (a : ℕ) : part G a →ₗ[k] part G' a where
  toFun m := ⟨f m.1, by change G'.P a _ = _; rw [← hf, m.2]⟩
  map_add' m m' := Subtype.ext (map_add f _ _)
  map_smul' c m := Subtype.ext (by
    change f (c • m.1) = c • f m.1
    rw [← C_smul (n := n), map_smul, C_smul])

lemma atDeg_surjective (G : Grading k n M) (G' : Grading k n M') (f : M →ₗ[Poly k n] M')
    (hf : ∀ a m, f (G.P a m) = G'.P a (f m)) (h : Surjective f) (a : ℕ) :
    Surjective (atDeg G G' f hf a) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := h y
  exact ⟨⟨G.P a x, G.same a x⟩, Subtype.ext ((hf a x).trans hy)⟩

/-- In an exact sequence the dimension of the middle part is the sum of two ranks. -/
lemma rank_add {M₀ : Type*} [AddCommGroup M₀] [Module (Poly k n) M₀] [Module k M₀]
    [IsScalarTower k (Poly k n) M₀] (G₀ : Grading k n M₀) (G : Grading k n M)
    (G' : Grading k n M') (f : M₀ →ₗ[Poly k n] M) (g : M →ₗ[Poly k n] M')
    (hf : ∀ a m, f (G₀.P a m) = G.P a (f m)) (hg : ∀ a m, g (G.P a m) = G'.P a (g m))
    (h : Exact f g) (a : ℕ) [FiniteDimensional k (part G a)] :
    Module.finrank k (part G a) = Module.finrank k (LinearMap.range (atDeg G₀ G f hf a)) +
      Module.finrank k (LinearMap.range (atDeg G G' g hg a)) := by
  have ex : LinearMap.ker (atDeg G G' g hg a) = LinearMap.range (atDeg G₀ G f hf a) := by
    ext ⟨y, hy⟩
    constructor
    · intro h0
      obtain ⟨x, rfl⟩ := (h y).mp (congrArg Subtype.val h0)
      exact ⟨⟨G₀.P a x, G₀.same a x⟩, Subtype.ext ((hf a x).trans hy)⟩
    · rintro ⟨x, hx⟩
      refine Subtype.ext ?_
      change g y = 0
      rw [← show f x.1 = y from congrArg Subtype.val hx]
      exact (h _).mpr ⟨_, rfl⟩
  rw [← ex, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker _).symm

end Parts

/-- The number of monomials of degree `d` in `n` variables. -/
lemma finrank_homogeneous (d : ℕ) :
    FiniteDimensional k (homogeneousSubmodule (Fin n) k d) ∧
    Module.finrank k (homogeneousSubmodule (Fin n) k d) =
      (Finset.finsuppAntidiag (univ : Finset (Fin n)) d).card := by
  have hs : {m : Fin n →₀ ℕ | m.degree = d} = ((Finset.finsuppAntidiag univ d : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  let b : Module.Basis {m : Fin n →₀ ℕ | m.degree = d} k (homogeneousSubmodule (Fin n) k d) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact Module.Basis.ofRepr (AddMonoidAlgebra.supportedEquivFinsupp _)
  have : Finite {m : Fin n →₀ ℕ | m.degree = d} := by rw [hs]; exact Finset.finite_toSet _
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq, hs, Set.ncard_coe_finset]

/-- `H_S = (1 - t)^{-n}`: the number of monomials of degree `d` is the coefficient of `t^d` in
`(1 + t + t² + ⋯)ⁿ`. -/
lemma series_S : (PowerSeries.mk fun d =>
    ((Finset.finsuppAntidiag (univ : Finset (Fin n)) d).card : ℤ)) * (1 - PowerSeries.X) ^ n = 1 := by
  have : (PowerSeries.mk fun d => ((Finset.finsuppAntidiag (univ : Finset (Fin n)) d).card : ℤ)) =
      (PowerSeries.mk 1) ^ n := by
    ext d
    have := PowerSeries.coeff_prod (R := ℤ) (fun _ : Fin n => PowerSeries.mk 1) d univ
    rw [prod_const, card_univ, Fintype.card_fin] at this
    rw [this, PowerSeries.coeff_mk]
    simp
  rw [this, ← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]

lemma finrank_if {E : Type*} [AddCommGroup E] [Module k E] (p : Prop) [Decidable p]
    (W : Submodule k E) (c : ℕ) (h : FiniteDimensional k W ∧ Module.finrank k W = c) :
    FiniteDimensional k (if p then W else ⊥ : Submodule k E) ∧
      Module.finrank k (if p then W else ⊥ : Submodule k E) = if p then c else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact h
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact ⟨inferInstance, finrank_bot _ _⟩

/-- The dimension of the part of degree `a` of a free module with basis elements of degrees `e j`. -/
lemma finrank_free {ι : Type*} [Fintype ι] (e : ι → ℕ) (a : ℕ) :
    FiniteDimensional k (part (free k n e) a) ∧ Module.finrank k (part (free k n e) a) =
      ∑ j, if e j ≤ a then (Finset.finsuppAntidiag (univ : Finset (Fin n)) (a - e j)).card else 0 := by
  let V : ι → Submodule k (Poly k n) := fun j =>
    if e j ≤ a then homogeneousSubmodule (Fin n) k (a - e j) else ⊥
  have hv : ∀ v : ι → Poly k n, v ∈ part (free k n e) a ↔ ∀ j, v j ∈ V j := by
    intro v
    change (free k n e).P a v = v ↔ _
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    change (if e j ≤ a then homogeneousComponent (a - e j) (v j) else 0) = v j ↔ v j ∈ V j
    unfold V
    split_ifs
    · exact ⟨fun h => h ▸ homogeneousComponent_mem _ _, homogeneousComponent_eq_self⟩
    · rw [Submodule.mem_bot, eq_comm]
  have dims := fun j => finrank_if (k := k) (e j ≤ a) _ _ (finrank_homogeneous (k := k) (n := n) (a - e j))
  have fin : ∀ j, FiniteDimensional k (V j) := fun j => (dims j).1
  let φ : part (free k n e) a ≃ₗ[k] ∀ j, V j :=
    { toFun := fun v j => ⟨v.1 j, (hv v.1).mp v.2 j⟩
      invFun := fun v => ⟨fun j => (v j).1, (hv _).mpr fun j => (v j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Module.Finite.equiv φ.symm, ?_⟩
  rw [φ.finrank_eq, Module.finrank_pi_fintype]
  exact sum_congr rfl fun j _ => (dims j).2

/-- The series of a module with a grading. -/
def series {M : Type*} [AddCommGroup M] [Module (Poly k n) M] [Module k M]
    [IsScalarTower k (Poly k n) M] (G : Grading k n M) : PowerSeries ℤ :=
  PowerSeries.mk fun a => (Module.finrank k (part G a) : ℤ)

/-- A free module with one basis element of degree `e` has the series `t^e H_S`. -/
lemma series_free {ι : Type*} [Fintype ι] (e : ι → ℕ) :
    series (free k n e) * (1 - PowerSeries.X) ^ n = ∑ j, PowerSeries.X ^ e j := by
  have : series (free k n e) = ∑ j, PowerSeries.X ^ e j * PowerSeries.mk fun d =>
      ((Finset.finsuppAntidiag (univ : Finset (Fin n)) d).card : ℤ) := by
    ext a
    rw [series, PowerSeries.coeff_mk, (finrank_free e a).2, map_sum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rw [this, sum_mul]
  exact sum_congr rfl fun j _ => by rw [mul_assoc, series_S, mul_one]

/-- `H_M = ∑ (-1)^i H_{F_i}`: in each degree the alternating sum of the dimensions is `0`. -/
theorem alternating {M : Type*} [AddCommGroup M] [Module (Poly k n) M] [Module k M]
    [IsScalarTower k (Poly k n) M] (G : Grading k n M) (ι : ℕ → Type*) [∀ i, Fintype (ι i)]
    (e : ∀ i, ι i → ℕ) (d : ∀ i, (ι (i + 1) → Poly k n) →ₗ[Poly k n] (ι i → Poly k n))
    (ε : (ι 0 → Poly k n) →ₗ[Poly k n] M) (surj : Surjective ε) (ex₀ : Exact (d 0) ε)
    (ex : ∀ i, Exact (d (i + 1)) (d i)) (l : ℕ) (bounded : ∀ i, l < i → IsEmpty (ι i))
    (hε : ∀ a v, ε ((free k n (e 0)).P a v) = G.P a (ε v))
    (hd : ∀ i a v, d i ((free k n (e (i + 1))).P a v) = (free k n (e i)).P a (d i v)) :
    (∀ a, FiniteDimensional k (part G a)) ∧
      series G * (1 - PowerSeries.X) ^ n =
        ∑ i ∈ range (l + 1), (-1) ^ i * ∑ j, PowerSeries.X ^ e i j := by
  have fin := fun i a => (finrank_free (k := k) (n := n) (e i) a).1
  have dims : ∀ a, (Module.finrank k (part G a) : ℤ) = ∑ i ∈ range (l + 1),
      (-1) ^ i * (Module.finrank k (part (free k n (e i)) a) : ℤ) := by
    intro a
    let ρ : ℕ → ℤ := fun i => Module.finrank k (LinearMap.range (atDeg _ _ (d i) (hd i) a))
    have zero := rank_add _ _ _ (d 0) ε (hd 0) hε ex₀ a
    rw [LinearMap.range_eq_top.mpr (atDeg_surjective _ _ ε hε surj a), finrank_top] at zero
    have step := fun i => rank_add _ _ _ (d (i + 1)) (d i) (hd (i + 1)) (hd i) (ex i) a
    have tele : ∀ m, ∑ i ∈ range (m + 1),
        (-1) ^ i * (Module.finrank k (part (free k n (e i)) a) : ℤ) =
        Module.finrank k (part G a) + (-1) ^ m * ρ m := by
      intro m
      induction m with
      | zero =>
        rw [sum_range_one, zero]
        push_cast
        ring
      | succ m ih =>
        rw [sum_range_succ, ih, step m]
        push_cast
        ring
    have last : ρ l = 0 := by
      have := bounded (l + 1) (Nat.lt_succ_self l)
      have h0 : atDeg _ _ (d l) (hd l) a = 0 := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change d l x.1 = 0
        rw [Subsingleton.elim x.1 0, map_zero]
      change ((Module.finrank k _ : ℕ) : ℤ) = 0
      rw [h0, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
    rw [tele l, last, mul_zero, add_zero]
  refine ⟨fun a => ?_, ?_⟩
  · have := fin 0 a
    exact Module.Finite.of_surjective _ (atDeg_surjective _ _ ε hε surj a)
  · have : series G = ∑ i ∈ range (l + 1), (-1) ^ i * series (free k n (e i)) := by
      ext a
      rw [series, PowerSeries.coeff_mk, dims, map_sum]
      refine sum_congr rfl fun i _ => ?_
      have : ((-1) ^ i : PowerSeries ℤ) = PowerSeries.C ((-1) ^ i) := by simp
      rw [this, PowerSeries.coeff_C_mul, series, PowerSeries.coeff_mk]
    rw [this, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, series_free]

/-- The parts of a module with a grading form a direct sum. -/
theorem internal {M : Type*} [AddCommGroup M] [Module (Poly k n) M] [Module k M]
    [IsScalarTower k (Poly k n) M] (G : Grading k n M) : DirectSum.IsInternal (part G) := by
  classical
  have coord : ∀ (x : DirectSum ℕ fun a => part G a) a,
      G.P a (DirectSum.coeAddMonoidHom (part G) x) = x a := by
    intro x a
    induction x using DirectSum.induction_on with
    | zero => simp
    | of b m =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : b = a
      · subst h
        rw [DirectSum.of_eq_same]
        exact m.2
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), ← show G.P b m.1 = m.1 from m.2,
          G.orth a b _ (Ne.symm h)]
        rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]; rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine DFinsupp.ext fun a => Subtype.ext ?_
    exact (coord x a).symm.trans (by rw [hx, map_zero]; rfl)
  · intro m
    obtain ⟨s, hs⟩ := G.fin m
    refine ⟨∑ a ∈ s, DirectSum.of (fun a => part G a) a ⟨G.P a m, G.same a m⟩, ?_⟩
    rw [map_sum, ← hs]
    exact sum_congr rfl fun a _ => by rw [DirectSum.coeAddMonoidHom_of, hs]

/-! ### Step 2. Two polynomials -/

section Two

/-- The grading of a quotient by a graded submodule. -/
def quot {M : Type*} [AddCommGroup M] [Module (Poly k n) M] (G : Grading k n M)
    (N : Submodule (Poly k n) M) (hN : ∀ a, ∀ m ∈ N, G.P a m ∈ N) : Grading k n (M ⧸ N) where
  P a := QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup (G.P a) (fun m hm => hN a m hm)
  const a c m := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    exact congrArg N.mkQ (G.const a c m)
  same a m := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    exact congrArg N.mkQ (G.same a m)
  orth a b m h := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    exact congrArg N.mkQ (G.orth a b m h)
  zero i m := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    exact congrArg N.mkQ (G.zero i m)
  succ a i m := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    exact congrArg N.mkQ (G.succ a i m)
  fin m := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    obtain ⟨s, hs⟩ := G.fin m
    exact ⟨s, (map_sum N.mkQ _ _).symm.trans (congrArg N.mkQ hs)⟩

variable {f g : Poly k n} {a b : ℕ}

/-- `f, g` is a regular sequence: `f ≠ 0`, and if `f` divides `gh`, it divides `h`, as `S` has unique
factorisation. -/
theorem regular_pair (hg : g.IsHomogeneous b) (hb : 0 < b) (h : IsRelPrime f g) :
    Regular ![f, g] (Poly k n) := by
  have f0 : f ≠ 0 := by
    rintro rfl
    have unit : IsUnit g := h (dvd_zero g) dvd_rfl
    have c0 : constantCoeff g = 0 := by
      by_contra hc
      have := hg (d := 0) hc
      simp at this
      omega
    have := unit.map (constantCoeff (R := k) (σ := Fin n))
    rw [c0] at this
    exact not_isUnit_zero this
  rw [regular_iff]
  intro i m hm
  rw [mem_part] at hm ⊢
  obtain ⟨c, hc⟩ := hm
  fin_cases i
  · have e : (univ.filter (· < (0 : Fin 2))) = ∅ := by decide
    refine ⟨c, ?_⟩
    change ∑ j ∈ univ.filter (· < (0 : Fin 2)), _ = _ at hc
    change ∑ j ∈ univ.filter (· < (0 : Fin 2)), _ = _
    rw [e, sum_empty] at hc ⊢
    exact ((mul_eq_zero.mp hc.symm).resolve_left f0).symm
  · have e : (univ.filter (· < (1 : Fin 2))) = {0} := by decide
    change ∑ j ∈ univ.filter (· < (1 : Fin 2)), _ = _ at hc
    change ∃ c, ∑ j ∈ univ.filter (· < (1 : Fin 2)), _ = _
    rw [e, sum_singleton] at hc
    obtain ⟨q, hq⟩ := h.dvd_of_dvd_mul_left ⟨c 0, hc.symm⟩
    exact ⟨fun _ => q, by rw [e, sum_singleton]; exact hq.symm⟩

/-- The grading of `S` by the degree. -/
def poly (k : Type u) [Field k] (n : ℕ) : Grading k n (Poly k n) where
  P a := (homogeneousComponent a).toAddMonoidHom
  const a c m := homogeneousComponent_C_mul _ _ _
  same a m := homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)
  orth a b m h := by
    change homogeneousComponent a (homogeneousComponent b m) = 0
    rw [homogeneousComponent_of_mem (homogeneousComponent_mem _ _), ite_eq_right h]
  zero := X_hom_zero
  succ a i m := X_hom_succ i m a
  fin m := ⟨_, sum_homogeneousComponent m⟩

attribute [local instance] MvPolynomial.decomposition in
/-- The Koszul complex of homogeneous elements preserves degrees if `e_I` has the degree
`∑_{i ∈ I} w_i`. -/
theorem boundary_free {m : ℕ} (x : Fin m → Poly k n) (w : Fin m → ℕ)
    (hx : ∀ i, (x i).IsHomogeneous (w i)) (p D : ℕ) (c : K m (p + 1) (Poly k n)) :
    boundary x p (Poly k n) ((free k n fun I : {I : Finset (Fin m) // I.card = p + 1} =>
        ∑ i ∈ I.1, w i).P D c) =
      (free k n fun I : {I : Finset (Fin m) // I.card = p} => ∑ i ∈ I.1, w i).P D
        (boundary x p (Poly k n) c) := by
  have same : ∀ (q : ℕ) (c : K m q (Poly k n)),
      (free k n fun I : {I : Finset (Fin m) // I.card = q} => ∑ i ∈ I.1, w i).P D c =
        FalseOrder.homPart (homogeneousSubmodule (Fin n) k) w D c := fun q c => by
    ext1 I
    change (if _ then _ else _) = if _ then _ else _
    refine if_congr Iff.rfl ?_ rfl
    exact (decomposition.decompose'_apply _ _).symm
  rw [same, same]
  exact (FalseOrder.homPart_d (homogeneousSubmodule (Fin n) k) x w (fun i a m hm => by
    rw [add_comm]
    exact (hx i).mul hm) D _ _ _ c).symm

/-- Step 2. The series of `S/(f, g)` from the Koszul complex `0 → S → S² → S → S/(f, g) → 0`. -/
theorem pair_series (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) (hb : 0 < b)
    (h : IsRelPrime f g) (N : Submodule (Poly k n) (Poly k n))
    (hN : N = Koszul.part ![f, g] (Poly k n) univ) (hN' : ∀ a, ∀ m ∈ N, (poly k n).P a m ∈ N) :
    series (quot (poly k n) N hN') * (1 - PowerSeries.X) ^ n =
      (1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) := by
  subst hN
  let w : Fin 2 → ℕ := ![a, b]
  have hx : ∀ i, ((![f, g] : Fin 2 → Poly k n) i).IsHomogeneous (w i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  obtain ⟨-, e⟩ := alternating (quot (poly k n) _ hN')
    (fun p => {I : Finset (Fin 2) // I.card = p}) (fun p I => ∑ i ∈ I.1, w i)
    (fun p => boundary ![f, g] p (Poly k n)) (augmentation ![f, g] (Poly k n))
    (augmentation_surjective _) (augmentation_exact _)
    (regular_exact _ (regular_pair hg hb h)) 2
    (fun p hp => ⟨fun I => by have := card_finset_fin_le I.1; have := I.2; omega⟩)
    (fun D c => by
      change Submodule.mkQ _ (if ∑ i ∈ (∅ : Finset (Fin 2)), w i ≤ D then
        homogeneousComponent (D - ∑ i ∈ (∅ : Finset (Fin 2)), w i) (c ⟨∅, _⟩) else 0) =
        Submodule.mkQ _ (homogeneousComponent D (c ⟨∅, _⟩))
      rw [sum_empty, ite_eq_left (Nat.zero_le _), Nat.sub_zero])
    (boundary_free _ w hx)
  rw [e]
  have total : ∀ p, ∑ I : {I : Finset (Fin 2) // I.card = p},
      (PowerSeries.X : PowerSeries ℤ) ^ (∑ i ∈ I.1, w i) =
      ∑ I ∈ (univ : Finset (Fin 2)).powersetCard p, PowerSeries.X ^ (∑ i ∈ I, w i) := fun p =>
    (Finset.sum_subtype _ (fun I => by simp [mem_powersetCard])
      (fun I : Finset (Fin 2) => (PowerSeries.X : PowerSeries ℤ) ^ (∑ i ∈ I, w i))).symm
  have s0 : (univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
  have s1 : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have s2 : (univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  simp only [total]
  rw [sum_range_succ, sum_range_succ, sum_range_one, s0, s1, s2, sum_singleton, sum_singleton,
    sum_pair (by decide), sum_pair (by decide), sum_empty, sum_singleton, sum_singleton]
  change (-1) ^ 0 * PowerSeries.X ^ 0 + (-1) ^ 1 * (PowerSeries.X ^ a + PowerSeries.X ^ b) +
    (-1) ^ 2 * PowerSeries.X ^ (a + b) = _
  ring

end Two

/-! ### The statement -/

/-- Step 1. The series of a graded module with finitely many generators, multiplied by `(1 - t)ⁿ`,
is a polynomial. -/
theorem general {M : Type v} [AddCommGroup M] [Module (Poly k n) M] [Module k M]
    [IsScalarTower k (Poly k n) M] [Module.Finite (Poly k n) M] (G : Grading k n M) :
    (∀ a, FiniteDimensional k (part G a)) ∧
      ∃ q : Polynomial ℤ, series G * (1 - PowerSeries.X) ^ n = (q : PowerSeries ℤ) := by
  obtain ⟨F⟩ := SyzygyVariables.graded_resolution G
  obtain ⟨fin, h⟩ := alternating G (fun i => Fin (F.rank i)) F.deg F.d F.ε F.surj F.exact₀ F.exact n
    (fun i hi => by rw [F.bounded i hi]; infer_instance) F.ε_P F.d_P
  refine ⟨fin, ∑ i ∈ range (n + 1), (-1) ^ i * ∑ j, Polynomial.X ^ F.deg i j, ?_⟩
  rw [h, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, map_sum]
  congr 1
  exact sum_congr rfl fun j _ => by
    rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- x.mod.homological.hilbert-series.solution. For a graded module `M = ⨁ M_d` with finitely many
generators over `S = k[x₁, …, xₙ]` all `M_d` have finite dimension and
`(∑ dim(M_d) t^d) (1 - t)ⁿ` is a polynomial `q` with integer coefficients. For `M = S/(f, g)`, where
`f` and `g` are homogeneous of the positive degrees `a` and `b` without a common factor, it is
`q = (1 - t^a)(1 - t^b)`. -/
theorem certificate (k : Type u) [Field k] (n : ℕ) :
    (∀ (M : Type v) [AddCommGroup M] [Module k M] [Module (MvPolynomial (Fin n) k) M]
      [IsScalarTower k (MvPolynomial (Fin n) k) M] [Module.Finite (MvPolynomial (Fin n) k) M]
      (𝓜 : ℕ → Submodule k M), DirectSum.IsInternal 𝓜 →
      (∀ (i : Fin n) d, ∀ m ∈ 𝓜 d, (X i : MvPolynomial (Fin n) k) • m ∈ 𝓜 (d + 1)) →
      (∀ d, FiniteDimensional k (𝓜 d)) ∧ ∃ q : Polynomial ℤ,
        (PowerSeries.mk fun d => (Module.finrank k (𝓜 d) : ℤ)) * (1 - PowerSeries.X) ^ n =
          (q : PowerSeries ℤ)) ∧
    ∀ (f g : MvPolynomial (Fin n) k) (a b : ℕ), 0 < a → 0 < b → f.IsHomogeneous a →
      g.IsHomogeneous b → IsRelPrime f g →
      let 𝓜 : ℕ → Submodule k (MvPolynomial (Fin n) k ⧸ Ideal.span {f, g}) := fun d =>
        (homogeneousSubmodule (Fin n) k d).map (Ideal.Quotient.mkₐ k (Ideal.span {f, g})).toLinearMap
      DirectSum.IsInternal 𝓜 ∧
      (∀ (i : Fin n) d, ∀ m ∈ 𝓜 d, (X i : MvPolynomial (Fin n) k) • m ∈ 𝓜 (d + 1)) ∧
      (PowerSeries.mk fun d => (Module.finrank k (𝓜 d) : ℤ)) * (1 - PowerSeries.X) ^ n =
        (((1 - Polynomial.X ^ a) * (1 - Polynomial.X ^ b) : Polynomial ℤ) : PowerSeries ℤ) := by
  constructor
  · intro M _ _ _ _ _ 𝓜 h𝓜 hX
    let _ := h𝓜.chooseDecomposition
    have eq : part (ofInternal 𝓜 hX) = 𝓜 := by
      ext a m
      constructor
      · intro h
        rw [← show (ofInternal 𝓜 hX).P a m = m from h]
        exact ofInternal_mem 𝓜 hX a m
      · intro h
        change (DirectSum.decompose 𝓜 m a : M) = m
        rw [DirectSum.decompose_of_mem 𝓜 h, DirectSum.of_eq_same]
    have := general (ofInternal 𝓜 hX)
    rw [series, eq] at this
    exact this
  · intro f g a b _ hb hf hg h 𝓜
    have hI : (Ideal.span {f, g} : Submodule (Poly k n) (Poly k n)) =
        Koszul.part ![f, g] (Poly k n) univ := by
      ext p
      rw [mem_part, Ideal.mem_span_pair]
      constructor
      · rintro ⟨c, d, rfl⟩
        exact ⟨![c, d], by simp [Fin.sum_univ_two, mul_comm]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c 0, c 1, by simp [Fin.sum_univ_two, mul_comm]⟩
    have hI' : ∀ a, ∀ m ∈ (Ideal.span {f, g} : Submodule (Poly k n) (Poly k n)),
        (poly k n).P a m ∈ (Ideal.span {f, g} : Submodule (Poly k n) (Poly k n)) := by
      have mul : ∀ d (c p : Poly k n) e, p.IsHomogeneous e →
          p ∈ (Ideal.span {f, g} : Submodule (Poly k n) (Poly k n)) →
          (poly k n).P d (c * p) ∈ (Ideal.span {f, g} : Submodule (Poly k n) (Poly k n)) := by
        intro d c p e hp hmem
        have := (poly k n).P_smul (homogeneousComponent_eq_self hp : (poly k n).P e p = p) d c
        rw [smul_eq_mul] at this
        rw [this]
        split_ifs
        · exact Submodule.smul_mem _ _ hmem
        · exact Submodule.zero_mem _
      intro d m hm
      obtain ⟨c, c', rfl⟩ := Ideal.mem_span_pair.mp hm
      rw [map_add]
      exact Submodule.add_mem _ (mul d c f a hf (Ideal.subset_span (by simp)))
        (mul d c' g b hg (Ideal.subset_span (by simp)))
    have eq : part (quot (poly k n) (Ideal.span {f, g}) hI') = 𝓜 := by
      ext d m
      constructor
      · intro h
        obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ m
        exact ⟨homogeneousComponent d p, homogeneousComponent_mem _ _, h⟩
      · rintro ⟨p, hp, rfl⟩
        exact congrArg (Submodule.mkQ _) (homogeneousComponent_eq_self hp)
    refine ⟨eq ▸ internal _, fun i d m hm => ?_, ?_⟩
    · rw [← eq] at hm ⊢
      exact ((quot (poly k n) _ hI').succ d i m).trans (congrArg _ hm)
    · have := pair_series hf hg hb h _ hI hI'
      rw [series, eq] at this
      rw [this]
      simp

end Arche.Lessons.Homological.HilbertSeries

