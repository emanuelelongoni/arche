import Arche.Lessons.Characters.SquareRoots

/-!
# Real, quaternionic and complex representations (`grp.induction.real`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Real
open Representation Module Characters.SquareRoots
open scoped Classical ComplexConjugate Quaternion

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

/-- Antilinear maps `V → V`. -/
abbrev Anti (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₛₗ[starRingEnd ℂ] V

/-- The complex conjugation of the coordinates. -/
def bar {n : ℕ} (b : Basis (Fin n) ℂ V) : Anti V where
  toFun v := ∑ i, conj (b.repr v i) • b i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

omit [FiniteDimensional ℂ V] in
lemma bar_repr {n : ℕ} (b : Basis (Fin n) ℂ V) (v : V) (i : Fin n) :
    b.repr (bar b v) i = conj (b.repr v i) := by
  change b.repr (∑ j, conj (b.repr v j) • b j) i = _
  rw [b.repr_sum_self]

omit [FiniteDimensional ℂ V] in
lemma bar_bar {n : ℕ} (b : Basis (Fin n) ℂ V) (v : V) : bar b (bar b v) = v := by
  refine b.ext_elem fun i => ?_
  rw [bar_repr, bar_repr, Complex.conj_conj]

/-- An inner product, antilinear in the first argument, that is invariant under `G`: the average of
the standard one for a basis. -/
def inner : V →ₛₗ[starRingEnd ℂ] Dual ℂ V :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => ∑ g : G, ∑ i, conj ((finBasis ℂ V).repr (ρ g u) i) * (finBasis ℂ V).repr (ρ g v) i)
    (fun u u' v => by simp [add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_left_comm])

lemma inner_apply (u v : V) : inner ρ u v =
    ∑ g : G, ∑ i, conj ((finBasis ℂ V).repr (ρ g u) i) * (finBasis ℂ V).repr (ρ g v) i := rfl

lemma inner_inv (h : G) (u v : V) : inner ρ (ρ h u) (ρ h v) = inner ρ u v := by
  simp only [inner_apply]
  rw [← Equiv.sum_comp (Equiv.mulRight h) (fun g => ∑ i, conj ((finBasis ℂ V).repr (ρ g u) i) *
    (finBasis ℂ V).repr (ρ g v) i)]
  simp [map_mul]

lemma inner_pos (u : V) (hu : u ≠ 0) : ∃ r : ℝ, 0 < r ∧ inner ρ u u = r := by
  refine ⟨∑ g : G, ∑ i, Complex.normSq ((finBasis ℂ V).repr (ρ g u) i), ?_, ?_⟩
  · refine Finset.sum_pos' (fun g _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
      ⟨1, Finset.mem_univ _, ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, (finBasis ℂ V).repr u i ≠ 0 := by
      by_contra! h
      exact hu ((finBasis ℂ V).ext_elem fun i => by rw [h i]; simp)
    refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    rw [map_one ρ]
    exact Complex.normSq_pos.mpr hi
  · rw [inner_apply]
    push_cast
    simp_rw [Complex.normSq_eq_conj_mul_self]

lemma inner_inj : Function.Injective (inner ρ) := by
  refine (injective_iff_map_eq_zero _).mpr fun u h => ?_
  by_contra hu
  obtain ⟨r, hr, e⟩ := inner_pos ρ u hu
  rw [h, LinearMap.zero_apply] at e
  exact hr.ne (by exact_mod_cast e)

/-- Every linear form is `⟨w, ·⟩` for a unique `w`. -/
def riesz : V ≃ₛₗ[starRingEnd ℂ] Dual ℂ V :=
  LinearEquiv.ofBijective (inner ρ) ⟨inner_inj ρ, by
    let c := bar (finBasis ℂ V)
    let T : V →ₗ[ℂ] Dual ℂ V := (inner ρ).comp c
    have inj : Function.Injective T := (inner_inj ρ).comp
      (Function.LeftInverse.injective (g := c) (bar_bar _))
    have surj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm).mp inj
    exact fun f => let ⟨v, hv⟩ := surj f; ⟨c v, hv⟩⟩

/-- A map commutes with the action. -/
def Commutes (J : Anti V) : Prop := ∀ g v, J (ρ g v) = ρ g (J v)

/-- Step 1. The antilinear map `J` with `B(u, v) = ⟨J u, v⟩`. -/
def toAnti (B : Forms V) : Anti V := (riesz ρ).symm.toLinearMap.comp B

lemma toAnti_spec (B : Forms V) (u v : V) : inner ρ (toAnti ρ B u) v = B u v :=
  congrArg (fun f : Dual ℂ V => f v) ((riesz ρ).apply_symm_apply (B u))

/-- Step 1. The bilinear form `B(u, v) = ⟨J u, v⟩`. -/
def toForm (J : Anti V) : Forms V := (inner ρ).comp J

/-- Step 1. The two constructions are inverse to each other. -/
lemma form_anti (B : Forms V) : toForm ρ (toAnti ρ B) = B :=
  LinearMap.ext fun u => LinearMap.ext fun v => toAnti_spec ρ B u v

lemma anti_form (J : Anti V) : toAnti ρ (toForm ρ J) = J :=
  LinearMap.ext fun u => (riesz ρ).symm_apply_apply (J u)

/-- Step 1. The form is invariant exactly if `J` commutes with `G`. -/
lemma invariant_iff (J : Anti V) : invariant ρ (toForm ρ J) ↔ Commutes ρ J := by
  constructor
  · intro h g u
    apply inner_inj ρ
    ext w
    have h1 : inner ρ (J (ρ g u)) (ρ g (ρ g⁻¹ w)) = inner ρ (J u) (ρ g⁻¹ w) := h g u (ρ g⁻¹ w)
    rw [← inner_inv ρ g (J u)] at h1
    simpa using h1
  · intro h g u v
    change inner ρ (J (ρ g u)) (ρ g v) = inner ρ (J u) v
    rw [h, inner_inv]

section Irreducible
variable [IsIrreducible ρ]

omit [Fintype G] in
/-- Schur's lemma for the composite of two antilinear maps. -/
lemma schur (J J' : Anti V) (h : Commutes ρ J) (h' : Commutes ρ J') :
    ∃ c : ℂ, ∀ v, J' (J v) = c • v := by
  let A : V →ₗ[ℂ] V := J'.comp J
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (k := ℂ) (ρ := ρ)).2 ⟨A, fun g => LinearMap.ext fun v => by
      change J' (J (ρ g v)) = ρ g (J' (J v))
      rw [h, h']⟩
  refine ⟨c, fun v => ?_⟩
  exact (congrArg (fun f : ρ.IntertwiningMap ρ => f v) hc).symm

/-- Step 2. If `B(v, u) = ε B(u, v)` with a real `ε` and `B ≠ 0`, then `J² = ε t` with `t > 0`. -/
lemma square (J : Anti V) (hJ : Commutes ρ J) (h0 : J ≠ 0) (ε : ℝ)
    (sym : ∀ u v, toForm ρ J v u = ε * toForm ρ J u v) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, J (J v) = ((ε * t : ℝ) : ℂ) • v := by
  obtain ⟨c, hc⟩ := schur ρ J J hJ hJ
  obtain ⟨u, hu⟩ : ∃ u, J u ≠ 0 := by
    by_contra! h
    exact h0 (LinearMap.ext h)
  obtain ⟨r, hr, er⟩ := inner_pos ρ (J u) hu
  obtain ⟨s, hs, es⟩ := inner_pos ρ u (fun h => hu (by rw [h, map_zero]))
  have h1 : toForm ρ J u (J u) = r := er
  have h2 : toForm ρ J (J u) u = conj c * s := by
    change inner ρ (J (J u)) u = _
    rw [hc, map_smulₛₗ, LinearMap.smul_apply, es, smul_eq_mul]
  have h3 := sym u (J u)
  rw [h1, h2] at h3
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h4 : c = ((ε * (r / s) : ℝ) : ℂ) := by
    have : conj c = ((ε * (r / s) : ℝ) : ℂ) := by
      push_cast
      field_simp
      linear_combination h3
    rw [← Complex.conj_conj c, this, Complex.conj_ofReal]
  exact ⟨r / s, div_pos hr hs, fun v => by rw [hc, h4]⟩

/-- Step 4. A nonzero invariant form with `B(v, u) = ε B(u, v)` exists exactly if there is an
antilinear map `J` that commutes with `G` and has `J² = ε`. -/
lemma form_iff (ε : ℝ) (hε : ε * ε = 1) :
    (∃ B : Forms V, B ≠ 0 ∧ invariant ρ B ∧ ∀ u v, B v u = ε * B u v) ↔
      ∃ J : Anti V, (∀ v, J (J v) = (ε : ℂ) • v) ∧ Commutes ρ J := by
  constructor
  · rintro ⟨B, h0, inv, sym⟩
    let J := toAnti ρ B
    have hB : toForm ρ J = B := form_anti ρ B
    have hJ : Commutes ρ J := (invariant_iff ρ J).mp (by rwa [hB])
    have J0 : J ≠ 0 := fun h => h0 (by
      rw [← hB, h]; ext u v
      change inner ρ 0 v = 0
      rw [map_zero]; rfl)
    obtain ⟨t, ht, hsq⟩ := square ρ J hJ J0 ε (by rw [hB]; exact sym)
    -- divide by the square root of `|c|`
    let a : ℝ := (√t)⁻¹
    have ha : a * a * t = 1 := by
      have h1 : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have h2 : √t * √t = t := Real.mul_self_sqrt ht.le
      change (√t)⁻¹ * (√t)⁻¹ * t = 1
      field_simp
      nlinarith
    refine ⟨(a : ℂ) • J, fun v => ?_, fun g v => ?_⟩
    · change (a : ℂ) • J ((a : ℂ) • J v) = _
      rw [map_smulₛₗ, hsq, Complex.conj_ofReal, smul_smul, smul_smul]
      congr 1
      norm_cast
      linear_combination ε * ha
    · change (a : ℂ) • J (ρ g v) = ρ g ((a : ℂ) • J v)
      rw [hJ, map_smul]
  · rintro ⟨J, hsq, hJ⟩
    have nt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    have hε' : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
    have J0 : J ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have := hsq v
      rw [h] at this
      have h1 : (ε : ℂ) • v = 0 := this.symm
      apply hv
      rw [← one_smul ℂ v, ← hε', mul_smul, h1, smul_zero]
    let B := toForm ρ J
    have B0 : B ≠ 0 := fun h => J0 (by
      rw [← anti_form ρ J, show toForm ρ J = 0 from h]
      ext v
      change (riesz ρ).symm 0 = 0
      rw [map_zero])
    have inv : invariant ρ B := (invariant_iff ρ J).mpr hJ
    -- `(u, v) ↦ B(v, u)` is a multiple of `B`
    let B' : Forms V := LinearMap.flip B
    let J' := toAnti ρ B'
    have hB' : toForm ρ J' = B' := form_anti ρ B'
    have hJ' : Commutes ρ J' := (invariant_iff ρ J').mp (by
      rw [hB']; exact fun g x y => inv g y x)
    obtain ⟨c, hc⟩ := schur ρ J J' hJ hJ'
    have mult : ∃ l : ℂ, ∀ u v, B v u = l * B u v := by
      refine ⟨conj (c * ε), fun u v => ?_⟩
      have h1 : J' u = (c * ε) • J u := by
        have h2 := hc ((ε : ℂ) • J u)
        rw [map_smulₛₗ, hsq, Complex.conj_ofReal, smul_smul, hε', one_smul, smul_smul] at h2
        exact h2
      calc B v u = toForm ρ J' u v := by rw [hB']; rfl
        _ = inner ρ (J' u) v := rfl
        _ = _ := by rw [h1, map_smulₛₗ]; rfl
    obtain ⟨l, hl⟩ := mult
    obtain ⟨u, v, huv⟩ : ∃ u v, B u v ≠ 0 := by
      by_contra! h
      exact B0 (LinearMap.ext fun u => LinearMap.ext fun v => h u v)
    -- applying this twice, `l = ± 1`
    have l2 : l * l = 1 := by
      have := hl v u
      rw [hl u v, ← mul_assoc] at this
      exact mul_right_cancel₀ huv (by rw [one_mul]; exact this.symm)
    obtain ⟨δ, hδ, rfl⟩ : ∃ δ : ℝ, δ * δ = 1 ∧ l = δ := by
      rcases mul_self_eq_one_iff.mp l2 with h | h
      · exact ⟨1, by norm_num, by simp [h]⟩
      · exact ⟨-1, by norm_num, by simp [h]⟩
    -- the sign of `J²` decides which
    obtain ⟨t, ht, ht'⟩ := square ρ J hJ J0 δ hl
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have e : ε = δ * t := by
      have := smul_left_injective ℂ hw ((hsq w).symm.trans (ht' w))
      exact_mod_cast this
    have : δ = ε := by
      rcases mul_self_eq_one_iff.mp hδ with h | h <;> rcases mul_self_eq_one_iff.mp hε with h' | h'
      · rw [h, h']
      · rw [h, h'] at e; linarith
      · rw [h, h'] at e; linarith
      · rw [h, h']
    rw [this] at hl
    exact ⟨B, B0, inv, hl⟩
end Irreducible

omit [Fintype G] in
/-- Step 3. An antilinear `J` with `J² = 1` that commutes with `G` exists exactly if `G` acts by
real matrices in some basis. -/
lemma real_basis : (∃ J : Anti V, (∀ v, J (J v) = v) ∧ Commutes ρ J) ↔
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ V), ∀ g i j, (LinearMap.toMatrix b b (ρ g) i j).im = 0 := by
  constructor
  · rintro ⟨J, hsq, hJ⟩
    have realSmul (r : ℝ) (v : V) : r • v = (r : ℂ) • v := rfl
    -- the real vector space of the fixed vectors
    let V₀ : Submodule ℝ V :=
      { carrier := {v | J v = v}
        add_mem' := fun {a b} ha hb => by
          change J (a + b) = a + b
          rw [map_add, show J a = a from ha, show J b = b from hb]
        zero_mem' := map_zero J
        smul_mem' := fun r v hv => by
          change J (r • v) = r • v
          rw [realSmul, map_smulₛₗ, Complex.conj_ofReal, show J v = v from hv] }
    have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
    let b₀ := finBasis ℝ V₀
    let v : Fin (finrank ℝ V₀) → V := fun i => (b₀ i).1
    have fix (i) : J (v i) = v i := (b₀ i).2
    -- real combinations
    have coe (r : Fin (finrank ℝ V₀) → ℝ) : (∑ i, r i • b₀ i).1 = ∑ i, (r i : ℂ) • v i := by
      rw [← V₀.subtype_apply, map_sum]; rfl
    have comb (x : V) (hx : J x = x) : x = ∑ i, ((b₀.repr ⟨x, hx⟩ i : ℝ) : ℂ) • v i := by
      rw [← coe]
      exact (congrArg Subtype.val (b₀.sum_repr ⟨x, hx⟩)).symm
    have zero (r : Fin (finrank ℝ V₀) → ℝ) (h : ∑ i, (r i : ℂ) • v i = 0) (i) : r i = 0 := by
      have h1 : ∑ i, r i • b₀ i = 0 := Subtype.ext ((coe r).trans h)
      exact Fintype.linearIndependent_iff.mp b₀.linearIndependent r h1 i
    have li : LinearIndependent ℂ v := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
      -- apply `J`, then add and subtract
      have h1 : ∑ i, conj (c i) • v i = 0 := by
        have := congrArg J hc
        rw [map_sum, map_zero] at this
        simpa only [map_smulₛₗ, fix] using this
      have re : ∑ i, ((c i).re : ℂ) • v i = 0 := by
        have : ∑ i, ((c i).re : ℂ) • v i =
            (2 : ℂ)⁻¹ • (∑ i, c i • v i + ∑ i, conj (c i) • v i) := by
          rw [← Finset.sum_add_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← add_smul, Complex.add_conj, smul_smul]
          congr 1; push_cast; ring
        rw [this, hc, h1]; simp
      have im : ∑ i, ((c i).im : ℂ) • v i = 0 := by
        have : ∑ i, ((c i).im : ℂ) • v i =
            (2 * Complex.I)⁻¹ • (∑ i, c i • v i - ∑ i, conj (c i) • v i) := by
          rw [← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_smul, Complex.sub_conj, smul_smul]
          congr 1; push_cast
          field_simp
        rw [this, hc, h1]; simp
      exact Complex.ext (zero _ re i) (zero _ im i)
    have span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      have fixed (x : V) (hx : J x = x) : x ∈ Submodule.span ℂ (Set.range v) := by
        rw [comb x hx]
        exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      intro x _
      have h1 : x = (2 : ℂ)⁻¹ • (x + J x) + Complex.I • ((2 * Complex.I)⁻¹ • (x - J x)) := by
        rw [smul_smul, show Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ by field_simp, ← smul_add,
          add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
        norm_num
      rw [h1]
      refine add_mem (fixed _ ?_) (Submodule.smul_mem _ _ (fixed _ ?_))
      · rw [map_smulₛₗ, map_add, hsq, map_inv₀, Complex.conj_ofNat, add_comm]
      · rw [map_smulₛₗ, map_sub, hsq, map_inv₀, map_mul, Complex.conj_ofNat, Complex.conj_I,
          mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]
    let b := Basis.mk li span
    have hb (i) : b i = v i := by simp [b]
    refine ⟨_, b, fun g i j => ?_⟩
    have h1 : J (ρ g (v j)) = ρ g (v j) := by rw [hJ, fix]
    rw [LinearMap.toMatrix_apply, hb, comb _ h1]
    simp_rw [← hb]
    rw [b.repr_sum_self]
    exact Complex.ofReal_im _
  · rintro ⟨n, b, h⟩
    refine ⟨bar b, bar_bar b, fun g v => ?_⟩
    have onBasis (j : Fin n) : bar b (b j) = b j := by
      refine b.ext_elem fun i => ?_
      rw [bar_repr, b.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    have e : (bar b).comp (ρ g) = (ρ g).comp (bar b) := by
      refine b.ext fun j => ?_
      change bar b (ρ g (b j)) = ρ g (bar b (b j))
      rw [onBasis]
      refine b.ext_elem fun i => ?_
      rw [bar_repr, Complex.conj_eq_iff_im, ← LinearMap.toMatrix_apply]
      exact h g i j
    exact LinearMap.congr_fun e v

omit [Fintype G] [FiniteDimensional ℂ V] in
/-- Step 4. If `J² = -1`, the multiplications by `i` and `J` define an action of the quaternions on
`V`, and `G` acts by quaternionic linear maps. -/
lemma quaternionic (J : Anti V) (hsq : ∀ v, J (J v) = -v) (hJ : Commutes ρ J) :
    ∃ _ : Module ℍ[ℝ] V, (∀ (z : ℂ) (v : V), (z : ℍ[ℝ]) • v = z • v) ∧
      (∀ v : V, (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • v = J v) ∧
      ∀ (g : G) (q : ℍ[ℝ]) (v : V), ρ g (q • v) = q • ρ g v := by
  let I₁ : End ℝ V := (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ
  let J₁ : End ℝ V :=
    { toFun := J
      map_add' := map_add J
      map_smul' := fun r v => by
        change J ((r : ℂ) • v) = (r : ℂ) • J v
        rw [map_smulₛₗ, Complex.conj_ofReal] }
  let B : QuaternionAlgebra.Basis (End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I₁
      j := J₁
      k := I₁ * J₁
      i_mul_i := by
        ext v
        change Complex.I • Complex.I • v = ((-1 : ℝ) • (1 : End ℝ V) + (0 : ℝ) • I₁) v
        rw [smul_smul, Complex.I_mul_I]; simp
      j_mul_j := by
        ext v
        change J (J v) = ((-1 : ℝ) • (1 : End ℝ V)) v
        rw [hsq]; simp
      i_mul_j := rfl
      j_mul_i := by
        ext v
        change J (Complex.I • v) = (0 : ℝ) • J v - Complex.I • J v
        rw [map_smulₛₗ, Complex.conj_I, neg_smul, zero_smul, zero_sub] }
  let F : ℍ[ℝ] →+* End ℝ V := B.liftHom.toRingHom
  have hF (q : ℍ[ℝ]) (v : V) : F q v =
      q.re • v + q.imI • (Complex.I • v) + q.imJ • J v + q.imK • (Complex.I • J v) := rfl
  let M : Module ℍ[ℝ] V := Module.compHom V F
  refine ⟨M, fun z v => ?_, fun v => ?_, fun g q v => ?_⟩
  · change F z v = _
    rw [hF]
    change (z.re : ℂ) • v + (z.im : ℂ) • (Complex.I • v) + (0 : ℝ) • _ + (0 : ℝ) • _ = _
    rw [zero_smul, zero_smul, add_zero, add_zero, smul_smul, ← add_smul, Complex.re_add_im]
  · change F _ v = _
    rw [hF]; simp
  · change ρ g (F q v) = F q (ρ g v)
    have real (r : ℝ) (w : V) : ρ g (r • w) = r • ρ g w := (ρ g).map_smul (r : ℂ) w
    rw [hF, hF, map_add, map_add, map_add, real, real, real, real, map_smul, map_smul, hJ]

/-- `grp.induction.real.proof`. For an irreducible `ρ` with the character `χ` let
`ν = |G|⁻¹ ∑ χ(g²)`. (a) `ν = 1` exactly if some antilinear `J` with `J² = 1` commutes with `G`,
and exactly if `G` acts by real matrices in some basis. (b) `ν = -1` exactly if some antilinear `J`
with `J² = -1` commutes with `G`; then `V` is a vector space over the quaternions on which `G` acts
linearly. (c) `ν = 0` exactly if some value of `χ` is not real. -/
theorem types [IsIrreducible ρ] :
    ((nu ρ = 1 ↔ ∃ J : Anti V, (∀ v, J (J v) = v) ∧ ∀ g v, J (ρ g v) = ρ g (J v)) ∧
      (nu ρ = 1 ↔ ∃ (n : ℕ) (b : Basis (Fin n) ℂ V),
        ∀ g i j, (LinearMap.toMatrix b b (ρ g) i j).im = 0)) ∧
    ((nu ρ = -1 ↔ ∃ J : Anti V, (∀ v, J (J v) = -v) ∧ ∀ g v, J (ρ g v) = ρ g (J v)) ∧
      (nu ρ = -1 → ∃ _ : Module ℍ[ℝ] V, (∀ (z : ℂ) (v : V), (z : ℍ[ℝ]) • v = z • v) ∧
        ∀ (g : G) (q : ℍ[ℝ]) (v : V), ρ g (q • v) = q • ρ g v)) ∧
    (nu ρ = 0 ↔ ∃ g, (ρ.character g).im ≠ 0) := by
  obtain ⟨-, zero, sym, alt⟩ := indicator ρ
  have a : nu ρ = 1 ↔ ∃ J : Anti V, (∀ v, J (J v) = v) ∧ Commutes ρ J := by
    have := form_iff ρ 1 (by norm_num)
    simp only [Complex.ofReal_one, one_mul, one_smul] at this
    exact sym.trans this
  have alternating (B : Forms V) : (∀ x, B x x = 0) ↔ ∀ x y, B y x = ((-1 : ℝ) : ℂ) * B x y := by
    constructor
    · intro h x y
      have t := h (x + y)
      simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at t
      push_cast
      linear_combination t
    · intro h x
      have t := h x x
      push_cast at t
      linear_combination t / 2
  have b : nu ρ = -1 ↔ ∃ J : Anti V, (∀ v, J (J v) = -v) ∧ Commutes ρ J := by
    have := form_iff ρ (-1) (by norm_num)
    simp only [← alternating] at this
    rw [alt, this]
    simp
  refine ⟨⟨a, a.trans (real_basis ρ)⟩, ⟨b, fun h => ?_⟩, zero⟩
  obtain ⟨J, hsq, hJ⟩ := b.mp h
  obtain ⟨M, h1, -, h3⟩ := quaternionic ρ J hsq hJ
  exact ⟨M, h1, h3⟩
end Arche.Lessons.Induction.Real
