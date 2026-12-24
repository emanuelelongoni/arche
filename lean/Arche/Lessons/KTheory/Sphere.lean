import Arche.Lessons.KTheory.Column
import Arche.Lessons.KTheory.Maps
import Arche.Lessons.VectorBundles.Clutching

/-! `top.bundles.k-sphere.proof`: complex vector bundles over `S²` and the ring `K(S²)`.
The steps 1 and 2 are in `Column`. -/

noncomputable section
open Matrix Set Topology unitInterval
namespace Arche.Lessons.KTheory.Sphere
open VectorBundles VectorBundles.Shared VectorBundles.Shared.VBundle VectorBundles.Cocycles
  VectorBundles.Clutching VectorBundles.Projections Column Shared
  Arche.Lessons.KTheory.Ring Maps

universe v w

/-! ### The equator of `S²` is the circle -/

lemma coords (x : Sph 2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h : ∑ i, x.1 i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rwa [Fin.sum_univ_three] at h

lemma ht_two (x : Sph 2) : ht x = x.1 2 := rfl

/-- `z = x₁ + i x₂`. -/
def zed (x : Sph 2) : ℂ := ⟨x.1 0, x.1 1⟩

lemma continuous_zed : Continuous zed := by
  have h : zed = fun x => ((x.1 0 : ℝ) : ℂ) + (x.1 1 : ℝ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [zed]
  rw [h]; fun_prop

lemma zed_sq (x : Sph 2) : zed x * star (zed x) = 1 - (ht x : ℂ) ^ 2 := by
  have h := coords x
  apply Complex.ext
  · simp [zed, ht_two, sq] ; nlinarith
  · simp [zed, sq]; ring

lemma zed_mem (x : Equator 2) : zed x.1 ∈ Submonoid.unitSphere ℂ := by
  change zed x.1 ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have h := coords x.1
  have h0 : x.1.1 2 = 0 := x.2
  rw [h0] at h
  simp only [zed]; nlinarith

/-- The equator of `S²` is identified with the circle by `z = x₁ + i x₂`. -/
def eqt : Equator 2 ≃ₜ Circle where
  toFun x := ⟨zed x.1, zed_mem x⟩
  invFun z := ⟨⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simp; nlinarith⟩, by simp [ht, Fin.last]⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    have h0 : x.1.1 2 = 0 := x.2
    ext i; fin_cases i <;> simp [zed, h0]
  right_inv z := Subtype.ext (by apply Complex.ext <;> simp [zed])
  continuous_toFun := (continuous_zed.comp continuous_subtypeVal).subtype_mk zed_mem
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h : Continuous fun z : Circle => (z : ℂ) := continuous_subtypeVal
    fin_cases i
    · exact Complex.continuous_re.comp h
    · exact Complex.continuous_im.comp h
    · exact continuous_const

/-- The same as continuous maps. -/
def eqC : C(Equator 2, Circle) := ⟨eqt, eqt.continuous⟩
def eqI : C(Circle, Equator 2) := ⟨eqt.symm, eqt.symm.continuous⟩

lemma eqt_val (x : Equator 2) : (eqt x : ℂ) = zed x.1 := rfl

/-! ### Step 3: the rank and the degree determine a bundle -/

variable {k l : ℕ}

/-- `deg(det g)` for a gluing map `g`. -/
def gdeg (g : C(Equator 2, GL (Fin k) ℂ)) : ℤ := deg (g.comp eqI)

/-- The gluing map given by a map on `S¹ ⊆ ℂ`. -/
def ofCircle (g : C(Circle, GL (Fin k) ℂ)) : C(Equator 2, GL (Fin k) ℂ) :=
  g.comp eqC

lemma gdeg_ofCircle (g : C(Circle, GL (Fin k) ℂ)) : gdeg (ofCircle g) = deg g := by
  have : (ofCircle g).comp eqI = g := by ext1 z; exact congrArg g (eqt.apply_symm_apply z)
  rw [gdeg, this]

lemma homotopic_iff_gdeg (g h : C(Equator 2, GL (Fin k) ℂ)) : g.Homotopic h ↔ gdeg g = gdeg h := by
  rw [gdeg, gdeg, ← homotopic_iff]
  refine ⟨fun e => e.comp (.refl _), fun e => ?_⟩
  have e' := e.comp (.refl eqC)
  have r : ∀ g : C(Equator 2, GL (Fin k) ℂ),
      (g.comp eqI).comp eqC = g := fun g => by
    ext1 x; exact congrArg g (eqt.symm_apply_apply x)
  rwa [r, r] at e'

/-- `top.bundles.k-sphere`, part (a), first sentence. -/
theorem isom_clutch_iff (g h : C(Equator 2, GL (Fin k) ℂ)) :
    Isom (clutch g) (clutch h) ↔ gdeg g = gdeg h :=
  ((clutching.{0} 2 k).2.2 g h).trans (homotopic_iff_gdeg g h)

/-- `top.bundles.k-sphere`, part (a), second sentence. -/
theorem exists_gdeg (m : ℕ) (d : ℤ) : ∃ g : C(Equator 2, GL (Fin (m + 1)) ℂ), gdeg g = d :=
  ⟨ofCircle (norma m d), by rw [gdeg_ofCircle, deg_norma]⟩

/-- The point `(0, 0, 1)` of `S²`. -/
def north : Sph 2 := (pole 2 true).1

/-- The rank is locally constant and `S²` is connected. -/
theorem exists_rank (E : VBundle.{0, v} ℂ (Sph 2)) : ∃ k, E.HasRank k := by
  have hl : IsLocallyConstant fun x => Module.finrank ℂ (E.Fib x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [φ.finrank_eq hy, φ.finrank_eq hx]
  have : PreconnectedSpace (Sph 2) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
                               exact_mod_cast (by norm_num : 1 < 2 + 1)) _ _)
  exact ⟨_, fun x => hl.apply_eq_of_preconnectedSpace x north⟩

/-- The rank of a bundle over `S²`. -/
def rk (E : VBundle.{0, v} ℂ (Sph 2)) : ℕ := (exists_rank E).choose

lemma rk_spec (E : VBundle.{0, v} ℂ (Sph 2)) : E.HasRank (rk E) := (exists_rank E).choose_spec

lemma rk_eq {E : VBundle.{0, v} ℂ (Sph 2)} (h : E.HasRank k) : rk E = k :=
  (rk_spec E north).symm.trans (h north)

lemma clutch_rank (g : C(Equator 2, GL (Fin k) ℂ)) : (clutch g).HasRank k := fun x =>
  (cover_U x).elim fun b hb => (clutchFrames g b).finrank_eq hb

/-- The degree of a bundle: `deg(det g)` for a gluing map `g` with `E ≅ E_g`. -/
def degree (E : VBundle.{0, v} ℂ (Sph 2)) : ℤ := gdeg (exists_clutch E (rk_spec E)).choose

/-- The degree does not depend on the gluing map. -/
theorem degree_eq {E : VBundle.{0, v} ℂ (Sph 2)} {g : C(Equator 2, GL (Fin k) ℂ)}
    (h : Isom E (clutch g)) : degree E = gdeg g := by
  obtain rfl : rk E = k := rk_eq (h.symm.hasRank (clutch_rank g))
  exact (isom_clutch_iff _ _).1 ((exists_clutch E (rk_spec E)).choose_spec.symm.trans h)

lemma exists_glue (E : VBundle.{0, v} ℂ (Sph 2)) (hE : E.HasRank k) :
    ∃ g : C(Equator 2, GL (Fin k) ℂ), Isom E (clutch g) ∧ degree E = gdeg g := by
  obtain ⟨g, hg⟩ := exists_clutch E hE
  exact ⟨g, hg, degree_eq hg⟩

/-- A bundle of rank `0` has the degree `0`. -/
lemma gdeg_zero (g : C(Equator 2, GL (Fin 0) ℂ)) : gdeg g = 0 := by
  have : (dt 0).comp (g.comp eqI) = pw 0 := by
    ext1 z; exact Units.ext (by rw [pw_val]; simp [dt_val])
  rw [gdeg, deg, this, dg_pw]

lemma degree_zero {E : VBundle.{0, v} ℂ (Sph 2)} (h : E.HasRank 0) : degree E = 0 := by
  obtain ⟨g, -, hg⟩ := exists_glue E h
  rw [hg, gdeg_zero]

/-- `top.bundles.k-sphere.proof`, step 3: a bundle over `S²` is determined by its rank and degree. -/
theorem isom_iff_rank_degree (E : VBundle.{0, v} ℂ (Sph 2)) (F : VBundle.{0, w} ℂ (Sph 2)) :
    Isom E F ↔ rk E = rk F ∧ degree E = degree F := by
  obtain ⟨g, hg, dg⟩ := exists_glue E (rk_spec E)
  constructor
  · intro h
    have hr : rk F = rk E := rk_eq (h.hasRank (rk_spec E))
    exact ⟨hr.symm, dg.trans (degree_eq (h.symm.trans hg)).symm⟩
  · rintro ⟨hr, hd⟩
    obtain ⟨h, hh, dh⟩ := exists_glue F (hr ▸ rk_spec F : F.HasRank (rk E))
    exact hg.trans (((isom_clutch_iff g h).2 (dg.symm.trans (hd.trans dh))).trans hh.symm)

/-- Frames over `U_+` and `U_-` that are compared by `g(r(x))` give the gluing map `g`. -/
lemma isom_of_frames {E : VBundle.{0, v} ℂ (Sph 2)} (φ : ∀ b, E.FrameOn (U 2 b) k)
    (g : C(Equator 2, GL (Fin k) ℂ)) (h : ∀ x (hp : x ∈ U 2 true) (hm : x ∈ U 2 false) v,
      (φ false).equiv ⟨x, hm⟩ v = (φ true).equiv ⟨x, hp⟩ ((g (r 2 ⟨x, hp, hm⟩)).1 *ᵥ v)) :
    Isom E (clutch g) :=
  isom_of_same isOpen_U cover_U (belongs_two (γ := g.comp (r 2)) h) (clutch_belongs g)

/-! ### Step 4: sums and tensor products -/

/-- The block matrix with the blocks `A` and `B`. -/
def dsum (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin l) (Fin l) ℂ) :
    Matrix (Fin (k + l)) (Fin (k + l)) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

lemma det_dsum (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin l) (Fin l) ℂ) :
    (dsum A B).det = A.det * B.det := by
  rw [dsum, det_reindex_self, det_fromBlocks_zero₂₁]

lemma appendL_dsum (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin l) (Fin l) ℂ)
    (x : Fin (k + l) → ℂ) : appendL ℂ k l (dsum A B *ᵥ x) =
      (A *ᵥ (appendL ℂ k l x).1, B *ᵥ (appendL ℂ k l x).2) := by
  have h : (dsum A B *ᵥ x) ∘ finSumFinEquiv = fromBlocks A 0 0 B *ᵥ (x ∘ finSumFinEquiv) := by
    rw [dsum, reindex_apply, submatrix_mulVec_equiv]
    ext i; simp
  have h1 : ∀ y : Fin (k + l) → ℂ, y ∘ finSumFinEquiv =
      Sum.elim (appendL ℂ k l y).1 (appendL ℂ k l y).2 := fun y => by
    ext i; rcases i with i | i <;> rfl
  rw [h1, h1, fromBlocks_mulVec] at h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa using congrFun h (.inl i)
  · simpa using congrFun h (.inr i)

lemma exists_dsum (g : C(Equator 2, GL (Fin k) ℂ)) (h : C(Equator 2, GL (Fin l) ℂ)) :
    ∃ s : C(Equator 2, GL (Fin (k + l)) ℂ), ∀ x, (s x).1 = dsum (g x).1 (h x).1 :=
  exists_toGL (((Units.continuous_val.comp g.continuous).matrix_fromBlocks continuous_const
    continuous_const (Units.continuous_val.comp h.continuous)).matrix_reindex _ _) fun x => by
      rw [isUnit_iff_isUnit_det]
      change IsUnit (dsum (g x).1 (h x).1).det
      rw [det_dsum]
      exact ((isUnit_iff_isUnit_det _).1 (g x).isUnit).mul ((isUnit_iff_isUnit_det _).1 (h x).isUnit)

lemma gdeg_dsum {g : C(Equator 2, GL (Fin k) ℂ)} {h : C(Equator 2, GL (Fin l) ℂ)}
    {s : C(Equator 2, GL (Fin (k + l)) ℂ)} (hs : ∀ x, (s x).1 = dsum (g x).1 (h x).1) :
    gdeg s = gdeg g + gdeg h := by
  rw [gdeg, gdeg, gdeg, deg, deg, deg, ← dg_mul]
  congr 1; ext1 z
  refine Units.ext ?_
  change (s (eqt.symm z)).1.det = (g (eqt.symm z)).1.det * (h (eqt.symm z)).1.det
  rw [hs, det_dsum]

/-- `top.bundles.k-sphere`, part (b), sums. -/
theorem degree_sum (E : VBundle.{0, v} ℂ (Sph 2)) (F : VBundle.{0, w} ℂ (Sph 2)) :
    degree (E.sum F) = degree E + degree F := by
  obtain ⟨g, hg, dg⟩ := exists_glue E (rk_spec E)
  obtain ⟨h, hh, dh⟩ := exists_glue F (rk_spec F)
  obtain ⟨s, hs⟩ := exists_dsum g h
  have key : Isom ((clutch g).sum (clutch h)) (clutch s) :=
    isom_of_frames (fun b => sumFrame (clutchFrames g b) (clutchFrames h b)) s fun x hp hm v => by
      refine Prod.ext ?_ ?_
      · change (clutchFrames g false).equiv ⟨x, hm⟩ (appendL ℂ _ _ v).1 =
          (clutchFrames g true).equiv ⟨x, hp⟩ (appendL ℂ _ _ ((s (r 2 ⟨x, hp, hm⟩)).1 *ᵥ v)).1
        rw [hs, appendL_dsum, clutch_spec g x hp hm]
      · change (clutchFrames h false).equiv ⟨x, hm⟩ (appendL ℂ _ _ v).2 =
          (clutchFrames h true).equiv ⟨x, hp⟩ (appendL ℂ _ _ ((s (r 2 ⟨x, hp, hm⟩)).1 *ᵥ v)).2
        rw [hs, appendL_dsum, clutch_spec h x hp hm]
  rw [degree_eq ((hg.sum hh).trans key), gdeg_dsum hs, dg, dh]

lemma rk_sum (E : VBundle.{0, v} ℂ (Sph 2)) (F : VBundle.{0, w} ℂ (Sph 2)) :
    rk (E.sum F) = rk E + rk F := rk_eq fun x => by
  change Module.finrank ℂ (E.Fib x × F.Fib x) = _
  rw [Module.finrank_prod, rk_spec E x, rk_spec F x]

/-- `(A, B) ↦ A ⊗ B` as a continuous map. -/
def krC (k l : ℕ) : C(GL (Fin k) ℂ × GL (Fin l) ℂ, GL (Fin (k * l)) ℂ) :=
  ⟨fun p => Tensor.kronGL p.1 p.2, Units.continuous_iff.2
    ⟨continuous_kron (Units.continuous_val.comp continuous_fst) (Units.continuous_val.comp continuous_snd),
      continuous_kron ((Units.continuous_iff.1 continuous_fst).2)
        ((Units.continuous_iff.1 continuous_snd).2)⟩⟩

lemma kron_diagonal (a : Fin k → ℂ) (b : Fin l → ℂ) : kron (diagonal a) (diagonal b) =
    diagonal fun n => a (finProdFinEquiv.symm n).1 * b (finProdFinEquiv.symm n).2 := by
  ext m n
  by_cases h : m = n
  · subst h; simp [kron]
  · rw [diagonal_apply_ne _ h]
    have h' : finProdFinEquiv.symm m ≠ finProdFinEquiv.symm n := fun e =>
      h (finProdFinEquiv.symm.injective e)
    rw [kron]
    by_cases h1 : (finProdFinEquiv.symm m).1 = (finProdFinEquiv.symm n).1
    · rw [diagonal_apply_ne b fun h2 => h' (Prod.ext h1 h2), mul_zero]
    · rw [diagonal_apply_ne a h1, zero_mul]

lemma deg_isEmpty {n : ℕ} (hn : n = 0) (g : C(Circle, GL (Fin n) ℂ)) : deg g = 0 := by
  subst hn
  have : (dt 0).comp g = pw 0 := by
    ext1 z; exact Units.ext (by rw [pw_val]; simp [dt_val])
  rw [deg, this, dg_pw]

/-- The degree of `det(g ⊗ h)`: replace `g` and `h` by diagonal matrices. In the determinant each
entry of the first occurs in `l` products and each entry of the second in `k` products. -/
lemma deg_kron (g : C(Circle, GL (Fin k) ℂ)) (h : C(Circle, GL (Fin l) ℂ)) :
    deg ((krC k l).comp (g.prodMk h)) = l * deg g + k * deg h := by
  cases k with
  | zero => rw [deg_isEmpty (Nat.zero_mul l), deg_isEmpty rfl]; simp
  | succ m =>
  cases l with
  | zero => rw [deg_isEmpty (Nat.mul_zero _), deg_isEmpty rfl h]; simp
  | succ n =>
  set d := deg g with hd
  set e := deg h with he
  have H : ((krC _ _).comp (g.prodMk h)).Homotopic ((krC _ _).comp ((norma m d).prodMk (norma n e))) :=
    (ContinuousMap.Homotopic.refl _).comp ((normal_form m g).prodMk (normal_form n h))
  have key : (dt _).comp ((krC _ _).comp ((norma m d).prodMk (norma n e))) =
      pw (((n + 1 : ℕ) : ℤ) * d + ((m + 1 : ℕ) : ℤ) * e) := by
    ext1 z
    refine Units.ext ?_
    change (kron (norma m d z).1 (norma n e z).1).det = _
    have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    rw [norma_val, norma_val, kron_diagonal, det_diagonal, ← finProdFinEquiv.prod_comp,
      Fintype.prod_prod_type, pw_val]
    simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]
    rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
    rw [zpow_add₀ hz, mul_comm _ d, mul_comm _ e, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast]
  rw [deg_invariant H, deg, key, dg_pw]

lemma gdeg_kron (g : C(Equator 2, GL (Fin k) ℂ)) (h : C(Equator 2, GL (Fin l) ℂ)) :
    gdeg ((krC k l).comp (g.prodMk h)) = l * gdeg g + k * gdeg h :=
  deg_kron (g.comp eqI) (h.comp eqI)

/-- By `top.bundles.tensor` (c) the frames `φ_± ⊗ ψ_±` are compared by `g ⊗ h`. -/
lemma tensor_clutch (g : C(Equator 2, GL (Fin k) ℂ)) (h : C(Equator 2, GL (Fin l) ℂ)) :
    Isom (tensor (clutch g) (clutch h)) (clutch ((krC k l).comp (g.prodMk h))) :=
  isom_of_frames (fun b => tensorFrame (isOpen_U b) (clutchFrames g b) (clutchFrames h b)) _
    fun x hp hm v => Tensor.belongs_tensor isOpen_U (clutch_belongs g) (clutch_belongs h)
      true false x hp hm v

/-- `top.bundles.k-sphere`, part (b), tensor products. -/
theorem degree_tensor (E : VBundle.{0, v} ℂ (Sph 2)) (F : VBundle.{0, w} ℂ (Sph 2)) :
    degree (tensor E F) = rk F * degree E + rk E * degree F := by
  obtain ⟨g, hg, dg⟩ := exists_glue E (rk_spec E)
  obtain ⟨h, hh, dh⟩ := exists_glue F (rk_spec F)
  rw [degree_eq ((Tensor.isom_tensor hg hh).trans (tensor_clutch g h)), gdeg_kron, dg, dh]

lemma rk_tensor (E : VBundle.{0, v} ℂ (Sph 2)) (F : VBundle.{0, w} ℂ (Sph 2)) :
    rk (tensor E F) = rk E * rk F := rk_eq fun x => by
  change Module.finrank ℂ (TensorProduct ℂ (E.Fib x) (F.Fib x)) = _
  rw [Module.finrank_tensorProduct, rk_spec E x, rk_spec F x]

/-! ### The line bundle `L` of `top.bundles.eg-lines` -/

/-- The projection `p(x) = ½ (1 + x₃, z̄; z, 1 - x₃)`. -/
def pr (x : Sph 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • !![1 + (ht x : ℂ), star (zed x); zed x, 1 - (ht x : ℂ)]

lemma continuous_pr : Continuous pr := by
  have h1 := Complex.continuous_ofReal.comp (continuous_ht (n := 2))
  have h2 := continuous_zed
  have h : Continuous fun x : Sph 2 =>
      !![1 + (ht x : ℂ), star (zed x); zed x, 1 - (ht x : ℂ)] := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const.add h1
    · exact h2.star
    · exact h2
    · exact continuous_const.sub h1
  exact Continuous.const_smul h (2 : ℂ)⁻¹

lemma pr_mul (x : Sph 2) : pr x * pr x = pr x := by
  have h := zed_sq x
  rw [pr, smul_mul_smul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> simp at h <;>
    first | ring1 | linear_combination (1/4 : ℂ) * h

/-- The bundle `L` whose fibre at `x` is the line `p(x)(ℂ²)`. -/
def Lb : VBundle ℂ (Sph 2) := proj ⟨pr, continuous_pr⟩ pr_mul

/-- The equations of the fibre at `x`. -/
lemma mem_line {x : Sph 2} {w : Fin 2 → ℂ} : w ∈ fix (pr x) ↔
    zed x * w 0 = (1 + (ht x : ℂ)) * w 1 ∧ star (zed x) * w 1 = (1 - (ht x : ℂ)) * w 0 := by
  rw [mem_fix, pr, smul_mulVec, funext_iff, Fin.forall_fin_two]
  simp only [Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
    smul_eq_mul]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination 2 * h1, by linear_combination 2 * h0⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination (1/2 : ℂ) * h1, by linear_combination (1/2 : ℂ) * h0⟩

/-- The columns `(1 + x₃, z)` and `(z̄, 1 - x₃)` of `2 p(x)`. -/
def column (b : Bool) (x : Sph 2) : Fin 2 → ℂ :=
  if b then ![1 + (ht x : ℂ), zed x] else ![star (zed x), 1 - (ht x : ℂ)]

/-- The entry of the column that has no zero over `U_±`. -/
def place (b : Bool) : Fin 2 := if b then 0 else 1

lemma continuous_column (b : Bool) : Continuous (column b) := by
  have h1 := Complex.continuous_ofReal.comp (continuous_ht (n := 2))
  have h2 := continuous_zed
  refine continuous_pi fun i => ?_
  cases b <;> fin_cases i
  · exact h2.star
  · exact continuous_const.sub h1
  · exact continuous_const.add h1
  · exact h2

lemma column_mem (b : Bool) (x : Sph 2) (c : ℂ) : c • column b x ∈ fix (pr x) := by
  have h := zed_sq x
  refine (fix (pr x)).smul_mem c (mem_line.2 ?_)
  cases b <;> simp only [column, Bool.false_eq_true, ite_false, ite_true, cons_val_zero, cons_val_one]
  · exact ⟨by linear_combination h, by ring⟩
  · exact ⟨by ring, by linear_combination h⟩

lemma column_ne (b : Bool) {x : Sph 2} (hx : x ∈ U 2 b) : column b x (place b) ≠ 0 := by
  have hx : ht x ≠ -sgn b := hx
  cases b <;> simp only [column, place, sgn, Bool.false_eq_true, ite_false, ite_true, cons_val_zero,
    cons_val_one, neg_neg] at hx ⊢
  · intro h; exact hx (by exact_mod_cast (sub_eq_zero.1 h).symm)
  · intro h; exact hx (by exact_mod_cast eq_neg_of_add_eq_zero_right h)

/-- A vector of the fibre is a multiple of the column. -/
lemma eq_column (b : Bool) {x : Sph 2} (hx : x ∈ U 2 b) {w : Fin 2 → ℂ} (hw : w ∈ fix (pr x)) :
    (w (place b) / column b x (place b)) • column b x = w := by
  have h0 := column_ne b hx
  obtain ⟨h1, h2⟩ := mem_line.1 hw
  cases b <;> simp only [column, place, Bool.false_eq_true, ite_false, ite_true, cons_val_zero,
    cons_val_one] at h0 ⊢ <;> ext i <;> fin_cases i <;> simp <;> simp at h2 <;> field_simp
  · linear_combination h2
  · linear_combination h1

/-- The frames `φ_+` and `φ_-` of `L`. -/
def lineFrame (b : Bool) : Lb.FrameOn (U 2 b) 1 where
  equiv x :=
    { toFun := fun c => ⟨c 0 • column b x, column_mem b x _⟩
      invFun := fun w => fun _ => w.1 (place b) / column b x (place b)
      map_add' := fun c d => Subtype.ext (add_smul _ _ _)
      map_smul' := fun c d => Subtype.ext (mul_smul _ _ _)
      left_inv := fun c => by
        ext i
        obtain rfl := Subsingleton.elim i 0
        simp [column_ne b x.2]
      right_inv := fun w => Subtype.ext (eq_column b x.2 w.2) }
  cont := proj_continuous_iff.2 ⟨continuous_subtypeVal.comp continuous_fst,
    ((continuous_apply 0).comp continuous_snd).smul
      ((continuous_column b).comp (continuous_subtypeVal.comp continuous_fst))⟩
  cont_symm := by
    have h := proj_continuous_iff.1 (continuous_subtypeVal (p := fun e : Lb.Total => e.base ∈ Clutching.U 2 b))
    exact continuous_pi fun _ => ((continuous_apply _).comp h.2).div
      ((continuous_apply _).comp ((continuous_column b).comp h.1)) fun e => column_ne b e.2

/-- The gluing map `z̄` of `L`. -/
def zbar : C(Equator 2, GL (Fin 1) ℂ) := ofCircle (norma 0 (-1))

lemma zbar_mulVec (x : Equator 2) (c : Fin 1 → ℂ) : (zbar x).1 *ᵥ c = fun _ => star (zed x.1) * c 0 := by
  change (norma 0 (-1) (eqt x)).1 *ᵥ c = _
  rw [norma_val]
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  have : ((eqt x : Circle) : ℂ)⁻¹ = star (zed x.1) := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; rfl
  simp [mulVec_diagonal, ← this]

/-- `top.bundles.eg-lines`: on the equator `φ_-(x, v) = φ_+(x, z̄ v)`, so `L ≅ E_g` with `g = z̄`. -/
theorem line_isom : Isom Lb (clutch zbar) := by
  let γ : ↥(D 2 true ∩ D 2 false) → GL (Fin 1) ℂ := fun x => zbar ⟨x.1, ht_eq_zero x.2.1 x.2.2⟩
  refine isom_of_closed isClosed_D cover_D (fun b => (lineFrame b).restrict (D_subset b))
    (fun b => (clutchFrames zbar b).restrict (D_subset b)) γ (fun x hp hm c => ?_)
    fun x hp hm v => ?_
  · have h0 := ht_eq_zero hp hm
    have hz := zed_sq x
    change _ = (lineFrame true).equiv ⟨x, D_subset _ hp⟩ ((zbar ⟨x, h0⟩).1 *ᵥ c)
    rw [zbar_mulVec]
    refine Subtype.ext ?_
    change c 0 • column false x = (star (zed x) * c 0) • column true x
    rw [h0] at hz
    ext i; fin_cases i <;> simp [column, h0] <;> simp at hz
    · ring
    · linear_combination - c 0 * hz
  · have h := clutch_spec zbar x (D_subset _ hp) (D_subset _ hm) v
    rw [r_eq ⟨x, ht_eq_zero hp hm⟩ ⟨D_subset _ hp, D_subset _ hm⟩] at h
    exact h

lemma line_rk : rk Lb = 1 := rk_eq (line_isom.symm.hasRank (clutch_rank _))

lemma line_degree : degree Lb = -1 := by
  rw [degree_eq line_isom, zbar, gdeg_ofCircle, deg_norma]

/-! ### Step 5: the ring `K(S²)` -/

lemma rk_isom {E F : Bun (Sph 2)} (h : Isom E F) : rk E = rk F := ((isom_iff_rank_degree E F).1 h).1

lemma degree_isom {E F : Bun (Sph 2)} (h : Isom E F) : degree E = degree F :=
  ((isom_iff_rank_degree E F).1 h).2

/-- The homomorphism `ρ : K(S²) → ℤ²` with `ρ([E]) = (rank E, deg E)`. -/
def rho : KRing (Sph 2) →+ ℤ × ℤ :=
  lift (fun E => ((rk E : ℤ), degree E))
    (fun E F h => by simp only [rk_isom h, degree_isom h])
    (fun E F => by simp only [rk_sum, degree_sum, Nat.cast_add, Prod.mk_add_mk])

lemma rho_cls (E : Bun (Sph 2)) : rho (cls E) = ((rk E : ℤ), degree E) := lift_cls _ _ _ E

lemma rk_triv (n : ℕ) : rk (triv (Sph 2) n) = n := rk_eq (trivial_hasRank n)

lemma degree_triv (n : ℕ) : degree (triv (Sph 2) n) = 0 := by
  have h1 : degree (triv (Sph 2) 1) = 0 := by
    have h := degree_isom (⟨Tensor.oneTensor (triv (Sph 2) 1)⟩ : Isom _ _)
    rw [degree_tensor, rk_triv] at h
    push_cast at h; linarith
  induction n with
  | zero => exact degree_zero (trivial_hasRank 0)
  | succ n ih => rw [← degree_isom (trivSum n 1), degree_sum, ih, h1, add_zero]

instance : CompactSpace (Sph 2) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

/-- `ρ` is injective: `[E] - [n]` goes to `0` only if `E` has the rank `n` and the degree `0`. -/
theorem rho_injective : Function.Injective rho := by
  refine (injective_iff_map_eq_zero rho).2 fun ξ hξ => ?_
  obtain ⟨E, n, rfl⟩ := exists_sub_triv ξ
  rw [map_sub, rho_cls, rho_cls, sub_eq_zero, Prod.mk.injEq, rk_triv, degree_triv] at hξ
  have : Isom E (triv (Sph 2) n) := (isom_iff_rank_degree _ _).2
    ⟨by rw [rk_triv]; exact_mod_cast hξ.1, by rw [degree_triv, hξ.2]⟩
  rw [cls_isom this, sub_self]

/-- `ε = [L] - [1]`. -/
def eps : KRing (Sph 2) := cls Lb - cls (triv (Sph 2) 1)

lemma rho_one : rho 1 = (1, 0) := by
  rw [← cls_one, rho_cls, rk_triv, degree_triv]; rfl

lemma rho_eps : rho eps = (0, -1) := by
  rw [eps, map_sub, rho_cls, rho_cls, line_rk, line_degree, rk_triv, degree_triv]; rfl

lemma rho_comb (m n : ℤ) : rho (m • 1 + n • eps) = (m, -n) := by
  rw [map_add, map_zsmul, map_zsmul, rho_one, rho_eps]
  ext <;> simp

/-- `[1]` and `ε` form a basis of `K(S²)`. -/
theorem basis (ξ : KRing (Sph 2)) : ∃! p : ℤ × ℤ, ξ = p.1 • 1 + p.2 • eps := by
  refine ⟨((rho ξ).1, -(rho ξ).2), rho_injective (by rw [rho_comb, neg_neg]), fun p hp => ?_⟩
  rw [hp, rho_comb, neg_neg]

/-- `[E] = k [1] - deg(E) ε`. -/
theorem cls_formula (E : Bun (Sph 2)) : cls E = (rk E : ℤ) • 1 - degree E • eps := by
  apply rho_injective
  rw [sub_eq_add_neg, ← neg_smul, rho_comb, rho_cls, neg_neg]

/-- `ε² = 0`, because `ε² = [L ⊗ L] - 2[L] + [1]` and `deg(L ⊗ L) = -2`. -/
theorem eps_sq : eps ^ 2 = 0 := by
  have h : eps ^ 2 = cls (tensor Lb Lb) - (2 : ℤ) • cls Lb + cls (triv (Sph 2) 1) := by
    rw [eps, cls_tensor, cls_one, zsmul_eq_mul]; push_cast; ring
  apply rho_injective
  rw [h, map_add, map_sub, map_zsmul, rho_cls, rho_cls, rho_cls, rk_tensor, degree_tensor, line_rk,
    line_degree, rk_triv, degree_triv, map_zero]
  rfl

open Polynomial in
/-- The homomorphism `ℤ[t] → K(S²)`, `t ↦ ε`, on the quotient by `(t²)`. -/
def fromPoly : ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ 2} →+* KRing (Sph 2) :=
  Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom _) eps) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eps_sq, zero_mul]

open Polynomial in
/-- `ℤ[t]/(t²) ≅ K(S²)` by `t ↦ ε`: each class has a representative `m + n t`, and `m[1] + n ε` is
zero only for `m = n = 0`. -/
theorem fromPoly_bijective : Function.Bijective fromPoly := by
  have hval : ∀ m n : ℤ, fromPoly (Ideal.Quotient.mk _ (C m + C n * X)) = m • 1 + n • eps :=
    fun m n => by
      rw [fromPoly, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_C,
        eval₂_X, zsmul_eq_mul, zsmul_eq_mul, mul_one]; rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hd : ∀ d < 2, (f - (C (f.coeff 0) + C (f.coeff 1) * X)).coeff d = 0 := fun d hd => by
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · rw [coeff_sub, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero]; ring
      · rw [coeff_sub, coeff_add, coeff_C_succ, coeff_C_mul, coeff_X_one]; ring
    obtain ⟨g, hg⟩ := X_pow_dvd_iff.2 hd
    have e : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ 2}) f =
        Ideal.Quotient.mk _ (C (f.coeff 0) + C (f.coeff 1) * X) :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨g, hg⟩)
    rw [e, hval] at hq
    have h := congrArg rho hq
    rw [rho_comb, rho.map_zero, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [e, h.1, h.2]; simp
  · intro ξ
    obtain ⟨p, hp, -⟩ := basis ξ
    exact ⟨_, (hval p.1 p.2).trans hp.symm⟩

/-- The rank of `m[1] + n ε` at any point is `m`. -/
lemma rankAt_comb (x : Sph 2) (m n : ℤ) : rankAt x (m • 1 + n • eps) = m := by
  have h : rankAt x eps = 0 := by
    rw [eps, map_sub, rankAt_cls, rankAt_cls, line_isom.symm.hasRank (clutch_rank _) x,
      trivial_hasRank 1 x, sub_self]
  rw [map_add, map_zsmul, map_zsmul, map_one, h]; simp

lemma mem_reduced_iff (x : Sph 2) (ξ : KRing (Sph 2)) : ξ ∈ reduced x ↔ ∃ n : ℤ, ξ = n • eps := by
  rw [mem_reduced]
  constructor
  · intro h
    obtain ⟨p, hp, -⟩ := basis ξ
    rw [hp, rankAt_comb] at h
    exact ⟨p.2, by rw [hp, h, zero_smul, zero_add]⟩
  · rintro ⟨n, rfl⟩
    have := rankAt_comb x 0 n
    rwa [zero_smul, zero_add] at this

lemma eps_smul_injective {m n : ℤ} (h : m • eps = n • eps) : m = n := by
  have h := congrArg rho h
  rw [map_zsmul, map_zsmul, rho_eps] at h
  simpa using congrArg Prod.snd h

/-- `n ↦ n ε` is an isomorphism from `ℤ` to the reduced group. -/
theorem exists_reducedEquiv (x : Sph 2) :
    ∃ e : ℤ ≃+ reduced x, ∀ n : ℤ, (e n : KRing (Sph 2)) = n • eps := by
  let f : ℤ →+ reduced x :=
    { toFun := fun n => ⟨n • eps, (mem_reduced_iff x _).2 ⟨n, rfl⟩⟩
      map_zero' := Subtype.ext (zero_smul _ _)
      map_add' := fun m n => Subtype.ext (add_smul _ _ _) }
  refine ⟨AddEquiv.ofBijective f ⟨fun m n h => eps_smul_injective (congrArg Subtype.val h), ?_⟩,
    fun n => rfl⟩
  rintro ⟨ξ, hξ⟩
  obtain ⟨n, rfl⟩ := (mem_reduced_iff x ξ).1 hξ
  exact ⟨n, rfl⟩

/-- `top.bundles.k-sphere.proof`: the parts (a), (b) and (c). Here `gdeg g` is the degree of `det g`,
`rk E` is the constant rank of `E`, `Lb` is the line bundle `L` of `top.bundles.eg-lines` and
`eps = [L] - [1]`. -/
theorem kSphere :
    -- (a)
    ((∀ (k : ℕ) (g h : C(Equator 2, GL (Fin k) ℂ)), Isom (clutch g) (clutch h) ↔ gdeg g = gdeg h) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ d : ℤ, ∃ g : C(Equator 2, GL (Fin k) ℂ), gdeg g = d) ∧
      (∀ E : Bun (Sph 2), E.HasRank (rk E) ∧
        ∃ g : C(Equator 2, GL (Fin (rk E)) ℂ), Isom E (clutch g)) ∧
      (∀ (E : Bun (Sph 2)) (k : ℕ) (g : C(Equator 2, GL (Fin k) ℂ)), Isom E (clutch g) →
        degree E = gdeg g) ∧
      (∀ E : Bun (Sph 2), rk E = 0 → degree E = 0) ∧
      ∀ E F : Bun (Sph 2), Isom E F ↔ rk E = rk F ∧ degree E = degree F) ∧
    -- (b)
    (∀ E F : Bun (Sph 2), degree (E.sum F) = degree E + degree F ∧
      degree (tensor E F) = rk F * degree E + rk E * degree F) ∧
    -- (c)
    (∀ ξ : KRing (Sph 2), ∃! p : ℤ × ℤ, ξ = p.1 • 1 + p.2 • eps) ∧ eps ^ 2 = 0 ∧
    (∃ φ : (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}) ≃+* KRing (Sph 2),
      φ (Ideal.Quotient.mk _ Polynomial.X) = eps) ∧
    (∀ x : Sph 2, (∀ ξ, ξ ∈ reduced x ↔ ∃ n : ℤ, ξ = n • eps) ∧
      ∃ e : ℤ ≃+ reduced x, ∀ n : ℤ, (e n : KRing (Sph 2)) = n • eps) ∧
    ∀ E : Bun (Sph 2), cls E = (rk E : ℤ) • 1 - degree E • eps := by
  refine ⟨⟨fun _ => isom_clutch_iff, fun k hk d => ?_, fun E => ⟨rk_spec E, exists_clutch E (rk_spec E)⟩,
    fun _ _ _ => degree_eq, fun E h => degree_zero (h ▸ rk_spec E), isom_iff_rank_degree⟩,
    fun E F => ⟨degree_sum E F, degree_tensor E F⟩, basis, eps_sq,
    ⟨RingEquiv.ofBijective fromPoly fromPoly_bijective, ?_⟩,
    fun x => ⟨mem_reduced_iff x, exists_reducedEquiv x⟩, cls_formula⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact exists_gdeg m d
  · rw [RingEquiv.ofBijective_apply, fromPoly, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

end Arche.Lessons.KTheory.Sphere
