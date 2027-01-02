import Mathlib
import Arche.Lessons.Forms.Stokes

namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Cube

open Finset MeasureTheory

noncomputable section

abbrev V (k : ℕ) := Fin k → ℝ
variable {k n : ℕ}

def cube (k : ℕ) : Set (V k) := Set.univ.pi fun _ => Set.Ioo 0 1

def simplex (n : ℕ) : Set (V (n+1)) :=
  {s | s 0 < 1 ∧ (∀ i, 0 < s i) ∧ ∀ i : Fin n, s i.succ < s i.castSucc}

def κ (u : V k) : V k := fun i => ∏ j ∈ Iic i, u j

def D (u : V k) : V k →L[ℝ] V k :=
  ContinuousLinearMap.pi fun i => ∑ j ∈ Iic i,
    (∏ l ∈ (Iic i).erase j, u l) • (ContinuousLinearMap.proj j : V k →L[ℝ] ℝ)

theorem deriv (u : V k) : HasFDerivAt κ (D u) u := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact HasFDerivAt.finsetProd (g := fun j (v : V k) => v j)
    (fun j _ => hasFDerivAt_apply j u)

theorem jac (u : V k) : (D u).det = ∏ j, u j ^ (k - 1 - j.val) := by
  change LinearMap.det (D u).toLinearMap = _
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular _ ?_]
  · calc
      _ = ∏ i : Fin k, ∏ j ∈ Iio i, u j := by
        refine prod_congr rfl fun i _ => ?_
        simp [LinearMap.toMatrix'_apply, D, Pi.single_apply,
          mul_ite, Iic_erase]
      _ = ∏ j : Fin k, ∏ _i ∈ Ioi j, u j :=
        prod_comm' (f := fun _ j => u j) (by simp)
      _ = _ := by simp [Fin.card_Ioi]
  · intro i j h
    have lt : i < j := h
    simp [LinearMap.toMatrix'_apply, D, Pi.single_apply,
      mul_ite, not_le.mpr lt]

theorem first (u : V (n+1)) : κ u 0 = u 0 := by
  have h : Iic (0 : Fin (n+1)) = {0} := by ext; simp
  simp [κ, h]

theorem next (u : V (n+1)) (i : Fin n) :
    κ u i.succ = u i.succ * κ u i.castSucc := by
  have h : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [κ, h, prod_insert (by simp), κ]

def ratios (s : V (n+1)) : V (n+1) :=
  Fin.cases (s 0) (fun i => s i.succ / s i.castSucc)

lemma pos {u : V k} (hu : u ∈ cube k) (i : Fin k) : 0 < κ u i :=
  prod_pos fun j _ => (hu j trivial).1

lemma bijective : Set.BijOn κ (cube (n+1)) (simplex n) := by
  have left : Set.LeftInvOn ratios κ (cube (n+1)) := by
    intro u hu
    funext i
    cases i using Fin.cases with
    | zero => simpa [ratios] using first u
    | succ j => simp [ratios, next, (pos hu j.castSucc).ne']
  refine ⟨?_, left.injOn, ?_⟩
  · intro u hu
    refine ⟨by rw [first]; exact (hu 0 trivial).2, pos hu, fun i => ?_⟩
    rw [next]
    exact mul_lt_of_lt_one_left (pos hu _) (hu i.succ trivial).2
  · rintro s ⟨hs,hp,hl⟩
    refine ⟨ratios s, ?_, ?_⟩
    · intro i _
      cases i using Fin.cases with
      | zero => simpa [ratios] using And.intro (hp 0) hs
      | succ j =>
        simpa [ratios] using And.intro (div_pos (hp j.succ) (hp j.castSucc))
          ((div_lt_one (hp j.castSucc)).mpr (hl j))
    · funext i
      induction i using Fin.induction with
      | zero => rw [first]; rfl
      | succ j ih => rw [next, ih]; simp [ratios, (hp j.castSucc).ne']

theorem integral (g : V (n+1) → ℝ) :
    (∫ s in simplex n, g s) =
      ∫ u in cube (n+1), (∏ j, u j ^ (n + 1 - 1 - j.val)) * g (κ u) := by
  rw [← bijective.image_eq, integral_image_eq_integral_abs_det_fderiv_smul volume
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
    (fun x _ => (deriv x).hasFDerivWithinAt) bijective.injOn]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) ?_
  intro u hu
  dsimp only
  rw [jac, abs_of_pos (prod_pos (fun i _ => pow_pos (hu i trivial).1 _)), smul_eq_mul]

def tails (k : ℕ) : V k →L[ℝ] V k :=
  ContinuousLinearMap.pi fun i => ∑ j ∈ Ici i, (ContinuousLinearMap.proj j : V k →L[ℝ] ℝ)

lemma tails_apply (t : V k) (i : Fin k) : tails k t i = ∑ j ∈ Ici i, t j := by
  simp [tails]

lemma tails_det (k : ℕ) : (tails k).det = 1 := by
  change LinearMap.det (tails k).toLinearMap = _
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular ?_]
  · exact prod_eq_one fun i _ => by simp [LinearMap.toMatrix'_apply, tails_apply, Pi.single_apply]
  · intro i j h
    have lt : j < i := h
    simp [LinearMap.toMatrix'_apply, tails_apply, Pi.single_apply, not_le.mpr lt]

def delta (k : ℕ) : Set (V k) := {t | (∑ i, t i) < 1 ∧ ∀ i, 0 < t i}

lemma start (t : V (n+1)) : tails (n+1) t 0 = ∑ i, t i := by simp [tails_apply]

lemma tails_bij : Set.BijOn (tails (n+1)) (delta (n+1)) (simplex n) := by
  let e := LinearMap.equivOfDetNeZero (tails (n+1)).toLinearMap
    (show (tails (n+1)).det ≠ 0 by rw [tails_det]; exact one_ne_zero)
  have diff (t : V (n+1)) (i : Fin n) :
      tails (n+1) t i.castSucc = t i.castSucc + tails (n+1) t i.succ := by
    have eq : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
      ext j
      simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [tails_apply, eq, sum_insert (by simp), tails_apply]
  refine ⟨?_, e.injective.injOn, ?_⟩
  · rintro t ⟨h, p⟩
    refine ⟨by rwa [start], fun i => ?_, fun i => ?_⟩
    · rw [tails_apply]
      exact sum_pos (fun j _ => p j) ⟨i, by simp⟩
    · rw [diff]
      exact lt_add_of_pos_left _ (p _)
  · intro s hs
    obtain ⟨t, ht⟩ := (show Function.Surjective (tails (n+1)) from e.surjective) s
    subst s
    refine ⟨t, ⟨by rw [← start]; exact hs.1, ?_⟩, rfl⟩
    intro i
    cases i using Fin.lastCases with
    | last =>
      have h := hs.2.1 (Fin.last n)
      have h' : Ici (Fin.last n) = {Fin.last n} := by ext; simp
      simpa [tails_apply, h'] using h
    | cast j =>
      have h := hs.2.2 j
      rw [diff] at h
      exact pos_of_lt_add_left h

def simplexT (k : ℕ) : Set (V k) := {t | (∑ i, t i) ≤ 1 ∧ ∀ i, 0 ≤ t i}

lemma boundary : simplexT (n+1) =ᵐ[volume] delta (n+1) := by
  have hp (i : Fin (n+1)) (x : ℝ) : volume {t : V (n+1) | t i = x} = 0 :=
    Measure.pi_hyperplane (α := fun _ => ℝ) (fun _ => volume) i x
  have h1 : ∀ᵐ t : V (n+1) ∂volume, tails (n+1) t 0 ≠ 1 := by
    apply ae_iff.mpr
    simp only [not_not]
    change volume ((tails (n+1)) ⁻¹' {s | s 0 = 1}) = 0
    have nz : (tails (n+1)).det ≠ 0 := by rw [tails_det]; exact one_ne_zero
    rw [Measure.addHaar_preimage_continuousLinearMap volume (f := tails (n+1)) nz,
      hp, mul_zero]
  have h0 : ∀ᵐ t : V (n+1) ∂volume, ∀ i, t i ≠ 0 :=
    ae_all_iff.mpr fun i => ae_iff.mpr (by simpa using hp i 0)
  filter_upwards [h1,h0] with t ht ht'
  rw [start] at ht
  exact and_congr (lt_iff_le_and_ne.trans (and_iff_left ht)).symm
    (forall_congr' fun i => (lt_iff_le_and_ne.trans (and_iff_left (Ne.symm (ht' i)))).symm)

def coordinates (n : ℕ) : V (n+1) ≃ₗ[ℝ] V (n+1) :=
  LinearMap.equivOfDetNeZero (tails (n+1)).toLinearMap
    (show (tails (n+1)).det ≠ 0 by rw [tails_det]; exact one_ne_zero)

theorem change (g : V (n+1) → ℝ) :
    (∫ t in simplexT (n+1), g t) =
      ∫ u in Set.Icc (0 : V (n+1)) 1, (∏ j, u j ^ (n + 1 - 1 - j.val)) *
        g ((coordinates n).symm (κ u)) := by
  have hc : cube (n+1) =ᵐ[volume] Set.Icc 0 1 :=
    Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)
  rw [setIntegral_congr_set boundary, ← setIntegral_congr_set hc,
    ← integral (fun s => g ((coordinates n).symm s)), ← tails_bij.image_eq]
  have hd : MeasurableSet (delta (n+1)) := by
    unfold delta
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_lt (by fun_prop) measurable_const).inter
      (MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (by fun_prop))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hd
    (fun t _ => (tails (n+1)).hasFDerivAt.hasFDerivWithinAt) tails_bij.injOn]
  refine setIntegral_congr_fun hd (fun t _ => ?_)
  rw [tails_det, abs_one, one_smul]
  exact congrArg g ((coordinates n).symm_apply_apply t).symm

open Forms.Stokes
open scoped ContDiff

/-- The inverse of the cumulative-coordinate change, also in dimension zero. -/
def back (k : ℕ) : V k →L[ℝ] V k :=
  (LinearMap.equivOfDetNeZero (tails k).toLinearMap
    (show (tails k).det ≠ 0 by rw [tails_det]; exact one_ne_zero)).symm.toLinearMap.toContinuousLinearMap

def θ (u : V k) : V k := back k (κ u)

lemma tails_back (s : V k) : tails k (back k s) = s :=
  (LinearMap.equivOfDetNeZero (tails k).toLinearMap
    (show (tails k).det ≠ 0 by rw [tails_det]; exact one_ne_zero)).apply_symm_apply s

lemma tails_θ (u : V k) : tails k (θ u) = κ u := tails_back _

lemma θ_smooth : ContDiff ℝ ∞ (θ (k := k)) := by
  unfold θ κ
  exact (back k).contDiff.comp (contDiff_pi.mpr fun i => by fun_prop)

lemma θ_diff (u : V k) : HasFDerivAt θ ((back k).comp (D u)) u :=
  (back k).hasFDerivAt.comp u (deriv u)

lemma θ_jac (u : V k) : (fderiv ℝ θ u).det = ∏ j, u j ^ (k - 1 - j.val) := by
  have h : (tails k).toLinearMap.comp (back k).toLinearMap = LinearMap.id := by
    exact LinearMap.ext tails_back
  have d : LinearMap.det (tails k).toLinearMap = 1 := tails_det k
  have e := congrArg LinearMap.det h
  rw [LinearMap.det_comp, d, one_mul, LinearMap.det_id] at e
  rw [(θ_diff u).fderiv]
  change LinearMap.det ((back k).toLinearMap.comp (D u).toLinearMap) = _
  rw [LinearMap.det_comp, e, one_mul]
  exact jac u

/-- Insert the missing barycentric coordinate as zero. The zeroth coordinate
is implicit, so face zero inserts the unused mass in front of the other coordinates. -/
def face (i : Fin (n+2)) (t : V n) : V (n+1) :=
  Fin.cases (ins 0 (1 - ∑ j, t j) t) (fun j => ins j 0 t) i

lemma κ_ins (i j : Fin (n+1)) (z : ℝ) (u : V n) :
    κ (ins i z u) j =
      (if i ≤ j then z else 1) * ∏ l, if i.succAbove l ≤ j then u l else 1 := by
  have h : Iic j = univ.filter (· ≤ j) := by ext; simp
  rw [κ, h, prod_filter, Fin.prod_univ_succAbove _ i]
  simp [ins]

lemma tails_ins (i j : Fin (n+1)) (z : ℝ) (u : V n) :
    tails (n+1) (ins i z u) j =
      (if j ≤ i then z else 0) + ∑ l, if j ≤ i.succAbove l then u l else 0 := by
  have h : Ici j = univ.filter (j ≤ ·) := by ext; simp
  rw [tails_apply, h, sum_filter, Fin.sum_univ_succAbove _ i]
  simp [ins]

lemma κ_extra (i : Fin (n+1)) (j : Fin n) (u : V n) :
    κ (ins i 1 u) (i.succAbove j) = κ u j := by
  rw [κ_ins, κ, show Iic j = univ.filter (· ≤ j) from by ext; simp, prod_filter]
  simp [Fin.strictMono_succAbove i |>.le_iff_le]

lemma tails_extra (i j : Fin n) (u : V n) :
    tails (n+1) (ins i.castSucc 0 u) (i.succ.succAbove j) = tails n u j := by
  rw [tails_ins, tails_apply, show Ici j = univ.filter (j ≤ ·) from by ext; simp, sum_filter,
    ite_self, zero_add]
  refine sum_congr rfl fun l _ => ?_
  have h : i.succ.succAbove j ≤ i.castSucc.succAbove l ↔ j ≤ l := by
    simp only [Fin.succAbove, Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
  simp only [h]

theorem upper (i : Fin (n+1)) : θ ∘ ins i 1 = face i.castSucc ∘ θ := by
  funext u
  apply (coordinates n).injective
  change tails _ (θ _) = tails _ (face _ _)
  rw [tails_θ]
  funext j
  cases i using Fin.cases with
  | zero =>
    change κ (ins 0 1 u) j = tails _ (ins 0 (1 - ∑ k, θ u k) (θ u)) j
    cases j using Fin.cases with
    | zero => rw [first, tails_ins]; simp [ins]
    | succ j =>
      rw [← Fin.succAbove_zero_apply j, κ_extra, tails_ins]
      simpa [tails_apply, ← sum_filter, show univ.filter (j ≤ ·) = Ici j from by ext; simp]
        using (congrFun (tails_θ u) j).symm
  | succ i =>
    rw [← Fin.succ_castSucc]
    change κ (ins i.succ 1 u) j = tails _ (ins i.castSucc 0 (θ u)) j
    cases j using i.succ.succAboveCases with
    | p j => rw [κ_extra, tails_extra, tails_θ]
    | x =>
      have eq : tails _ (ins i.castSucc 0 (θ u)) i.castSucc =
          tails _ (ins i.castSucc 0 (θ u)) i.succ := by
        rw [tails_ins, tails_ins, ite_self, ite_self]
        congr 1
        refine sum_congr rfl fun l _ => ?_
        have h := i.castSucc.succAbove_ne l
        have : i.castSucc ≤ i.castSucc.succAbove l ↔ i.succ ≤ i.castSucc.succAbove l := by
          simp only [Fin.le_def, ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *
          omega
        simp only [this]
      rw [next, show ins i.succ 1 u i.succ = 1 by simp [ins], one_mul, ← eq,
        ← Fin.succAbove_succ_self i, κ_extra]
      simpa only [Fin.succAbove_succ_self, tails_θ] using (tails_extra i i (θ u)).symm

theorem bottom : θ ∘ ins (Fin.last n) 0 = face (Fin.last (n+1)) ∘ θ := by
  funext u
  apply (coordinates n).injective
  change tails _ (θ _) = tails _ (ins (Fin.last n) 0 (θ u))
  rw [tails_θ]
  funext j
  rw [κ_ins, tails_ins]
  cases j using Fin.lastCases with
  | last => simp
  | cast j =>
    simpa [κ, tails_apply, ← sum_filter, ← prod_filter,
      show univ.filter (j ≤ ·) = Ici j from by ext; simp,
      show univ.filter (· ≤ j) = Iic j from by ext; simp] using (congrFun (tails_θ u) j).symm

lemma θ_mem {u : V (n+1)} (hu : u ∈ box (n+1)) : θ u ∈ simplexT (n+1) := by
  constructor
  · rw [← start, tails_θ, first]
    exact (hu 0 trivial).2
  intro i
  have nonneg (j : Fin (n+1)) : 0 ≤ κ u j := prod_nonneg fun l _ => (hu l trivial).1
  cases i using Fin.lastCases with
  | last =>
    have h := congrFun (tails_θ u) (Fin.last _)
    have e : Ici (Fin.last n) = {Fin.last n} := by ext; simp
    simp only [tails_apply, e, sum_singleton] at h
    exact h.symm ▸ nonneg _
  | cast i =>
    have h : tails _ (θ u) i.castSucc = θ u i.castSucc + tails _ (θ u) i.succ := by
      have eq : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
        ext j
        simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [tails_apply, eq, sum_insert (by simp), tails_apply]
    rw [tails_θ, next] at h
    linarith [mul_le_of_le_one_left (nonneg i.castSucc) (hu i.succ trivial).2]

lemma collapse (i : Fin n) (u : V n) :
    fderiv ℝ (θ ∘ ins i.castSucc 0) u (basis i) = 0 := by
  have h := (θ_diff (ins i.castSucc 0 u)).comp u (faceDeriv i.castSucc 0 u)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, keep, Fin.succAbove_castSucc_self,
    ContinuousLinearMap.comp_apply]
  suffices D (ins i.castSucc 0 u) (basis i.succ) = 0 by rw [this, map_zero]
  funext j
  by_cases e : i.succ ≤ j
  · have mem : i.castSucc ∈ (Iic j).erase i.succ :=
      mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne, mem_Iic.mpr (Fin.castSucc_lt_succ.le.trans e)⟩
    have h : (∏ l ∈ (Iic j).erase i.succ, ins i.castSucc 0 u l) = 0 :=
      prod_eq_zero mem (by simp [ins])
    simp [D, basis, Pi.single_apply, mul_ite, e, h]
  · simp [D, basis, Pi.single_apply, mul_ite, e]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma collapsed (i : Fin n) (W : Form (V (n+1)) n) :
    Forms.Stokes.cube W (θ ∘ ins i.castSucc 0) = 0 := by
  unfold Forms.Stokes.cube
  have h (u : V n) : density W (θ ∘ ins i.castSucc 0) u = 0 :=
    ContinuousAlternatingMap.map_coord_zero _ i (collapse i u)
  simp [h]

lemma topForm (W : V k [⋀^Fin k]→L[ℝ] ℝ) (L : V k →L[ℝ] V k) :
    W (fun i => L (basis i)) = L.det * W basis := by
  let b := Pi.basisFun ℝ (Fin k)
  have hb : basis = (b : Fin k → V k) := by funext i; exact (Pi.basisFun_apply ℝ (Fin k) i).symm
  rw [hb]
  change W.toAlternatingMap (L.toLinearMap ∘ b) = _
  rw [W.toAlternatingMap.eq_smul_basis_det b, smul_apply, b.det_comp, b.det_self,
    mul_one, smul_eq_mul, mul_comm]
  rfl

lemma density_change (W : Form E k) (c : V k → E) (hc : Differentiable ℝ c) (u : V k) :
    density W (c ∘ θ) u = (∏ j, u j^(k-1-j.val)) * density W c (θ u) := by
  unfold density
  rw [fderiv_comp _ (hc _) ((θ_diff u).differentiableAt), ← θ_jac]
  exact topForm ((W (c (θ u))).compContinuousLinearMap (fderiv ℝ c (θ u))) _

lemma simplex_integral (W : Form E k) (c : V k → E) (hc : Differentiable ℝ c) :
    Forms.Stokes.cube W (c ∘ θ) = ∫ x in simplexT k, density W c x := by
  rw [Forms.Stokes.cube, restr]
  have h : box k = Set.Icc (0 : V k) 1 := Set.pi_univ_Icc _ _
  rw [h]
  simp_rw [density_change W c hc]
  cases k with
  | succ n => exact (change (density W c)).symm
  | zero =>
    have hs : simplexT 0 = Set.univ := by ext; simp [simplexT]
    have hi : Set.Icc (0 : V 0) 1 = Set.univ := by
      ext t
      simp [Set.mem_Icc]
    have eq (x : V 0) : θ x = x := Subsingleton.elim _ _
    rw [hi, hs]; simp [eq, volume_pi]

lemma face_diff (i : Fin (n+2)) : Differentiable ℝ (face i) := by
  cases i using Fin.cases with
  | zero =>
    apply differentiable_pi.mpr
    intro j
    cases j using Fin.cases with
    | zero => simp [face, ins]; fun_prop
    | succ j => simp [face, ins]; fun_prop
  | succ i => exact fun x => (faceDeriv i 0 x).differentiableAt

/-- Stokes on a closed simplex, with differential forms smooth in a neighbourhood
of each point and the standard signs for the omitted barycentric coordinates. -/
theorem simplex_stokes (W : Form (V (n+1)) n) (hw : ∀ x ∈ simplexT (n+1), ContDiffAt ℝ ∞ W x) :
    (∫ x in simplexT (n+1), density (extDeriv W) id x) =
      ∑ i : Fin (n+2), (-1 : ℝ)^i.val * ∫ x in simplexT n, density W (face i) x := by
  rw [← simplex_integral _ _ (differentiable_id), Function.id_comp,
    Forms.Stokes.stokes W θ (fun _ hu => hw _ (θ_mem hu)) (fun _ _ => θ_smooth.contDiffAt),
    Fin.sum_univ_castSucc (fun i : Fin (n+2) => _)]
  simp_rw [mul_sub, upper, simplex_integral W _ (face_diff _)]
  rw [sum_sub_distrib, Fin.sum_univ_castSucc (fun i : Fin (n+1) =>
    (-1 : ℝ)^i.val * Forms.Stokes.cube W (θ ∘ ins i 0))]
  simp only [collapsed, mul_zero, sum_const_zero, zero_add, bottom,
    simplex_integral W _ (face_diff _), Fin.val_last, Fin.val_castSucc, pow_succ]
  ring

end
end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Cube
