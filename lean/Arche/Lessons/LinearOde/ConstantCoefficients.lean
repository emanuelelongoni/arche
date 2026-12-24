import Mathlib
noncomputable section
namespace Arche.Lessons.LinearOde.ConstantCoefficients
open Module Polynomial Finset LinearMap
open scoped ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}

def BasisFor {ι : Type} (T : End ℂ V) (b : ι → V) :=
  LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = ker T

def poly (z : Fin r → ℂ) (m : Fin r → ℕ) := ∏ i, (X - C (z i)) ^ m i

private lemma combine (T : End ℂ V) (z : Fin r → ℂ) (hz : Function.Injective z)
    (m : Fin r → ℕ) (b : Fin r → ℕ → V)
    (hb : ∀ i, BasisFor ((T - z i • 1)^m i) (fun k : Fin (m i) => b i k)) :
    BasisFor (aeval T (poly z m)) (fun p : Σ i, Fin (m i) => b p.1 p.2) := by
  classical
  let q := fun i => (X - C (z i)) ^ m i
  let U := fun i => ker (aeval T (q i))
  have cop (i j) (h : i ≠ j) : IsCoprime (q i) (q j) :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hz.ne h)))).pow
  have split (s : Finset (Fin r)) :
      ker (aeval T (∏ i ∈ s, q i)) = s.sup U ∧ s.SupIndep U := by
    induction s using Finset.induction_on with
    | empty => simp [show (1 : End ℂ V) = LinearMap.id by rfl]
    | @insert i s hi ih =>
      have c := IsCoprime.prod_right (t := s) (s := q)
        (fun j hj => cop i j (by rintro rfl; contradiction))
      have dis : Disjoint (U i) (s.sup U) := by
        rw [← ih.1]
        apply Submodule.disjoint_def.mpr
        intro x hx hy
        obtain ⟨a,d,e⟩ := c
        have h := DFunLike.congr_fun (congrArg (aeval T) e) x
        simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, mem_ker.mp hx, mem_ker.mp hy,
          map_zero, zero_add, map_one, one_apply_eq_self] at h
        exact h.symm
      rw [prod_insert hi, sup_insert, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T c, ih.1]
      exact ⟨rfl, ih.2.insert dis⟩
  have sp (i) : Submodule.span ℂ (Set.range (fun k : Fin (m i) => b i k)) = U i := by
    simp only [U,q,map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
    exact (hb i).2
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg
    rw [Fintype.sum_sigma] at hg
    let w := fun i => ∑ k : Fin (m i), g ⟨i,k⟩ • b i k
    have mem (i) : w i ∈ U i := by
      rw [← sp]
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,rfl⟩
    rintro ⟨i,k⟩
    have other : w i ∈ (univ.erase i).sup U := by
      change ∑ j, w j = 0 at hg
      rw [← add_sum_erase _ w (mem_univ i), add_eq_zero_iff_eq_neg] at hg
      rw [hg]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => (le_sup hj : U j ≤ _) (mem j))
    have zero := Submodule.disjoint_def.mp
      ((split univ).2 (subset_univ _) (mem_univ i) (notMem_erase i univ)) _ (mem i) other
    exact Fintype.linearIndependent_iff.mp (hb i).1 (fun j => g ⟨i,j⟩) zero k
  · rw [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion, show poly z m = ∏ i, q i from rfl,
      (split univ).1, sup_univ_eq_iSup]
    exact iSup_congr sp

-- Taking a derivative or a difference removes the first coefficient.
private lemma lower (T : End ℂ V) (b : ℕ → V) (a : ℕ → ℂ) (ha : ∀ i, a i ≠ 0)
    (nz : b 0 ≠ 0) (base : ker T = ℂ ∙ b 0)
    (step : ∀ i, T (b (i+1)) = a i • b i) (m : ℕ) :
    BasisFor (T^m) (fun i : Fin m => b i) := by
  have zero : T (b 0) = 0 := mem_ker.mp (base.symm ▸ Submodule.mem_span_singleton_self _)
  induction m with
  | zero =>
    exact ⟨linearIndependent_empty_type, by simp [show (1 : End ℂ V) = LinearMap.id by rfl]⟩
  | succ m ih =>
    let tail := fun i : Fin m => b (i.val+1)
    have li : LinearIndependent ℂ (T ∘ tail) := by
      have e : T ∘ tail = (fun i : Fin m => Units.mk0 (a i) (ha i)) • (fun i : Fin m => b i) :=
        funext fun i => step i
      rw [e]
      exact ih.1.units_smul _
    have mapped : Submodule.map T (Submodule.span ℂ (Set.range tail)) = ker (T^m) := by
      rw [Submodule.map_span, ← Set.range_comp, ← ih.2]
      apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
      · change T (b (i.val+1)) ∈ _
        rw [step]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      · have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := T ∘ tail) i)
        change T (b (i.val+1)) ∈ _ at h
        rw [step] at h
        simpa [smul_smul,ha] using Submodule.smul_mem _ (a i)⁻¹ h
    constructor
    · rw [linearIndependent_finSucc]
      refine ⟨li.of_comp T, ?_⟩
      intro h
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := tail)).mp h
      change ∑ i, c i • tail i = b 0 at hc
      have d := congrArg T hc
      rw [map_sum,zero] at d
      simp only [map_smul] at d
      have eq := Fintype.linearIndependent_iff.mp li c d
      simp [eq,nz.symm] at hc
    · rw [pow_succ, show T^m * T = (T^m).comp T from rfl, ker_comp,
        ← mapped, Submodule.comap_map_eq, base, sup_comm, ← Submodule.span_union]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i,rfl⟩
      · rintro (rfl|⟨i,rfl⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨i.succ,rfl⟩

private lemma twist (T U L : End ℂ V) (bij : Function.Bijective L) (a : ℂ) (ha : a ≠ 0)
    (step : ∀ u, T (L u) = a • L (U u)) {m : ℕ} {b : Fin m → V}
    (hb : BasisFor (U^m) b) : BasisFor (T^m) (L ∘ b) := by
  have iter (k : ℕ) (u : V) : (T^k) (L u) = a^k • L ((U^k) u) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ' U, mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul,
        step, smul_smul, pow_succ]
  refine ⟨hb.1.map' L (ker_eq_bot.mpr bij.1), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, hb.2]
  ext x
  obtain ⟨u,rfl⟩ := bij.2 x
  rw [Submodule.mem_map, mem_ker, iter,
    smul_eq_zero_iff_right (pow_ne_zero _ ha), map_eq_zero_iff L bij.1]
  simp only [bij.1.eq_iff, exists_eq_right, mem_ker]

def smooth : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)) from contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := fun a f hf => (contDiff_const (c := a)).smul (show ContDiff ℝ ∞ f from hf)

private lemma diff (u : smooth) : Differentiable ℝ u.val :=
  (show ContDiff ℝ ∞ u.val from u.property).differentiable (by simp)

def D : End ℂ smooth where
  toFun u := ⟨deriv u.val, (show ContDiff ℝ (∞+1) u.val by
    simpa using (show ContDiff ℝ ∞ u.val from u.property)).deriv'⟩
  map_add' u v := Subtype.ext (funext fun t => deriv_add (diff u t) (diff v t))
  map_smul' a u := Subtype.ext (funext fun t => deriv_const_smul a (diff u t))

def mon (k : ℕ) : smooth :=
  ⟨fun t => (t : ℂ)^k, show ContDiff ℝ ∞ _ from Complex.ofRealCLM.contDiff.pow k⟩

private lemma polynomials (m : ℕ) : BasisFor (D^m) (fun k : Fin m => mon k) := by
  apply lower D mon (fun i => (i : ℂ)+1) (fun i => by exact_mod_cast Nat.succ_ne_zero i)
  · intro h
    have e := congrFun (congrArg Subtype.val h) 0
    change ((0 : ℝ) : ℂ)^0 = 0 at e
    simp at e
  · ext u
    rw [mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have z (t : ℝ) : deriv u.val t = 0 := congrFun (congrArg Subtype.val h) t
      refine ⟨u.val 0, Subtype.ext (funext fun t => ?_)⟩
      change u.val 0 * (t : ℂ)^0 = u.val t
      rw [pow_zero,mul_one,is_const_of_deriv_eq_zero (diff u) z 0 t]
    · rintro ⟨c,rfl⟩
      rw [map_smul]
      have h : D (mon 0) = 0 := by
        apply Subtype.ext
        change deriv (fun t : ℝ => (t : ℂ)^0) = _
        simp; rfl
      rw [h,smul_zero]
  · intro k
    apply Subtype.ext
    funext t
    change deriv (fun t : ℝ => (t : ℂ)^(k+1)) t = ((k : ℂ)+1) * (t : ℂ)^k
    have e := ((hasDerivAt_id' t).ofReal_comp.pow (k+1)).deriv
    simp at e
    exact e

def weight (z : ℂ) : End ℂ smooth where
  toFun u := ⟨fun t => Complex.exp (z*t) * u.val t,
    show ContDiff ℝ ∞ _ from ((contDiff_const (c := z)).mul Complex.ofRealCLM.contDiff).cexp.mul
      (show ContDiff ℝ ∞ u.val from u.property)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

private lemma single (z : ℂ) (m : ℕ) :
    BasisFor ((D - z • 1)^m) (fun i : Fin m => weight z (mon i)) := by
  have inv (w : ℂ) (u : smooth) : weight (-w) (weight w u) = u := by
    apply Subtype.ext
    funext t
    change Complex.exp (-w*t) * (Complex.exp (w*t) * u.val t) = _
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  have bij : Function.Bijective (weight z) :=
    ⟨Function.LeftInverse.injective (inv z), fun u => ⟨weight (-z) u, by simpa using inv (-z) u⟩⟩
  apply twist (D - z • 1) D (weight z) bij 1 one_ne_zero _ (polynomials m)
  intro u
  rw [one_smul]
  apply Subtype.ext
  funext t
  change deriv (fun t : ℝ => Complex.exp (z*t) * u.val t) t -
    z * (Complex.exp (z*t) * u.val t) = Complex.exp (z*t) * deriv u.val t
  rw [((((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp).fun_mul (diff u t).hasDerivAt).deriv]
  simp only [Complex.ofReal_one]
  ring

/-- ana.ode.constant-coefficients.proof (a). Smooth exponential monomials. -/
theorem functions (z : Fin r → ℂ) (hz : Function.Injective z) (m : Fin r → ℕ) :
    BasisFor (aeval D (poly z m))
      (fun p : Σ i, Fin (m i) => weight (z p.1) (mon p.2)) :=
  combine D z hz m (fun i k => weight (z i) (mon k)) (fun i => single (z i) (m i))


abbrev Seq := ℕ → ℂ
def S : End ℂ Seq where
  toFun u j := u (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta : End ℂ Seq := S - 1
def choose (k j : ℕ) : ℂ := j.choose k
def spike (k j : ℕ) : ℂ := if j = k then 1 else 0

private lemma triangular (T : End ℂ Seq) (m : ℕ) (b : ℕ → Seq)
    (kill : ∀ k < m, T (b k) = 0)
    (unique : ∀ u, T u = 0 → (∀ j < m, u j = 0) → u = 0)
    (diag : ∀ k, b k k = 1) (off : ∀ j k, j < k → b k j = 0) :
    BasisFor T (fun k : Fin m => b k) := by
  let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k => b k i
  have tri : B.IsLowerTriangular := by
    intro i k h
    exact off i k h
  have unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular B tri]
    simp [B,diag]
  have eval (c : Fin m → ℂ) (i : Fin m) :
      B.mulVec c i = (∑ k : Fin m, c k • b k) i := by
    simp [Matrix.mulVec, dotProduct, B, Finset.sum_apply, mul_comm]
  have sub : Submodule.span ℂ (Set.range fun k : Fin m => b k) ≤ ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact mem_ker.mpr (kill k k.isLt)
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c h
    have e : B.mulVec c = B.mulVec 0 := by
      funext i
      rw [eval,h,Matrix.mulVec_zero]
      rfl
    exact fun i => congrFun (Matrix.mulVec_injective_iff_isUnit.mpr unit e) i
  · refine le_antisymm sub ?_
    intro u hu
    obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (fun i => u i)
    have mem : (∑ k : Fin m, c k • b k) ∈ Submodule.span ℂ (Set.range fun k : Fin m => b k) :=
      (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,rfl⟩
    have e := unique ((∑ k : Fin m, c k • b k) - u)
      (mem_ker.mp ((ker T).sub_mem (sub mem) hu)) (fun j hj =>
        sub_eq_zero.mpr ((eval c ⟨j,hj⟩).symm.trans (congrFun hc ⟨j,hj⟩)))
    rwa [sub_eq_zero.mp e] at mem

private lemma differences (m : ℕ) :
    BasisFor (delta^m) (fun k : Fin m => choose k) := by
  have pascal (k : ℕ) : delta (choose (k+1)) = choose k := by
    funext j
    change ((j+1).choose (k+1) : ℂ) - (j.choose (k+1) : ℂ) = _
    simp [Nat.choose_succ_succ,choose]
  have kill (d k : ℕ) (h : k < d) : (delta^d) (choose k) = 0 := by
    induction d generalizing k with
    | zero => omega
    | succ d ih =>
      rw [pow_succ, mul_apply_eq_comp]
      cases k with
      | zero =>
        have e : delta (choose 0) = 0 := by
          funext j
          change ((j+1).choose 0 : ℂ) - (j.choose 0 : ℂ) = 0
          simp
        rw [e,map_zero]
      | succ k => rw [pascal]; exact ih k (by omega)
  apply triangular _ m choose (kill m) _ (by simp [choose])
    (fun j k h => by simp [choose,Nat.choose_eq_zero_of_lt h])
  intro u hu init
  induction m generalizing u with
  | zero => simpa using hu
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at hu
    have d := ih (delta u) hu (fun j hj => by
      change u (j+1) - u j = 0
      rw [init _ (by omega), init _ (by omega), sub_self])
    funext j
    change u j = 0
    induction j with
    | zero => exact init _ (by omega)
    | succ j ihj =>
      have e : u (j+1) - u j = 0 := congrFun d j
      exact (sub_eq_zero.mp e).trans ihj

def scale (z : ℂ) : End ℂ Seq where
  toFun u j := z^j * u j
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

def mode (z : ℂ) (k : ℕ) : Seq := if z = 0 then spike k else scale z (choose k)

private lemma discrete (z : ℂ) (m : ℕ) :
    BasisFor ((S - z • 1)^m) (fun k : Fin m => mode z k) := by
  by_cases hz : z ≠ 0
  · simp only [mode, ite_eq_right hz]
    have inv (w : ℂ) (hw : w ≠ 0) (u : Seq) : scale w⁻¹ (scale w u) = u := by
      funext j
      change (w⁻¹)^j * (w^j * u j) = _
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, one_mul]
    have bij : Function.Bijective (scale z) :=
      ⟨Function.LeftInverse.injective (inv z hz), fun u => ⟨scale z⁻¹ u, by
        simpa using inv z⁻¹ (inv_ne_zero hz) u⟩⟩
    apply twist _ delta (scale z) bij z hz _ (differences m)
    intro u
    funext j
    change z^(j+1) * u (j+1) - z * (z^j * u j) = z * (z^j * (u (j+1)-u j))
    ring
  · push Not at hz
    subst z
    simp only [zero_smul,sub_zero,mode,ite_true]
    have shift (d : ℕ) (u : Seq) (j : ℕ) : (S^d) u j = u (j+d) := by
      induction d generalizing u with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, mul_apply_eq_comp, ih]
        exact congrArg u (by omega : j+d+1 = j+(d+1))
    apply triangular _ m spike
    · intro k hk
      funext j
      rw [shift]
      simp [spike,show j+m ≠ k by omega]
    · intro u hu init
      funext j
      by_cases h : j < m
      · exact init j h
      · have e := congrFun hu (j-m)
        rwa [shift,Nat.sub_add_cancel (by omega : m ≤ j)] at e
    · simp [spike]
    · intro j k h; simp [spike,h.ne]

/-- ana.ode.constant-coefficients.proof (b,c). Binomial modes and initial spikes. -/
theorem sequences (z : Fin r → ℂ) (hz : Function.Injective z) (m : Fin r → ℕ) :
    BasisFor (aeval S (poly z m)) (fun p : Σ i, Fin (m i) => mode (z p.1) p.2) :=
  combine S z hz m (fun i => mode (z i)) (fun i => discrete (z i) (m i))


/-- ana.ode.constant-coefficients.proof. Both kernel bases for the same polynomial. -/
theorem bases (z : Fin r → ℂ) (hz : Function.Injective z) (m : Fin r → ℕ) :
    BasisFor (aeval D (poly z m))
      (fun p : Σ i, Fin (m i) => weight (z p.1) (mon p.2)) ∧
    BasisFor (aeval S (poly z m)) (fun p : Σ i, Fin (m i) => mode (z p.1) p.2) :=
  ⟨functions z hz m, sequences z hz m⟩
end Arche.Lessons.LinearOde.ConstantCoefficients
