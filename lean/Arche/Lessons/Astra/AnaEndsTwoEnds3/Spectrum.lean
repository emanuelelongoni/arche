import Arche.Lessons.Astra.AnaEndsTwoEnds3.Modes
import Arche.Lessons.Astra.AnaEndsTwoEnds3.Factor
import Arche.Lessons.HilbertSpaces.Spectral

/-! # The hanging chain, the ordered zeros and the normalized shapes -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Spectrum

open Set Filter Topology MeasureTheory Shared Kernel Green Modes

open Arche.Lessons.HilbertSpaces.Spectral
open scoped InnerProductSpace ComplexConjugate

def realB (x : ℝ) := (B ↑x).re
def term (x : ℝ) (n : ℕ) := (-x)^n / (n.factorial:ℝ)^2

lemma realSum (x : ℝ) : HasSum (term x) (realB x) := by
  refine (Complex.hasSum_re (sumB ↑x)).congr_fun fun n ↦ ?_
  have e : (term x n : ℂ) = termB ↑x n := by simp [term,termB]
  rw [← e,Complex.ofReal_re]

lemma coerced (x : ℝ) : (realB x : ℂ) = B ↑x := by
  refine (Complex.hasSum_ofReal.mpr (realSum x)).unique ?_
  exact (sumB ↑x).congr_fun (fun _ ↦ by simp [term,termB])

lemma positive {x : ℝ} (h : B ↑x = 0) : 0 < x := by
  by_contra! h'
  have e : 0 ≤ -x := neg_nonneg.mpr h'
  have b := le_hasSum (realSum x) 0 (fun n _ ↦
    div_nonneg (pow_nonneg e n) (sq_nonneg _))
  norm_num [realB,term,h] at b

lemma complete {ι : Type*} {e : ι → H} (o : Orthonormal ℂ e)
    (t : ∀ g : H, (∀ i, ⟪e i,g⟫_ℂ = 0) → g = 0) :
    ∃ b : HilbertBasis ι ℂ H, ⇑b = e := by
  have p : (Submodule.span ℂ (range e))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun g hg ↦ t g fun i ↦ ?_
    exact (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span (mem_range_self i))
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot o p,HilbertBasis.coe_mkOfOrthogonalEqBot o p⟩

lemma detects {ι : Type*} (e : HilbertBasis ι ℂ H) (g : H)
    (h : ∀ i, ⟪e i,g⟫_ℂ = 0) : g = 0 := by
  refine (e.hasSum_repr g).unique ?_
  simp only [e.repr_apply_apply,h,zero_smul]
  exact hasSum_zero

lemma separated {a : ℝ} {b : ℂ} {f g : H} (hf : T f = (a:ℂ) • f)
    (hg : T g = b • g) (hne : (a:ℂ) ≠ b) : ⟪f,g⟫_ℂ = 0 := by
  have h := symmT g f
  rw [hg,hf,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  exact (mul_eq_zero.mp (show (↑a - b) * ⟪f,g⟫_ℂ = 0 by rw [sub_mul,h,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)


lemma one_per {ι : Type*} {e : ι → H} {r : ι → ℝ} (o : Orthonormal ℂ e)
    (nz : ∀ i, r i ≠ 0) (eig : ∀ i, T (e i) = (r i : ℂ) • e i) :
    Function.Injective r := by
  intro i j h
  by_contra n
  obtain ⟨_,a,ha,eq⟩ := eigen (Complex.ofReal_ne_zero.mpr (nz i)) (o.ne_zero i) (eig i)
  obtain ⟨_,b,hb,eq'⟩ := eigen (Complex.ofReal_ne_zero.mpr (nz j)) (o.ne_zero j) (eig j)
  have f : ⟪e i,e j⟫_ℂ = 0 := o.2 n
  rw [eq,eq',h,inner_smul_left,inner_smul_right] at f
  exact (mul_ne_zero (show conj a ≠ 0 by simpa using ha)
    (mul_ne_zero hb (inner_self_ne_zero.mpr (nzMode _)))) f

theorem ordered :
    ∃ (e : HilbertBasis ℕ ℂ H) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧ StrictAnti r ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ n, T (e n) = (r n : ℂ) • e n) := by
  have sy : T.toLinearMap.IsSymmetric := fun f g ↦ (symmT g f).symm
  obtain ⟨_,_,I,v,r,o,nz,eig,⟨_,t,k,order⟩,_,d⟩ :=
    spectral T sy (Arche.Lessons.FredholmOperators.compactSeq (K := T) compact)
  obtain ⟨b,hb⟩ := complete o (fun g h ↦ no_kernel g ((d g).mpr h))
  have inf : Infinite I := by
    refine not_finite_iff_infinite.mp fun fin ↦ ?_
    let := Fintype.ofFinite I
    exact infinite_H (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have p (i : I) : 0 < r i := by
    have q := (eigen (Complex.ofReal_ne_zero.mpr (nz i)) (o.ne_zero i) (eig i)).1
    rw [← Complex.ofReal_inv] at q
    exact inv_pos.mp (positive q)
  have ri := one_per o nz eig
  let l := Equiv.ofInjective k k.injective
  have : Infinite (range k) := Infinite.of_injective l l.injective
  let u := Nat.Subtype.orderIsoOfNat (range k)
  let a := u.toEquiv.trans l.symm
  have m (i : ℕ) : k (a i) = (u i).val :=
    congrArg Subtype.val (l.apply_symm_apply (u i))
  refine ⟨b.reindex a.symm,r ∘ a,fun i ↦ p _,?_,?_,?_⟩
  · intro i j hij
    have q : k (a i) < k (a j) := by rw [m,m]; exact u.strictMono hij
    have h := order _ _ q
    rw [abs_of_pos (p _), abs_of_pos (p _)] at h
    exact lt_of_le_of_ne h (fun e ↦ hij.ne' (a.injective (ri e)))
  · rw [← Nat.cofinite_eq_atTop]
    exact t.comp a.injective.tendsto_cofinite
  intro n
  rw [HilbertBasis.reindex_apply,Equiv.symm_symm,hb]
  exact eig _

def Roots (m : ℕ → ℝ) :=
  (∀ n, 0 < m n) ∧ StrictMono m ∧ Tendsto m atTop atTop ∧
  ∀ z : ℂ, B z = 0 ↔ ∃ n, z = (m n : ℂ)

theorem spectrum :
    ∃ (m : ℕ → ℝ) (e : HilbertBasis ℕ ℂ H), Roots m ∧
      (∀ n, T (e n) = (↑((m n)⁻¹) : ℂ) • e n) ∧
      HasSum (fun n ↦ (m n)⁻¹) 1 ∧ HasSum (fun n ↦ (m n)⁻¹ ^ 2) (1/2) := by
  obtain ⟨e,r,p,a,t,eig⟩ := ordered
  refine ⟨fun n ↦ (r n)⁻¹,e,⟨fun n ↦ inv_pos.mpr (p n),
    fun i j h ↦ (inv_lt_inv₀ (p i) (p j)).mpr (a h),
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall p⟩),
    ?_⟩,?_,?_⟩
  · intro z
    constructor
    · intro hz
      by_contra! h
      exact nzMode z (detects e _ fun n ↦ separated (eig n) (mode_eig hz) (by
        intro q
        apply h n
        simp [q]))
    rintro ⟨n,rfl⟩
    rw [Complex.ofReal_inv]
    exact (eigen (Complex.ofReal_ne_zero.mpr (p n).ne') (e.orthonormal.ne_zero n) (eig n)).1
  · simpa only [inv_inv] using eig
  simpa only [inv_inv] using Factor.trace e r eig


variable {m : ℕ → ℝ} (h : Roots m)
include h

theorem nodes (n : ℕ) :
    {x | x ∈ Ioo (0:ℝ) 1 ∧ Y ↑(m n) x = 0} =
      (fun j ↦ m j / m n) '' (Iio n) ∧
    {x | x ∈ Ioo (0:ℝ) 1 ∧ Y ↑(m n) x = 0}.ncard = n := by
  have p := h.1 n
  have s := h.2.1
  have e : {x | x ∈ Ioo (0:ℝ) 1 ∧ Y ↑(m n) x = 0} =
      (fun j ↦ m j / m n) '' (Iio n) := by
    ext x
    constructor
    · rintro ⟨hx,z⟩
      obtain ⟨j,hj⟩ := (h.2.2.2 _).mp z
      have u : m n * x = m j := Complex.ofReal_injective (by rw [Complex.ofReal_mul]; exact hj)
      refine ⟨j,s.lt_iff_lt.mp ?_,?_⟩
      · rw [← u]
        exact mul_lt_of_lt_one_right p hx.2
      exact (div_eq_iff p.ne').mpr (by rw [mul_comm,u])
    rintro ⟨j,hj,rfl⟩
    refine ⟨⟨div_pos (h.1 _) p,(div_lt_one p).mpr (s hj)⟩,(h.2.2.2 _).mpr ⟨j,?_⟩⟩
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ p.ne']
  refine ⟨e,?_⟩
  rw [e,ncard_image_of_injective _ (fun i j q ↦ s.injective
    ((div_left_inj₀ p.ne').mp q)),ncard_Iio_nat]

theorem orthogonal {i j : ℕ} (a : i ≠ j) :
    ⟪mode ↑(m i),mode ↑(m j)⟫_ℂ = 0 := by
  have E (n) : T (mode ↑(m n)) = (↑((m n)⁻¹) : ℂ) • mode ↑(m n) := by
    rw [Complex.ofReal_inv]
    exact mode_eig ((h.2.2.2 _).mpr ⟨n,rfl⟩)
  exact separated (E i) (E j) (fun u ↦ a (h.2.1.injective (inv_injective
    (Complex.ofReal_injective u))))

/-- One norm-one multiple for each index. Phases may vary independently. -/
theorem arbitrary (e : HilbertBasis ℕ ℂ H)
    (eig : ∀ n, T (e n) = (↑((m n)⁻¹) : ℂ) • e n) (c : ℕ → ℂ)
    (u : ∀ n, ‖c n • mode ↑(m n)‖ = 1) :
    ∃ b : HilbertBasis ℕ ℂ H, ∀ n, b n = c n • mode ↑(m n) := by
  let f := fun n ↦ c n • mode ↑(m n)
  have o : Orthonormal ℂ f := by
    refine ⟨u,fun i j a ↦ ?_⟩
    change ⟪c i • mode ↑(m i),c j • mode ↑(m j)⟫_ℂ = 0
    rw [inner_smul_left,inner_smul_right,orthogonal h a,mul_zero,mul_zero]
  have t : ∀ g : H, (∀ i, ⟪f i,g⟫_ℂ = 0) → g = 0 := by
    intro g hg
    refine detects e g fun n ↦ ?_
    have a : c n ≠ 0 := fun l ↦ by have z := u n; simp [l] at z
    have q := hg n
    rw [show f n = _ from rfl,inner_smul_left] at q
    have v := (mul_eq_zero.mp q).resolve_left (by simpa using a)
    obtain ⟨_,d,_,hd⟩ := eigen (Complex.ofReal_ne_zero.mpr (inv_ne_zero (h.1 n).ne'))
      (e.orthonormal.ne_zero n) (eig n)
    rw [Complex.ofReal_inv,inv_inv] at hd
    rw [hd,inner_smul_left,v,mul_zero]
  obtain ⟨b,hb⟩ := complete o t
  exact ⟨b,fun n ↦ congrFun hb n⟩

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Spectrum
