import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisParseval
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisShift
import Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisUniform

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisPoint
open Set MeasureTheory Filter Topology Shared BasisShift BasisData BasisParseval OneEnd
noncomputable section
variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {f g v : F}

lemma scale (d : Data P q w l r Λ U V) (cf : ContinuousOn f P.I)
    (h : Adm P (cx q) l r f g v) (n : ℕ) :
    coeff P w U (fun t => f t / w t) n = (Λ n:ℂ) * coeff P w U g n := by
  have c : ContinuousOn (fun s => (Λ n : ℂ) * cx w s * cx (U n) s) P.I :=
    (continuousOn_const.mul (cc d.cw)).mul (cc (d.cu n))
  have e := Identity.exchange h (d.eig n).1 cf c
  rw [coeff,coeff,←intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (e.trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le P.lt.le]
    intro x hx
    have ne := Complex.ofReal_ne_zero.mpr (d.pw x hx).ne'
    unfold cx
    field_simp
  · congr 1
    funext x; unfold cx; ring

lemma kernel (a : Inverse P q l r G) (d : Data P q w l r Λ U V) {x : ℝ} (hx : x ∈ P.I)
    (n : ℕ) : coeff P w U (cx (G x)) n = (U n x:ℂ) / Λ n := by
  have c : ContinuousOn (fun s => (Λ n : ℂ) * cx w s * cx (U n) s) P.I :=
    (continuousOn_const.mul (cc d.cw)).mul (cc (d.cu n))
  obtain ⟨_,z⟩ := a.solve _ c
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (nz d a.reg n))).mpr
  rw [coeff,← intervalIntegral.integral_mul_const]
  refine Eq.trans ?_ (Green.unique a.reg z (d.eig n).1 hx)
  congr 1
  funext s; unfold cx; ring

def mass (P : Coeff) (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∫ t in P.a..P.b, w t * ‖cx (G x) t‖ ^ 2

lemma row (a : Inverse P q l r G) {x : ℝ} (hx : x ∈ P.I) :
    ContinuousOn (cx (G x)) P.I :=
  cc (a.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩))

lemma bounded (a : Inverse P q l r G) (cw : ContinuousOn w P.I) :
    ∃ C, ∀ x ∈ P.I, mass P w G x ≤ C := by
  have c : ContinuousOn (fun z : ℝ × ℝ => w z.2 * ‖cx (G z.1) z.2‖^2) (P.I ×ˢ P.I) :=
    (cw.comp (s := P.I ×ˢ P.I) continuous_snd.continuousOn (fun _ h => h.2)).mul
      ((Complex.continuous_ofReal.comp_continuousOn a.cont).norm.pow 2)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn c
  refine ⟨∫ _ in P.a..P.b, M,fun x hx => ?_⟩
  apply intervalIntegral.integral_mono_on P.lt.le
    ((cw.mul ((row a hx).norm.pow 2)).intervalIntegrable_of_Icc P.lt.le)
    intervalIntegrable_const
  intro t ht
  exact (le_abs_self _).trans (hM (x,t) ⟨hx,ht⟩)


theorem point (a : Inverse P q l r G) (d : Data P q w l r Λ U V)
    (B : HilbertBasis ℕ ℂ (H P))
    (hb : ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ))
    (cf : ContinuousOn f P.I) (h : Adm P (cx q) l r f g v) :
    (∀ x ∈ P.I, Summable (fun n => ‖coeff P w U g n * U n x‖)) ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, coeff P w U g n * U n x) g atTop P.I := by
  have series (y : F) (cy : ContinuousOn y P.I) :=
    (expansion d.cw d.pw d.cu B hb (cy.aestronglyMeasurable measurableSet_Icc)
      (d.cw.mul (cy.norm.pow 2)).integrableOn_Icc).2
  have hg (x) (hx : x ∈ P.I) : HasSum (fun n => ‖(U n x:ℂ) / Λ n‖^2) (mass P w G x) := by
    have z := series _ (row a hx)
    simp_rw [kernel a d hx] at z
    exact z
  have cy : ContinuousOn (fun t => f t / w t) P.I :=
    cf.div (cc d.cw) (fun t ht => Complex.ofReal_ne_zero.mpr (d.pw t ht).ne')
  obtain ⟨C,bd⟩ := bounded a d.cw
  have e (n : ℕ) (x : ℝ) : coeff P w U (fun t => f t / w t) n * ((U n x:ℂ) / Λ n) =
      coeff P w U g n * U n x := by
    have ne := Complex.ofReal_ne_zero.mpr (nz d a.reg n)
    rw [scale d cf h]; field_simp
  have un := BasisUniform.uniform (g := fun n x => (U n x:ℂ) / Λ n)
    (series _ cy).summable hg bd
  simp_rw [e] at un
  have c := un.2.continuousOn (Frequently.of_forall fun N =>
    continuousOn_finsetSum _ (fun n _ => continuousOn_const.mul (cc (d.cu n))))
  exact ⟨un.1,un.2.congr_right (identify d.cw d.pw d.cu B hb h.1.cu c un.2).symm⟩

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisPoint
