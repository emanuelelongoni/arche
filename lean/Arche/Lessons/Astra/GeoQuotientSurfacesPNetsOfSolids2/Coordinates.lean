import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Poles

noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Coordinates

open Arche.Lessons.Linear.SU2CoversSO3
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1
open Poles (W)
open Matrix MvPolynomial
open scoped ComplexConjugate

abbrev Form := MvPolynomial (Fin 2) ℂ
def diag (ζ : ℂ) : Form →ₐ[ℂ] Form := aeval ![C ζ * X 0, C ζ⁻¹ * X 1]
def flip : Form →ₐ[ℂ] Form := aeval ![X 1, -X 0]

def Invariant (G : Subgroup Q) (E : W ≃ₗ[ℂ] W) (P : Form) : Prop :=
  ∀ g : G, ∀ v, eval (E.symm (psi g.val.val *ᵥ E v)) P = eval v P

abbrev act (q : Q) (v : W) := psi q.val *ᵥ v

lemma act_mul (q r : Q) (v : W) : act (q*r) v = act q (act r v) := by
  change psi (q.val*r.val) *ᵥ v = _
  rw [psi_mul,← mulVec_mulVec]

lemma act_one (v : W) : act 1 v = v := by
  change psi 1 *ᵥ v = v
  rw [psi_one,one_mulVec]

def stabilizing (E : W ≃ₗ[ℂ] W) (P : Form) : Subgroup Q where
  carrier := {g | ∀ v, eval (E.symm (act g (E v))) P = eval v P}
  one_mem' := by intro v; rw [act_one,E.symm_apply_apply]
  mul_mem' := by
    intro q r hq hr v
    rw [act_mul,← hr v]
    simpa only [E.apply_symm_apply] using hq (E.symm (act r (E v)))
  inv_mem' := by
    intro q hq v
    simpa only [E.apply_symm_apply,← act_mul,mul_inv_cancel,act_one,E.symm_apply_apply]
      using (hq (E.symm (act q⁻¹ (E v)))).symm

lemma invariant_iff (G : Subgroup Q) (E : W ≃ₗ[ℂ] W) (P : Form) :
    Invariant G E P ↔ G ≤ stabilizing E P :=
  ⟨fun h q hq => h ⟨q,hq⟩, fun h q => h q.property⟩

def area (v w : W) : ℂ := v 0*w 1 - v 1*w 0

lemma preserved (q : Q) (v w : W) : area (act q v) (act q w) = area v w := by
  have h : (psi q.val).det = 1 := by simp [psi_det,norm_one]
  unfold area
  conv_rhs => rw [← one_mul (v 0*w 1 - v 1*w 0),← h]
  simp [act,mulVec,dotProduct,Fin.sum_univ_succ,det_fin_two]
  ring

lemma reciprocal {q : Q} {v w : W} {ζ η : ℂ} (h : area v w ≠ 0)
    (hv : act q v = ζ • v) (hw : act q w = η • w) : act q w = ζ⁻¹ • w := by
  have hm : ζ * η = 1 := by
    apply mul_right_cancel₀ h
    rw [one_mul]
    conv_rhs => rw [← preserved q, hv, hw]
    simp [area]
    ring
  rw [hw,eq_inv_of_mul_eq_one_right hm]

def cols (v w : W) : Matrix (Fin 2) (Fin 2) ℂ := !![v 0,w 0;v 1,w 1]

def frame (v w : W) (h : area v w ≠ 0) : W ≃ₗ[ℂ] W :=
  let h' : (cols v w).det ≠ 0 := by simpa [cols,det_fin_two,area,mul_comm] using h
  let i : Function.Injective (cols v w).mulVecLin := mulVec_injective_of_det_ne_zero h'
  LinearEquiv.ofBijective (cols v w).mulVecLin ⟨i, LinearMap.injective_iff_surjective.mp i⟩

lemma frame_apply (v w : W) (h : area v w ≠ 0) (u : W) :
    frame v w h u = u 0 • v + u 1 • w := by
  change (cols v w) *ᵥ u = _
  funext i
  fin_cases i <;> simp [cols,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

lemma test {q : Q} (E : W ≃ₗ[ℂ] W) (F : Fin 2 → Form)
    (he : ∀ u : W, act q (E u) = E (fun i => eval u (F i))) (P : Form) :
    q ∈ stabilizing E P ↔ aeval F P = P := by
  change (∀ u, eval (E.symm (act q (E u))) P = eval u P) ↔ _
  rw [MvPolynomial.funext_iff]
  apply forall_congr'
  intro u
  rw [he,E.symm_apply_apply]
  exact iff_of_eq (congrArg (· = eval u P) (comp_aeval_apply F (aeval u) P).symm)

lemma test_diag {v w : W} (h : area v w ≠ 0) {q : Q} {ζ : ℂ}
    (hv : act q v = ζ • v) (hw : act q w = ζ⁻¹ • w) (P : Form) :
    q ∈ stabilizing (frame v w h) P ↔ diag ζ P = P := by
  apply test
  intro u
  rw [frame_apply,frame_apply]
  unfold act at *
  rw [mulVec_add,mulVec_smul,mulVec_smul,hv,hw]
  simp [smul_smul,mul_comm]

lemma test_flip {v w : W} (h : area v w ≠ 0) {q : Q}
    (hv : act q v = -w) (hw : act q w = v) (P : Form) :
    q ∈ stabilizing (frame v w h) P ↔ flip P = P := by
  apply test
  intro u
  rw [frame_apply,frame_apply]
  unfold act at *
  rw [mulVec_add,mulVec_smul,mulVec_smul,hv,hw]
  simp [add_comm]

/-- The second column is the quaternionic partner of a nonzero vector. -/
def partner (v : W) : W := ![-conj (v 1), conj (v 0)]

lemma paired (q : Q) (v : W) : act q (partner v) = partner (act q v) := by
  funext i
  fin_cases i <;> simp [act,partner,mulVec,dotProduct,psi,Fin.sum_univ_succ]; ring

lemma positive {v : W} (hv : v ≠ 0) : area v (partner v) ≠ 0 := by
  intro h
  have h' : Complex.normSq (v 0) + Complex.normSq (v 1) = 0 := by
    apply Complex.ofReal_injective
    simpa [area,partner,Complex.mul_conj] using h
  obtain ⟨h0,h1⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)).mp h'
  apply hv
  funext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp h0
  · exact Complex.normSq_eq_zero.mp h1

lemma primitive {q : Q} {v : W} {ζ : ℂ} (ne : v ≠ 0) (hv : act q v = ζ • v) :
    IsPrimitiveRoot ζ (orderOf q) := by
  have ep := Poles.eigenpower q v ζ hv
  change ∀ i : ℕ, act (q ^ i) v = ζ ^ i • v at ep
  constructor
  · apply smul_left_injective ℂ ne
    dsimp only
    rw [← ep,pow_orderOf_eq_one,act_one,one_smul]
  · intro i h
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Subtype.ext
    apply Poles.faithful ne
    change act (q ^ i) v = act 1 v
    rw [ep,h,one_smul,act_one]

variable (G : Subgroup Q) [Finite G]

omit [Finite G] in
theorem cyclic (hc : IsCyclic G) (_hm : 2 ≤ Nat.card G) :
    ∃ (E : W ≃ₗ[ℂ] W) (ζ : ℂ), IsPrimitiveRoot ζ (Nat.card G) ∧
      ∀ P : Form, Invariant G E P ↔ diag ζ P = P := by
  obtain ⟨q,hq⟩ := G.isCyclic_iff_exists_zpowers_eq.mp hc
  obtain ⟨ζ,hζ⟩ := Module.End.exists_eigenvalue (psi q.val).mulVecLin
  obtain ⟨v,hv,ne⟩ := hζ.exists_hasEigenvector
  have hv' : act q v = ζ • v := Module.End.mem_eigenspace_iff.mp hv
  have hw : act q (partner v) = conj ζ • partner v := by
    rw [paired,hv']
    funext i
    fin_cases i <;> simp [partner]
  refine ⟨frame v (partner v) (positive ne), ζ,?_, fun P => ?_⟩
  · rw [← hq,Nat.card_zpowers]
    exact primitive ne hv'
  · rw [invariant_iff,← hq,Subgroup.zpowers_le]
    exact test_diag _ hv' (reciprocal (positive ne) hv' hw) P


lemma parallel {v w : W} (hv : v ≠ 0) (h : area v w = 0) : ∃ z : ℂ, w = z • v := by
  unfold area at h
  by_cases e : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun e' => hv (by funext i; fin_cases i <;> assumption)
    have : w 0 = 0 := by simpa [e,h1] using h
    refine ⟨w 1 / v 1, ?_⟩
    funext i
    fin_cases i <;> simp [e,this,h1]
  · refine ⟨w 0 / v 0, ?_⟩
    funext i
    fin_cases i <;> simp [e]
    field_simp
    linear_combination h

lemma off_axis (x : Poles.Axis) {h : Q} (hg : h ∈ G) (hn : h ∉ Poles.station G x)
    {v : W} (hv : v ∈ Poles.eig x) (ne : v ≠ 0) :
    area v (-act h v) ≠ 0 := by
  intro h0
  obtain ⟨z,hz⟩ := parallel ne h0
  have hm : act h v ∈ Poles.eig x :=
    (Submodule.neg_mem_iff _).mp (hz.symm ▸ (Poles.eig x).smul_mem z hv)
  have hnz : act h v ≠ 0 := by
    intro ho
    have t := act_mul h⁻¹ h v
    rw [inv_mul_cancel,act_one,ho] at t
    exact ne (by simpa [act] using t)
  have hp : act h v ∈ Poles.eig (Poles.image h x) := (Poles.moves h x v).mpr hv
  apply hn
  refine (Poles.station_mem G h x).mpr ⟨hg,Poles.line_inj ?_⟩
  have span (y : Poles.Axis) (hy : act h v ∈ Poles.eig y) : ℂ ∙ (act h v) = Poles.eig y :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr hy)
      ((finrank_span_singleton hnz).trans (Poles.dim _).symm)
  exact (span _ hp).symm.trans (span _ hm)

lemma exchange {v : W} {h : Q} {z : ℂ} (hne : area v (-act h v) ≠ 0)
    (hs : act (h*h) v = z • v) : act h (-act h v) = v := by
  have hx := preserved h v (-act h v)
  have hy : act h (-act h v) = -(z • v) := by
    rw [act_mul] at hs
    unfold act at hs ⊢
    rw [mulVec_neg,hs]
  rw [hy] at hx
  have hz : z = -1 := by
    apply mul_right_cancel₀ hne
    simp [area] at hx ⊢
    linear_combination -hx
  rw [hy,hz,neg_one_smul,neg_neg]


/-- A point stabilizer of index two is diagonal in the two eigenlines.
An element outside it exchanges these lines and has square minus one. -/
theorem dihedral (minus : (-1:Q) ∈ G) (n : ℕ) (hn : 2 ≤ n)
    (size : Nat.card G = 4*n) (p : Poles.P G) (hp : Poles.n G (Poles.axis G p) = n) :
    ∃ (E : W ≃ₗ[ℂ] W) (ζ : ℂ), IsPrimitiveRoot ζ (2*n) ∧
      ∀ P : Form, Invariant G E P ↔ diag ζ P = P ∧ flip P = P := by
  let x := Poles.axis G p
  let H := Poles.station G x
  let q := Poles.gen G x
  let ζ := Poles.root (Poles.n G x)
  have hx : 2 ≤ Poles.n G x := hp.symm ▸ hn
  have hHG : H ≤ G := inf_le_left
  have hidx : H.relIndex G = 2 := by
    have h := H.relIndex_mul_card G
    rw [inf_eq_left.mpr hHG,Poles.size G minus x,hp,size] at h
    apply mul_right_cancel₀ (show 2*n ≠ 0 by omega)
    rw [h]
    ring
  obtain ⟨h,hg,hout,cosets⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp hidx
  have gen : H = Subgroup.zpowers q := Poles.generate G minus x hx
  have hq : q ∈ H := gen.symm ▸ Subgroup.mem_zpowers q
  have hh : h*h ∈ H := (cosets h hg).resolve_right hout
  have hc : h⁻¹*q*h ∈ H := by
    refine (cosets _ (G.mul_mem (G.inv_mem hg) (hHG hq))).resolve_right ?_
    intro he
    exact hout (H.inv_mem_iff.mp (by simpa using H.mul_mem he (H.inv_mem hq)))
  obtain ⟨v,hv,ne⟩ := Poles.witness x
  have eigen : act q v = ζ • v := Poles.split x _ v hv
  have diagH {r : Q} (hr : r ∈ H) : ∃ z : ℂ, act r v = z • v := by
    obtain ⟨i,_,rfl⟩ := Poles.enumerate G minus x hx hr
    exact ⟨_,Poles.eigenpower q v ζ eigen i⟩
  let w := -act h v
  have hne : area v w ≠ 0 := off_axis G x hg hout hv ne
  have he : act h w = v := by
    obtain ⟨z,hz⟩ := diagH hh
    exact exchange hne hz
  have second : act q w = ζ⁻¹ • w := by
    obtain ⟨z,hz⟩ := diagH hc
    apply reciprocal hne eigen (η := z)
    have t : act q (act h v) = z • act h v := by
      rw [← act_mul,show q*h = h*(h⁻¹*q*h) by group,act_mul,hz]
      exact mulVec_smul _ _ _
    change act q (-act h v) = z • (-act h v)
    unfold act at *
    rw [mulVec_neg,t,smul_neg]
  let E := frame v w hne
  refine ⟨E,ζ,by rw [← hp]; exact Poles.primitive _ hx,fun P => ?_⟩
  have test1 : q ∈ stabilizing E P ↔ diag ζ P = P := test_diag hne eigen second P
  have test2 : h ∈ stabilizing E P ↔ flip P = P := test_flip hne (neg_neg _).symm he P
  rw [invariant_iff,← test1,← test2]
  constructor
  · intro hG
    exact ⟨hG (hHG hq),hG hg⟩
  · rintro ⟨h₁,h₂⟩ g gm
    have hH : H ≤ stabilizing E P := by rw [gen,Subgroup.zpowers_le]; exact h₁
    rcases cosets g gm with hm|hm
    · simpa using (stabilizing E P).mul_mem (hH hm) ((stabilizing E P).inv_mem h₂)
    · exact hH hm

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Coordinates

