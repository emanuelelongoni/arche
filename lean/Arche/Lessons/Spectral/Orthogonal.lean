import Mathlib

noncomputable section
namespace Arche.Lessons.Spectral.Orthogonal
open Module Submodule LinearMap
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : E →ₗ[ℝ] E)

def Stable (U : Submodule ℝ E) := ∀ ⦃x⦄, x ∈ U → T x ∈ U

/-- Finite orthogonal sums. A signed basis contributes one line per basis vector. -/
inductive Blocks : Submodule ℝ E → Prop
  | empty : Blocks ⊥
  | lines {U : Submodule ℝ E} {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ U)
      (h : ∀ i, T (e i) = (e i : E) ∨ T (e i) = -(e i : E)) : Blocks U
  | plane {U : Submodule ℝ E} (e : OrthonormalBasis (Fin 2) ℝ U) (t : ℝ)
      (x : T (e 0) = Real.cos t • (e 0 : E) + Real.sin t • (e 1 : E))
      (y : T (e 1) = (-Real.sin t) • (e 0 : E) + Real.cos t • (e 1 : E)) : Blocks U
  | join {U W} (a : Blocks U) (b : Blocks W) (h : W ≤ Uᗮ) : Blocks (U ⊔ W)

variable [FiniteDimensional ℝ E] (iso : ∀ x y, ⟪T x,T y⟫ = ⟪x,y⟫)
include iso

omit [FiniteDimensional ℝ E] in
lemma inj : Function.Injective T := by
  intro x y h
  have hh := iso (x-y) (x-y)
  simpa [map_sub,h,sub_eq_zero] using hh.symm

lemma small (V : Submodule ℝ E) (hv : Stable T V) (pos : 0 < finrank ℝ V) :
    ∃ U ≤ V, Stable T U ∧ U ≠ ⊥ ∧ finrank ℝ U ≤ 2 := by
  classical
  let S : V →ₗ[ℝ] V := T.restrict hv
  have left : Function.LeftInverse (adjoint S) S := by
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left]
    exact iso x y
  have right := Function.LeftInverse.rightInverse_of_surjective left
    (LinearMap.surjective_of_injective left.injective)
  have sym : (S + adjoint S).IsSymmetric := by
    intro x y
    rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,adjoint_inner_left,
      adjoint_inner_right,add_comm]
  let i : Fin (finrank ℝ V) := ⟨0,pos⟩
  let v := sym.eigenvectorBasis rfl i
  let c : ℝ := sym.eigenvalues rfl i
  have ev : S v + adjoint S v = c • v := sym.apply_eigenvectorBasis rfl i
  have rel : S (S v) = c • S v - v := by
    have := congrArg S ev
    rw [map_add,right v,map_smul] at this
    exact eq_sub_of_add_eq this
  have rel' : T (T v) = c • T v - (v : E) := congrArg Subtype.val rel
  let U := span ℝ {(v : E), T v}
  have a : (v : E) ∈ U := subset_span (by simp)
  have b : T v ∈ U := subset_span (by simp)
  refine ⟨U,span_le.mpr ?_,?_,?_,?_⟩
  · rintro x (rfl | hx)
    · exact v.property
    · rw [Set.mem_singleton_iff.mp hx]; exact hv v.property
  · intro x hx
    obtain ⟨r,s,rfl⟩ := mem_span_pair.mp hx
    rw [map_add,map_smul,map_smul,rel']
    exact U.add_mem (U.smul_mem _ b) (U.smul_mem _ (U.sub_mem (U.smul_mem _ b) a))
  · intro hz
    rw [hz,mem_bot] at a
    exact (sym.eigenvectorBasis rfl).orthonormal.ne_zero i (Subtype.ext a)
  · apply (finrank_span_le_card _).trans
    simp only [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le ..).trans (by simp)

lemma perp (U : Submodule ℝ E) (hu : Stable T U) : Stable T Uᗮ := by
  have hi : Function.Injective (T.restrict hu) :=
    fun _ _ h => Subtype.ext (inj T iso (congrArg Subtype.val h))
  intro w hw
  rw [mem_orthogonal] at hw ⊢
  intro u h
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi ⟨u,h⟩
  have he : T v = u := congrArg Subtype.val hv
  rw [← he,iso]
  exact hw v v.property

omit [FiniteDimensional ℝ E] in
lemma sign (x : E) (nx : ‖x‖ = 1) (c : ℝ) (h : T x = c • x) :
    T x = x ∨ T x = -x := by
  have hn := iso x x
  rw [h,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,nx] at hn
  rcases (show c = 1 ∨ c = -1 by
    apply mul_eq_zero.mp (show (c-1)*(c+1) = 0 by nlinarith) |>.imp <;> intro <;> linarith) with rfl|rfl
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

lemma line (U : Submodule ℝ E) (hu : Stable T U) (dim : finrank ℝ U = 1) : Blocks T U := by
  let e := stdOrthonormalBasis ℝ U
  apply Blocks.lines e
  intro i
  have top := (finrank_eq_one_iff_of_ne_zero (e i) (e.orthonormal.ne_zero i)).mp dim
  have hx : T.restrict hu (e i) ∈ ℝ ∙ e i := by rw [top]; trivial
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hx
  exact sign T iso _ (e.orthonormal.1 i) c (congrArg Subtype.val hc.symm)

omit iso in
lemma columns (a b c d : ℝ) (u : a^2+b^2=1) (v : c^2+d^2=1) (p : a*c+b*d=0) :
    (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  let D := a*d-b*c
  have det : (D-1)*(D+1) = 0 := by
    unfold D
    linear_combination (c^2+d^2)*u + v - (a*c+b*d)*p
  have hc : c = -b*D := by unfold D; linear_combination a*p - c*u
  have hd : d = a*D := by unfold D; linear_combination b*p - d*u
  rcases mul_eq_zero.mp det with h|h
  · rw [sub_eq_zero.mp h] at hc hd
    exact .inl ⟨by simpa using hc,by simpa using hd⟩
  · rw [show D = -1 by linarith] at hc hd
    exact .inr ⟨by simpa using hc,by simpa using hd⟩

omit iso in
lemma angle (a b : ℝ) (u : a^2+b^2=1) : ∃ t, Real.cos t = a ∧ Real.sin t = b := by
  let z : ℂ := ⟨a,b⟩
  have h : ‖z‖^2 = 1 := by rw [Complex.sq_norm,Complex.normSq_apply]; exact_mod_cast (by
    simpa [pow_two] using u : a*a+b*b=1)
  have nz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have ne : z ≠ 0 := by intro hz; simp [hz] at nz
  exact ⟨z.arg,by rw [Complex.cos_arg ne,nz,div_one],
    by rw [Complex.sin_arg,nz,div_one]⟩

lemma plane (U : Submodule ℝ E) (hu : Stable T U) (dim : finrank ℝ U = 2) : Blocks T U := by
  let S := T.restrict hu
  let e := (stdOrthonormalBasis ℝ U).reindex (finCongr dim)
  let a := ⟪e 0,S (e 0)⟫
  let b := ⟪e 1,S (e 0)⟫
  let c := ⟪e 0,S (e 1)⟫
  let d := ⟪e 1,S (e 1)⟫
  have coord (x : U) : ⟪e 0,x⟫ • e 0 + ⟪e 1,x⟫ • e 1 = x := by
    simpa [Fin.sum_univ_two,OrthonormalBasis.repr_apply_apply] using e.sum_repr x
  have unit (i : Fin 2) : ⟪e 0,S (e i)⟫^2 + ⟪e 1,S (e i)⟫^2 = 1 := by
    have hs : ⟪S (e i),S (e i)⟫ = ⟪e i,e i⟫ := iso _ _
    rw [real_inner_self_eq_norm_sq,e.inner_eq_ite,ite_eq_left rfl] at hs
    simpa [Fin.sum_univ_two] using (e.sum_sq_norm_inner_right (S (e i))).trans hs
  have dot : a*c+b*d = 0 := by
    have hs : ⟪S (e 0),S (e 1)⟫ = ⟪e 0,e 1⟫ := iso _ _
    rw [e.inner_eq_ite,ite_eq_right (by decide),← coord (S (e 0)),inner_add_left,
      real_inner_smul_left,real_inner_smul_left] at hs
    exact hs
  rcases columns a b c d (unit 0) (unit 1) dot with ⟨hc,hd⟩|⟨hc,hd⟩
  · obtain ⟨t,ht,ht'⟩ := angle a b (unit 0)
    apply Blocks.plane e t
    · rw [ht,ht']
      exact congrArg Subtype.val (coord (S (e 0))).symm
    · rw [ht,ht',← hc,← hd]
      exact congrArg Subtype.val (coord (S (e 1))).symm
  · have sym : S.IsSymmetric := by
      have basisSym (i j : Fin 2) : ⟪S (e i),e j⟫ = ⟪e i,S (e j)⟫ := by
        rw [real_inner_comm]
        fin_cases i <;> fin_cases j
        · rfl
        · exact hc.symm
        · exact hc
        · rfl
      intro x y
      rw [← e.sum_repr x,← e.sum_repr y]
      simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
        real_inner_smul_right,basisSym]
    let f := sym.eigenvectorBasis dim
    apply Blocks.lines f
    intro i
    exact sign T iso _ (f.orthonormal.1 i) (sym.eigenvalues dim i)
      (congrArg Subtype.val (sym.apply_eigenvectorBasis dim i))

lemma decompose (V : Submodule ℝ E) (hv : Stable T V) : Blocks T V := by
  induction V using WellFounded.induction
    (measure (fun W : Submodule ℝ E => finrank ℝ W)).wf with
  | h V ih =>
    by_cases hz : V = ⊥
    · rw [hz]; exact .empty
    have pos := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hz)
    obtain ⟨U,le,hu,ne,dim⟩ := small T iso V hv pos
    have u : Blocks T U := by
      have := mt Submodule.finrank_eq_zero.mp ne
      rcases (show finrank ℝ U = 1 ∨ finrank ℝ U = 2 by omega) with h|h
      · exact line T iso U hu h
      · exact plane T iso U hu h
    let W := Uᗮ ⊓ V
    have hw : Stable T W := fun _ h => ⟨perp T iso U hu h.1,hv h.2⟩
    have lt : W < V := by
      refine lt_of_le_of_ne inf_le_right ?_
      intro he
      apply ne
      have sub : U ≤ Uᗮ := le.trans (he ▸ (inf_le_left : W ≤ Uᗮ))
      exact le_bot_iff.mp ((le_inf le_rfl sub).trans U.inf_orthogonal_eq_bot.le)
    have w := ih W (Submodule.finrank_lt_finrank_of_lt lt) hw
    have split : U ⊔ W = V := by
      unfold W
      rw [← sup_inf_assoc_of_le _ le,sup_orthogonal_of_hasOrthogonalProjection,top_inf_eq]
    exact split ▸ Blocks.join u w inf_le_left

omit iso in
/-- lin.spectral.orthogonal-form.proof. Split off invariant lines and rotation planes. -/
theorem orthogonalForm (h : adjoint T * T = 1) : Blocks T ⊤ := by
  have preserve (x y : E) : ⟪T x,T y⟫ = ⟪x,y⟫ := by
    have hy : adjoint T (T y) = y := DFunLike.congr_fun h y
    rw [← adjoint_inner_right,hy]
  exact decompose T preserve ⊤ (fun _ _ => trivial)

end Arche.Lessons.Spectral.Orthogonal
