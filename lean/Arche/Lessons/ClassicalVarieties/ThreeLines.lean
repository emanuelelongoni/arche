import Arche.Lessons.ClassicalVarieties.Quadric

/-!
# The quadric through three lines without common points
-/

namespace Arche.Lessons.ClassicalVarieties.ThreeLines

open MvPolynomial hiding C
open Module Shared Quadric

variable {K : Type*} [Field K]

/-- The coordinates `T` turn the three lines into `{(v,0)}`, `{(0,v)}` and `{(v,v)}`. -/
def Standard (T : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (L₁ L₂ L₃ : Submodule K (Fin 4 → K)) : Prop :=
  L₁.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = R ![1, 0] ∧
  L₂.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = R ![0, 1] ∧
  L₃.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = R ![1, 1]

/-- The lines that meet all four lines `L i`. -/
def common (L : Fin 4 → Submodule K (Fin 4 → K)) : Set (Submodule K (Fin 4 → K)) :=
  {M | IsLine M ∧ ∀ i, Meets M (L i)}

lemma one_one : (![1, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

/-- Step 1: `K⁴ = V₁ ⊕ V₂`, and `V₃` is the graph of an isomorphism `φ : V₁ → V₂`. -/
theorem standard {L₁ L₂ L₃ : Submodule K (Fin 4 → K)} (h₁ : IsLine L₁) (h₂ : IsLine L₂)
    (h₃ : IsLine L₃) (h₁₂ : ¬ Meets L₁ L₂) (h₁₃ : ¬ Meets L₁ L₃) (h₂₃ : ¬ Meets L₂ L₃) :
    ∃ T, Standard T L₁ L₂ L₃ := by
  unfold Meets at h₁₂ h₁₃ h₂₃
  rw [not_not] at h₁₂ h₁₃ h₂₃
  unfold IsLine at h₁ h₂ h₃
  have compl : IsCompl L₁ L₂ := by
    refine ⟨disjoint_iff.mpr h₁₂, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [h₁₂, finrank_bot] at this
    simp; omega
  -- the two projections of `V₃` are bijective
  let p₁ : L₃ →ₗ[K] L₁ := (L₁.projectionOnto L₂ compl).comp L₃.subtype
  let p₂ : L₃ →ₗ[K] L₂ := (L₂.projectionOnto L₁ compl.symm).comp L₃.subtype
  have inj₁ : Function.Injective p₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have m : (z : Fin 4 → K) ∈ L₂ := (Submodule.projectionOnto_apply_eq_zero_iff compl).mp hz
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp h₂₃ z ⟨m, z.2⟩)
  have inj₂ : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have m : (z : Fin 4 → K) ∈ L₁ := (Submodule.projectionOnto_apply_eq_zero_iff compl.symm).mp hz
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp h₁₃ z ⟨m, z.2⟩)
  let e₁ := LinearEquiv.ofInjectiveOfFinrankEq p₁ inj₁ (h₃.trans h₁.symm)
  let e₂ := LinearEquiv.ofInjectiveOfFinrankEq p₂ inj₂ (h₃.trans h₂.symm)
  let φ : L₁ ≃ₗ[K] L₂ := e₁.symm.trans e₂
  have graph (w : L₁) : (w : Fin 4 → K) + φ w ∈ L₃ := by
    obtain ⟨z, rfl⟩ := e₁.surjective w
    have : ((e₁ z : L₁) : Fin 4 → K) + φ (e₁ z) = z := by
      have a : φ (e₁ z) = p₂ z := by simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl
      have b : e₁ z = p₁ z := rfl
      rw [a, b]
      exact Submodule.projection_add_projection_eq_self compl (z : Fin 4 → K)
    rw [this]; exact z.2
  -- a basis of `V₁` and its image under `φ`
  let W : (Fin 2 → K) ≃ₗ[K] L₁ := (finBasisOfFinrankEq K L₁ h₁).equivFun.symm
  let S : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun y => (W ![y 0, y 1] : Fin 4 → K) + φ (W ![y 2, y 3])
      map_add' := by
        intro x y
        have a : (![(x + y) 0, (x + y) 1] : Fin 2 → K) = ![x 0, x 1] + ![y 0, y 1] := by simp
        have b : (![(x + y) 2, (x + y) 3] : Fin 2 → K) = ![x 2, x 3] + ![y 2, y 3] := by simp
        rw [a, b]; simp only [map_add, Submodule.coe_add]; abel
      map_smul' := by
        intro c x
        have a : (![(c • x) 0, (c • x) 1] : Fin 2 → K) = c • ![x 0, x 1] := by simp
        have b : (![(c • x) 2, (c • x) 3] : Fin 2 → K) = c • ![x 2, x 3] := by simp
        rw [a, b]; simp only [map_smul, Submodule.coe_smul, smul_add, RingHom.id_apply] }
  have inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have z : (W ![y 0, y 1] : Fin 4 → K) + φ (W ![y 2, y 3]) = 0 := hy
    have m : (W ![y 0, y 1] : Fin 4 → K) = 0 := by
      apply (Submodule.eq_bot_iff _).mp h₁₂ _ ⟨(W _).2, _⟩
      rw [eq_neg_of_add_eq_zero_left z]
      exact L₂.neg_mem (φ _).2
    rw [m, zero_add] at z
    have a : (![y 0, y 1] : Fin 2 → K) = 0 := by simpa using m
    have b : (![y 2, y 3] : Fin 2 → K) = 0 := by simpa using z
    ext i
    fin_cases i
    exacts [congrFun a 0, congrFun a 1, congrFun b 0, congrFun b 1]
  let E := LinearEquiv.ofInjectiveEndo S inj
  have key (a : Fin 2 → K) (ha : a ≠ 0) (L : Submodule K (Fin 4 → K)) (hL : finrank K L = 2)
      (m : ∀ v, S (pt a v) ∈ L) :
      L.map (E.symm : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = R a := by
    refine (line_eq (isLine_R ha) ((E.symm.finrank_map_eq L).trans hL) ?_).symm
    rintro _ ⟨v, rfl⟩
    exact ⟨S (pt a v), m v, E.symm_apply_apply (pt a v)⟩
  have ev (a v : Fin 2 → K) :
      S (pt a v) = (W ![a 0 * v 0, a 0 * v 1] : Fin 4 → K) + φ (W ![a 1 * v 0, a 1 * v 1]) := rfl
  have zz : (![0, 0] : Fin 2 → K) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨E.symm, key _ one_ne _ h₁ fun v => ?_, key _ ne_one _ h₂ fun v => ?_,
    key _ one_one _ h₃ fun v => ?_⟩
  · rw [ev]; simp [zz]
  · rw [ev]; simp [zz]
  · rw [ev]; simpa using graph (W ![v 0, v 1])

/-- Step 2, the forms: a quadratic form that is 0 on the three lines is `c(x₀x₃ - x₁x₂)`. -/
theorem forms [CharZero K] {T : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)}
    {L₁ L₂ L₃ : Submodule K (Fin 4 → K)} (hT : Standard T L₁ L₂ L₃)
    {q : MvPolynomial (Fin 4) K} (h : q.IsHomogeneous 2)
    (z₁ : ZeroOn q L₁) (z₂ : ZeroOn q L₂) (z₃ : ZeroOn q L₃) :
    ∃ c : K, ∀ x, eval x q = c * det (T x) := by
  obtain ⟨B, sym, val, -⟩ := bilinear h
  have two : (2 : K) ≠ 0 := two_ne_zero
  let e : Fin 4 → Fin 4 → K := fun i => T.symm (Pi.single i 1)
  -- the values on the three lines
  have zero (a : Fin 2 → K) (L : Submodule K (Fin 4 → K))
      (m : L.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = R a) (z : ZeroOn q L) (v : Fin 2 → K) :
      B (T.symm (pt a v)) (T.symm (pt a v)) = 0 := by
    rw [← val]
    apply z
    obtain ⟨x, hx, ex⟩ := (m ▸ (⟨v, rfl⟩ : pt a v ∈ R a) :
      pt a v ∈ L.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)))
    rw [← ex]; simpa using hx
  have expand (y : Fin 4 → K) : B (T.symm y) (T.symm y) =
      ∑ i, ∑ j, y i * y j * B (e i) (e j) := by
    have d : T.symm y = ∑ i, y i • e i := by
      simp only [e, ← map_smul, ← map_sum]
      congr 1
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [d]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring)
  have f₁ (s t : K) := zero _ _ hT.1 z₁ ![s, t]
  have f₂ (s t : K) := zero _ _ hT.2.1 z₂ ![s, t]
  have f₃ (s t : K) := zero _ _ hT.2.2 z₃ ![s, t]
  simp only [expand, Fin.sum_univ_four, pt, Matrix.cons_val] at f₁ f₂ f₃
  -- no terms with squares of the same half
  have b00 : B (e 0) (e 0) = 0 := by linear_combination f₁ 1 0
  have b11 : B (e 1) (e 1) = 0 := by linear_combination f₁ 0 1
  have b22 : B (e 2) (e 2) = 0 := by linear_combination f₂ 1 0
  have b33 : B (e 3) (e 3) = 0 := by linear_combination f₂ 0 1
  have b01 : B (e 0) (e 1) = 0 := by
    linear_combination (f₁ 1 1 - b00 - b11 - sym (e 1) (e 0)) / 2
  have b23 : B (e 2) (e 3) = 0 := by
    linear_combination (f₂ 1 1 - b22 - b33 - sym (e 3) (e 2)) / 2
  -- `m₀₀ = m₁₁ = 0` and `m₁₀ = -m₀₁`
  have b02 : B (e 0) (e 2) = 0 := by
    linear_combination (f₃ 1 0 - b00 - b22 - sym (e 2) (e 0)) / 2
  have b13 : B (e 1) (e 3) = 0 := by
    linear_combination (f₃ 0 1 - b11 - b33 - sym (e 3) (e 1)) / 2
  have b12 : B (e 1) (e 2) = - B (e 0) (e 3) := by
    linear_combination (f₃ 1 1 - b00 - b11 - b22 - b33 - 2 * b01 - 2 * b23 - 2 * b02 - 2 * b13
      - sym (e 1) (e 0) - sym (e 3) (e 2) - sym (e 2) (e 0) - sym (e 3) (e 1) - sym (e 2) (e 1)
      - sym (e 3) (e 0)) / 2
  refine ⟨2 * B (e 0) (e 3), fun x => ?_⟩
  have x' := expand (T x)
  rw [T.symm_apply_apply] at x'
  rw [val, x']
  simp only [Fin.sum_univ_four, sym (e 1) (e 0), sym (e 3) (e 2), sym (e 2) (e 0),
    sym (e 3) (e 1), sym (e 2) (e 1), sym (e 3) (e 0), b00, b11, b22, b33, b01, b23, b02, b13, b12,
    det]
  ring

/-- The polynomial `x₀x₃ - x₁x₂`. -/
noncomputable def standardForm : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2

lemma standardForm_homogeneous : (standardForm (K := K)).IsHomogeneous 2 :=
  ((isHomogeneous_X K 0).mul (isHomogeneous_X K 3)).sub
    ((isHomogeneous_X K 1).mul (isHomogeneous_X K 2))

/-- Step 2, smoothness: the partial derivatives of `x₀x₃ - x₁x₂` are `x₃, -x₂, -x₁, x₀`. -/
theorem smooth_of_adapted [CharZero K] {q : MvPolynomial (Fin 4) K} (h : q.IsHomogeneous 2)
    {T : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)} (hT : Adapted q T) : Smooth q := by
  intro x hx
  have polar (y : Fin 4 → K) : det (y + T x) - det y - det (T x) = 0 := by
    have a := (critical_iff h x).mp hx (T.symm y)
    rw [hT, hT, hT, map_add, T.apply_symm_apply] at a
    exact a
  apply T.injective
  rw [map_zero]
  have p0 := polar (Pi.single 3 1)
  have p1 := polar (Pi.single 2 1)
  have p2 := polar (Pi.single 1 1)
  have p3 := polar (Pi.single 0 1)
  simp [det] at p0 p1 p2 p3
  ext i
  fin_cases i <;> simp
  · linear_combination p0
  · linear_combination -p1
  · linear_combination -p2
  · linear_combination p3

/-- Step 3: the lines that meet all three are the `C_{[v]}`. -/
theorem transversals {M : Submodule K (Fin 4 → K)} (h : IsLine M) :
    (Meets M (R ![1, 0]) ∧ Meets M (R ![0, 1]) ∧ Meets M (R ![1, 1])) ↔
      ∃ v, v ≠ 0 ∧ M = C v := by
  constructor
  · rintro ⟨m₁, m₂, m₃⟩
    obtain ⟨_, n₁, i₁, w, rfl⟩ := meets_iff.mp m₁
    obtain ⟨_, n₂, i₂, w', rfl⟩ := meets_iff.mp m₂
    obtain ⟨_, n₃, i₃, v, rfl⟩ := meets_iff.mp m₃
    change pt _ w ≠ 0 at n₁
    change pt _ w' ≠ 0 at n₂
    change pt _ v ≠ 0 at n₃
    change pt _ w ∈ M at i₁
    change pt _ w' ∈ M at i₂
    change pt _ v ∈ M at i₃
    have nw : w ≠ 0 := fun z => n₁ (pt_eq_zero.mpr (.inr z))
    have nw' : w' ≠ 0 := fun z => n₂ (pt_eq_zero.mpr (.inr z))
    have nv : v ≠ 0 := fun z => n₃ (pt_eq_zero.mpr (.inr z))
    -- the points `(w,0)` and `(0,w')` are different, so they span the line
    have sum (a b : K) : a • pt ![1, 0] w + b • pt ![0, 1] w' =
        ![a * w 0, a * w 1, b * w' 0, b * w' 1] := by
      ext j; fin_cases j <;> simp [pt]
    have ind : LinearIndependent K ![pt ![1, 0] w, pt ![0, 1] w'] := by
      rw [LinearIndependent.pair_iff]
      intro a b e
      rw [sum] at e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      have e3 := congrFun e 3
      simp at e0 e1 e2 e3
      constructor
      · rcases nonzero nw with z | z
        exacts [e0.resolve_right z, e1.resolve_right z]
      · rcases nonzero nw' with z | z
        exacts [e2.resolve_right z, e3.resolve_right z]
    have span : Submodule.span K {pt ![1, 0] w, pt ![0, 1] w'} = M := by
      refine line_eq ?_ h (Submodule.span_le.mpr ?_)
      · have := finrank_span_eq_card ind
        rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union, Fintype.card_fin] at this
      · rintro _ (rfl | rfl) <;> assumption
    rw [← span, Submodule.mem_span_pair] at i₃
    obtain ⟨a, b, e⟩ := i₃
    rw [sum] at e
    have ea : v = a • w := by
      ext i; fin_cases i
      · simpa [pt] using (congrFun e 0).symm
      · simpa [pt] using (congrFun e 1).symm
    have eb : v = b • w' := by
      ext i; fin_cases i
      · simpa [pt] using (congrFun e 2).symm
      · simpa [pt] using (congrFun e 3).symm
    have na : a ≠ 0 := fun z => nv (by rw [ea, z, zero_smul])
    have nb : b ≠ 0 := fun z => nv (by rw [eb, z, zero_smul])
    refine ⟨v, nv, (line_eq (isLine_C nv) h ?_).symm⟩
    rintro _ ⟨c, rfl⟩
    rw [← span, Submodule.mem_span_pair]
    refine ⟨c 0 * a, c 1 * b, ?_⟩
    rw [sum]
    have a0 : v 0 = a * w 0 := congrFun ea 0
    have a1 : v 1 = a * w 1 := congrFun ea 1
    have b0 : v 0 = b * w' 0 := congrFun eb 0
    have b1 : v 1 = b * w' 1 := congrFun eb 1
    ext j; fin_cases j
    · change c 0 * a * w 0 = c 0 * v 0; rw [a0]; ring
    · change c 0 * a * w 1 = c 0 * v 1; rw [a1]; ring
    · change c 1 * b * w' 0 = c 1 * v 0; rw [b0]; ring
    · change c 1 * b * w' 1 = c 1 * v 1; rw [b1]; ring
  · rintro ⟨v, nv, rfl⟩
    have m (a : Fin 2 → K) (ha : a ≠ 0) : Meets (C v) (R a) :=
      meets_iff.mpr ⟨pt a v, pt_eq_zero.not.mpr (not_or.mpr ⟨ha, nv⟩), ⟨a, rfl⟩, ⟨v, rfl⟩⟩
    exact ⟨m _ one_ne, m _ ne_one, m _ one_one⟩

/-- `x.geo.classical-varieties.three-lines.solution`. For any three lines without common points:
one quadratic form `q ≠ 0` up to a factor is 0 on all three; every such form is smooth, and it
has adapted coordinates in which the three lines are `R_{[1:0]}`, `R_{[0:1]}`, `R_{[1:1]}` and
the lines that meet all three are exactly the lines `C_{[v]}` of the other family. -/
theorem three_lines [CharZero K] [IsAlgClosed K] {L₁ L₂ L₃ : Submodule K (Fin 4 → K)}
    (h₁ : IsLine L₁) (h₂ : IsLine L₂)
    (h₃ : IsLine L₃) (h₁₂ : ¬ Meets L₁ L₂) (h₁₃ : ¬ Meets L₁ L₃) (h₂₃ : ¬ Meets L₂ L₃) :
    ∃ q : MvPolynomial (Fin 4) K, (q ≠ 0 ∧ q.IsHomogeneous 2 ∧
        ZeroOn q L₁ ∧ ZeroOn q L₂ ∧ ZeroOn q L₃) ∧
      (∀ q' : MvPolynomial (Fin 4) K, q'.IsHomogeneous 2 →
        ZeroOn q' L₁ → ZeroOn q' L₂ → ZeroOn q' L₃ → ∃ c : K, q' = MvPolynomial.C c * q) ∧
      Smooth q ∧ ∃ T, Adapted q T ∧ Standard T L₁ L₂ L₃ ∧
        ∀ M, IsLine M → ((Meets M L₁ ∧ Meets M L₂ ∧ Meets M L₃) ↔
          ∃ v, v ≠ 0 ∧ M.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = C v) := by
  obtain ⟨T, hT⟩ := standard h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let q := pull (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) (standardForm (K := K))
  have ev (x) : eval x q = det (T x) := by
    simp only [q, eval_pull]
    simp [standardForm, det]
  have hq : q.IsHomogeneous 2 := pull_homogeneous _ standardForm_homogeneous
  have zero (a : Fin 2 → K) (L : Submodule K (Fin 4 → K))
      (m : L.map (T : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) = R a) : ZeroOn q L := by
    intro x hx
    obtain ⟨v, hv⟩ : T x ∈ R a := m ▸ ⟨x, hx, rfl⟩
    rw [ev, ← hv]; exact det_pt a v
  refine ⟨q, ⟨?_, hq, zero _ _ hT.1, zero _ _ hT.2.1, zero _ _ hT.2.2⟩, ?_,
    smooth_of_adapted hq ev, T, ev, hT, fun M hM => ?_⟩
  · intro z
    have := ev (T.symm ![1, 0, 0, 1])
    rw [z] at this
    simp [det] at this
  · intro q' h' z₁ z₂ z₃
    obtain ⟨c, hc⟩ := forms hT h' z₁ z₂ z₃
    exact ⟨c, MvPolynomial.funext fun x => by rw [hc, map_mul, eval_C, ev]⟩
  · rw [← transversals ((T.finrank_map_eq M).trans hM), ← hT.1, ← hT.2.1, ← hT.2.2,
      meets_map, meets_map, meets_map]

end Arche.Lessons.ClassicalVarieties.ThreeLines
