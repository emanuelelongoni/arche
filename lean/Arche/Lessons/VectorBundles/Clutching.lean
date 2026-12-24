import Arche.Lessons.VectorBundles.Homotopy
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! `top.bundles.clutching.proof`: complex vector bundles over spheres. -/

namespace Arche.Lessons.VectorBundles.Clutching

open Set Topology Matrix Shared VBundle Cocycles Homotopy
open scoped unitInterval

universe u v w t

/-! ### Two sets and one map to `GL_k(K)`

The set `V true` has the index `+` and the set `V false` the index `-`. -/

section Two

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X] {k : ℕ} {V : Bool → Set X}

/-- The cocycle with `g_{+-} = γ`, `g_{-+} = γ⁻¹` and `g_{++} = g_{--} = 1`. -/
def two (γ : C(↥(V true ∩ V false), GL (Fin k) K)) : Cocycle K V k where
  g
    | true, true => ContinuousMap.const _ 1
    | true, false => γ
    | false, true => ⟨fun x => (γ ⟨x, x.2.2, x.2.1⟩)⁻¹,
        (γ.continuous.comp (continuous_subtypeVal.subtype_mk _)).inv⟩
    | false, false => ContinuousMap.const _ 1
  mul i j l x hi hj hl := by cases i <;> cases j <;> cases l <;> simp

lemma belongs_two {E : VBundle.{u, v} K X} {φ : ∀ b, E.FrameOn (V b) k}
    {γ : C(↥(V true ∩ V false), GL (Fin k) K)}
    (h : ∀ x (hp : x ∈ V true) (hm : x ∈ V false) v,
      (φ false).equiv ⟨x, hm⟩ v = (φ true).equiv ⟨x, hp⟩ ((γ ⟨x, hp, hm⟩).1 *ᵥ v)) :
    Belongs φ (two γ) := by
  intro i j x hi hj v
  cases i <;> cases j
  · change _ = (φ false).equiv ⟨x, hi⟩ ((1 : Matrix (Fin k) (Fin k) K) *ᵥ v)
    rw [Matrix.one_mulVec]
  · change _ = (φ false).equiv ⟨x, hi⟩ (((γ ⟨x, hj, hi⟩)⁻¹).1 *ᵥ v)
    rw [h x hj hi, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  · exact h x hi hj v
  · change _ = (φ true).equiv ⟨x, hi⟩ ((1 : Matrix (Fin k) (Fin k) K) *ᵥ v)
    rw [Matrix.one_mulVec]

/-- Two bundles with frames and the same cocycle are isomorphic. -/
lemma isom_of_same {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X} {c : Cocycle K V k}
    (hV : ∀ b, IsOpen (V b)) (cover : ∀ x, ∃ b, x ∈ V b) {φ : ∀ b, E.FrameOn (V b) k}
    {φ' : ∀ b, F.FrameOn (V b) k} (h : Belongs φ c) (h' : Belongs φ' c) : Isom E F :=
  (isom_iff hV cover h h').2 ⟨fun _ => ContinuousMap.const _ 1, fun i j x hi hj => by simp⟩

/-- An isomorphism of `E|_S` with a trivial bundle is a frame over `S`. -/
noncomputable def frameOfRestr {E : VBundle.{u, v} K X} {S : Set X} (ψ : Iso (trivial K S k) (E.restr S)) :
    E.FrameOn S k where
  equiv x := ψ.lin x
  cont := (continuous_pull_total E ⟨Subtype.val, continuous_subtypeVal⟩).comp
    (ψ.cont.comp ((trivialFrame K S k).cont.comp
      ((continuous_fst.subtype_mk fun _ => mem_univ _).prodMk continuous_snd)))
  cont_symm := by
    have h : Continuous fun e : {e : E.Total // e.base ∈ S} =>
        (⟨⟨e.1.base, e.2⟩, e.1.vec⟩ : (E.restr S).Total) :=
      pull_continuous_iff.2 ⟨(E.cont_base.comp continuous_subtypeVal).subtype_mk _,
        continuous_subtypeVal⟩
    exact (trivial_continuous_iff.1 (ψ.cont_symm.comp h)).2

/-- Maps given in frames over two closed sets that cover `X` and agree on the intersection give an
isomorphism. -/
lemma isom_of_closed {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X}
    (hV : ∀ b, IsClosed (V b)) (cover : ∀ x, ∃ b, x ∈ V b) (φ : ∀ b, E.FrameOn (V b) k)
    (ψ : ∀ b, F.FrameOn (V b) k) (γ : ↥(V true ∩ V false) → GL (Fin k) K)
    (h : ∀ x (hp : x ∈ V true) (hm : x ∈ V false) v,
      (φ false).equiv ⟨x, hm⟩ v = (φ true).equiv ⟨x, hp⟩ ((γ ⟨x, hp, hm⟩).1 *ᵥ v))
    (h' : ∀ x (hp : x ∈ V true) (hm : x ∈ V false) v,
      (ψ false).equiv ⟨x, hm⟩ v = (ψ true).equiv ⟨x, hp⟩ ((γ ⟨x, hp, hm⟩).1 *ᵥ v)) :
    Isom E F := by
  -- the maps `φ_±(x, v) ↦ ψ_±(x, v)`
  let L : ∀ b (x : V b), E.Fib x →ₗ[K] F.Fib x := fun b x =>
    (((φ b).equiv x).symm.trans ((ψ b).equiv x)).toLinearMap
  have hL : ∀ b (x : V b) v, L b x ((φ b).equiv x v) = (ψ b).equiv x v := fun b x v => by
    simp [L]
  have agree : ∀ x (hp : x ∈ V true) (hm : x ∈ V false), L true ⟨x, hp⟩ = L false ⟨x, hm⟩ := by
    intro x hp hm
    refine LinearMap.ext fun e => ?_
    obtain ⟨v, rfl⟩ := ((φ false).equiv ⟨x, hm⟩).surjective e
    rw [hL false ⟨x, hm⟩, h x hp hm, hL true ⟨x, hp⟩, h' x hp hm]
  obtain ⟨M, hM⟩ := glue cover L fun i j x hi hj => by
    cases i <;> cases j
    · rfl
    · exact (agree x hj hi).symm
    · exact agree x hi hj
    · rfl
  -- continuity on two closed sets that cover the total space
  have hc : ∀ b, ContinuousOn (fun e : E.Total => (⟨e.base, M e.base e.vec⟩ : F.Total))
      (Pt.base ⁻¹' V b) := fun b => by
    rw [(φ b).continuousOn_iff E.cont_base]
    refine (ψ b).cont.congr fun q => ?_
    have e : M q.1 ((φ b).equiv q.1 q.2) = (ψ b).equiv q.1 q.2 := by rw [hM b q.1, hL]
    exact congrArg (Pt.mk (Fib := F.Fib) (q.1 : X)) e.symm
  have hu : (Pt.base ⁻¹' V true ∪ Pt.base ⁻¹' V false : Set E.Total) = univ := by
    refine eq_univ_of_forall fun e => ?_
    obtain ⟨b, hb⟩ := cover e.base
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  refine isom_of_bijective ⟨M, continuousOn_univ.1 ?_⟩ fun x => ?_
  · rw [← hu]
    exact (hc true).union_of_isClosed (hc false) ((hV true).preimage E.cont_base)
      ((hV false).preimage E.cont_base)
  · obtain ⟨b, hb⟩ := cover x
    change Function.Bijective (M x)
    rw [hM b ⟨x, hb⟩]
    exact LinearEquiv.bijective _

end Two

/-! ### The sphere -/

/-- The unit sphere `S^n` in `ℝ^(n+1)`. -/
noncomputable abbrev Sph (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {n k : ℕ}

/-- The last coordinate. -/
noncomputable def ht (x : Sph n) : ℝ := x.1 (Fin.last n)

lemma continuous_ht : Continuous (ht : Sph n → ℝ) := by unfold ht; fun_prop

/-- The equator `S^{n-1}`. -/
abbrev Equator (n : ℕ) := {x : Sph n // ht x = 0}

/-- The sign that belongs to an index. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- `U_+` and `U_-`: the points with `x_{n+1} ≠ -1` and with `x_{n+1} ≠ 1`. -/
def U (n : ℕ) (b : Bool) : Set (Sph n) := {x | ht x ≠ -sgn b}

/-- The closed hemispheres `D_+` and `D_-`. -/
def D (n : ℕ) (b : Bool) : Set (Sph n) := {x | 0 ≤ sgn b * ht x}

lemma isOpen_U (b : Bool) : IsOpen (U n b) := isOpen_ne_fun continuous_ht continuous_const

lemma isClosed_D (b : Bool) : IsClosed (D n b) :=
  isClosed_le continuous_const (continuous_const.mul continuous_ht)

lemma D_subset (b : Bool) : D n b ⊆ U n b := fun x hx h => by
  have hx : 0 ≤ sgn b * ht x := hx
  rw [h, mul_neg, sgn_sq] at hx
  norm_num at hx

lemma cover_D (x : Sph n) : ∃ b, x ∈ D n b := by
  rcases le_total 0 (ht x) with h | h
  · exact ⟨true, by simpa [D, sgn] using h⟩
  · exact ⟨false, by simpa [D, sgn] using h⟩

lemma cover_U (x : Sph n) : ∃ b, x ∈ U n b := (cover_D x).imp fun b h => D_subset b h

lemma ht_eq_zero {x : Sph n} (hp : x ∈ D n true) (hm : x ∈ D n false) : ht x = 0 := by
  have h1 : 0 ≤ ht x := by simpa [D, sgn] using hp
  have h2 : ht x ≤ 0 := by simpa [D, sgn] using hm
  exact le_antisymm h2 h1

lemma mem_D (x : Equator n) (b : Bool) : x.1 ∈ D n b := by simp [D, x.2]

/-- Multiply the first `n` coordinates by `a` and replace the last one by `c`. -/
noncomputable def comb (a c : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => if i = Fin.last n then c else a * x i

lemma continuous_comb {Z : Type*} [TopologicalSpace Z] {a c : Z → ℝ}
    {x : Z → EuclideanSpace ℝ (Fin (n + 1))} (ha : Continuous a) (hc : Continuous c)
    (hx : Continuous x) : Continuous fun z => comb (a z) (c z) (x z) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i = Fin.last n
  · simpa [h] using hc
  · have hi : Continuous fun z => x z i := by fun_prop
    simp only [h, ite_false]
    exact ha.mul hi

lemma norm_comb_sq (a c : ℝ) (x : Sph n) : ‖comb a c x.1‖ ^ 2 = a ^ 2 * (1 - ht x ^ 2) + c ^ 2 := by
  have hx : ∑ i, x.1 i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [Fin.sum_univ_castSucc] at hx
  have h : 1 - ht x ^ 2 = ∑ i : Fin n, x.1 i.castSucc ^ 2 := by rw [← hx, ht]; ring
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, h, Finset.mul_sum]
  simp [comb, Fin.castSucc_ne_last, mul_pow]

lemma ht_sq_le (x : Sph n) : ht x ^ 2 ≤ 1 := by
  have := sq_nonneg ‖comb 1 0 x.1‖
  rw [norm_comb_sq] at this; linarith

/-! The map `r`: replace the last coordinate by `0` and divide by the norm. -/

lemma norm_pos {x : Sph n} (h : x ∈ U n true ∩ U n false) : 0 < ‖comb 1 0 x.1‖ := by
  have h1 : ht x ≠ -1 := by simpa [U, sgn] using h.1
  have h2 : ht x ≠ 1 := by simpa [U, sgn] using h.2
  have h3 : ht x ^ 2 ≠ 1 := sq_ne_one_iff.2 ⟨h2, h1⟩
  have h4 := (ht_sq_le x).lt_of_ne h3
  refine (norm_nonneg _).lt_of_ne fun h0 => ?_
  have h5 := norm_comb_sq 1 0 x
  rw [← h0] at h5; nlinarith

/-- The retraction `r : U_+ ∩ U_- → S^{n-1}`. -/
noncomputable def r (n : ℕ) : C(↥(U n true ∩ U n false), Equator n) where
  toFun x := ⟨⟨‖comb 1 0 x.1.1‖⁻¹ • comb 1 0 x.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos x.2).ne']⟩, by simp [ht, comb]⟩
  continuous_toFun := by
    have h : Continuous fun x : ↥(U n true ∩ U n false) => comb 1 0 x.1.1 :=
      continuous_comb continuous_const continuous_const
        (continuous_subtypeVal.comp continuous_subtypeVal)
    exact ((h.norm.inv₀ fun x => (norm_pos x.2).ne').smul h).subtype_mk _ |>.subtype_mk _

/-- On the equator `r(x) = x`. -/
lemma r_eq (x : Equator n) (h : x.1 ∈ U n true ∩ U n false) : r n ⟨x.1, h⟩ = x := by
  have h1 : comb 1 0 x.1.1 = x.1.1 := by
    ext i
    by_cases hi : i = Fin.last n
    · subst hi; simpa [comb, ht] using x.2.symm
    · simp [comb, hi]
  refine Subtype.ext (Subtype.ext ?_)
  change ‖comb 1 0 x.1.1‖⁻¹ • comb 1 0 x.1.1 = x.1.1
  rw [h1, mem_sphere_zero_iff_norm.1 x.1.2, inv_one, one_smul]

/-- The point of `D_±` over the centre of the ball. -/
noncomputable def pole (n : ℕ) (b : Bool) : D n b :=
  ⟨⟨comb 0 (sgn b) 0, by
    have h : ‖comb 0 (sgn b) (0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp [comb, Fin.castSucc_ne_last, sq, sgn_sq]
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h⟩, by
    simp [D, ht, comb, sgn_sq]⟩

/-- The homotopy `c_t` of a closed hemisphere from the identity to a constant map: in the ball of the
first `n` coordinates it is `y ↦ (1 - t) y`. -/
lemma contract (n : ℕ) (b : Bool) :
    (ContinuousMap.id (D n b)).Homotopic (ContinuousMap.const _ (pole n b)) := by
  let c : I × D n b → ℝ := fun z => sgn b * √(1 - (1 - (z.1 : ℝ)) ^ 2 * (1 - ht z.2.1 ^ 2))
  have hh : Continuous fun z : I × D n b => ht z.2.1 :=
    continuous_ht.comp (continuous_subtypeVal.comp continuous_snd)
  have ht' : Continuous fun z : I × D n b => 1 - (z.1 : ℝ) :=
    continuous_const.sub (continuous_subtypeVal.comp continuous_fst)
  have hc : Continuous c := continuous_const.mul
    ((continuous_const.sub ((ht'.pow 2).mul (continuous_const.sub (hh.pow 2)))).sqrt)
  have hle : ∀ z : I × D n b, 0 ≤ 1 - (1 - (z.1 : ℝ)) ^ 2 * (1 - ht z.2.1 ^ 2) := fun z => by
    have h1 := z.1.2.1
    have h2 := z.1.2.2
    have h3 := ht_sq_le z.2.1
    have h4 : (1 - (z.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (ht z.2.1), sq_nonneg (1 - (z.1 : ℝ))]
  have hn : ∀ z : I × D n b, comb (1 - (z.1 : ℝ)) (c z) z.2.1.1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun z => by
    have h : ‖comb (1 - (z.1 : ℝ)) (c z) z.2.1.1‖ ^ 2 = 1 := by
      rw [norm_comb_sq, mul_pow, Real.sq_sqrt (hle z), sq (sgn b), sgn_sq]; ring
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hD : ∀ z : I × D n b, (⟨_, hn z⟩ : Sph n) ∈ D n b := fun z => by
    change 0 ≤ sgn b * comb (1 - (z.1 : ℝ)) (c z) z.2.1.1 (Fin.last n)
    simp only [comb, ite_true]
    rw [← mul_assoc, sgn_sq, one_mul]
    exact Real.sqrt_nonneg _
  refine ⟨⟨⟨fun z => ⟨⟨_, hn z⟩, hD z⟩, ((continuous_comb ht' hc (continuous_subtypeVal.comp
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _).subtype_mk _⟩, fun x => ?_,
    fun x => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change comb (1 - ((0 : I) : ℝ)) (sgn b * √(1 - (1 - ((0 : I) : ℝ)) ^ 2 * (1 - ht x.1 ^ 2)))
      x.1.1 = x.1.1
    have hx : sgn b * √(1 - (1 - ((0 : I) : ℝ)) ^ 2 * (1 - ht x.1 ^ 2)) = ht x.1 := by
      have h0 : 0 ≤ sgn b * ht x.1 := x.2
      have h1 : 1 - (1 - ((0 : I) : ℝ)) ^ 2 * (1 - ht x.1 ^ 2) = (sgn b * ht x.1) ^ 2 := by
        rw [mul_pow, sq (sgn b), sgn_sq]; simp
      rw [h1, Real.sqrt_sq h0, ← mul_assoc, sgn_sq, one_mul]
    rw [hx]
    ext i
    by_cases hi : i = Fin.last n
    · subst hi; simp [comb, ht]
    · simp [comb, hi]
  · refine Subtype.ext (Subtype.ext ?_)
    change comb (1 - ((1 : I) : ℝ)) (sgn b * √(1 - (1 - ((1 : I) : ℝ)) ^ 2 * (1 - ht x.1 ^ 2)))
      x.1.1 = comb 0 (sgn b) 0
    ext i
    by_cases hi : i = Fin.last n
    · simp [comb, hi]
    · simp [comb, hi]

instance (b : Bool) : CompactSpace (D n b) := isCompact_iff_compactSpace.1 (isClosed_D b).isCompact

/-! ### The bundle `E_g` -/

/-- The bundle `E_g`, from the cocycle `g(r(x))` for the cover by `U_+` and `U_-`. -/
noncomputable def clutch (g : C(Equator n, GL (Fin k) ℂ)) : VBundle ℂ (Sph n) :=
  (two (V := U n) (g.comp (r n))).bundle cover_U isOpen_U

noncomputable def clutchFrames (g : C(Equator n, GL (Fin k) ℂ)) (b : Bool) :
    (clutch g).FrameOn (U n b) k := (two (V := U n) (g.comp (r n))).frames cover_U isOpen_U b

lemma clutch_belongs (g : C(Equator n, GL (Fin k) ℂ)) :
    Belongs (clutchFrames g) (two (V := U n) (g.comp (r n))) := Cocycle.belongs _ _ _

/-- The defining property: `φ_-(x, v) = φ_+(x, g(r(x)) v)`. -/
lemma clutch_spec (g : C(Equator n, GL (Fin k) ℂ)) (x : Sph n) (hp : x ∈ U n true) (hm : x ∈ U n false)
    (v : Fin k → ℂ) : (clutchFrames g false).equiv ⟨x, hm⟩ v =
      (clutchFrames g true).equiv ⟨x, hp⟩ ((g (r n ⟨x, hp, hm⟩)).1 *ᵥ v) :=
  clutch_belongs g true false x hp hm v

/-! ### Step 1: every bundle is glued -/

/-- `top.bundles.clutching.proof`, part (a). -/
theorem exists_clutch (E : VBundle.{0, v} ℂ (Sph n)) (hE : E.HasRank k) :
    ∃ g : C(Equator n, GL (Fin k) ℂ), Isom E (clutch g) := by
  -- the restrictions to the closed hemispheres are trivial
  have hψ : ∀ b, Nonempty (Iso (trivial ℂ (D n b) k) (E.restr (D n b))) := fun b => by
    obtain ⟨l, hl⟩ := isTrivial_of_contraction (contract n b) (E.restr (D n b))
    have h1 : (trivial ℂ (D n b) l).HasRank k :=
      hl.hasRank (hE.pull ⟨Subtype.val, continuous_subtypeVal⟩)
    obtain rfl : l = k := (trivial_hasRank l (pole n b)).symm.trans (h1 (pole n b))
    exact hl.symm
  let ψ := fun b => (hψ b).some
  -- the matrices of the two trivialisations over the equator
  obtain ⟨c, hc, -⟩ := existsUnique_cocycle fun b => frameOfRestr (ψ b)
  let g : C(Equator n, GL (Fin k) ℂ) := (c.g true false).comp
    ⟨fun x => ⟨x.1, mem_D x true, mem_D x false⟩, continuous_subtypeVal.subtype_mk _⟩
  refine ⟨g, Isom.symm ?_⟩
  refine isom_of_closed isClosed_D cover_D (fun b => (clutchFrames g b).restrict (D_subset b))
    (fun b => frameOfRestr (ψ b)) (c.g true false) (fun x hp hm v => ?_) (hc true false)
  have h := clutch_spec g x (D_subset _ hp) (D_subset _ hm) v
  rw [r_eq ⟨x, ht_eq_zero hp hm⟩ ⟨D_subset _ hp, D_subset _ hm⟩] at h
  exact h

/-! ### Step 2: invertible complex matrices -/

/-- For `A ∈ GL_k(ℂ)` there is a path in `GL_k(ℂ)` from `A` to `1`: the polynomial
`det((1 - z)A + z)` has finitely many zeros, and a path from `0` to `1` avoids them. -/
lemma joined_one (A : GL (Fin k) ℂ) : Joined A 1 := by
  let B : ℂ → Matrix (Fin k) (Fin k) ℂ := fun z => (1 - z) • A.1 + z • (1 : Matrix _ _ ℂ)
  let P : Polynomial ℂ := (((1 - Polynomial.X : Polynomial ℂ) • A.1.map Polynomial.C +
    (Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)))).det
  have hP : ∀ z, P.eval z = (B z).det := fun z => by
    change Polynomial.evalRingHom z _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [B, hij]
  have h0 : P.eval 0 ≠ 0 := by
    rw [hP]; simpa [B] using ((isUnit_iff_isUnit_det A.1).1 A.isUnit).ne_zero
  have h1 : P.eval 1 ≠ 0 := by rw [hP]; simp [B]
  have hP0 : P ≠ 0 := fun h => h0 (by rw [h, Polynomial.eval_zero])
  have hfin : {z | P.eval z = 0}.Finite := P.rootSet_finite ℂ |>.subset fun z hz => by
    rw [Polynomial.mem_rootSet]; exact ⟨hP0, by simpa using hz⟩
  have hconn : IsPathConnected {z | P.eval z = 0}ᶜ :=
    hfin.countable.isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn 0 h0 1 h1
  have hB : Continuous fun s : I => B (γ s) :=
    ((continuous_const.sub γ.continuous).smul continuous_const).add
      (γ.continuous.smul continuous_const)
  obtain ⟨δ, hδ⟩ := exists_toGL hB fun s => by
    rw [isUnit_iff_isUnit_det, ← hP]; exact isUnit_iff_ne_zero.2 (hγ s)
  exact ⟨⟨δ, Units.ext ((hδ 0).trans (by simp [B])), Units.ext ((hδ 1).trans (by simp [B]))⟩⟩

lemma homotopic_const {Z : Type*} [TopologicalSpace Z] (A : GL (Fin k) ℂ) :
    (ContinuousMap.const Z A).Homotopic (ContinuousMap.const Z 1) := by
  obtain ⟨γ⟩ := joined_one A
  exact ⟨⟨⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

/-! ### Step 3: isomorphic bundles -/

/-- A map `a : U_± → GL_k(ℂ)` is on the equator homotopic to `1`. -/
lemma homotopic_one (b : Bool) (a : C(U n b, GL (Fin k) ℂ)) :
    (a.comp ⟨fun x : Equator n => ⟨x.1, D_subset b (mem_D x b)⟩,
      continuous_subtypeVal.subtype_mk _⟩).Homotopic (ContinuousMap.const _ 1) := by
  let i : C(D n b, U n b) := ⟨inclusion (D_subset b), continuous_inclusion _⟩
  let j : C(Equator n, D n b) := ⟨fun x => ⟨x.1, mem_D x b⟩, continuous_subtypeVal.subtype_mk _⟩
  have h : ((a.comp i).comp ((ContinuousMap.id _).comp j)).Homotopic
      ((a.comp i).comp ((ContinuousMap.const _ (pole n b)).comp j)) :=
    (ContinuousMap.Homotopic.refl _).comp ((contract n b).comp (ContinuousMap.Homotopic.refl _))
  exact h.trans (homotopic_const (a (i (pole n b))))

/-- `top.bundles.clutching.proof`, part (b), first direction. -/
theorem homotopic_of_isom {g h : C(Equator n, GL (Fin k) ℂ)} (e : Isom (clutch g) (clutch h)) :
    g.Homotopic h := by
  obtain ⟨a, ha⟩ := (isom_iff isOpen_U cover_U (clutch_belongs g) (clutch_belongs h)).1 e
  let ρ : ∀ b, C(Equator n, U n b) := fun b =>
    ⟨fun x => ⟨x.1, D_subset b (mem_D x b)⟩, continuous_subtypeVal.subtype_mk _⟩
  let m : C(GL (Fin k) ℂ × GL (Fin k) ℂ × GL (Fin k) ℂ, GL (Fin k) ℂ) :=
    ⟨fun p => p.1 * p.2.1 * p.2.2⁻¹, by fun_prop⟩
  -- on the equator `h(x) = a_+(x) g(x) a_-(x)⁻¹`
  have h1 : h = m.comp (((a true).comp (ρ true)).prodMk (g.prodMk ((a false).comp (ρ false)))) := by
    ext1 x
    have e := r_eq x ⟨D_subset _ (mem_D x _), D_subset _ (mem_D x _)⟩
    exact ((congrArg h e).symm.trans (ha true false x.1 (D_subset _ (mem_D x _))
      (D_subset _ (mem_D x _)))).trans
        (congrArg (fun y => a true (ρ true x) * g y * (a false (ρ false x))⁻¹) e)
  have h2 : g = m.comp ((ContinuousMap.const _ 1).prodMk (g.prodMk (ContinuousMap.const _ 1))) := by
    ext1 x
    change g x = 1 * g x * 1⁻¹
    simp
  have key : (m.comp (((a true).comp (ρ true)).prodMk (g.prodMk ((a false).comp (ρ false))))).Homotopic
      (m.comp ((ContinuousMap.const _ 1).prodMk (g.prodMk (ContinuousMap.const _ 1)))) :=
    (ContinuousMap.Homotopic.refl m).comp ((homotopic_one true (a true)).prodMk
      ((ContinuousMap.Homotopic.refl g).prodMk (homotopic_one false (a false))))
  rw [← h1, ← h2] at key
  exact key.symm

/-! ### Step 4: homotopic maps -/

/-- `top.bundles.clutching.proof`, part (b), second direction. -/
theorem isom_of_homotopic {g h : C(Equator n, GL (Fin k) ℂ)} (e : g.Homotopic h) :
    Isom (clutch g) (clutch h) := by
  obtain ⟨G⟩ := e
  -- the cover of `S^n × [0, 1]` and its cocycle `G(r(x), t)`
  let W : Bool → Set (Sph n × I) := fun b => {z | z.1 ∈ U n b}
  have hW : ∀ b, IsOpen (W b) := fun b => (isOpen_U b).preimage continuous_fst
  have cW : ∀ z, ∃ b, z ∈ W b := fun z => cover_U z.1
  let γ : C(↥(W true ∩ W false), GL (Fin k) ℂ) :=
    ⟨fun z => G (z.1.2, r n ⟨z.1.1, z.2⟩), G.continuous.comp
      ((continuous_snd.comp continuous_subtypeVal).prodMk ((r n).continuous.comp
        ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)))⟩
  let F := (two γ).bundle cW hW
  let Φ : ∀ b, F.FrameOn (W b) k := (two γ).frames cW hW
  have hF : ∀ (s : I) (g' : C(Equator n, GL (Fin k) ℂ)), (∀ x, G (s, x) = g' x) →
      Isom (F.pull (slice (Sph n) s)) (clutch g') := fun s g' hs => by
    let Ψ : ∀ b, (F.pull (slice (Sph n) s)).FrameOn (U n b) k := fun b =>
      pullFrame (slice (Sph n) s) (Φ b)
    have hΨ : Belongs Ψ (two (V := U n) (g'.comp (r n))) := belongs_two fun x hp hm v => by
      have h := (two γ).belongs cW hW true false (x, s) hp hm v
      change (Φ false).equiv ⟨(x, s), hm⟩ v =
        (Φ true).equiv ⟨(x, s), hp⟩ ((g' (r n ⟨x, hp, hm⟩)).1 *ᵥ v)
      rw [← hs]; exact h
    exact isom_of_same isOpen_U cover_U hΨ (clutch_belongs g')
  exact ((hF 0 g fun x => G.apply_zero x).symm.trans (cylinder F)).trans
    (hF 1 h fun x => G.apply_one x)

/-- `top.bundles.clutching.proof`: the bundle `E_g` with its frames, and the parts (a) and (b). -/
theorem clutching (n k : ℕ) :
    (∀ g : C(Equator n, GL (Fin k) ℂ), ∃ φ : ∀ b, (clutch g).FrameOn (U n b) k,
      ∀ x (hp : x ∈ U n true) (hm : x ∈ U n false) v,
        (φ false).equiv ⟨x, hm⟩ v = (φ true).equiv ⟨x, hp⟩ ((g (r n ⟨x, hp, hm⟩)).1 *ᵥ v)) ∧
    (∀ E : VBundle.{0, v} ℂ (Sph n), E.HasRank k →
      ∃ g : C(Equator n, GL (Fin k) ℂ), Isom E (clutch g)) ∧
    ∀ g h : C(Equator n, GL (Fin k) ℂ), Isom (clutch g) (clutch h) ↔ g.Homotopic h :=
  ⟨fun g => ⟨clutchFrames g, clutch_spec g⟩, exists_clutch,
    fun _ _ => ⟨homotopic_of_isom, isom_of_homotopic⟩⟩

end Arche.Lessons.VectorBundles.Clutching
