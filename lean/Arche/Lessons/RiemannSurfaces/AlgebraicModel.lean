import Arche.Lessons.RiemannSurfaces.Algebraic
import Arche.Lessons.RiemannSurfaces.RiemannHurwitz

/-! Surfaces with two meromorphic functions that satisfy an irreducible equation, as in part (a) of
`geo.riemann-surfaces.algebraic`, and a test for points without ramification. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicModel
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicPoly AlgebraicCover
  RiemannHurwitz RiemannHurwitzCount
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- `X` with the meromorphic functions `x`, `y` is a Riemann surface of the polynomial `F`, in the
sense of part (a) of `geo.riemann-surfaces.algebraic`. -/
structure Model (F : ℂ[X][X]) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x y : X → OnePoint ℂ) : Prop where
  hx : Holo x
  nx : ∃ p, x p ≠ OnePoint.infty
  hy : Holo y
  ny : ∃ p, y p ≠ OnePoint.infty
  eqn : ∀ p, x p ≠ OnePoint.infty → y p ≠ OnePoint.infty → F.evalEval (toC (x p)) (toC (y p)) = 0
  bij : ∃ (A : Set X) (B : Set (ℂ × ℂ)), A.Finite ∧ B.Finite ∧
    (∀ p ∉ A, x p ≠ OnePoint.infty ∧ y p ≠ OnePoint.infty) ∧
    BijOn (fun p => (toC (x p), toC (y p))) Aᶜ ({c : ℂ × ℂ | F.evalEval c.1 c.2 = 0} \ B)

theorem exists_model (F : ℂ[X][X]) (hF : Irreducible F) (hd : 1 ≤ F.natDegree) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
      (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (x y : X → OnePoint ℂ),
      Model F x y := by
  obtain ⟨X, _, _, _, _, _, _, x, y, a, b, c, d, -⟩ := Algebraic.algebraic F hF hd
  exact ⟨X, _, _, ‹_›, ‹_›, ‹_›, ‹_›, x, y, a.1, a.2, b.1, b.2, c, d⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {F : ℂ[X][X]} {x y : X → OnePoint ℂ}

lemma off_finite {A : Set X} (hA : A.Finite) (p : X) : ∀ᶠ q in 𝓝[≠] p, q ∉ A := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hA.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds (x := p) (by simp)),
    self_mem_nhdsWithin] with q h1 h2 h
  exact h1 ⟨h, h2⟩

instance infinite : Infinite X := infinite_univ_iff.mp fun h => by
  obtain ⟨p⟩ : Nonempty X := inferInstance
  have := punctured p
  obtain ⟨q, hq⟩ := (off_finite h p).exists
  exact hq trivial

variable (M : Model F x y)
include M

lemma Model.nonconstant (hF : Irreducible F) (hd : F.natDegree ≠ 0) : ¬ ∃ q, ∀ p, x p = q := by
  rintro ⟨q, hq⟩
  obtain ⟨A, B, fA, -, fin, bij⟩ := M.bij
  refine fA.infinite_compl ?_
  refine Finite.of_finite_image ((zeros_finite hF hd (toC q)).subset ?_) (f := fun p => toC (y p)) ?_
  · rintro _ ⟨p, hp, rfl⟩
    have := M.eqn p (fin p hp).1 (fin p hp).2
    rwa [hq] at this
  · intro p hp p' hp' e
    exact bij.injOn hp hp' (Prod.ext (congrArg toC ((hq p).trans (hq p').symm)) e)

/-- The function `x` has the degree of `F` in `y`. -/
theorem Model.degree (hF : Irreducible F) (hd : F.natDegree ≠ 0) : IsDegree x F.natDegree := by
  have nc := M.nonconstant hF hd
  obtain ⟨-, -, d, -, deg⟩ := stepTwo M.hx nc
  obtain ⟨D, g⟩ := exists_good hF hd
  obtain ⟨A, B, fA, fB, fin, bij⟩ := M.bij
  -- a value that is taken only at good points
  have bad : ({OnePoint.infty} ∪ x '' A ∪ x '' {p | ram x p ≠ 1} ∪
      ((↑) : ℂ → OnePoint ℂ) '' (Prod.fst '' B ∪ (D.roots.toFinset : Set ℂ))).Finite :=
    (((finite_singleton _).union (fA.image _)).union ((ramified_finite M.hx nc).image _)).union
      (((fB.image _).union (Finset.finite_toSet _)).image _)
  obtain ⟨q, hq⟩ := bad.infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, not_or, mem_singleton_iff] at hq
  obtain ⟨⟨⟨qi, qA⟩, qr⟩, qB⟩ := hq
  obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp qi
  have aB : ∀ b, (a, b) ∉ B := fun b h => qB ⟨a, .inl ⟨_, h, rfl⟩, rfl⟩
  have aD : D.eval a ≠ 0 := fun h => qB ⟨a, .inr (by simpa [g.ne] using h), rfl⟩
  have nA (p) (hp : x p = a) : p ∉ A := fun h => qA ⟨p, h, hp⟩
  have im : (fun p => toC (y p)) '' (x ⁻¹' {(a : OnePoint ℂ)}) = {b | F.evalEval a b = 0} := by
    ext b
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : x p = a := hp
      have := M.eqn p (fin p (nA p hp)).1 (fin p (nA p hp)).2
      rwa [hp, toC_coe] at this
    · intro hb
      have hb' : F.evalEval a b = 0 := hb
      have mem : ((a, b) : ℂ × ℂ) ∈ {c : ℂ × ℂ | F.evalEval c.1 c.2 = 0} \ B := ⟨hb', aB b⟩
      obtain ⟨p, hp, e⟩ := bij.surjOn mem
      have e1 : toC (x p) = a := congrArg Prod.fst e
      have e2 : toC (y p) = b := congrArg Prod.snd e
      refine ⟨p, ?_, e2⟩
      rw [mem_preimage, mem_singleton_iff, ← coe_toC (fin p hp).1, e1]
  have inj : InjOn (fun p => toC (y p)) (x ⁻¹' {(a : OnePoint ℂ)}) := by
    intro p hp q hq e
    have hp' : x p = a := hp
    have hq' : x q = a := hq
    exact bij.injOn (nA p hp) (nA q hq) (Prod.ext (congrArg toC (hp'.trans hq'.symm)) e)
  have : d = F.natDegree := by
    obtain ⟨fi, e⟩ := deg a
    rw [← g.card a aD, ← im, inj.ncard_image, ← e, finsum_mem_eq_finite_toFinset_sum _ fi,
      ncard_eq_toFinset_card _ fi, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_contra h
    exact qr ⟨p, h, by simpa using hp⟩
  exact this ▸ deg

/-- If `y` is a function of `x` near a point, then `x` is not ramified there: otherwise it has
the same value at two points near by, and so has `y`. -/
theorem Model.unramified (nc : ¬ ∃ q, ∀ p, x p = q) {p : X} {σ : OnePoint ℂ → OnePoint ℂ}
    (h : ∀ᶠ q in 𝓝[≠] p, y q = σ (x q)) : ram x p = 1 := by
  obtain ⟨A, B, fA, -, -, bij⟩ := M.bij
  obtain ⟨V, hV, sV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h.and (off_finite fA p))
  obtain ⟨c, hc, hq, c0⟩ := centred (x p)
  have e0 := ram_pos M.hx nc p
  obtain ⟨r, r0, H⟩ := local_form (M.hx p) e0.ne' hc hq c0 hV
  obtain ⟨u, hu, pu, su, u0, tu, k⟩ := H r r0 le_rfl
  by_contra hne
  -- two points with the same `n`-th power
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ram x p)
  have hζ := Complex.isPrimitiveRoot_exp (ram x p) e0.ne'
  have nζ : ‖ζ‖ = 1 := hζ.norm'_eq_one e0.ne'
  let z : ℂ := (r / 2 : ℝ)
  have z0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have nz : ‖z‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have m1 : z ∈ u.target := by rw [tu, mem_ball_zero_iff]; exact nz
  have m2 : ζ * z ∈ u.target := by rw [tu, mem_ball_zero_iff, norm_mul, nζ, one_mul]; exact nz
  have good {w : ℂ} (hw : w ∈ u.target) (w0 : w ≠ 0) : u.symm w ∈ V ∩ {p}ᶜ := by
    refine ⟨su (u.map_target hw), fun e => w0 ?_⟩
    rw [← u.right_inv hw, show u.symm w = p from e, u0]
  have g1 := sV (good m1 z0)
  have g2 := sV (good m2 (mul_ne_zero (hζ.ne_zero e0.ne') z0))
  have ex : x (u.symm z) = x (u.symm (ζ * z)) := by
    obtain ⟨a1, a2⟩ := k _ (u.map_target m1)
    obtain ⟨b1, b2⟩ := k _ (u.map_target m2)
    refine c.injOn a1 b1 ?_
    rw [a2, b2, u.right_inv m1, u.right_inv m2, mul_pow, hζ.pow_eq_one, one_mul]
  have ey : y (u.symm z) = y (u.symm (ζ * z)) := by rw [g1.1, g2.1, ex]
  have := bij.injOn g1.2 g2.2 (Prod.ext (congrArg toC ex) (congrArg toC ey))
  have := u.symm.injOn (by exact m1) (by exact m2) this
  have h1 : ζ = 1 := mul_right_cancel₀ z0 (by rw [one_mul]; exact this.symm)
  exact hζ.ne_one (by omega) h1

omit M in
/-- An `n`-th root of a function of `x` with a nonzero value is a function of `x` near the point. -/
theorem branch (cx : Continuous x) {n : ℕ} (hn : n ≠ 0) {p : X} {H : OnePoint ℂ → ℂ}
    (cH : ∀ᶠ w in 𝓝 (x p), ContinuousAt H w) (H0 : H (x p) ≠ 0) {v : X → ℂ}
    (cv : ∀ᶠ q in 𝓝[≠] p, ContinuousAt v q) (h : ∀ᶠ q in 𝓝[≠] p, v q ^ n = H (x q)) :
    ∃ σ : OnePoint ℂ → ℂ, ∀ᶠ q in 𝓝[≠] p, v q = σ (x q) := by
  -- a continuous root of `H`
  let s : OnePoint ℂ → ℂ := fun w => H (x p) ^ ((n : ℂ)⁻¹) * (H w / H (x p)) ^ ((n : ℂ)⁻¹)
  have sn (w) : s w ^ n = H w := by
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn, mul_div_cancel₀ _ H0]
  have near : ∀ᶠ q in 𝓝 p, ContinuousAt (fun q => s (x q)) q ∧ H (x q) ≠ 0 := by
    have c : ContinuousAt (fun q => H (x q) / H (x p)) p :=
      (ContinuousAt.comp (f := x) (g := H) cH.self_of_nhds cx.continuousAt).div_const _
    have o : Complex.slitPlane ∈ 𝓝 (H (x p) / H (x p)) :=
      Complex.isOpen_slitPlane.mem_nhds (by rw [div_self H0]; exact Complex.one_mem_slitPlane)
    filter_upwards [c.eventually o, cx.continuousAt.eventually cH] with q hq hc
    refine ⟨?_, fun e => ?_⟩
    · have c' : ContinuousAt (fun q => H (x q) / H (x p)) q :=
        (ContinuousAt.comp (f := x) (g := H) hc cx.continuousAt).div_const _
      exact continuousAt_const.mul (c'.cpow continuousAt_const hq)
    · rw [e, zero_div] at hq
      exact Complex.zero_notMem_slitPlane hq
  -- the quotient by the root is a root of unity, so constant
  obtain ⟨V, hV, sV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((cv.and h).and (mem_nhdsWithin_of_mem_nhds near))
  obtain ⟨M, hM, sM, cM⟩ := PuncturesUnique.punctured_nhd p hV
  have s0 (q) (hq : q ∈ M \ {p}) : s (x q) ≠ 0 := fun e =>
    (sV ⟨sM hq.1, hq.2⟩).2.2 (by rw [← sn, e, zero_pow hn])
  have cr : ContinuousOn (fun q => v q / s (x q)) (M \ {p}) := fun q hq =>
    ((sV ⟨sM hq.1, hq.2⟩).1.1.div (sV ⟨sM hq.1, hq.2⟩).2.1 (s0 q hq)).continuousWithinAt
  have fin : {z : ℂ | z ^ n = 1}.Finite := by
    refine ((Polynomial.X ^ n - 1 : ℂ[X]).roots.toFinset.finite_toSet).subset fun z hz => ?_
    have hz : z ^ n = 1 := hz
    have : (Polynomial.X ^ n - 1 : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1
    simp [this, hz]
  have maps : MapsTo (fun q => v q / s (x q)) (M \ {p}) {z : ℂ | z ^ n = 1} := fun q hq => by
    have := (sV ⟨sM hq.1, hq.2⟩).1.2
    change (v q / s (x q)) ^ n = 1
    rw [div_pow, this, sn, div_self (sV ⟨sM hq.1, hq.2⟩).2.2]
  have := punctured p
  obtain ⟨q₀, h1, h2⟩ := (inferInstance : (𝓝[≠] p).NeBot).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hM) self_mem_nhdsWithin)
  refine ⟨fun w => v q₀ / s (x q₀) * s w, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hM, self_mem_nhdsWithin] with q hq hne
  rw [← cM.constant_of_mapsTo fin.isDiscrete cr maps ⟨hq, hne⟩ ⟨h1, h2⟩, div_mul_cancel₀ _ (s0 q ⟨hq, hne⟩)]

end
end Arche.Lessons.RiemannSurfaces.AlgebraicModel
