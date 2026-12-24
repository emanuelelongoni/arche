import Arche.Lessons.MissingAlgebra.Liouville.Theorem
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.Analysis.Meromorphic.Derivation

/-! Elementary functions on a disc. A meromorphic function on a disc is determined by its germ at the
centre `a`, so a field of meromorphic functions on the disc is a field of germs at `a` all of which
come from functions that are meromorphic on the whole disc. The field of germs and its derivative are
taken from TauCeti. -/

open Polynomial Differential IntermediateField Filter Topology TauCeti

namespace Arche.Lessons.MissingAlgebra.Liouville.Functions
open Shared Poles Theorem

/-- The numbers have the derivative `0`. -/
@[reducible] noncomputable def numbers : Differential ℂ := ⟨0⟩

attribute [local instance] numbers

/-- The germs of meromorphic functions at `a`, with the usual derivative. -/
noncomputable abbrev Germs (a : ℂ) := meromorphicGerms ℂ a

noncomputable instance (a : ℂ) : Differential (Germs a) :=
  ⟨meromorphicGerms.derivation.restrictScalars ℤ⟩

/-- The germ of a function. -/
noncomputable abbrev germ {a : ℂ} (f : ℂ → ℂ) (hf : MeromorphicAt f a) : Germs a :=
  meromorphicGerms.mk f hf

theorem deriv_germ {a : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f a) :
    (germ f hf)′ = germ (deriv f) hf.deriv := meromorphicGerms.derivation_mk hf

instance (a : ℂ) : DifferentialAlgebra ℂ (Germs a) :=
  ⟨fun c => by
    change meromorphicGerms.derivation (algebraMap ℂ (Germs a) c) = algebraMap ℂ (Germs a) 0
    rw [Derivation.map_algebraMap, map_zero]⟩

instance (a : ℂ) : CharZero (Germs a) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (Germs a)).injective

/-- The function `x`. -/
noncomputable def x (a : ℂ) : Germs a := germ (fun z => z) (MeromorphicAt.id a)

theorem deriv_x (a : ℂ) : (x a)′ = 1 := by
  rw [x, deriv_germ, ← meromorphicGerms.mk_one, meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z => by simp

theorem meromorphicAt_poly (P : ℂ[X]) (a : ℂ) : MeromorphicAt (fun z => P.eval z) a :=
  (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P a trivial).meromorphicAt

theorem aeval_x (a : ℂ) (P : ℂ[X]) :
    aeval (x a) P = germ (fun z => P.eval z) (meromorphicAt_poly P a) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← meromorphicGerms.mk_add, meromorphicGerms.mk_eq_mk_iff]
    exact .of_forall fun z => by simp
  | monomial n c =>
    have hpow : ∀ n : ℕ, x a ^ n = germ (fun z => z ^ n) ((MeromorphicAt.id a).pow n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, ← meromorphicGerms.mk_one, meromorphicGerms.mk_eq_mk_iff]
        exact .of_forall fun z => by simp
      | succ n ih =>
        rw [pow_succ, ih, x, ← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
        exact .of_forall fun z => by simp [pow_succ]
    rw [aeval_monomial, hpow, ← meromorphicGerms.mk_const, ← meromorphicGerms.mk_mul,
      meromorphicGerms.mk_eq_mk_iff]
    exact .of_forall fun z => by simp

/-- `x` is transcendental: a polynomial with infinitely many zeros is `0`. -/
theorem transcendental_x (a : ℂ) : Transcendental ℂ (x a) := by
  rw [transcendental_iff]
  intro P hP
  rw [aeval_x, ← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff] at hP
  by_contra h0
  have h1 : ∀ᶠ z in 𝓝[≠] a, z ∉ (P.roots.toFinset : Set ℂ) := by
    have h2 := (P.roots.toFinset.finite_toSet.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds
      (show a ∈ _ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hza hzP
    exact hz ⟨hzP, hza⟩
  obtain ⟨z, hz, hz'⟩ := (h1.and hP).exists
  exact hz (by simpa [h0] using hz')

/-- A germ with the derivative `0` is a number. -/
theorem constant {a : ℂ} (φ : Germs a) (h : φ′ = 0) : φ ∈ Set.range (algebraMap ℂ (Germs a)) := by
  obtain ⟨f, hf, rfl⟩ := meromorphicGerms.exists_mk φ
  have hd : deriv f =ᶠ[𝓝[≠] a] fun _ => 0 := by
    have := (deriv_germ hf).symm.trans h
    rwa [← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff] at this
  -- a finite order different from `0` would drop by one
  have key : ∀ {g : ℂ → ℂ}, deriv g =ᶠ[𝓝[≠] a] (fun _ => 0) →
      meromorphicOrderAt g a = 0 ∨ meromorphicOrderAt g a = ⊤ := by
    intro g hg
    by_contra hn
    push Not at hn
    obtain ⟨n, hn'⟩ := WithTop.ne_top_iff_exists.1 hn.2
    have hn0 : (n : ℂ) ≠ 0 := by
      intro h0; apply hn.1; rw [← hn']; exact_mod_cast h0
    have h1 := meromorphicOrderAt_deriv_eq_sub_one hn0 hn'.symm
    rw [meromorphicOrderAt_congr hg, meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)] at h1
    exact WithTop.coe_ne_top h1.symm
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf (by
    rcases key hd with h | h <;> rw [h]
    exact le_top)
  have hfc : MeromorphicAt (fun z => f z - c) a := hf.sub (.const c a)
  have h0 : Tendsto (fun z => f z - c) (𝓝[≠] a) (𝓝 0) := by simpa using hc.sub_const c
  have h1 := (tendsto_zero_iff_meromorphicOrderAt_pos hfc).1 h0
  have h2 : meromorphicOrderAt (fun z => f z - c) a = ⊤ :=
    (key (by filter_upwards [hd] with z hz; rw [deriv_sub_const]; exact hz)).resolve_left h1.ne'
  refine ⟨c, ?_⟩
  rw [← meromorphicGerms.mk_const, meromorphicGerms.mk_eq_mk_iff]
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 h2] with z hz
  exact (sub_eq_zero.1 hz).symm

/-- A rational function as a function on `ℂ`. -/
noncomputable def val (r : RatFunc ℂ) (z : ℂ) : ℂ := r.num.eval z / r.denom.eval z

/-- The derivative of a rational function, by the rule for quotients. -/
noncomputable def ratDeriv (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (derivative r.num * r.denom - r.num * derivative r.denom) /
    algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2)

/-- Rational functions as germs. -/
noncomputable def rat (a : ℂ) : RatFunc ℂ →+* Germs a :=
  RatFunc.liftRingHom (aeval (x a)).toRingHom (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_iff_injective.1 (transcendental_x a)))

theorem rat_poly (a : ℂ) (P : ℂ[X]) : rat a (algebraMap ℂ[X] (RatFunc ℂ) P) = aeval (x a) P := by
  simp [rat]

theorem rat_quot (a : ℂ) (r : RatFunc ℂ) :
    rat a r = aeval (x a) r.num / aeval (x a) r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, rat_poly, rat_poly]

theorem meromorphicAt_val (r : RatFunc ℂ) (a : ℂ) : MeromorphicAt (val r) a :=
  (meromorphicAt_poly _ a).div (meromorphicAt_poly _ a)

theorem rat_eq_germ (a : ℂ) (r : RatFunc ℂ) : rat a r = germ (val r) (meromorphicAt_val r a) := by
  rw [rat_quot, aeval_x, aeval_x, div_eq_mul_inv, ← meromorphicGerms.mk_inv,
    ← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z => (div_eq_mul_inv _ _).symm

theorem deriv_poly (a : ℂ) (P : ℂ[X]) : (aeval (x a) P)′ = aeval (x a) (derivative P) := by
  have h : mapCoeffs P = 0 := by ext i; rw [coeff_mapCoeffs]; rfl
  rw [deriv_aeval_eq, h, deriv_x, map_zero, zero_add, mul_one]

/-- `ratDeriv` is the derivative. -/
theorem deriv_rat (a : ℂ) (r : RatFunc ℂ) : (rat a r)′ = rat a (ratDeriv r) := by
  have := ev_ne (transcendental_x a) r.denom_ne_zero
  rw [ratDeriv, map_div₀, rat_poly, rat_poly, rat_quot, Derivation.leibniz_div, deriv_poly, deriv_poly]
  simp only [map_sub, map_mul, map_pow, smul_eq_mul]
  field_simp

/-- The field `ℂ(x)` of the rational functions, as germs at `a`. -/
noncomputable def rational (a : ℂ) : Subfield (Germs a) := (rat a).fieldRange

theorem rat_mem (a : ℂ) (r : RatFunc ℂ) : rat a r ∈ rational a := ⟨r, rfl⟩

theorem mem_adjoin_x {a : ℂ} {φ : Germs a} (h : φ ∈ rational a) : φ ∈ ℂ⟮x a⟯ := by
  obtain ⟨r, rfl⟩ := h
  exact mem_iff.2 ⟨_, _, rat_quot a r⟩

theorem stable_rational (a : ℂ) : Stable (rational a) := by
  rintro _ ⟨r, rfl⟩
  exact ⟨ratDeriv r, (deriv_rat a r).symm⟩

/-- `Y` is an elementary function on the disc `U` with centre `a`: it lies in an elementary extension
`E` of `ℂ(x)` that consists of meromorphic functions on `U`. -/
def ElementaryOn (a : ℂ) (U : Set ℂ) (Y : ℂ → ℂ) : Prop :=
  MeromorphicOn Y U ∧ ∃ E : Subfield (Germs a), Elementary (rational a) E ∧
    (∀ φ ∈ E, ∃ f : ℂ → ℂ, MeromorphicOn f U ∧ (φ : Germ (𝓝[≠] a) ℂ) = f) ∧
    ∃ φ ∈ E, (φ : Germ (𝓝[≠] a) ℂ) = Y

/-- The function `h` has an elementary antiderivative on the disc with centre `a` and radius `r`. -/
def Integrable (h : ℂ → ℂ) (a : ℂ) (r : ℝ) : Prop :=
  ∃ Y : ℂ → ℂ, ElementaryOn a (Metric.ball a r) Y ∧ ∀ z ∈ Metric.ball a r, HasDerivAt Y (h z) z

/-- `ℂ(x)(e^g)` consists of meromorphic functions on every set without poles of `g`. -/
theorem extends_simple {a : ℂ} {U : Set ℂ} (ha : a ∈ U) {T : ℂ → ℂ} (hT : MeromorphicOn T U) :
    ∀ φ ∈ simple (rational a) (germ T (hT a ha)),
      ∃ f : ℂ → ℂ, MeromorphicOn f U ∧ (φ : Germ (𝓝[≠] a) ℂ) = f := by
  let L : Subfield (Germs a) :=
    { carrier := {φ | ∃ f : ℂ → ℂ, MeromorphicOn f U ∧ (φ : Germ (𝓝[≠] a) ℂ) = f}
      mul_mem' := by
        rintro φ ψ ⟨f, hf, e⟩ ⟨g, hg, e'⟩
        exact ⟨f * g, hf.mul hg, by rw [Subring.coe_mul, e, e', Germ.coe_mul]⟩
      one_mem' := ⟨1, fun z _ => .const 1 z, rfl⟩
      add_mem' := by
        rintro φ ψ ⟨f, hf, e⟩ ⟨g, hg, e'⟩
        exact ⟨f + g, hf.add hg, by rw [Subring.coe_add, e, e', Germ.coe_add]⟩
      zero_mem' := ⟨0, fun z _ => .const 0 z, rfl⟩
      neg_mem' := by
        rintro φ ⟨f, hf, e⟩
        exact ⟨-f, hf.neg, by rw [Subring.coe_neg, e, Germ.coe_neg]⟩
      inv_mem' := by
        rintro φ ⟨f, hf, e⟩
        exact ⟨f⁻¹, hf.inv, by rw [meromorphicGerms.coe_inv, e, Germ.coe_inv]⟩ }
  refine simple_le (L := L) ?_ ⟨T, hT, rfl⟩
  rintro _ ⟨r, rfl⟩
  exact ⟨val r, fun z _ => meromorphicAt_val r z, by rw [rat_eq_germ]; rfl⟩

section Towers
variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Differential Ω] [Differential Ω']

theorem Elementary.trans {F K E : Subfield Ω} (h : Elementary F K) (h' : Elementary K E) :
    Elementary F E := by
  induction h' with
  | base => exact h
  | step t _ hk ih => exact .step t ih hk

/-- A homomorphism that respects derivatives up to a factor `m` (a change of variable) sends an
elementary extension of `F` to one of every field `G` that contains the image of `F`. -/
theorem Elementary.transport (ψ : Ω →+* Ω') (m : Ω') (hψ : ∀ x, (ψ x)′ = m * ψ x′)
    {F K : Subfield Ω} (h : Elementary F K) {G : Subfield Ω'} (hG : F.map ψ ≤ G) :
    Elementary G (G ⊔ K.map ψ) := by
  induction h with
  | base => rw [sup_eq_left.2 hG]; exact .base
  | @step K t _ hk ih =>
    have e : G ⊔ (simple K t).map ψ = simple (G ⊔ K.map ψ) (ψ t) := by
      apply le_antisymm
      · refine sup_le (le_sup_left.trans (le_simple _ _)) ?_
        rw [Subfield.map_le_iff_le_comap]
        exact simple_le (fun y hy => le_simple _ _ (le_sup_right (a := G) ⟨y, hy, rfl⟩))
          (mem_simple _ (ψ t))
      · exact simple_le (sup_le_sup_left ((Subfield.gc_map_comap ψ).monotone_l (le_simple K t)) G)
          (le_sup_right (a := G) ⟨t, mem_simple K t, rfl⟩)
    rw [e]
    refine .step _ ih ?_
    have hK : ∀ y ∈ K, ψ y ∈ G ⊔ K.map ψ := fun y hy => le_sup_right (a := G) ⟨y, hy, rfl⟩
    rcases hk with ⟨p, hp, h0⟩ | ⟨b, hb, hb0, e'⟩ | ⟨ht, b, hb, e'⟩
    · let i : K →+* (G ⊔ K.map ψ : Subfield Ω') := (ψ.comp K.subtype).codRestrict _ fun y => hK y y.2
      refine .inl ⟨p.map i, (Polynomial.map_ne_zero_iff i.injective).2 hp, ?_⟩
      have h1 : aeval (ψ t) (p.map i) = ψ (aeval t p) := by
        rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]; rfl
      rw [h1, h0, map_zero]
    · exact .inr (.inl ⟨ψ b, hK b hb, (_root_.map_ne_zero ψ).2 hb0, by
        rw [hψ, hψ, e', map_div₀]; ring⟩)
    · exact .inr (.inr ⟨(_root_.map_ne_zero ψ).2 ht, ψ b, hK b hb, by
        rw [hψ, hψ, ← e', map_div₀]; ring⟩)

end Towers

end Arche.Lessons.MissingAlgebra.Liouville.Functions
