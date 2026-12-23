import Arche.Lessons.Homological.Lifting
import TauCeti.LinearAlgebra.FreeModule.PID

/-! # Changing coefficients -/

noncomputable section

namespace Arche.Lessons.Homological.Coefficients

open Function TensorProduct SharedA Lifting
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

variable {R : Type*} [CommRing R] (N : Type*) [AddCommGroup N] [Module R N]

/-! ### Step 1. Three complexes -/

section Rows
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

/-- `0 → Z → C → B → 0` splits if `B` is projective, so it remains exact after `- ⊗ N`. -/
theorem row (f : X →ₗ[R] Y) [Module.Projective R (LinearMap.range f)] :
    Injective ((LinearMap.ker f).subtype.rTensor N) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hs' : ∀ y, f (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  let t : X →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - s ∘ₗ f.rangeRestrict).codRestrict _ fun x => by
      simp [hs']
  have ht : t ∘ₗ (LinearMap.ker f).subtype = LinearMap.id := by
    ext x
    have h0 : f.rangeRestrict x.1 = 0 := Subtype.ext x.2
    simp [t, h0]
  refine LeftInverse.injective (g := t.rTensor N) fun x => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ht, LinearMap.rTensor_id]
  rfl

theorem row_exact (f : X →ₗ[R] Y) :
    Exact ((LinearMap.ker f).subtype.rTensor N) (f.rangeRestrict.rTensor N) ∧
      Surjective (f.rangeRestrict.rTensor N) := by
  refine ⟨rTensor_exact N ?_ f.surjective_rangeRestrict,
    LinearMap.rTensor_surjective N f.surjective_rangeRestrict⟩
  intro x
  exact ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ Subtype.ext y.2⟩

variable {Z : Type*} [AddCommGroup Z] [Module R Z]

theorem comp (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (h : g ∘ₗ f = 0) (x : X ⊗[R] N) :
    g.rTensor N (f.rTensor N x) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_zero]
  rfl

theorem ker0 (f : X →ₗ[R] Y) : f ∘ₗ (LinearMap.ker f).subtype = 0 := LinearMap.ext fun x => x.2

theorem ran0 (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (h : g ∘ₗ f = 0) : g.rangeRestrict ∘ₗ f = 0 :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h x)

end Rows

variable {X₃ X₂ X₁ X₀ : Type*} [AddCommGroup X₃] [AddCommGroup X₂] [AddCommGroup X₁]
  [AddCommGroup X₀] [Module R X₃] [Module R X₂] [Module R X₁] [Module R X₀]

/-- The inclusion of the boundaries in the cycles. -/
def bz (q : X₂ →ₗ[R] X₁) (r : X₁ →ₗ[R] X₀) (h : r ∘ₗ q = 0) :
    LinearMap.range q →ₗ[R] LinearMap.ker r :=
  Submodule.inclusion (LinearMap.range_le_ker_iff.mpr h)

theorem subtype_bz (q : X₂ →ₗ[R] X₁) (r : X₁ →ₗ[R] X₀) (h : r ∘ₗ q = 0) :
    (LinearMap.ker r).subtype ∘ₗ bz q r h ∘ₗ q.rangeRestrict = q := rfl

/-- Step 1. The long exact sequence of `Z ⊗ N → C ⊗ N → B ⊗ N`, in which the outer complexes have
the boundary map `0`, at `C`, at `B` and at `Z`. The connecting map is the inclusion. -/
theorem long (p : X₃ →ₗ[R] X₂) (q : X₂ →ₗ[R] X₁) (r : X₁ →ₗ[R] X₀)
    (qp : q ∘ₗ p = 0) (rq : r ∘ₗ q = 0)
    [Module.Projective R (LinearMap.range q)] [Module.Projective R (LinearMap.range r)] :
    (∀ w : X₂ ⊗[R] N, q.rangeRestrict.rTensor N w = 0 →
      ∃ z v, w = (LinearMap.ker q).subtype.rTensor N z + p.rTensor N v) ∧
    (∀ u : LinearMap.range q ⊗[R] N, (bz q r rq).rTensor N u = 0 →
      ∃ w, q.rTensor N w = 0 ∧ q.rangeRestrict.rTensor N w = u) ∧
    (∀ z : LinearMap.ker r ⊗[R] N, (∃ w, (LinearMap.ker r).subtype.rTensor N z = q.rTensor N w) →
      ∃ u, (bz q r rq).rTensor N u = z) := by
  have e0 : Exact (LinearMap.id : X₀ ⊗[R] N →ₗ[R] X₀ ⊗[R] N)
      (0 : X₀ ⊗[R] N →ₗ[R] PUnit.{1}) := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  obtain ⟨F, G, δ, F', G', hF, hG, hδ, hF', -, e₁, e₂, e₃, -⟩ :=
    ExactSequences.LongExact.certificate
      ((LinearMap.ker p).subtype.rTensor N) (p.rangeRestrict.rTensor N)
      ((LinearMap.ker q).subtype.rTensor N) (q.rangeRestrict.rTensor N)
      ((LinearMap.ker r).subtype.rTensor N) (r.rangeRestrict.rTensor N)
      LinearMap.id (0 : X₀ ⊗[R] N →ₗ[R] PUnit.{1})
      0 (p.rTensor N) 0 0 (q.rTensor N) 0 0 (r.rTensor N) 0
      (row_exact N p).1 (row_exact N p).2 (row N q) (row_exact N q).1 (row_exact N q).2
      (row N r) (row_exact N r).1 (row_exact N r).2 injective_id e0
      (fun x => by rw [comp N _ _ (ker0 p)]; simp)
      (fun x => by rw [comp N _ _ (ran0 p q qp)]; simp)
      (fun x => by rw [comp N _ _ (ker0 q)]; simp)
      (fun x => by rw [comp N _ _ (ran0 q r rq)]; simp)
      (fun x => by rw [comp N _ _ (ker0 r)]; simp) (fun x => rfl)
      (fun _ => rfl) (comp N _ _ qp) (fun _ => rfl) (fun _ => rfl) (comp N _ _ rq) (fun _ => rfl)
  -- the connecting map sends `∂c ⊗ y` to `∂c ⊗ y`
  have rule : ∀ u, δ (cls _ _ u rfl) = cls _ _ ((bz q r rq).rTensor N u) rfl := by
    intro u
    obtain ⟨y, rfl⟩ := (row_exact N q).2 u
    refine hδ ⟨_, rfl⟩ y ⟨_, rfl⟩ rfl ?_
    change (LinearMap.ker r).subtype.rTensor N ((bz q r rq).rTensor N
      (q.rangeRestrict.rTensor N y)) = _
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, LinearMap.comp_assoc, subtype_bz]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hq : q.rTensor N w = 0 := by
      rw [← subtype_bz q r rq, ← LinearMap.comp_assoc, LinearMap.rTensor_comp,
        LinearMap.comp_apply, hw, map_zero]
    have hG' : G (cls _ _ w hq) = cls _ _ (q.rangeRestrict.rTensor N w) rfl :=
      hG ⟨w, hq⟩ ⟨_, rfl⟩ rfl
    obtain ⟨z, hz⟩ := (e₁ (cls _ _ w hq)).mp (by
      rw [hG', cls_eq_zero]; exact ⟨0, by rw [hw, map_zero]⟩)
    obtain ⟨z, h, rfl⟩ := exists_cls _ _ z
    have hF1 : F (cls _ _ z h) = cls _ _ ((LinearMap.ker q).subtype.rTensor N z)
      (comp N _ _ (ker0 q) z) := hF ⟨z, h⟩ ⟨_, _⟩ rfl
    rw [hF1, cls_eq] at hz
    obtain ⟨v, hv⟩ := hz
    exact ⟨z, -v, by rw [map_neg, hv]; abel⟩
  · intro u hu
    obtain ⟨w, hw⟩ := (e₂ (cls _ _ u rfl)).mp (by
      rw [rule, cls_eq_zero]; exact ⟨0, by rw [hu, map_zero]⟩)
    obtain ⟨w, h, rfl⟩ := exists_cls _ _ w
    have hG' : G (cls _ _ w h) = cls _ _ (q.rangeRestrict.rTensor N w) rfl :=
      hG ⟨w, h⟩ ⟨_, rfl⟩ rfl
    rw [hG', cls_eq] at hw
    obtain ⟨v, hv⟩ := hw
    exact ⟨w, h, (sub_eq_zero.mp hv.symm)⟩
  · rintro z ⟨w, hw⟩
    have hF1 : F' (cls _ _ z rfl) = cls _ _ ((LinearMap.ker r).subtype.rTensor N z)
      (comp N _ _ (ker0 r) z) := hF' ⟨z, rfl⟩ ⟨_, _⟩ rfl
    obtain ⟨u, hu⟩ := (e₃ (cls _ _ z rfl)).mp (by
      rw [hF1, cls_eq_zero]; exact ⟨w, hw.symm⟩)
    obtain ⟨u, h, rfl⟩ := exists_cls _ _ u
    have := (rule u).symm.trans hu
    rw [cls_eq] at this
    obtain ⟨v, hv⟩ := this
    exact ⟨u, sub_eq_zero.mp hv.symm⟩

/-! ### Step 2. The two ends -/

section Resolution
universe w
variable (A B : Type w) [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

/-- The modules `A, B, 0, 0, …`. -/
def Two : ℕ → Type w
  | 0 => A
  | 1 => B
  | _ + 2 => PUnit.{w + 1}

instance : ∀ n, AddCommGroup (Two A B n)
  | 0 => inferInstanceAs (AddCommGroup A)
  | 1 => inferInstanceAs (AddCommGroup B)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit.{w + 1})

instance : ∀ n, Module R (Two A B n)
  | 0 => inferInstanceAs (Module R A)
  | 1 => inferInstanceAs (Module R B)
  | _ + 2 => inferInstanceAs (Module R PUnit.{w + 1})

variable {A B} {M : Type*} [AddCommGroup M] [Module R M]

/-- An exact sequence `0 → B → A → M → 0` with projective `A` and `B` is a resolution. -/
def twoStep [hA : Module.Projective R A] [hB : Module.Projective R B] (j : B →ₗ[R] A)
    (ε : A →ₗ[R] M) (hj : Injective j) (hε : Surjective ε) (h : Exact j ε) : Resolution R M where
  X := Two A B
  proj
    | 0 => hA
    | 1 => hB
    | _ + 2 => inferInstanceAs (Module.Projective R PUnit.{w + 1})
  d
    | 0 => j
    | _ + 1 => 0
  ε := ε
  surj := hε
  exact₀ := h
  exact
    | 0 => fun x => ⟨fun hx => ⟨0, (hj ((show j x = 0 from hx).trans (map_zero j).symm)).symm⟩,
        fun ⟨y, hy⟩ => by rw [← hy]; exact map_zero j⟩
    | _ + 1 => fun x => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩

/-- `Tor₁(M, N)` is the kernel of `B ⊗ N → A ⊗ N`. -/
def torTwo [Module.Projective R A] [Module.Projective R B] (j : B →ₗ[R] A)
    (ε : A →ₗ[R] M) (hj : Injective j) (hε : Surjective ε) (h : Exact j ε) :
    Tor N (twoStep j ε hj hε h) 1 ≃ₗ[R] LinearMap.ker (j.rTensor N) :=
  Submodule.quotEquivOfEqBot (boundaries _ (j.rTensor N)) (by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have : (0 : PUnit.{w + 1} →ₗ[R] B).rTensor N y = x := hy
    rw [LinearMap.rTensor_zero] at this
    exact Subtype.ext this.symm)

end Resolution

universe w

/-- Step 2, for five consecutive modules `X₃ → X₂ → X₁ → X₀`: the homology with coefficients
at `X₂` is made of the homology at `X₂` and of the homology at `X₁`. -/
theorem ends {X₃ X₂ X₀ : Type*} {X₁ : Type w} [AddCommGroup X₃] [AddCommGroup X₂]
    [AddCommGroup X₁] [AddCommGroup X₀] [Module R X₃] [Module R X₂] [Module R X₁] [Module R X₀]
    [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Free R X₂] [Module.Free R X₁] [Module.Free R X₀]
    (p : X₃ →ₗ[R] X₂) (q : X₂ →ₗ[R] X₁) (r : X₁ →ₗ[R] X₀)
    (qp : q ∘ₗ p = 0) (rq : r ∘ₗ q = 0) (P : Resolution.{_, _, w} R (homology q r)) :
    ∃ (μ : homology p q ⊗[R] N →ₗ[R] homology (p.rTensor N) (q.rTensor N))
      (ν : homology (p.rTensor N) (q.rTensor N) →ₗ[R] Tor N P 1),
      (∀ z hz y, ∃ h, μ (cls p q z hz ⊗ₜ y) = cls (p.rTensor N) (q.rTensor N) (z ⊗ₜ y) h) ∧
      Injective μ ∧ Exact μ ν ∧ Surjective ν := by
  -- `B` and `Z` are submodules of free modules, hence free
  have := (LinearMap.range q).free_of_isPrincipalIdealRing
  have := (LinearMap.range r).free_of_isPrincipalIdealRing
  have := (LinearMap.range p).free_of_isPrincipalIdealRing
  have := (LinearMap.ker r).free_of_isPrincipalIdealRing
  obtain ⟨atC, atB, -⟩ := long N p q r qp rq
  obtain ⟨-, -, atZ⟩ := long N (0 : PUnit.{1} →ₗ[R] X₃) p q (by simp) qp
  -- the cokernel of `B_n ⊗ N → Z_n ⊗ N` is `H_n(C) ⊗ N`
  let π := (boundaries p q).mkQ.rTensor N
  have πs : Surjective π := LinearMap.rTensor_surjective N (Submodule.mkQ_surjective _)
  have πe : Exact ((bz p q qp).rTensor N) π := by
    refine rTensor_exact N ?_ (Submodule.mkQ_surjective _)
    intro z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨z.1, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  let F : LinearMap.ker q ⊗[R] N →ₗ[R] homology (p.rTensor N) (q.rTensor N) :=
    (boundaries _ _).mkQ ∘ₗ ((LinearMap.ker q).subtype.rTensor N).codRestrict _
      (comp N _ _ (ker0 q))
  have hF : ∀ z, F z = cls _ _ ((LinearMap.ker q).subtype.rTensor N z) (comp N _ _ (ker0 q) z) :=
    fun z => rfl
  have hker : ∀ z, π z = 0 ↔ F z = 0 := by
    intro z
    rw [hF, cls_eq_zero, πe z]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨y, rfl⟩ := (row_exact N p).2 u
      refine ⟨y, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        ← LinearMap.rTensor_comp, LinearMap.comp_assoc, subtype_bz]
    · rintro ⟨w, hw⟩
      exact atZ z ⟨w, hw.symm⟩
  have hle : LinearMap.ker π ≤ LinearMap.ker F := fun z hz => (hker z).mp hz
  let μ := (LinearMap.ker π).liftQ F hle ∘ₗ
    (π.quotKerEquivOfSurjective πs).symm.toLinearMap
  have hμ : ∀ z, μ (π z) = F z := by
    intro z
    have : (π.quotKerEquivOfSurjective πs).symm (π z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker π).liftQ F hle ((π.quotKerEquivOfSurjective πs).symm (π z)) = _
    rw [this]; rfl
  -- the kernel of `B_{n-1} ⊗ N → Z_{n-1} ⊗ N` is `Tor₁(H_{n-1}(C), N)`
  let j := bz q r rq
  have jinj : Injective j := Submodule.inclusion_injective _
  have jex : Exact j (boundaries q r).mkQ := by
    intro z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨z.1, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  let T := (torTwo N j _ jinj (Submodule.mkQ_surjective _) jex).symm.trans (torEquiv N _ P 1)
  have hj : ∀ w, (LinearMap.ker r).subtype.rTensor N (j.rTensor N (q.rangeRestrict.rTensor N w)) =
      q.rTensor N w := fun w => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, LinearMap.comp_assoc, subtype_bz]
  let G₀ : homology (p.rTensor N) (q.rTensor N) →ₗ[R] LinearMap.range q ⊗[R] N :=
    (boundaries (p.rTensor N) (q.rTensor N)).liftQ
      (q.rangeRestrict.rTensor N ∘ₗ Submodule.subtype _) (by
        rintro ⟨w, hw⟩ ⟨v, hv⟩
        change q.rangeRestrict.rTensor N w = 0
        rw [← show p.rTensor N v = w from hv]
        exact comp N _ _ (ran0 p q qp) v)
  let G : homology (p.rTensor N) (q.rTensor N) →ₗ[R] LinearMap.ker (j.rTensor N) :=
    G₀.codRestrict _ fun x => by
      obtain ⟨w, hw, rfl⟩ := exists_cls _ _ x
      refine LinearMap.mem_ker.mpr (row N r ?_)
      change (LinearMap.ker r).subtype.rTensor N (j.rTensor N (q.rangeRestrict.rTensor N w)) = _
      rw [hj, map_zero]; exact hw
  have hG : ∀ w hw, (G (cls _ _ w hw)).1 = q.rangeRestrict.rTensor N w := fun w hw => rfl
  refine ⟨μ, T.toLinearMap ∘ₗ G, fun z hz y => ⟨_, hμ (⟨z, hz⟩ ⊗ₜ y)⟩, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := πs x
    rw [hμ] at hx
    exact (hker z).mpr hx
  · intro x
    obtain ⟨w, hw, rfl⟩ := exists_cls _ _ x
    change T (G _) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, ← Subtype.coe_inj, hG]
    constructor
    · intro h
      obtain ⟨z, v, e⟩ := atC w h
      refine ⟨π z, ?_⟩
      rw [hμ, hF, cls_eq]
      exact ⟨-v, by rw [e, map_neg]; abel⟩
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := πs x
      rw [hμ, hF, cls_eq] at hx
      obtain ⟨v, hv⟩ := hx
      have : w = (LinearMap.ker q).subtype.rTensor N z - p.rTensor N v := by rw [hv]; abel
      rw [this, map_sub, comp N _ _ (ran0 p q qp), sub_zero]
      exact (row_exact N q).1.apply_apply_eq_zero z
  · refine T.surjective.comp fun u => ?_
    obtain ⟨w, hw, hu⟩ := atB u.1 u.2
    exact ⟨cls _ _ w hw, Subtype.ext hu⟩

/-! ### The statement -/

/-- The boundary map out of degree `n`, which is `0` for `n = 0`. -/
def out {C : ℕ → Type w} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n) : ∀ n, C n →ₗ[R] C (n - 1)
  | 0 => 0
  | n + 1 => d n

/-- mod.homological.coefficients.proof. For a complex `⋯ → C 1 → C 0 → 0` of free modules over a
principal ideal domain there are exact sequences
`0 → H_n(C) ⊗ N → H_n(C ⊗ N) → Tor₁(H_{n-1}(C), N) → 0`, where `[z] ⊗ y` goes to `[z ⊗ y]` and `Tor₁`
is computed by any projective resolution. The second part is the case `n = 0`, where
`H_{-1}(C) = 0`. -/
theorem certificate [IsDomain R] [IsPrincipalIdealRing R]
    (C : ℕ → Type w) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] [∀ n, Module.Free R (C n)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n) (dd : ∀ n, d n ∘ₗ d (n + 1) = 0) :
    (∀ n (P : Resolution.{_, _, w} R (homology (d n) (out d n))),
      ∃ (μ : homology (d (n + 1)) (out d (n + 1)) ⊗[R] N →ₗ[R]
          homology ((d (n + 1)).rTensor N) ((out d (n + 1)).rTensor N))
        (ν : homology ((d (n + 1)).rTensor N) ((out d (n + 1)).rTensor N) →ₗ[R] Tor N P 1),
        (∀ z hz y, ∃ h, μ (cls _ _ z hz ⊗ₜ y) = cls _ _ (z ⊗ₜ y) h) ∧
        Injective μ ∧ Exact μ ν ∧ Surjective ν) ∧
    (∀ (H : Type w) [AddCommGroup H] [Module R H] [Subsingleton H] (P : Resolution.{_, _, w} R H),
      ∃ (μ : homology (d 0) (out d 0) ⊗[R] N →ₗ[R]
          homology ((d 0).rTensor N) ((out d 0).rTensor N))
        (ν : homology ((d 0).rTensor N) ((out d 0).rTensor N) →ₗ[R] Tor N P 1),
        (∀ z hz y, ∃ h, μ (cls _ _ z hz ⊗ₜ y) = cls _ _ (z ⊗ₜ y) h) ∧
        Injective μ ∧ Exact μ ν ∧ Surjective ν) := by
  constructor
  · intro n P
    refine ends N (d (n + 1)) (d n) (out d n) (dd n) ?_ P
    cases n with
    | zero => exact LinearMap.zero_comp _
    | succ n => exact dd n
  · intro H _ _ _ P
    have : Subsingleton (homology (0 : C 0 →ₗ[R] C 0) (LinearMap.id : C 0 →ₗ[R] C 0)) :=
      subsingleton_of_exact _ _ fun x => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    let P' : Resolution.{_, _, w} R
        (homology (0 : C 0 →ₗ[R] C 0) (LinearMap.id : C 0 →ₗ[R] C 0)) :=
      { X := P.X, d := P.d, ε := 0
        surj := fun x => ⟨0, Subsingleton.elim _ _⟩
        exact₀ := fun x => (iff_of_true rfl
          ((P.exact₀ x).mp (Subsingleton.elim _ _)))
        exact := P.exact }
    exact ends N (d 0) (0 : C 0 →ₗ[R] C 0) LinearMap.id (LinearMap.zero_comp _)
      (LinearMap.comp_zero _) P'

end Arche.Lessons.Homological.Coefficients


