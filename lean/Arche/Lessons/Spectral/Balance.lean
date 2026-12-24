import Arche.Lessons.Spectral.DoubleComplex
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Tor is symmetric

Resolutions are first indexed by the integers `i ≤ 0`, as in the double complex `C^{-i,-j}` of the
prose. The main theorem is stated for Mathlib's projective resolutions and derived functors.
-/

namespace Arche.Lessons.Spectral.Balance
open Pages DoubleComplex TensorProduct

universe u
variable {R : Type u} [CommRing R]

lemma mid_zero {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
    [Module R N] [Module R P] {a : M →ₗ[R] N} {b : N →ₗ[R] P} :
    Subsingleton (Mid a b) ↔ ∀ x, b x = 0 → ∃ y, a y = x := by
  constructor
  · intro h x hx
    exact (cl_zero (B := LinearMap.range a) (⟨x, hx⟩ : LinearMap.ker b)).1 (Subsingleton.elim _ _)
  · refine fun h => ⟨fun x y => ?_⟩
    have z (e : Mid a b) : e = 0 := by
      obtain ⟨x, rfl⟩ := cl_surj e
      exact (cl_zero _).2 (h x.1 x.2)
    rw [z x, z y]

section Read
variable {C : ℤ → ℤ → Type u} [∀ p q, AddCommGroup (C p q)] [∀ p q, Module R (C p q)]
  {B : ℤ → Type u} [∀ p, AddCommGroup (B p)] [∀ p, Module R (B p)]

/-- Part (d) of `mod.spectral.double`, with the cokernels of the columns named `B p`. -/
lemma read (D : DC R C) (hD : D.FiniteDiagonals) (h0 : ∀ p q, 0 < q → Subsingleton (C p q))
    (hH : ∀ p q, q ≠ 0 → Subsingleton ((D.col p).H q)) (T : Cx R B)
    (e : ∀ p, C p 0 →ₗ[R] B p) (he : ∀ p, Function.Surjective (e p))
    (hk : ∀ p, LinearMap.ker (e p) = LinearMap.range (D.d₂ p (-1) 0))
    (hd : ∀ p p' x, e p' (D.d₁ p p' 0 x) = T.d p p' (e p x)) (n : ℤ) :
    Nonempty (D.tot.H n ≃ₗ[R] T.H n) := by
  let f (p : ℤ) : (C p 0 ⧸ LinearMap.range (D.d₂ p (-1) 0)) →ₗ[R] B p :=
    Submodule.liftQ _ (e p) (hk p).ge
  have hf (p : ℤ) : Function.Bijective (f p) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hk p).le hx)
    · intro y
      obtain ⟨x, rfl⟩ := he p y
      exact ⟨Submodule.mkQ _ x, rfl⟩
  have comm (i j : ℤ) (x) : f j (D.cokCx.d i j x) = T.d i j (f i x) := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact hd i j x
  let φ : D.cokCx.Hom T := ⟨f, comm⟩
  exact ⟨(LinearEquiv.ofBijective _ ((D.double hD).2.2.2 h0 hH n)).trans
    (LinearEquiv.ofBijective (φ.H n) (midMap_bij (hf _).2 (hf _) (hf _).1))⟩

end Read

variable {E E' : ℤ → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
  [∀ i, AddCommGroup (E' i)] [∀ i, Module R (E' i)]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The sign `(-1)^i`. -/
def sg (R : Type u) [CommRing R] (p : ℤ) : R := (((-1 : Rˣ) ^ p : Rˣ) : R)

lemma sg_succ (p : ℤ) : sg R (p + 1) = -sg R p := by simp [sg, zpow_add_one]
lemma sg_mul (p : ℤ) : sg R (-p) * sg R p = 1 := by simp [sg, ← Units.val_mul]

/-- The double complex `P_i ⊗ Q_j` with `d' = ∂ ⊗ 1` and `d'' = (-1)^i 1 ⊗ ∂`. -/
def tens (K : Cx R E) (L : Cx R E') : DC R (fun p q => E p ⊗[R] E' q) where
  d₁ p p' q := (K.d p p').rTensor (E' q)
  d₂ p q q' := sg R p • (L.d q q').lTensor (E p)
  shape₁ p p' q h := by rw [K.shape _ _ h, LinearMap.rTensor_zero]
  shape₂ p q q' h := by rw [L.shape _ _ h, LinearMap.lTensor_zero, smul_zero]
  d₁₁ p p' p'' q x := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show K.d p' p'' ∘ₗ K.d p p' = 0 from LinearMap.ext (K.dd _ _ _), LinearMap.rTensor_zero]
    rfl
  d₂₂ p q q' q'' x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp,
      show L.d q' q'' ∘ₗ L.d q q' = 0 from LinearMap.ext (L.dd _ _ _), LinearMap.lTensor_zero]
    simp
  anti p p' q q' x := by
    by_cases h : p + 1 = p'
    · subst h
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, sg_succ, ← LinearMap.comp_apply,
        ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor,
        neg_smul, add_neg_cancel]
    · simp [K.shape _ _ h]

/-- The complex `P ⊗ N`. -/
def ten (K : Cx R E) (N : Type u) [AddCommGroup N] [Module R N] : Cx R (fun p => E p ⊗[R] N) where
  d p p' := (K.d p p').rTensor N
  shape p p' h := by rw [K.shape _ _ h, LinearMap.rTensor_zero]
  dd p p' p'' x := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show K.d p' p'' ∘ₗ K.d p p' = 0 from LinearMap.ext (K.dd _ _ _), LinearMap.rTensor_zero]
    rfl

/-- A resolution of `M` by flat modules, in the degrees `i ≤ 0`, with augmentation `a`. -/
structure Res (K : Cx R E) (a : E 0 →ₗ[R] M) : Prop where
  flat : ∀ i, Module.Flat R (E i)
  top : ∀ i, 0 < i → Subsingleton (E i)
  surj : Function.Surjective a
  zero : Function.Exact (K.d (-1) 0) a
  exact : ∀ i j k, i + 1 = j → j + 1 = k → j < 0 → Function.Exact (K.d i j) (K.d j k)

lemma tens_finite {K : Cx R E} {L : Cx R E'} {a : E 0 →ₗ[R] M} {b : E' 0 →ₗ[R] N}
    (hK : Res K a) (hL : Res L b) : (tens K L).FiniteDiagonals := by
  intro n
  refine ((Set.finite_Icc n 0).image fun p => (p, n - p)).subset ?_
  rintro ⟨p, q⟩ ⟨h, hn⟩
  have hp : p ≤ 0 := by
    by_contra c
    have := hK.top p (by omega)
    exact not_subsingleton (E p ⊗[R] E' q) inferInstance
  have hq : q ≤ 0 := by
    by_contra c
    have := hL.top q (by omega)
    exact not_subsingleton (E p ⊗[R] E' q) inferInstance
  change p + q = n at h
  exact ⟨p, ⟨by omega, hp⟩, Prod.ext rfl (by change n - p = q; omega)⟩

/-- Step 2: `H(Tot) = H(P ⊗ N)` and `H(Tot) = H(Q ⊗ M)`. -/
theorem core {K : Cx R E} {L : Cx R E'} {a : E 0 →ₗ[R] M} {b : E' 0 →ₗ[R] N}
    (hK : Res K a) (hL : Res L b) (n : ℤ) :
    Nonempty ((tens K L).tot.H n ≃ₗ[R] (ten K N).H n) ∧
      Nonempty ((tens K L).tot.H n ≃ₗ[R] (ten L M).H n) := by
  have hD := tens_finite hK hL
  constructor
  · refine read (tens K L) hD ?_ ?_ (ten K N) (fun p => b.lTensor (E p))
      (fun p => LinearMap.lTensor_surjective _ hL.surj) ?_ ?_ n
    · intro p q h
      have := hL.top q h
      infer_instance
    · intro p q h
      refine mid_zero.2 fun x hx => ?_
      have := hK.flat p
      rcases lt_or_gt_of_ne h with h | h
      · have hx' : (L.d q (q + 1)).lTensor (E p) x = 0 := by
          have := congrArg (sg R (-p) • ·) hx
          simpa [tens, DC.col, smul_smul, sg_mul] using this
        obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact (E p)
          (hL.exact _ _ _ (sub_add_cancel q 1) rfl h) x).1 hx'
        refine ⟨sg R (-p) • y, ?_⟩
        change sg R p • (L.d (q - 1) q).lTensor (E p) (sg R (-p) • y) = x
        rw [map_smul, smul_smul, mul_comm, sg_mul, one_smul, hy]
      · have := hL.top q h
        exact ⟨0, Subsingleton.elim (α := E p ⊗[R] E' q) _ _⟩
    · intro p
      have e := lTensor_exact (E p) hL.zero hL.surj
      rw [LinearMap.exact_iff.1 e]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨sg R (-p) • y, ?_⟩
        change sg R p • (L.d (-1) 0).lTensor (E p) (sg R (-p) • y) = _
        rw [map_smul, smul_smul, mul_comm, sg_mul, one_smul]
      · rintro ⟨y, rfl⟩
        exact ⟨sg R p • y, map_smul _ _ _⟩
    · intro p p' x
      exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
        (LinearMap.rTensor_comp_lTensor _ _ _).symm) x
  · have hs := (tens K L).swap_finite hD
    have key : Nonempty ((tens K L).swap.tot.H n ≃ₗ[R] (ten L M).H n) := by
      refine read (tens K L).swap hs ?_ ?_ (ten L M)
        (fun q => (TensorProduct.comm R M (E' q)).toLinearMap ∘ₗ a.rTensor (E' q)) ?_ ?_ ?_ n
      · intro q p h
        have := hK.top p h
        infer_instance
      · intro q p h
        refine mid_zero.2 fun x hx => ?_
        have := hL.flat q
        rcases lt_or_gt_of_ne h with h | h
        · exact (Module.Flat.rTensor_exact (E' q)
            (hK.exact _ _ _ (sub_add_cancel p 1) rfl h) x).1 hx
        · have := hK.top p h
          exact ⟨0, Subsingleton.elim (α := E p ⊗[R] E' q) _ _⟩
      · intro q
        exact (TensorProduct.comm R M (E' q)).surjective.comp (LinearMap.rTensor_surjective _ hK.surj)
      · intro q
        rw [LinearEquiv.ker_comp]
        exact LinearMap.exact_iff.1 (rTensor_exact (E' q) hK.zero hK.surj)
      · intro q q' x
        change TensorProduct.comm R M (E' q') (a.rTensor (E' q')
          ((sg R 0 • (L.d q q').lTensor (E 0)) x)) =
          (L.d q q').rTensor M (TensorProduct.comm R M (E' q) (a.rTensor (E' q) x))
        rw [show sg R 0 = 1 by simp [sg], one_smul]
        induction x using TensorProduct.inductionOn with
        | tmul x y => simp
        | add x y hx hy => simp only [map_add, hx, hy]
    obtain ⟨e⟩ := key
    exact ⟨(LinearEquiv.ofBijective ((tens K L).toSwap.H n)
      (midMap_bij ((tens K L).toSwap_bij _).2 ((tens K L).toSwap_bij _)
        ((tens K L).toSwap_bij _).1)).trans e⟩

section Bridge
open CategoryTheory CategoryTheory.Limits

variable {A : ModuleCat.{u} R} (P : ProjectiveResolution A)

/-- The module `P_{-i}`, and zero for `i > 0`. -/
abbrev Cut (i : ℤ) : Submodule R (P.complex.X (-i).toNat) where
  carrier := {x | 0 < i → x = 0}
  add_mem' hx hy h := by simp [hx h, hy h]
  zero_mem' _ := rfl
  smul_mem' r x hx h := by simp [hx h]

lemma cut_top {i : ℤ} (h : i ≤ 0) : Cut P i = ⊤ :=
  eq_top_iff.2 fun _ _ h' => absurd h' (by omega)

lemma cut_sub {i : ℤ} (h : 0 < i) : Subsingleton (Cut P i) :=
  ⟨fun x y => Subtype.ext ((x.2 h).trans (y.2 h).symm)⟩

lemma d_d (i j k : ℕ) (x : P.complex.X i) :
    (P.complex.d j k).hom ((P.complex.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, P.complex.d_comp_d]; rfl

lemma d_shape {i j : ℕ} (h : j + 1 ≠ i) : (P.complex.d i j).hom = 0 := by
  rw [P.complex.shape _ _ h]; rfl

/-- The resolution as a complex on the integers `i ≤ 0`. -/
noncomputable def cx : Cx R (fun i => Cut P i) where
  d i j := if h : i + 1 = j then (P.complex.d (-i).toNat (-j).toNat).hom.restrict fun x hx hj => by
    rcases lt_or_ge 0 i with h' | h'
    · rw [hx h', map_zero]
    · rw [d_shape P (by omega)]; rfl
    else 0
  shape i j h := dite_eq_right h
  dd i j k x := by
    by_cases h : i + 1 = j
    · by_cases h' : j + 1 = k
      · rw [dite_eq_left h, dite_eq_left h']
        exact Subtype.ext (d_d P _ _ _ _)
      · rw [dite_eq_right h']; rfl
    · rw [dite_eq_right h, LinearMap.zero_apply, map_zero]

lemma cx_d {i j : ℤ} (h : i + 1 = j) (x : Cut P i) :
    ((cx P).d i j x : P.complex.X (-j).toNat) = (P.complex.d (-i).toNat (-j).toNat).hom x := by
  simp only [cx, dite_eq_left h]; rfl

/-- The augmentation `P_0 → M`. -/
noncomputable def aug : Cut P 0 →ₗ[R] A := (P.π.f 0).hom ∘ₗ Submodule.subtype _

lemma isRes : Res (cx P) (aug P) where
  flat i := by
    rcases lt_or_ge 0 i with h | h
    · have := cut_sub P h
      infer_instance
    · have : Module.Projective R (P.complex.X (-i).toNat) :=
        (IsProjective.iff_projective _).2 (P.projective _)
      rw [cut_top P h]
      exact Module.Flat.of_linearEquiv Submodule.topEquiv
  top i h := cut_sub P h
  surj y := by
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (P.π.f 0)).1 inferInstance y
    exact ⟨⟨x, fun h => absurd h (lt_irrefl _)⟩, hx⟩
  zero x := by
    have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 P.exact₀
    refine (e x.1).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, fun h => absurd h (by omega)⟩, Subtype.ext ((cx_d P (by norm_num) _).trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, (cx_d P (show (-1 : ℤ) + 1 = 0 by norm_num) y).symm⟩
  exact i j k hij hjk hj x := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (-j).toNat = n + 1 := ⟨(-j).toNat - 1, by omega⟩
    have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (P.exact_succ n)
    have h1 : (-i).toNat = n + 2 := by omega
    have h2 : (-k).toNat = n := by omega
    have e' : Function.Exact (P.complex.d (-i).toNat (-j).toNat).hom
        (P.complex.d (-j).toNat (-k).toNat).hom := by
      rw [hn, h1, h2]; exact e
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (e' x.1).1 (by rw [← cx_d P hjk, hx]; rfl)
      exact ⟨⟨y, fun h => absurd h (by omega)⟩, Subtype.ext ((cx_d P hij _).trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact (cx P).dd _ _ _ _

/-- The homology of a short complex of modules in Mathlib, as a subquotient. -/
lemma mid_homology (S : ShortComplex (ModuleCat.{u} R)) :
    Nonempty (Mid S.f.hom S.g.hom ≃ₗ[R] S.homology) := by
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans S.moduleCatHomologyIso.toLinearEquiv.symm⟩
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- `H^{-n}(P ⊗ N)`, computed on the integers, is `Tor_n(A, N)`. -/
lemma tor_eq (N : ModuleCat.{u} R) (n : ℕ) :
    Nonempty ((ten (cx P) N).H (-n) ≃ₗ[R]
      (((MonoidalCategory.tensorRight N).leftDerived n).obj A : ModuleCat.{u} R)) := by
  let T := ((MonoidalCategory.tensorRight N).mapHomologicalComplex _).obj P.complex
  let c (i : ℤ) : Cut P i ⊗[R] N →ₗ[R] P.complex.X (-i).toNat ⊗[R] N :=
    (Submodule.subtype _).rTensor N
  have hc {i : ℤ} (h : i ≤ 0) : Function.Bijective (c i) := by
    let e : Cut P i ≃ₗ[R] P.complex.X (-i).toNat :=
      (LinearEquiv.ofEq _ _ (cut_top P h)).trans Submodule.topEquiv
    exact (e.rTensor N).bijective
  have hcomm {i j : ℤ} (h : i + 1 = j) (x) : c j ((ten (cx P) N).d i j x) =
      ((P.complex.d (-i).toNat (-j).toNat).hom.rTensor N) (c i x) := by
    change (LinearMap.rTensor N _ ∘ₗ LinearMap.rTensor N _) x =
      (LinearMap.rTensor N _ ∘ₗ LinearMap.rTensor N _) x
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    congr 2
    exact LinearMap.ext fun x => cx_d P h x
  have key (a b k : ℕ) (hb : b = n) (ha : a = n + 1) (hk : k = n - 1) :
      Nonempty (Mid ((P.complex.d a b).hom.rTensor N) ((P.complex.d b k).hom.rTensor N) ≃ₗ[R]
        T.homology n) := by
    subst hb ha hk
    obtain ⟨e⟩ := mid_homology (T.sc' (b + 1) b (b - 1))
    refine ⟨e.trans (T.homologyIsoSc' (b + 1) b (b - 1) (by simp) ?_).toLinearEquiv.symm⟩
    cases b <;> simp
  obtain ⟨e⟩ := key (-(-n - 1 : ℤ)).toNat (-(-n : ℤ)).toNat (-(-n + 1 : ℤ)).toNat (by omega)
    (by omega) (by omega)
  have hinj : Function.Injective (c (-n + 1)) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := cut_sub P (show 0 < (-n + 1 : ℤ) by omega)
      exact Function.injective_of_subsingleton _
    · exact (hc (by omega)).1
  exact ⟨((LinearEquiv.ofBijective (midMap (c _) (c _) (c _) (hcomm (sub_add_cancel _ _)) (hcomm rfl))
    (midMap_bij (hc (by omega)).2 (hc (by omega)) hinj)).trans e).trans
      (P.isoLeftDerivedObj (MonoidalCategory.tensorRight N) n).symm.toLinearEquiv⟩

/-- `mod.homological.balance.proof-by-two-filtrations`: `Tor_n(M, N) ≅ Tor_n(N, M)` over a
commutative ring, where `Tor_n(M, N)` is the `n`-th left derived functor of `- ⊗ N` at `M`. The
last part gives the same for the homology of `P ⊗ N` and `Q ⊗ M` with any projective resolutions. -/
theorem balance (M N : ModuleCat.{u} R) (n : ℕ) :
    Nonempty (((MonoidalCategory.tensorRight N).leftDerived n).obj M ≅
      ((MonoidalCategory.tensorRight M).leftDerived n).obj N) ∧
    ∀ (P : ProjectiveResolution M) (Q : ProjectiveResolution N),
      Nonempty ((tens (cx P) (cx Q)).tot.H (-n) ≃ₗ[R]
        (((MonoidalCategory.tensorRight N).leftDerived n).obj M : ModuleCat.{u} R)) ∧
      Nonempty ((tens (cx P) (cx Q)).tot.H (-n) ≃ₗ[R]
        (((MonoidalCategory.tensorRight M).leftDerived n).obj N : ModuleCat.{u} R)) := by
  have key (P : ProjectiveResolution M) (Q : ProjectiveResolution N) :
      Nonempty ((tens (cx P) (cx Q)).tot.H (-n) ≃ₗ[R]
        (((MonoidalCategory.tensorRight N).leftDerived n).obj M : ModuleCat.{u} R)) ∧
      Nonempty ((tens (cx P) (cx Q)).tot.H (-n) ≃ₗ[R]
        (((MonoidalCategory.tensorRight M).leftDerived n).obj N : ModuleCat.{u} R)) := by
    obtain ⟨⟨e⟩, ⟨f⟩⟩ := core (isRes P) (isRes Q) (-n)
    obtain ⟨g⟩ := tor_eq P N n
    obtain ⟨h⟩ := tor_eq Q M n
    exact ⟨⟨e.trans g⟩, ⟨f.trans h⟩⟩
  obtain ⟨⟨e⟩, ⟨f⟩⟩ := key (ProjectiveResolution.of M) (ProjectiveResolution.of N)
  exact ⟨⟨(e.symm.trans f).toModuleIso⟩, key⟩

end Bridge
end Arche.Lessons.Spectral.Balance
