import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Tactic

/-!
# The cone and its long exact sequence

The cone is Mathlib's `mappingCone φ`, with `C(φ)^n = X^{n+1} ⊕ Y^n` and `d (x, y) = (-dx, φ x + dy)`
as in the atom. The third map of the atom's triangle is the projection `(x, y) ↦ x`, which is the
negative of Mathlib's, so Mathlib's distinguished triangles are not used.
-/

namespace Arche.Lessons.Spectral.Triangles
open CategoryTheory Category Limits CochainComplex CochainComplex.HomComplex HomologicalComplex
open CategoryTheory.Pretriangulated

universe w v u
variable {A : Type u} [Category.{v} A] [Abelian A]

section Cone
variable {X Y : CochainComplex A ℤ} (φ : X ⟶ Y)

/-- The projection `C(φ) → X[1]`, `(x, y) ↦ x`. -/
noncomputable def pr : mappingCone φ ⟶ X⟦(1 : ℤ)⟧ :=
  ((mappingCone.fst φ).rightShift 1 0 (zero_add 1)).homOf

lemma pr_f (n : ℤ) : (pr φ).f n = (mappingCone.fst φ).val.v n (n + 1) rfl := by
  simp [pr, Cochain.rightShift_v _ 1 0 _ n n _ (n + 1) rfl]

lemma inr_pr : mappingCone.inr φ ≫ pr φ = 0 := by
  ext n
  rw [comp_f, pr_f, mappingCone.inr_f_fst_v]
  rfl

/-- The sequence `0 → Y → C(φ) → X[1] → 0`. -/
noncomputable abbrev coneSeq : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (mappingCone.inr φ) (pr φ) (inr_pr φ)

/-- It splits in each degree. -/
lemma coneSeq_exact : (coneSeq φ).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.Splitting.shortExact
    { r := (mappingCone.snd φ).v n n (add_zero n)
      s := (mappingCone.inl φ).v (n + 1) n (by lia)
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · exact mappingCone.inr_f_snd_v φ n
  · change _ ≫ (pr φ).f n = _
    rw [pr_f]
    exact mappingCone.inl_v_fst_v φ (n + 1) n rfl
  · have h := mappingCone.id_X φ n (n + 1) rfl
    rw [← pr_f, add_comm] at h
    exact h

/-- The isomorphism `H^n(X[1]) = H^{n+1}(X)`. -/
noncomputable def shiftH (X : CochainComplex A ℤ) (n : ℤ) :
    (X⟦(1 : ℤ)⟧).homology n ≅ X.homology (n + 1) :=
  ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 n (n + 1) (add_comm 1 n)).app X

/-- The connecting map of the cone sequence is `H^{n+1}(φ)`: the cycle `x` lifts to `(x, 0)`, whose
boundary is `(-dx, φ x) = (0, φ x)`. -/
lemma connecting (n : ℤ) :
    (coneSeq_exact φ).δ n (n + 1) rfl = (shiftH X n).hom ≫ homologyMap φ (n + 1) := by
  suffices h : (shiftH X n).inv ≫ (coneSeq_exact φ).δ n (n + 1) rfl = homologyMap φ (n + 1) from
    (Iso.inv_comp_eq _).1 h
  apply yoneda.map_injective
  ext ⟨T⟩ (γ : T ⟶ X.homology (n + 1))
  obtain ⟨T', π, _, x, hx, e⟩ :=
    X.eq_liftCycles_homologyπ_up_to_refinements γ (n + 1 + 1) (by simp)
  change γ ≫ _ = γ ≫ _
  rw [← cancel_epi π, reassoc_of% e, reassoc_of% e, homologyπ_naturality,
    liftCycles_comp_cyclesMap_assoc]
  have hx' : x ≫ (X⟦(1 : ℤ)⟧).d n (n + 1) = 0 := by simp [hx]
  have shift : X.liftCycles x _ (by simp) hx ≫ X.homologyπ (n + 1) ≫ (shiftH X n).inv =
      (X⟦(1 : ℤ)⟧).liftCycles x (n + 1) (by simp) hx' ≫ (X⟦(1 : ℤ)⟧).homologyπ n := by
    rw [liftCycles_shift_homologyπ X x (n + 1) (by simp) hx' (n + 1) (add_comm 1 n) (n + 1 + 1)
      (by simp)]
    simp [shiftH]
  rw [reassoc_of% shift]
  refine (coneSeq_exact φ).δ_eq n (n + 1) rfl x hx'
    (x ≫ (mappingCone.inl φ).v (n + 1) n (by lia)) ?_ (x ≫ φ.f (n + 1)) ?_ (n + 1 + 1) (by simp)
  · change _ ≫ (pr φ).f n = x
    rw [pr_f, assoc, mappingCone.inl_v_fst_v]
    exact comp_id _
  · change _ ≫ (mappingCone.inr φ).f (n + 1) = _ ≫ (mappingCone φ).d n (n + 1)
    rw [assoc, assoc, mappingCone.inl_v_d φ (n + 1) n (n + 1 + 1) (by lia) (by lia),
      Preadditive.comp_sub, reassoc_of% hx, zero_comp, sub_zero]

/-- `H^n(C(φ)) → H^{n+1}(X)`, induced by the projection. -/
noncomputable def toNext (n : ℤ) : (mappingCone φ).homology n ⟶ X.homology (n + 1) :=
  homologyMap (pr φ) n ≫ (shiftH X n).hom

lemma zero₁ (n : ℤ) : homologyMap φ n ≫ homologyMap (mappingCone.inr φ) n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [← cancel_epi (shiftH X m).hom, ← assoc, ← connecting, comp_zero]
  exact (coneSeq_exact φ).δ_comp m (m + 1) rfl

lemma zero₂ (n : ℤ) : homologyMap (mappingCone.inr φ) n ≫ toNext φ n = 0 := by
  rw [toNext, ← assoc, ← homologyMap_comp, inr_pr, homologyMap_zero, zero_comp]

lemma zero₃ (n : ℤ) : toNext φ n ≫ homologyMap φ (n + 1) = 0 := by
  rw [toNext, assoc, ← connecting]
  exact (coneSeq_exact φ).comp_δ n (n + 1) rfl

/-- Step 1: the long exact sequence of the cone. -/
lemma long (n : ℤ) :
    (ShortComplex.mk _ _ (zero₁ φ n)).Exact ∧ (ShortComplex.mk _ _ (zero₂ φ n)).Exact ∧
      (ShortComplex.mk _ _ (zero₃ φ n)).Exact := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    refine ShortComplex.exact_of_iso ?_ ((coneSeq_exact φ).homology_exact₁ m (m + 1) rfl)
    refine ShortComplex.isoMk (shiftH X m) (Iso.refl _) (Iso.refl _) ?_ ?_
    · exact (connecting φ m).symm.trans (comp_id _).symm
    · exact (id_comp _).trans (comp_id _).symm
  · refine ShortComplex.exact_of_iso ?_ ((coneSeq_exact φ).homology_exact₂ n)
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (shiftH X n) ?_ ?_
    · exact (id_comp _).trans (comp_id _).symm
    · exact id_comp _
  · refine ShortComplex.exact_of_iso ?_ ((coneSeq_exact φ).homology_exact₃ n (n + 1) rfl)
    refine ShortComplex.isoMk (Iso.refl _) (shiftH X n) (Iso.refl _) ?_ ?_
    · exact id_comp _
    · exact (connecting φ n).symm.trans (comp_id _).symm

/-- Step 2: `φ` is a quasi-isomorphism if and only if its cone has no cohomology. -/
lemma quasiIso_iff_cone : QuasiIso φ ↔ ∀ n, IsZero ((mappingCone φ).homology n) := by
  constructor
  · intro h n
    have h1 : homologyMap (mappingCone.inr φ) n = 0 := by
      rw [← cancel_epi (homologyMap φ n), zero₁, comp_zero]
    have h2 : toNext φ n = 0 := by
      rw [← cancel_mono (homologyMap φ (n + 1)), zero₃, zero_comp]
    exact (long φ n).2.1.isZero_of_both_zeros h1 h2
  · intro h
    refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
    have : Epi (homologyMap φ n) := (long φ n).1.epi_f ((h n).eq_of_tgt _ _)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    have : Mono (homologyMap φ (m + 1)) := (long φ m).2.2.mono_g ((h m).eq_of_src _ _)
    exact isIso_of_mono_of_epi _

/-- The last map of a short exact sequence is a quasi-isomorphism if the kernel has no
cohomology. -/
lemma quasiIso_of_kernel {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    (h : ∀ n, IsZero (S.X₁.homology n)) : QuasiIso S.g := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
  have : Mono (homologyMap S.g n) := (hS.homology_exact₂ n).mono_g ((h n).eq_of_src _ _)
  have : Epi (homologyMap S.g n) :=
    (hS.homology_exact₃ n (n + 1) rfl).epi_f ((h (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Cone

section Sequence
variable {S : ShortComplex (CochainComplex A ℤ)}

variable (S) in
/-- `q = (0, g) : C(f) → Z`. -/
noncomputable def q : mappingCone S.f ⟶ S.X₃ := mappingCone.desc S.f 0 S.g (by simp)

variable (S) in
/-- The cone of the identity of `X` goes into `C(f)` by `(x, x') ↦ (x, f x')`. -/
noncomputable def j : mappingCone (𝟙 S.X₁) ⟶ mappingCone S.f :=
  mappingCone.desc _ (mappingCone.inl S.f) (S.f ≫ mappingCone.inr S.f) (by
    rw [mappingCone.δ_inl, id_comp])

lemma j_q : j S ≫ q S = 0 := by
  ext n
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · simp [j, q]
  · simp [j, q, ← comp_f]

/-- The kernel of `q` is the cone of the identity of `X`. -/
lemma kernelSeq (hS : S.ShortExact) : (ShortComplex.mk (j S) (q S) j_q).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  have hn : (S.map (eval A (ComplexShape.up ℤ) n)).ShortExact := hS.map_of_exact _
  have hf : Mono (S.f.f n) := hn.mono_f
  have hg : Epi (S.g.f n) := hn.epi_g
  have m : Mono ((j S).f n) := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} w hw => ?_
    obtain ⟨a, b, rfl⟩ := mappingCone.decomp_to _ w (n + 1) rfl
    have h1 := hw =≫ (mappingCone.fst S.f).val.v n (n + 1) rfl
    have h2 := hw =≫ (mappingCone.snd S.f).v n n (add_zero n)
    simp [j] at h1 h2
    have h3 : b = 0 := by rw [← cancel_mono (S.f.f n), h2, zero_comp]
    simp [h1, h3]
  have e : Epi ((q S).f n) := by
    have : (mappingCone.inr S.f).f n ≫ (q S).f n = S.g.f n := by simp [q]
    exact epi_of_epi_fac this
  refine { exact := ?_, mono_f := m, epi_g := e }
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T w hw
  obtain ⟨a, b, hab⟩ := mappingCone.decomp_to S.f w (n + 1) rfl
  subst hab
  have hb : b ≫ S.g.f n = 0 := by simpa [q] using hw
  obtain ⟨T', π, hπ, c, hc⟩ := hn.exact.exact_up_to_refinements b hb
  refine ⟨T', π, hπ, (π ≫ a) ≫ (mappingCone.inl (𝟙 S.X₁)).v (n + 1) n (by lia) +
    c ≫ (mappingCone.inr (𝟙 S.X₁)).f n, ?_⟩
  change π ≫ b = c ≫ S.f.f n at hc
  simp [j, reassoc_of% hc]

/-- Step 3: `q` is a quasi-isomorphism. -/
lemma quasiIso_q (hS : S.ShortExact) : QuasiIso (q S) :=
  quasiIso_of_kernel (kernelSeq hS) ((quasiIso_iff_cone (𝟙 S.X₁)).1 inferInstance)

end Sequence

/-- The sequence `X → Y → C(φ) → X[1]` of the atom. -/
noncomputable abbrev coneTriangle {X Y : CochainComplex A ℤ} (φ : X ⟶ Y) :
    Triangle (CochainComplex A ℤ) := Triangle.mk φ (mappingCone.inr φ) (pr φ)

/-- A distinguished triangle of `D(A)` in the sense of the atom: it is isomorphic to the image of
some `X → Y → C(φ) → X[1]`. -/
def Distinguished [HasDerivedCategory.{w} A] (T : Triangle (DerivedCategory A)) : Prop :=
  ∃ (X Y : CochainComplex A ℤ) (φ : X ⟶ Y),
    Nonempty (T ≅ DerivedCategory.Q.mapTriangle.obj (coneTriangle φ))

/-- `cat.derived.triangles.proof`, all four parts. -/
theorem triangles {X Y : CochainComplex A ℤ} (φ : X ⟶ Y) :
    -- (a)
    (∀ n, (ShortComplex.mk _ _ (zero₁ φ n)).Exact ∧ (ShortComplex.mk _ _ (zero₂ φ n)).Exact ∧
      (ShortComplex.mk _ _ (zero₃ φ n)).Exact) ∧
    -- (b)
    (QuasiIso φ ↔ ∀ n, IsZero ((mappingCone φ).homology n)) ∧
    -- (c)
    (∀ (Z : CochainComplex A ℤ) (g : Y ⟶ Z) (w : φ ≫ g = 0),
      (∀ n, ((ShortComplex.mk φ g w).map (eval A (ComplexShape.up ℤ) n)).ShortExact) →
      QuasiIso (mappingCone.desc φ 0 g (by simp [w])) ∧
      ∀ [HasDerivedCategory.{w} A], ∃ h : DerivedCategory.Q.obj Z ⟶ (DerivedCategory.Q.obj X)⟦(1 : ℤ)⟧,
        Distinguished (Triangle.mk (DerivedCategory.Q.map φ) (DerivedCategory.Q.map g) h)) ∧
    -- (d)
    (Nonempty (Homotopy (φ ≫ mappingCone.inr φ) 0) ∧
      Nonempty (Homotopy (mappingCone.inr φ ≫ pr φ) 0) ∧
      Nonempty (Homotopy (pr φ ≫ φ⟦(1 : ℤ)⟧') 0)) := by
  refine ⟨long φ, quasiIso_iff_cone φ, fun Z g w hS => ?_, ?_, ?_, ?_⟩
  · let S := ShortComplex.mk φ g w
    have h : QuasiIso (q S) := quasiIso_q (HomologicalComplex.shortExact_of_degreewise_shortExact _ hS)
    refine ⟨h, fun {_} => ?_⟩
    have : IsIso (DerivedCategory.Q.map (q S)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h
    let T := DerivedCategory.Q.mapTriangle.obj (coneTriangle φ)
    refine ⟨inv (DerivedCategory.Q.map (q S)) ≫ T.mor₃, X, Y, φ, ⟨Iso.symm ?_⟩⟩
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso (DerivedCategory.Q.map (q S)))
      ?_ ?_ ?_
    · exact (comp_id _).trans (id_comp _).symm
    · change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ = 𝟙 _ ≫ DerivedCategory.Q.map g
      rw [id_comp, ← Functor.map_comp]
      congr 1
      exact mappingCone.inr_desc _ _ _ _
    · change T.mor₃ ≫ (𝟙 _)⟦(1 : ℤ)⟧' = DerivedCategory.Q.map (q S) ≫ inv _ ≫ T.mor₃
      rw [CategoryTheory.Functor.map_id, comp_id, IsIso.hom_inv_id_assoc]
  · exact ⟨(Cochain.equivHomotopy _ _).symm ⟨mappingCone.inl φ, by
      rw [mappingCone.δ_inl, Cochain.ofHom_zero, add_zero]⟩⟩
  · rw [inr_pr]; exact ⟨Homotopy.refl _⟩
  · refine ⟨(Cochain.equivHomotopy _ _).symm
      ⟨(mappingCone.snd φ).rightShift 1 (-1) (by lia), ?_⟩⟩
    rw [Cochain.ofHom_zero, add_zero]
    rw [Cochain.δ_rightShift _ 1 (-1) 0 (by lia) 1 (by lia), mappingCone.δ_snd]
    ext n
    simp [pr_f, Cochain.rightShift_v _ 1 0 _ n n _ (n + 1) rfl]

end Arche.Lessons.Spectral.Triangles
