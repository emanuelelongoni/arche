import Arche.Drills.Items.ThreePoints
import Arche.Lessons.First.G1Affine.LinesConverse
import Arche.Lessons.First.G1Infinity.CrossRatio
import Arche.Lessons.First.G1Infinity.LinesTwo
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.geo.infinity.frames.boat-in-the-painting.yaml`.

`ℙ K W` is the projective space of a vector space `W`, and `IsPt P w` says that `P` is the point of the
vector `w`. A projective map is `pmap T` with a linear bijection `T`. Lines are the sets `flat U` with
`dim U = 2`, and `KeepsLines f` says that the image of every line is a line, as in `G1Infinity.Lines`.
The real plane with its points at infinity is `ℙ ℝ (ℝ × ℝ × ℝ)`, with the height in front.
-/

namespace Arche.Drills.Items.BoatInThePainting

open Module LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt pmap pmap_injective)
open Arche.Lessons.First.G1Infinity.Lines (flat IsLine KeepsLines mk_mem_flat indep_iff finrank_pair
  exists_pair eq_span)

/-! ### Frames and projective maps -/

section Frames
variable {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- `g` is a projective map: it comes from a linear bijection. -/
def IsProj (g : ℙ K W → ℙ K W') : Prop := ∃ T : W ≃ₗ[K] W', g = pmap T

/-- The three points lie on one line. -/
def OnOneLine (A B C : ℙ K W) : Prop := ∃ l, IsLine K l ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l

/-- No three of the four points lie on one line. -/
def General (A B C D : ℙ K W) : Prop :=
  ¬ OnOneLine A B C ∧ ¬ OnOneLine A B D ∧ ¬ OnOneLine A C D ∧ ¬ OnOneLine B C D

/-- The points `P i` have independent vectors whose sum is a vector of `Q`. -/
def Frame {ι : Type*} [Fintype ι] (P : ι → ℙ K W) (Q : ℙ K W) : Prop :=
  ∃ v : ι → W, LinearIndependent K v ∧ (∀ i, IsPt (P i) (v i)) ∧ IsPt Q (∑ i, v i)

theorem pmap_eq_of_smul (S T : W ≃ₗ[K] W') (c : K) (h : ∀ w, S w = c • T w) : pmap S = pmap T := by
  funext p
  obtain ⟨w, hw⟩ := IsPt.exists p
  have h1 := hw.pmap S
  rw [h] at h1
  exact h1.of_smul.eq (hw.pmap T)

theorem isProj_id : IsProj (id : ℙ K W → ℙ K W) := by
  refine ⟨LinearEquiv.refl K W, funext fun p => ?_⟩
  obtain ⟨w, hw⟩ := IsPt.exists p
  exact hw.eq (hw.pmap (LinearEquiv.refl K W))

theorem Frame.map {ι : Type*} [Fintype ι] {P : ι → ℙ K W} {Q : ℙ K W} (h : Frame P Q)
    {g : ℙ K W → ℙ K W'} (hg : IsProj g) : Frame (fun i => g (P i)) (g Q) := by
  obtain ⟨T, rfl⟩ := hg
  obtain ⟨v, hv, hP, hQ⟩ := h
  refine ⟨fun i => T (v i), hv.map' T.toLinearMap T.ker, fun i => (hP i).pmap T, ?_⟩
  simpa using hQ.pmap T

/-- The theorem on frames, in every dimension: exactly one projective map sends one frame to another. -/
theorem Frame.existsUnique {ι : Type*} [Fintype ι] [Nonempty ι] (hW : finrank K W = Fintype.card ι)
    (hW' : finrank K W' = Fintype.card ι) {P : ι → ℙ K W} {Q : ℙ K W} {P' : ι → ℙ K W'} {Q' : ℙ K W'}
    (h : Frame P Q) (h' : Frame P' Q') : ∃! g : ℙ K W → ℙ K W', IsProj g ∧ (∀ i, g (P i) = P' i) ∧
      g Q = Q' := by
  obtain ⟨v, hv, hP, hQ⟩ := h
  obtain ⟨v', hv', hP', hQ'⟩ := h'
  let b := basisOfLinearIndependentOfCardEqFinrank hv hW.symm
  let b' := basisOfLinearIndependentOfCardEqFinrank hv' hW'.symm
  have hb : ∀ i, b i = v i := fun i => by simp [b]
  let T : W ≃ₗ[K] W' := b.equiv b' (Equiv.refl ι)
  have hT : ∀ i, T (v i) = v' i := fun i => by
    rw [← hb, Basis.equiv_apply]; simp [b']
  refine ⟨pmap T, ⟨⟨T, rfl⟩, fun i => ?_, ?_⟩, ?_⟩
  · have := (hP i).pmap T
    rw [hT] at this
    exact this.eq (hP' i)
  · have := hQ.pmap T
    rw [map_sum, Finset.sum_congr rfl fun i _ => hT i] at this
    exact this.eq hQ'
  · rintro _ ⟨⟨S, rfl⟩, h1, h2⟩
    have h3 : ∀ i, ∃ c : K, S (v i) = c • v' i := fun i => by
      have := (hP i).pmap S
      rw [h1] at this
      obtain ⟨c, -, hc⟩ := (hP' i).exists_smul this
      exact ⟨c, hc⟩
    choose c hc using h3
    obtain ⟨m, hm⟩ : ∃ m : K, S (∑ i, v i) = m • ∑ i, v' i := by
      have := hQ.pmap S
      rw [h2] at this
      obtain ⟨m, -, hm⟩ := hQ'.exists_smul this
      exact ⟨m, hm⟩
    have h4 : ∀ i, c i = m := by
      have e : ∑ i, (c i - m) • v' i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [← hm, map_sum, Finset.sum_congr rfl fun i _ => hc i, sub_self]
      exact fun i => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv' _ e i)
    refine pmap_eq_of_smul S T m fun w => ?_
    have : S.toLinearMap = m • T.toLinearMap := b.ext fun i => by
      simp [hb, hT, hc, h4]
    exact LinearMap.congr_fun this w

/-- Two projective maps that agree on a frame are equal. -/
theorem Frame.ext {ι : Type*} [Fintype ι] [Nonempty ι] (hW : finrank K W = Fintype.card ι)
    {P : ι → ℙ K W} {Q : ℙ K W} (h : Frame P Q) {f g : ℙ K W → ℙ K W'} (hf : IsProj f)
    (hg : IsProj g) (h1 : ∀ i, f (P i) = g (P i)) (h2 : f Q = g Q) : f = g := by
  have hW' : finrank K W' = Fintype.card ι := by
    obtain ⟨T, -⟩ := hf
    rw [← hW, T.finrank_eq]
  exact (Frame.existsUnique hW hW' h (h.map hg)).unique ⟨hf, h1, h2⟩ ⟨hg, fun _ => rfl, rfl⟩

/-- Every space has a frame. -/
theorem exists_frame (n : ℕ) (hW : finrank K W = n + 1) :
    ∃ (P : Fin (n + 1) → ℙ K W) (Q : ℙ K W), Frame P Q := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq K W hW
  have h0 : ∑ i, b i ≠ 0 := fun h => one_ne_zero (α := K)
    (Fintype.linearIndependent_iff.1 b.linearIndependent (fun _ => 1) (by simpa using h) 0)
  exact ⟨fun i => .mk K (b i) (b.ne_zero i), .mk K _ h0, b, b.linearIndependent,
    fun i => ⟨b.ne_zero i, rfl⟩, h0, rfl⟩

/-! On a line a frame consists of three different points. -/

theorem frame_two (hW : finrank K W = 2) (A B C : ℙ K W) :
    Frame ![A, B] C ↔ A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  constructor
  · rintro ⟨v, hv, hP, hQ⟩
    have hA : IsPt A (v 0) := hP 0
    have hB : IsPt B (v 1) := hP 1
    rw [Fin.sum_univ_two] at hQ
    have hi : ∀ s t : K, s • v 0 + t • v 1 = 0 → s = 0 ∧ t = 0 := fun s t e => by
      have := Fintype.linearIndependent_iff.1 hv ![s, t] (by simpa [Fin.sum_univ_two] using e)
      exact ⟨this 0, this 1⟩
    refine ⟨hA.ne hB hi, hA.ne hQ fun s t e => ?_, hB.ne hQ fun s t e => ?_⟩
    · obtain ⟨h1, h2⟩ := hi (s + t) t (by rw [← e]; module)
      exact ⟨by simpa [h2] using h1, h2⟩
    · obtain ⟨h1, h2⟩ := hi t (s + t) (by rw [← e]; module)
      exact ⟨by simpa [h1] using h2, h1⟩
  · rintro ⟨h1, h2, h3⟩
    have ht : finrank K (⊤ : Submodule K W) = 2 := by rw [finrank_top, hW]
    obtain ⟨a, b, ha, hb, hc⟩ := Arche.Lessons.First.G1Infinity.CrossRatio.exists_frame ht
      le_top le_top le_top h1 h2 h3
    refine ⟨![a, b], LinearIndependent.pair_iff.2 fun s t e => ha.indep hb h1 e, fun i => ?_, by
      simpa [Fin.sum_univ_two] using hc⟩
    fin_cases i
    exacts [ha, hb]

/-! In a plane a frame consists of four points of which no three lie on one line. -/

/-- Three points of a plane lie on one line exactly if their vectors are dependent. -/
theorem onOneLine_iff (hW : finrank K W = 3) {A B C : ℙ K W} {a b c : W} (ha : IsPt A a)
    (hb : IsPt B b) (hc : IsPt C c) : OnOneLine A B C ↔ ¬ LinearIndependent K ![a, b, c] := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have mem : ∀ {P : ℙ K W} {w : W} (_ : IsPt P w) (U : Submodule K W), P ∈ flat U ↔ w ∈ U :=
    fun h U => h.le_iff U
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, h1, h2, h3⟩ hi
    rw [mem ha] at h1
    rw [mem hb] at h2
    rw [mem hc] at h3
    have h4 := finrank_span_eq_card hi
    have h5 : Submodule.span K (Set.range ![a, b, c]) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [h1, h2, h3]
    have h6 := Submodule.finrank_mono h5
    rw [h4, hU] at h6
    simp at h6
  · intro hi
    have h1 : Submodule.span K (Set.range ![a, b, c]) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hi (linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp [hW]))
    obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ h1
    have h2 : finrank K (LinearMap.ker φ) = 2 := by
      have h3 := φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective h0), finrank_top, finrank_self, hW] at h3
      omega
    have h3 : ∀ i, ![a, b, c] i ∈ LinearMap.ker φ := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨_, ⟨_, h2, rfl⟩, (mem ha _).2 (h3 0), (mem hb _).2 (h3 1), (mem hc _).2 (h3 2)⟩

theorem indep_three {a b c : W} : LinearIndependent K ![a, b, c] ↔
    ∀ r s t : K, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h r s t e
    have := h ![r, s, t] (by simpa [Fin.sum_univ_three] using e)
    exact ⟨this 0, this 1, this 2⟩
  · intro h g e
    rw [Fin.sum_univ_three] at e
    obtain ⟨h0, h1, h2⟩ := h _ _ _ e
    intro i
    fin_cases i
    exacts [h0, h1, h2]

theorem frame_three (hW : finrank K W = 3) (A B C D : ℙ K W) :
    Frame ![A, B, C] D ↔ General A B C D := by
  constructor
  · rintro ⟨v, hv, hP, hQ⟩
    have hA : IsPt A (v 0) := hP 0
    have hB : IsPt B (v 1) := hP 1
    have hC : IsPt C (v 2) := hP 2
    rw [Fin.sum_univ_three] at hQ
    have hi : ∀ r s t : K, r • v 0 + s • v 1 + t • v 2 = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
      refine indep_three.1 ?_
      convert hv using 1
      ext i
      fin_cases i <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [onOneLine_iff hW hA hB hC, not_not, indep_three]
      exact hi
    · rw [onOneLine_iff hW hA hB hQ, not_not, indep_three]
      intro r s t e
      obtain ⟨h1, h2, h3⟩ := hi (r + t) (s + t) t (by rw [← e]; module)
      subst h3
      simpa using And.intro h1 h2
    · rw [onOneLine_iff hW hA hC hQ, not_not, indep_three]
      intro r s t e
      obtain ⟨h1, h2, h3⟩ := hi (r + t) t (s + t) (by rw [← e]; module)
      subst h2
      simpa using And.intro h1 h3
    · rw [onOneLine_iff hW hB hC hQ, not_not, indep_three]
      intro r s t e
      obtain ⟨h1, h2, h3⟩ := hi t (r + t) (s + t) (by rw [← e]; module)
      subst h1
      simpa using And.intro h2 h3
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a, ha⟩ := IsPt.exists A
    obtain ⟨b, hb⟩ := IsPt.exists B
    obtain ⟨c, hc⟩ := IsPt.exists C
    obtain ⟨d, hd⟩ := IsPt.exists D
    rw [onOneLine_iff hW ha hb hc, not_not] at h1
    rw [onOneLine_iff hW ha hb hd, not_not, indep_three] at h2
    rw [onOneLine_iff hW ha hc hd, not_not, indep_three] at h3
    rw [onOneLine_iff hW hb hc hd, not_not, indep_three] at h4
    let e := basisOfLinearIndependentOfCardEqFinrank h1 (by simp [hW])
    have hs := e.sum_repr d
    simp only [Fin.sum_univ_three, e, coe_basisOfLinearIndependentOfCardEqFinrank] at hs
    change _ • a + _ • b + _ • c = d at hs
    generalize e.repr d 0 = r at hs
    generalize e.repr d 1 = s at hs
    generalize e.repr d 2 = t at hs
    have r0 : r ≠ 0 := by
      rintro rfl
      have := (h4 s t (-1) (by rw [← hs]; module)).2.2
      simp at this
    have s0 : s ≠ 0 := by
      rintro rfl
      have := (h3 r t (-1) (by rw [← hs]; module)).2.2
      simp at this
    have t0 : t ≠ 0 := by
      rintro rfl
      have := (h2 r s (-1) (by rw [← hs]; module)).2.2
      simp at this
    refine ⟨![r • a, s • b, t • c], indep_three.2 fun x y z e => ?_, fun i => ?_, ?_⟩
    · obtain ⟨h5, h6, h7⟩ := indep_three.1 h1 (x * r) (y * s) (z * t) (by rw [← e]; module)
      exact ⟨by simpa [r0] using h5, by simpa [s0] using h6, by simpa [t0] using h7⟩
    · fin_cases i
      exacts [ha.smul r0, hb.smul s0, hc.smul t0]
    · rw [Fin.sum_univ_three]
      change IsPt D (r • a + s • b + t • c)
      rwa [hs]

theorem onOneLine_swap {A B C : ℙ K W} : OnOneLine A B C ↔ OnOneLine A C B :=
  ⟨fun ⟨l, h, a, b, c⟩ => ⟨l, h, a, c, b⟩, fun ⟨l, h, a, b, c⟩ => ⟨l, h, a, c, b⟩⟩

theorem General.swap {A B C D : ℙ K W} (h : General A B C D) : General A B D C :=
  ⟨h.2.1, h.1, fun e => h.2.2.1 (onOneLine_swap.1 e), fun e => h.2.2.2 (onOneLine_swap.1 e)⟩

/-- Three different points of a projective line may go to any three different points, by exactly one
projective map. -/
theorem three_points (hW : finrank K W = 2) (hW' : finrank K W' = 2) {A B C : ℙ K W}
    {A' B' C' : ℙ K W'} (h : A ≠ B ∧ A ≠ C ∧ B ≠ C) (h' : A' ≠ B' ∧ A' ≠ C' ∧ B' ≠ C') :
    ∃! g : ℙ K W → ℙ K W', IsProj g ∧ g A = A' ∧ g B = B' ∧ g C = C' := by
  have := Frame.existsUnique (by simpa using hW) (by simpa using hW') ((frame_two hW A B C).2 h)
    ((frame_two hW' A' B' C').2 h')
  simpa [Fin.forall_fin_two, and_assoc] using this

/-- Four points of a plane of which no three lie on one line may go to any four such points, by exactly
one projective map. -/
theorem four_points (hW : finrank K W = 3) (hW' : finrank K W' = 3) {A B C D : ℙ K W}
    {A' B' C' D' : ℙ K W'} (h : General A B C D) (h' : General A' B' C' D') :
    ∃! g : ℙ K W → ℙ K W', IsProj g ∧ g A = A' ∧ g B = B' ∧ g C = C' ∧ g D = D' := by
  have := Frame.existsUnique (by simpa using hW) (by simpa using hW') ((frame_three hW A B C D).2 h)
    ((frame_three hW' A' B' C' D').2 h')
  simpa [Fin.forall_fin_succ, and_assoc] using this

theorem General.map (hW : finrank K W = 3) {A B C D : ℙ K W} (h : General A B C D)
    {g : ℙ K W → ℙ K W'} (hg : IsProj g) : General (g A) (g B) (g C) (g D) := by
  have hW' : finrank K W' = 3 := by
    obtain ⟨T, -⟩ := hg
    rw [← hW, T.finrank_eq]
  rw [← frame_three hW']
  convert ((frame_three hW A B C D).2 h).map hg using 1
  ext i
  fin_cases i <;> rfl

theorem General.ext (hW : finrank K W = 3) {A B C D : ℙ K W} (h : General A B C D)
    {f g : ℙ K W → ℙ K W'} (hf : IsProj f) (hg : IsProj g) (hA : f A = g A) (hB : f B = g B)
    (hC : f C = g C) (hD : f D = g D) : f = g := by
  refine Frame.ext (by simpa using hW) ((frame_three hW A B C D).2 h) hf hg (fun i => ?_) hD
  fin_cases i
  exacts [hA, hB, hC]

/-- Any projective map of a plane can be changed outside a line `ℙ(U)`: a point `x` outside the line
goes to any place outside the image of the line. -/
theorem exists_change (hW : finrank K W = 3) (T : W ≃ₗ[K] W') {U : Submodule K W}
    (hU : finrank K U = 2) {x : W} (hx : x ∉ U) {x' : W'} (hx' : T.symm x' ∉ U) :
    ∃ S : W ≃ₗ[K] W', (∀ u ∈ U, S u = T u) ∧ S x = x' := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have : FiniteDimensional K W' := T.finiteDimensional
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hx
  have hker : U = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le h2 ?_
    have h3 := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h => h1 (by rw [h]; rfl)), finrank_top,
      finrank_self, hW] at h3
    omega
  let S₀ : W →ₗ[K] W' := T.toLinearMap + ((φ x)⁻¹ • φ).smulRight (x' - T x)
  have hS : ∀ w, S₀ w = T w + ((φ x)⁻¹ * φ w) • (x' - T x) := fun w => by simp [S₀]
  have inj : Function.Injective S₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [hS] at hw
    have h3 := congrArg (fun z => φ (T.symm z)) hw
    simp only [map_add, map_smul, map_sub, T.symm_apply_apply, smul_eq_mul, map_zero] at h3
    have h4 : φ (T.symm x') ≠ 0 := fun h => hx' (hker ▸ h)
    have h5 : φ w * ((φ x)⁻¹ * φ (T.symm x')) = 0 := by
      field_simp at h3 ⊢
      linear_combination h3
    have h6 : φ w = 0 := by simpa [h1, h4] using h5
    simpa [h6] using hw
  refine ⟨LinearMap.linearEquivOfInjective S₀ inj T.finrank_eq, fun u hu => ?_, ?_⟩
  · have : φ u = 0 := by rw [hker] at hu; exact hu
    rw [LinearMap.linearEquivOfInjective_apply, hS, this]
    simp
  · rw [LinearMap.linearEquivOfInjective_apply, hS, inv_mul_cancel₀ h1]
    simp

/-- If a line and one more point are given, a projective map is not known by its values there: some other
projective map has the same values. (The field must have a number different from `0` and `1`.) -/
theorem exists_other (hW : finrank K W = 3) {k : K} (h0 : k ≠ 0) (h1 : k ≠ 1) {l : Set (ℙ K W)}
    (hl : IsLine K l) (C : ℙ K W) {f : ℙ K W → ℙ K W'} (hf : IsProj f) :
    ∃ g, IsProj g ∧ g ≠ f ∧ g C = f C ∧ ∀ P ∈ l, g P = f P := by
  obtain ⟨U, hU, rfl⟩ := hl
  obtain ⟨T, rfl⟩ := hf
  -- a vector outside `U`, in the point `C` if this is possible
  obtain ⟨x, hx, hC⟩ : ∃ x, x ∉ U ∧ (C ∈ flat U ∨ IsPt C x) := by
    by_cases h : C ∈ flat U
    · have : U ≠ ⊤ := by
        rintro rfl
        rw [finrank_top, hW] at hU
        omega
      obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 this)
      exact ⟨x, hx, .inl h⟩
    · obtain ⟨x, hx⟩ := IsPt.exists C
      exact ⟨x, fun e => h ((hx.le_iff U).2 e), .inr hx⟩
  obtain ⟨S, hS, hSx⟩ := exists_change hW T hU hx (x' := k • T x) (by
    rwa [map_smul, T.symm_apply_apply, U.smul_mem_iff h0])
  have hl : ∀ P ∈ flat U, pmap S P = pmap T P := by
    intro P hP
    obtain ⟨w, hw⟩ := IsPt.exists P
    have := hw.pmap S
    rw [hS w ((hw.le_iff U).1 hP)] at this
    exact this.eq (hw.pmap T)
  refine ⟨pmap S, ⟨S, rfl⟩, fun e => ?_, hC.elim (hl C) fun h => ?_, hl⟩
  · obtain ⟨u, w, hi, hu, -⟩ := exists_pair hU
    have hu0 : u ≠ 0 := hi.ne_zero 0
    have h2 : u + x ≠ 0 := fun h => hx (by
      rw [← neg_eq_of_add_eq_zero_right h]; exact U.neg_mem hu)
    have h3 : IsPt (Projectivization.mk K _ h2) (u + x) := ⟨h2, rfl⟩
    have h4 := h3.pmap S
    rw [e, map_add, hS u hu, hSx] at h4
    obtain ⟨c, -, hc⟩ := (h3.pmap T).exists_smul h4
    have h5 : (1 - c) • u + (k - c) • x = 0 := T.injective (by
      simp only [map_add, map_smul, map_zero] at hc ⊢
      linear_combination (norm := module) hc)
    have h6 : k - c = 0 := by
      by_contra h7
      refine hx ((U.smul_mem_iff h7).1 ?_)
      rw [← neg_eq_of_add_eq_zero_right h5]
      exact U.neg_mem (U.smul_mem _ hu)
    rw [h6, zero_smul, add_zero] at h5
    have h7 := (smul_eq_zero.1 h5).resolve_right hu0
    exact h1 (by linear_combination h6 - h7)
  · have := h.pmap S
    rw [hSx] at this
    exact this.of_smul.eq (h.pmap T)

/-- Through any two points of a plane there is a line. -/
theorem exists_line (hW : finrank K W = 3) (A B : ℙ K W) : ∃ l, IsLine K l ∧ A ∈ l ∧ B ∈ l := by
  obtain ⟨a, ha⟩ := IsPt.exists A
  obtain ⟨b, hb⟩ := IsPt.exists B
  obtain ⟨l, hl, h1, -, h2⟩ := (onOneLine_iff hW ha ha hb).2 fun h => by
    have := (indep_three.1 h 1 (-1) 0 (by module)).1
    simp at this
  exact ⟨l, hl, h1, h2⟩

end Frames

/-! ### The real plane -/

/-- The vectors of the real plane with its points at infinity: the height, and two coordinates. -/
abbrev Vec : Type := ℝ × ℝ × ℝ

theorem finrank_vec : finrank ℝ Vec = 3 := by simp

/-- The point `(x, y)` of the real plane, given by the vector `(1, x, y)`. -/
noncomputable def aff (p : ℝ × ℝ) : ℙ ℝ Vec :=
  Projectivization.mk ℝ (1, p) fun h => one_ne_zero (congrArg Prod.fst h)

/-- The point at infinity with the direction `d`, given by the vector `(0, d)`. -/
noncomputable def dir (d : ℝ × ℝ) (hd : d ≠ 0) : ℙ ℝ Vec :=
  Projectivization.mk ℝ (0, d) fun h => hd (congrArg Prod.snd h)

theorem isPt_aff (p : ℝ × ℝ) : IsPt (aff p) ((1, p) : Vec) := ⟨_, rfl⟩

theorem isPt_dir (d : ℝ × ℝ) (hd : d ≠ 0) : IsPt (dir d hd) ((0, d) : Vec) := ⟨_, rfl⟩

theorem aff_injective : Function.Injective aff := by
  intro p q h
  obtain ⟨c, -, hc⟩ := (h ▸ isPt_aff p : IsPt (aff q) _).exists_smul (isPt_aff q)
  have h1 : c = 1 := by simpa using (congrArg Prod.fst hc).symm
  rw [h1, one_smul] at hc
  exact (congrArg Prod.snd hc).symm

/-- A turn of a vector by a right angle. -/
def turn (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

/-- The four numbers `c 0, c 1, c 2, c 3` are the corners of a square, in the order around it: it has a
corner `p` and the sides `u` and `turn u` at this corner. Every square has this form. -/
def IsSquare (c : Fin 4 → ℝ × ℝ) : Prop :=
  ∃ p u : ℝ × ℝ, u ≠ 0 ∧ c = ![p, p + u, p + u + turn u, p + turn u]

/-- No three corners of a square lie on one line. -/
theorem IsSquare.general {c : Fin 4 → ℝ × ℝ} (h : IsSquare c) :
    General (aff (c 0)) (aff (c 1)) (aff (c 2)) (aff (c 3)) := by
  obtain ⟨p, u, hu, rfl⟩ := h
  refine General.swap ((frame_three finrank_vec _ _ _ _).1
    ⟨![(-1 : ℝ) • (1, p), (1, p + u), (1, p + turn u)], indep_three.2 fun r s t e => ?_, fun i => ?_, ?_⟩)
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨u1, u2⟩ := u
    simp only [turn, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hn : u1 * u1 + u2 * u2 ≠ 0 := fun h => hu (by
      obtain ⟨h1, h2⟩ := (mul_self_add_mul_self_eq_zero).1 h
      rw [h1, h2]; rfl)
    have hs : s = 0 := by
      refine (mul_eq_zero.1 (?_ : s * (u1 * u1 + u2 * u2) = 0)).resolve_right hn
      linear_combination u1 * e2 + u2 * e3 - (p1 * u1 + p2 * u2) * e1
    have ht : t = 0 := by
      refine (mul_eq_zero.1 (?_ : t * (u1 * u1 + u2 * u2) = 0)).resolve_right hn
      linear_combination u1 * e3 - u2 * e2 - (p2 * u1 - p1 * u2) * e1
    exact ⟨by linear_combination -e1 + hs + ht, hs, ht⟩
  · fin_cases i
    exacts [(isPt_aff p).smul (by norm_num), isPt_aff _, isPt_aff _]
  · rw [Fin.sum_univ_three]
    change IsPt (aff (p + u + turn u)) _
    convert isPt_aff (p + u + turn u) using 1
    ext <;> simp <;> ring

/-! ### The fourth point -/

/-- `find-the-factors`: `c = α a + β b + δ d` holds exactly if `3α = -1`, `3β = 2` and `3δ = 2`. It says
that `3β = 2`, `3δ = 2` and `α + β + δ = 1`.
Then the last sentence: let a projective map, given by a linear bijection `T`, send the corners
`A, B, C, D` of a square, in the order around it, to the points of `a, b, c, d`. Then `T` sends the
vectors of `A`, `B`, `D` with the height `1` to `k a`, `2k b` and `2k d`, with a common factor `k ≠ 0`.
And for every square there is exactly one such projective map. -/
theorem find_the_factors :
    let a : Vec := (1, 0, 0)
    let b : Vec := (1, 3, 0)
    let d : Vec := (1, 0, 3)
    let c : Vec := (1, 2, 2)
    (∀ α β δ : ℝ, c = α • a + β • b + δ • d ↔ 3 * α = -1 ∧ 3 * β = 2 ∧ 3 * δ = 2) ∧
    (∀ α β δ : ℝ, c = α • a + β • b + δ • d ↔ 3 * β = 2 ∧ 3 * δ = 2 ∧ α + β + δ = 1) ∧
    ∀ q : Fin 4 → ℝ × ℝ, IsSquare q →
      (∀ T : Vec ≃ₗ[ℝ] Vec, pmap T (aff (q 0)) = aff (0, 0) → pmap T (aff (q 1)) = aff (3, 0) →
        pmap T (aff (q 2)) = aff (2, 2) → pmap T (aff (q 3)) = aff (0, 3) →
        ∃ k : ℝ, k ≠ 0 ∧ T (1, q 0) = k • (1 : ℝ) • a ∧ T (1, q 1) = k • (2 : ℝ) • b ∧
          T (1, q 3) = k • (2 : ℝ) • d) ∧
      ∃! g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧ g (aff (q 0)) = aff (0, 0) ∧ g (aff (q 1)) = aff (3, 0) ∧
        g (aff (q 2)) = aff (2, 2) ∧ g (aff (q 3)) = aff (0, 3) := by
  intro a b d c
  have key : ∀ α β δ : ℝ, c = α • a + β • b + δ • d ↔ 3 * β = 2 ∧ 3 * δ = 2 ∧ α + β + δ = 1 := by
    intro α β δ
    simp only [a, b, c, d, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun α β δ => (key α β δ).trans ⟨?_, ?_⟩, key, fun q hq => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, by linarith⟩
  · intro T h0 h1 h2 h3
    have im : ∀ {p p' : ℝ × ℝ}, pmap T (aff p) = aff p' →
        ∃ k : ℝ, k ≠ 0 ∧ T (1, p) = k • ((1, p') : Vec) := fun h =>
      (isPt_aff _).exists_smul (h ▸ (isPt_aff _).pmap T)
    obtain ⟨k0, n0, e0⟩ := im h0
    obtain ⟨k1, -, e1⟩ := im h1
    obtain ⟨k2, -, e2⟩ := im h2
    obtain ⟨k3, -, e3⟩ := im h3
    have hs : ((1, q 2) : Vec) = (1, q 1) + (1, q 3) - (1, q 0) := by
      obtain ⟨p, u, -, rfl⟩ := hq
      ext <;> simp <;> ring
    rw [hs, map_sub, map_add, e0, e1, e3] at e2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at e2
    obtain ⟨f1, f2, f3⟩ := e2
    refine ⟨k0, n0, by rw [e0, one_smul], ?_, ?_⟩
    · rw [e1, smul_smul, show k1 = k0 * 2 by linarith]
    · rw [e3, smul_smul, show k3 = k0 * 2 by linarith]
  · have ind : General (aff (0, 0)) (aff (3, 0)) (aff (2, 2)) (aff (0, 3)) := by
      refine General.swap ((frame_three finrank_vec _ _ _ _).1
        ⟨![(-1 : ℝ) • (1, 0, 0), (2 : ℝ) • (1, 3, 0), (2 : ℝ) • (1, 0, 3)],
          indep_three.2 fun r s t e => ?_, fun i => ?_, ?_⟩)
      · simp [Prod.ext_iff] at e
        obtain ⟨e1, e2, e3⟩ := e
        exact ⟨by rw [e2, e3] at e1; linarith, e2, e3⟩
      · fin_cases i
        exacts [(isPt_aff _).smul (by norm_num), (isPt_aff _).smul (by norm_num),
          (isPt_aff _).smul (by norm_num)]
      · rw [Fin.sum_univ_three]
        convert (isPt_aff (2, 2)).smul (show (3 : ℝ) ≠ 0 by norm_num) using 1
        ext <;> simp <;> norm_num
    exact four_points finrank_vec finrank_vec hq.general ind

/-- The place in the photograph of the point with the parts `u` and `v`. -/
noncomputable def photo (u v : ℝ) : ℝ × ℝ := (60 * u / (1 + u + v), 60 * v / (1 + u + v))

/-- `where-is-the-middle`: the centre is seen at `(15, 15)` and the upper right corner at `(20, 20)`.
The denominators are `2` and `3`, the lower left corner is seen at `(0, 0)`, and the centre is not seen
in the middle between the two corners. On the picture the denominator is never `0`, and the formula
belongs to a projective map. -/
theorem where_is_the_middle :
    photo (1 / 2) (1 / 2) = (15, 15) ∧ photo 1 1 = (20, 20) ∧
    ((1 : ℝ) + 1 / 2 + 1 / 2 = 2 ∧ (1 : ℝ) + 1 + 1 = 3) ∧ photo 0 0 = (0, 0) ∧
    photo (1 / 2) (1 / 2) ≠ midpoint ℝ (photo 0 0) (photo 1 1) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 1 + u + v ≠ 0) ∧
    ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧ ∀ u v : ℝ, 1 + u + v ≠ 0 → g (aff (u, v)) = aff (photo u v) := by
  have h1 : photo (1 / 2) (1 / 2) = (15, 15) := by norm_num [photo]
  have h2 : photo 1 1 = (20, 20) := by norm_num [photo]
  have h3 : photo 0 0 = (0, 0) := by norm_num [photo]
  refine ⟨h1, h2, by norm_num, h3, ?_, fun u v hu hv => by positivity, ?_⟩
  · rw [h1, h2, h3, midpoint_eq_smul_add]
    norm_num
  · let T : Vec ≃ₗ[ℝ] Vec :=
      { toFun := fun w => (w.1 + w.2.1 + w.2.2, 60 * w.2.1, 60 * w.2.2)
        map_add' := fun v w => by ext <;> simp <;> ring
        map_smul' := fun k w => by ext <;> simp <;> ring
        invFun := fun w => (w.1 - w.2.1 / 60 - w.2.2 / 60, w.2.1 / 60, w.2.2 / 60)
        left_inv := fun w => by ext <;> simp; ring
        right_inv := fun w => by ext <;> simp <;> ring }
    refine ⟨pmap T, ⟨T, rfl⟩, fun u v h => ((isPt_aff (u, v)).pmap T).eq ?_⟩
    convert (isPt_aff (photo u v)).smul h using 1
    ext <;> simp [T, photo] <;> field_simp

/-- The images of the points of `S` under a projective map to `ℙ(V)` determine this map. -/
def Suffices (V : Type*) [AddCommGroup V] [Module ℝ V] (S : Set (ℙ ℝ Vec)) : Prop :=
  ∀ f g : ℙ ℝ Vec → ℙ ℝ V, IsProj f → IsProj g → (∀ P ∈ S, g P = f P) → g = f

/-- Whatever the images of the points of `S` under a projective map to `ℙ(V)` are, they never determine
this map: there is always another one with the same images. -/
def NeverSuffices (V : Type*) [AddCommGroup V] [Module ℝ V] (S : Set (ℙ ℝ Vec)) : Prop :=
  ∀ f : ℙ ℝ Vec → ℙ ℝ V, IsProj f → ∃ g, IsProj g ∧ g ≠ f ∧ ∀ P ∈ S, g P = f P

theorem General.suffices {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C D : ℙ ℝ Vec}
    (h : General A B C D) : Suffices V {A, B, C, D} := fun _ _ hf hg e =>
  h.ext finrank_vec hg hf (e _ (by simp)) (e _ (by simp)) (e _ (by simp)) (e _ (by simp))

theorem never_of_line (V : Type*) [AddCommGroup V] [Module ℝ V] {l : Set (ℙ ℝ Vec)}
    (hl : IsLine ℝ l) (C : ℙ ℝ Vec) {S : Set (ℙ ℝ Vec)} (hS : S ⊆ insert C l) : NeverSuffices V S := by
  intro f hf
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_other finrank_vec two_ne_zero (by norm_num : (2 : ℝ) ≠ 1) hl C hf
  refine ⟨g, h1, h2, fun P hP => ?_⟩
  rcases hS hP with rfl | h
  exacts [h3, h4 P h]

/-- The midpoint lies on the line through two points. -/
theorem midpoint_onOneLine (A B : ℝ × ℝ) : OnOneLine (aff A) (aff B) (aff (midpoint ℝ A B)) := by
  refine (onOneLine_iff finrank_vec (isPt_aff _) (isPt_aff _) (isPt_aff _)).2 fun h => ?_
  have := (indep_three.1 h 1 1 (-2) (by
    rw [midpoint_eq_smul_add]
    ext <;> simp; ring)).1
  simp at this

/-- Three points of the plane that are not on one line have independent vectors. -/
theorem triangle_indep {A B C : ℝ × ℝ} (h : ¬ Collinear ℝ {A, B, C}) :
    LinearIndependent ℝ ![((1, A) : Vec), (1, B), (1, C)] := by
  rw [ThreePoints.collinear_iff_det] at h
  refine indep_three.2 fun r s t e => ?_
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e
  obtain ⟨e1, e2, e3⟩ := e
  have h0 := sub_ne_zero.2 h
  have hs : s = 0 := by
    refine (mul_eq_zero.1 (?_ : s * _ = 0)).resolve_right h0
    linear_combination (C.2 - A.2) * e2 - (C.1 - A.1) * e3 +
      ((C.1 - A.1) * A.2 - (C.2 - A.2) * A.1) * e1
  have ht : t = 0 := by
    refine (mul_eq_zero.1 (?_ : t * _ = 0)).resolve_right h0
    linear_combination (B.1 - A.1) * e3 - (B.2 - A.2) * e2 +
      ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * e1
  exact ⟨by linear_combination e1 - hs - ht, hs, ht⟩

/-- A triangle and its centroid: no three of the four points are on one line. -/
theorem centroid_general {A B C : ℝ × ℝ} (h : ¬ Collinear ℝ {A, B, C}) :
    General (aff A) (aff B) (aff C) (aff ((1 / 3 : ℝ) • (A + B + C))) := by
  refine (frame_three finrank_vec _ _ _ _).1 ⟨_, triangle_indep h, fun i => ?_, ?_⟩
  · fin_cases i
    exacts [isPt_aff _, isPt_aff _, isPt_aff _]
  · rw [Fin.sum_univ_three]
    convert (isPt_aff ((1 / 3 : ℝ) • (A + B + C))).smul (show (3 : ℝ) ≠ 0 by norm_num) using 1
    ext <;> simp; norm_num

/-- `which-lists-suffice`, for the projective maps from the real projective plane to any real projective
plane `ℙ(V)`. The images of the four corners of any square determine the map, and so do those of the
corners of any triangle and its centroid. In the other three cases the images never determine it:
whatever the map is, there is another projective map with the same images. This holds for any two
corners of any square with their midpoint and any third corner, for any three points that are not on
one line, and for any five different points of any line.
Then the explanation. Four points of which no three lie on one line always suffice, and the corners of a
square and a triangle with its centroid are such lists. For every line and every further point there is a
projective map that is not the identity and fixes this point and each point of the line; and if three
of four points are on one line, the images of the four points never determine the map.
If the points of independent vectors `a`, `b`, `c` are given and one map with their images is that of
`T`, then the maps with the same images are those with `a ↦ T a`, `b ↦ s T b`, `c ↦ t T c`, one map
for each choice of the two factors `s, t ≠ 0`. And if the images of all points of a line are given,
a point outside the line can still go to any place outside the image of the line. -/
theorem which_lists_suffice (V : Type*) [AddCommGroup V] [Module ℝ V] :
    ((∀ q, IsSquare q → Suffices V (aff '' Set.range q)) ∧
      (∀ q, IsSquare q → ∀ i j k : Fin 4, i ≠ j → k ≠ i → k ≠ j →
        NeverSuffices V {aff (q i), aff (q j), aff (midpoint ℝ (q i) (q j)), aff (q k)}) ∧
      (∀ A B C : ℙ ℝ Vec, ¬ OnOneLine A B C → NeverSuffices V {A, B, C}) ∧
      (∀ A B C : ℝ × ℝ, ¬ Collinear ℝ {A, B, C} →
        Suffices V {aff A, aff B, aff C, aff ((1 / 3 : ℝ) • (A + B + C))}) ∧
      (∀ l, IsLine ℝ l → ∀ P : Fin 5 → ℙ ℝ Vec, Function.Injective P → (∀ i, P i ∈ l) →
        NeverSuffices V (Set.range P))) ∧
    ((∀ A B C D : ℙ ℝ Vec, General A B C D → Suffices V {A, B, C, D}) ∧
      (∀ q, IsSquare q → General (aff (q 0)) (aff (q 1)) (aff (q 2)) (aff (q 3))) ∧
      (∀ A B C : ℝ × ℝ, ¬ Collinear ℝ {A, B, C} →
        General (aff A) (aff B) (aff C) (aff ((1 / 3 : ℝ) • (A + B + C))))) ∧
    ((∀ l, IsLine ℝ l → ∀ C : ℙ ℝ Vec, ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧ g ≠ id ∧ g C = C ∧
        ∀ P ∈ l, g P = P) ∧
      ∀ A B C D : ℙ ℝ Vec, OnOneLine A B C → NeverSuffices V {A, B, C, D}) ∧
    (∀ (A B C : ℙ ℝ Vec) (a b c : Vec), IsPt A a → IsPt B b → IsPt C c → ¬ OnOneLine A B C →
      ∀ T : Vec ≃ₗ[ℝ] V,
        (∀ s t : ℝˣ, ∃ S : Vec ≃ₗ[ℝ] V, S a = T a ∧ S b = s • T b ∧ S c = t • T c) ∧
        ∀ g : ℙ ℝ Vec → ℙ ℝ V,
          (IsProj g ∧ g A = pmap T A ∧ g B = pmap T B ∧ g C = pmap T C) ↔
          ∃! st : ℝˣ × ℝˣ, ∃ S : Vec ≃ₗ[ℝ] V, g = pmap S ∧ S a = T a ∧ S b = st.1 • T b ∧
            S c = st.2 • T c) ∧
    ∀ l, IsLine ℝ l → ∀ f : ℙ ℝ Vec → ℙ ℝ V, IsProj f → ∀ X, X ∉ l → ∀ X', X' ∉ f '' l →
      ∃ g, IsProj g ∧ (∀ P ∈ l, g P = f P) ∧ g X = X' := by
  have three : ∀ A B C D : ℙ ℝ Vec, OnOneLine A B C → NeverSuffices V {A, B, C, D} := by
    rintro A B C D ⟨l, hl, h1, h2, h3⟩
    refine never_of_line V hl D ?_
    rintro P (rfl | rfl | rfl | rfl)
    exacts [.inr h1, .inr h2, .inr h3, .inl rfl]
  refine ⟨⟨fun q hq => ?_, fun q _ i j k _ _ _ => three _ _ _ _ (midpoint_onOneLine _ _),
    fun A B C _ => ?_, fun A B C h => (centroid_general h).suffices, fun l hl P _ hP => ?_⟩,
    ⟨fun _ _ _ _ h => h.suffices, fun q hq => hq.general, fun _ _ _ h => centroid_general h⟩,
    ⟨fun l hl C => ?_, three⟩, ?_, ?_⟩
  · have := hq.general.suffices (V := V)
    convert this using 1
    ext P
    simp [Fin.exists_fin_succ, eq_comm]
  · obtain ⟨l, hl, h1, h2⟩ := exists_line finrank_vec A B
    refine never_of_line V hl C ?_
    rintro P (rfl | rfl | rfl)
    exacts [.inr h1, .inr h2, .inl rfl]
  · refine never_of_line V hl (P 0) ?_
    rintro _ ⟨i, rfl⟩
    exact .inr (hP i)
  · exact exists_other finrank_vec two_ne_zero (by norm_num : (2 : ℝ) ≠ 1) hl C isProj_id
  · intro A B C a b c ha hb hc h T
    rw [onOneLine_iff finrank_vec ha hb hc, not_not] at h
    let e := basisOfLinearIndependentOfCardEqFinrank h (by simp)
    have e0 : e 0 = a := by simp [e]
    have e1 : e 1 = b := by simp [e]
    have e2 : e 2 = c := by simp [e]
    have ex : ∀ s t : ℝˣ, ∃ S : Vec ≃ₗ[ℝ] V, S a = T a ∧ S b = s • T b ∧ S c = t • T c := by
      intro s t
      let S := (e.unitsSMul ![1, s, t]).equiv e (Equiv.refl _)
      have hS : ∀ i, S.symm (e i) = (![1, s, t] : Fin 3 → ℝˣ) i • e i := fun i => by
        rw [LinearEquiv.symm_apply_eq, ← Basis.unitsSMul_apply, Basis.equiv_apply]; rfl
      refine ⟨S.symm.trans T, ?_, ?_, ?_⟩
      · have := hS 0
        rw [e0] at this
        simp [this]
      · have := hS 1
        rw [e1] at this
        simp [this, Units.smul_def]
      · have := hS 2
        rw [e2] at this
        simp [this, Units.smul_def]
    refine ⟨ex, fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨S, rfl⟩, h1, h2, h3⟩
      obtain ⟨x, hx, ex⟩ := (ha.pmap T).exists_smul (h1 ▸ ha.pmap S)
      obtain ⟨y, hy, ey⟩ := (hb.pmap T).exists_smul (h2 ▸ hb.pmap S)
      obtain ⟨z, hz, ez⟩ := (hc.pmap T).exists_smul (h3 ▸ hc.pmap S)
      refine ⟨(Units.mk0 (x⁻¹ * y) (by simp [hx, hy]), Units.mk0 (x⁻¹ * z) (by simp [hx, hz])),
        ⟨(LinearEquiv.smulOfNeZero ℝ Vec x⁻¹ (inv_ne_zero hx)).trans S,
          (pmap_eq_of_smul _ S x⁻¹ fun w => by simp).symm, ?_, ?_, ?_⟩, ?_⟩
      · simp [ex, smul_smul, hx]
      · simp [ey, smul_smul, Units.smul_def]
      · simp [ez, smul_smul, Units.smul_def]
      · rintro ⟨s, t⟩ ⟨S', h4, h5, h6, h7⟩
        -- `S` and `S'` give the same map, so they differ by one factor
        obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ w, S w = m • S' w := by
          have hi : ∀ i, ∃ m : ℝ, S (e i) = m • S' (e i) := fun i => by
            have h8 : IsPt (Projectivization.mk ℝ (e i) (e.ne_zero i)) (e i) := ⟨_, rfl⟩
            obtain ⟨m, -, hm⟩ := (h8.pmap S').exists_smul (h4 ▸ h8.pmap S)
            exact ⟨m, hm⟩
          choose m hm using hi
          have h0 : ∑ i, e i ≠ 0 := fun h => one_ne_zero (α := ℝ)
            (Fintype.linearIndependent_iff.1 e.linearIndependent (fun _ => 1) (by simpa using h) 0)
          have h8 : IsPt (Projectivization.mk ℝ _ h0) (∑ i, e i) := ⟨_, rfl⟩
          obtain ⟨n, -, hn⟩ := (h8.pmap S').exists_smul (h4 ▸ h8.pmap S)
          have h9 : ∀ i, m i = n := by
            have h9 : ∑ i, (m i - n) • S' (e i) = 0 := by
              rw [map_sum, map_sum] at hn
              simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
              rw [← hn, Finset.sum_congr rfl fun i _ => hm i, sub_self]
            have h10 : ∑ i, (m i - n) • e i = 0 := S'.injective (by
              rw [map_sum, map_zero, ← h9]
              exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
            exact fun i => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ h10 i)
          refine ⟨n, fun w => ?_⟩
          have : S.toLinearMap = n • S'.toLinearMap := e.ext fun i => by simp [hm, h9]
          exact LinearMap.congr_fun this w
        have cancel : ∀ {w : Vec} {r r' : ℝ}, w ≠ 0 → r • T w = r' • T w → r = r' :=
          fun hw h => smul_left_injective ℝ (T.map_ne_zero_iff.2 hw) h
        have m1 : x = m := cancel ha.1 (by rw [← ex, hm, h5])
        have m2 : y = m * s := cancel hb.1 (by rw [← ey, hm, h6, mul_smul]; rfl)
        have m3 : z = m * t := cancel hc.1 (by rw [← ez, hm, h7, mul_smul]; rfl)
        rw [← m1] at m2 m3
        refine Prod.ext (Units.ext ?_) (Units.ext ?_)
        · simp [m2, hx]
        · simp [m3, hx]
    · rintro ⟨⟨s, t⟩, ⟨S, rfl, h1, h2, h3⟩, -⟩
      refine ⟨⟨S, rfl⟩, (ha.pmap S).eq (h1 ▸ ha.pmap T), ?_, ?_⟩
      · have := hb.pmap S
        rw [h2] at this
        exact IsPt.eq this ((hb.pmap T).smul s.ne_zero)
      · have := hc.pmap S
        rw [h3] at this
        exact IsPt.eq this ((hc.pmap T).smul t.ne_zero)
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨T, rfl⟩ X hX X' hX'
    obtain ⟨x, hx⟩ := IsPt.exists X
    obtain ⟨x', hx'⟩ := IsPt.exists X'
    obtain ⟨S, h1, h2⟩ := exists_change finrank_vec T hU (x := x) (x' := x')
      (fun h => hX ((hx.le_iff U).2 h)) fun h => hX' (by
        have h0 : T.symm x' ≠ 0 := T.symm.map_ne_zero_iff.2 hx'.1
        have h3 : IsPt (Projectivization.mk ℝ _ h0) (T.symm x') := ⟨_, rfl⟩
        refine ⟨_, (h3.le_iff U).2 h, ?_⟩
        have := h3.pmap T
        rw [T.apply_symm_apply] at this
        exact this.eq hx')
    refine ⟨pmap S, ⟨S, rfl⟩, fun P hP => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := IsPt.exists P
      have := hw.pmap S
      rw [h1 w ((hw.le_iff U).1 hP)] at this
      exact this.eq (hw.pmap T)
    · have := hx.pmap S
      rw [h2] at this
      exact this.eq hx'

/-! ### Exactly one map -/

/-- If every point of `t` is the first entry of `k` pairs of `s`, and the first entries of all pairs of
`s` are in `t`, then `s` has `k` times as many elements as `t`. -/
theorem ncard_pairs {X Y : Type*} [Finite X] [Finite Y] {t : Set X} {s : Set (X × Y)} {k : ℕ}
    (h : ∀ p ∈ s, p.1 ∈ t) (hk : ∀ x ∈ t, {y | (x, y) ∈ s}.ncard = k) :
    s.ncard = t.ncard * k := by
  classical
  have := Fintype.ofFinite t
  let e : s ≃ Σ x : t, {y | (x.1, y) ∈ s} :=
    { toFun := fun p => ⟨⟨p.1.1, h _ p.2⟩, p.1.2, p.2⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma,
    Finset.sum_congr rfl fun x _ => (Nat.card_coe_set_eq _).trans (hk x.1 x.2), Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, smul_eq_mul]

section Count
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem finite_points [Finite K] [FiniteDimensional K W] : Finite (ℙ K W) := by
  have : Finite W := Module.finite_of_finite K
  exact (Projectivization.finite_iff_of_finite K W).2 this

theorem ncard_ne {X : Type*} [Finite X] (x : X) : {y | x ≠ y}.ncard = Nat.card X - 1 := by
  have : {y | x ≠ y} = {x}ᶜ := by ext y; simp [eq_comm]
  rw [this, Set.ncard_compl, Set.ncard_singleton]

/-- All lists of three different points of a set. -/
def lists₃ (X : Type*) : Set ((X × X) × X) := {t | t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2}

theorem ncard_lists₂ (X : Type*) [Finite X] :
    {t : X × X | t.1 ≠ t.2}.ncard = Nat.card X * (Nat.card X - 1) := by
  rw [ncard_pairs (t := Set.univ) (fun _ _ => trivial) fun x _ => ncard_ne x, Set.ncard_univ]

theorem ncard_lists₃ (X : Type*) [Finite X] :
    (lists₃ X).ncard = Nat.card X * (Nat.card X - 1) * (Nat.card X - 2) := by
  rw [← ncard_lists₂ X]
  refine ncard_pairs (fun p hp => hp.1) fun x hx => ?_
  have hx : x.1 ≠ x.2 := hx
  have : {y | (x, y) ∈ lists₃ X} = {x.1, x.2}ᶜ := by
    ext y
    simp [lists₃, hx, eq_comm]
  rw [this, Set.ncard_compl, Set.ncard_pair hx]

/-- All lists of four points of a plane of which no three lie on one line. -/
def lists₄ (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Set (((ℙ K W × ℙ K W) × ℙ K W) × ℙ K W) := {t | General t.1.1.1 t.1.1.2 t.1.2 t.2}

/-- Choose one list of three different points of a line. Then the projective maps of the line are in
bijection with all such lists: each map goes to the images of the chosen points. -/
theorem maps_bijOn_line (hW : finrank K W = 2) {A B C : ℙ K W} (h : A ≠ B ∧ A ≠ C ∧ B ≠ C) :
    Set.BijOn (fun g : ℙ K W → ℙ K W => ((g A, g B), g C)) {g | IsProj g} (lists₃ (ℙ K W)) := by
  refine ⟨?_, fun f hf g hg e => ?_, fun t ht => ?_⟩
  · rintro _ ⟨T, rfl⟩
    exact ⟨(pmap_injective T).ne h.1, (pmap_injective T).ne h.2.1, (pmap_injective T).ne h.2.2⟩
  · simp only [Prod.mk.injEq] at e
    refine Frame.ext (by simpa using hW) ((frame_two hW A B C).2 h) hf hg (fun i => ?_) e.2
    fin_cases i
    exacts [e.1.1, e.1.2]
  · obtain ⟨g, ⟨h0, h1, h2, h3⟩, -⟩ := three_points hW hW h ht
    exact ⟨g, h0, Prod.ext (Prod.ext h1 h2) h3⟩

/-- The same for the plane, with lists of four points of which no three lie on one line. -/
theorem maps_bijOn_plane (hW : finrank K W = 3) {A B C D : ℙ K W} (h : General A B C D) :
    Set.BijOn (fun g : ℙ K W → ℙ K W => (((g A, g B), g C), g D)) {g | IsProj g} (lists₄ K W) := by
  refine ⟨fun g hg => h.map hW hg, fun f hf g hg e => ?_, fun t ht => ?_⟩
  · simp only [Prod.mk.injEq] at e
    exact h.ext hW hf hg e.1.1.1 e.1.1.2 e.1.2 e.2
  · obtain ⟨g, ⟨h0, h1, h2, h3, h4⟩, -⟩ := four_points hW hW h ht
    exact ⟨g, h0, Prod.ext (Prod.ext (Prod.ext h1 h2) h3) h4⟩

/-- A line has as many points as the projective line of its subspace. -/
theorem ncard_line [Finite K] {l : Set (ℙ K W)} (hl : IsLine K l) : l.ncard = Nat.card K + 1 := by
  obtain ⟨U, hU, rfl⟩ := hl
  have h : flat U = Set.range (Projectivization.map U.subtype U.injective_subtype) := by
    ext p
    induction p using Projectivization.ind with | h w hw =>
    rw [mk_mem_flat]
    constructor
    · intro h
      exact ⟨.mk K ⟨w, h⟩ fun e => hw (congrArg Subtype.val e), rfl⟩
    · rintro ⟨q, hq⟩
      induction q using Projectivization.ind with | h u hu =>
      rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at hq
      obtain ⟨a, ha⟩ := hq
      have h1 : a • w ∈ U := by rw [ha]; exact u.2
      have h2 : a ≠ 0 := by
        rintro rfl
        rw [zero_smul] at ha
        exact hu (Subtype.ext ha.symm)
      exact (U.smul_mem_iff h2).1 h1
  rw [h, Set.ncard_range_of_injective (Projectivization.map_injective _ _),
    Projectivization.card_of_finrank_two K U hU]

/-- Through two different points of a plane there is exactly one line, so the third points on it are the
points of this line. -/
theorem third_points (hW : finrank K W = 3) {A B : ℙ K W} (h : A ≠ B) :
    ∃ l, IsLine K l ∧ A ∈ l ∧ B ∈ l ∧ {C | OnOneLine A B C} = l := by
  obtain ⟨l, hl, h1, h2⟩ := exists_line hW A B
  refine ⟨l, hl, h1, h2, Set.ext fun C => ⟨?_, fun h3 => ⟨l, hl, h1, h2, h3⟩⟩⟩
  rintro ⟨m, ⟨V, hV, rfl⟩, h3, h4, h5⟩
  obtain ⟨U, hU, rfl⟩ := hl
  rwa [Arche.Lessons.First.G1Infinity.CrossRatio.eq_sup hU h1 h2 h,
    ← Arche.Lessons.First.G1Infinity.CrossRatio.eq_sup hV h3 h4 h]

theorem two_cases (hK : Nat.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  have := Nat.finite_of_card_ne_zero (α := K) (by omega)
  by_contra! h
  have h1 : ({0, 1, a} : Set K).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨0, 1, a, zero_ne_one, h.1.symm, h.2.symm, rfl⟩
  have h2 := Set.ncard_le_card ({0, 1, a} : Set K)
  omega

/-- Over the field with two elements only one point is left for the fourth. -/
theorem fourth_point (hK : Nat.card K = 2) (hW : finrank K W = 3) {A B C : ℙ K W}
    (h : ¬ OnOneLine A B C) : ∃ D, {D | General A B C D} = {D} := by
  obtain ⟨a, ha⟩ := IsPt.exists A
  obtain ⟨b, hb⟩ := IsPt.exists B
  obtain ⟨c, hc⟩ := IsPt.exists C
  rw [onOneLine_iff hW ha hb hc, not_not] at h
  have h0 : a + b + c ≠ 0 := fun e => by
    have := (indep_three.1 h 1 1 1 (by rw [← e]; module)).1
    simp at this
  have hs : IsPt (Projectivization.mk K _ h0) (a + b + c) := ⟨h0, rfl⟩
  have same : ∀ {P : ℙ K W} {v w : W}, IsPt P v → IsPt P w → w = v := fun hv hw => by
    obtain ⟨r, hr, e⟩ := hv.exists_smul hw
    rw [e, (two_cases hK r).resolve_left hr, one_smul]
  refine ⟨Projectivization.mk K _ h0, Set.ext fun D => ?_⟩
  change General A B C D ↔ D = _
  rw [← frame_three hW]
  constructor
  · rintro ⟨v, -, hP, hQ⟩
    rw [Fin.sum_univ_three, same ha (hP 0), same hb (hP 1), same hc (hP 2)] at hQ
    exact hQ.eq hs
  · rintro rfl
    refine ⟨_, h, fun i => ?_, by rwa [Fin.sum_univ_three]⟩
    fin_cases i
    exacts [ha, hb, hc]

/-- The numbers for a projective line over a field with `5` elements. -/
theorem numbers_line (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (hK : Nat.card K = 5)
    (hW : finrank K W = 2) : Nat.card (ℙ K W) = 6 ∧ (lists₃ (ℙ K W)).ncard = 6 * 5 * 4 := by
  have := Nat.finite_of_card_ne_zero (α := K) (by omega)
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have := finite_points (K := K) (W := W)
  have h := Projectivization.card_of_finrank_two K W hW
  rw [hK] at h
  exact ⟨h, by rw [ncard_lists₃, h]⟩

/-- The numbers for a projective plane over a field with `2` elements. -/
theorem numbers_plane (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (hK : Nat.card K = 2)
    (hW : finrank K W = 3) :
    Nat.card (ℙ K W) = 7 ∧ (∀ l : Set (ℙ K W), IsLine K l → l.ncard = 3) ∧
    {t : ℙ K W × ℙ K W | t.1 ≠ t.2}.ncard = 7 * 6 ∧
    (∀ A B : ℙ K W, A ≠ B → {C | ¬ OnOneLine A B C}.ncard = 7 - 3) ∧
    (∀ A B C : ℙ K W, ¬ OnOneLine A B C →
      {D | OnOneLine A B D ∨ OnOneLine A C D ∨ OnOneLine B C D}.ncard = 6 ∧
      {D | General A B C D}.ncard = 1) ∧
    (lists₄ K W).ncard = 7 * 6 * 4 * 1 := by
  have := Nat.finite_of_card_ne_zero (α := K) (by omega)
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have := finite_points (K := K) (W := W)
  have h7 : Nat.card (ℙ K W) = 7 := by
    rw [Projectivization.card_of_finrank K W hW, hK]
    rfl
  have h3 : ∀ l : Set (ℙ K W), IsLine K l → l.ncard = 3 := fun l hl => by rw [ncard_line hl, hK]
  have h42 : {t : ℙ K W × ℙ K W | t.1 ≠ t.2}.ncard = 7 * 6 := by rw [ncard_lists₂, h7]
  have h4 : ∀ A B : ℙ K W, A ≠ B → {C | ¬ OnOneLine A B C}.ncard = 7 - 3 := by
    intro A B h
    obtain ⟨l, hl, -, -, e⟩ := third_points hW h
    change {C | OnOneLine A B C}ᶜ.ncard = _
    rw [e, Set.ncard_compl, h7, h3 l hl]
  have h1 : ∀ A B C : ℙ K W, ¬ OnOneLine A B C → {D | General A B C D}.ncard = 1 := by
    intro A B C h
    obtain ⟨D, hD⟩ := fourth_point hK hW h
    rw [hD, Set.ncard_singleton]
  refine ⟨h7, h3, h42, h4, fun A B C h => ⟨?_, h1 A B C h⟩, ?_⟩
  · have e : {D | OnOneLine A B D ∨ OnOneLine A C D ∨ OnOneLine B C D} =
        {D | General A B C D}ᶜ := by
      ext D
      simp only [General, Set.mem_ofPred_eq, Set.mem_compl_iff]
      tauto
    rw [e, Set.ncard_compl, h7, h1 A B C h]
  · have h5 : {t : (ℙ K W × ℙ K W) × ℙ K W | ¬ OnOneLine t.1.1 t.1.2 t.2}.ncard = 7 * 6 * 4 := by
      rw [← h42]
      refine ncard_pairs (fun p hp e => hp ?_) fun x hx => h4 x.1 x.2 hx
      obtain ⟨l, hl, h8, h9⟩ := exists_line hW p.1.1 p.2
      exact ⟨l, hl, h8, e ▸ h8, h9⟩
    refine (ncard_pairs (s := lists₄ K W)
      (t := {t : (ℙ K W × ℙ K W) × ℙ K W | ¬ OnOneLine t.1.1 t.1.2 t.2}) (fun p hp => hp.1)
      fun x hx => h1 x.1.1 x.1.2 x.2 hx).trans (by rw [h5])

end Count

/-- `count-the-maps`, for every projective line over any field with `5` elements and every projective
plane over any field with `2` elements: there are `120` and `168` projective maps to itself.
The two sentences of the question are proved for all fields: for any two lists of three different points
of a projective line, and for any two lists of four points of a projective plane of which no three lie
on one line, exactly one projective map sends the first to the second. If one list is chosen, the maps
are in bijection with all lists.
The numbers of the explanation: the line has `6` points, and `6 · 5 · 4 = 120` lists. The plane has `7`
points, and `3` on each line. There are `7 · 6` lists of two different points. For two different points,
`4` points are not on their line. For three points that are not on one line, the three lines through two
of them have `6` points together, and `1` point is left for the fourth. -/
theorem count_the_maps :
    ((∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], Nat.card K = 5 → finrank K W = 2 →
        {g : ℙ K W → ℙ K W | IsProj g}.ncard = 120) ∧
      ∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], Nat.card K = 2 → finrank K W = 3 →
        {g : ℙ K W → ℙ K W | IsProj g}.ncard = 168) ∧
    ((∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], finrank K W = 2 →
        ∀ A B C A' B' C' : ℙ K W, (A ≠ B ∧ A ≠ C ∧ B ≠ C) → (A' ≠ B' ∧ A' ≠ C' ∧ B' ≠ C') →
          ∃! g : ℙ K W → ℙ K W, IsProj g ∧ g A = A' ∧ g B = B' ∧ g C = C') ∧
      ∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], finrank K W = 3 →
        ∀ A B C D A' B' C' D' : ℙ K W, General A B C D → General A' B' C' D' →
          ∃! g : ℙ K W → ℙ K W, IsProj g ∧ g A = A' ∧ g B = B' ∧ g C = C' ∧ g D = D') ∧
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], Nat.card K = 5 → finrank K W = 2 →
      Nat.card (ℙ K W) = 6 ∧ (lists₃ (ℙ K W)).ncard = 6 * 5 * 4) ∧
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], Nat.card K = 2 → finrank K W = 3 →
      Nat.card (ℙ K W) = 7 ∧ (∀ l : Set (ℙ K W), IsLine K l → l.ncard = 3) ∧
      {t : ℙ K W × ℙ K W | t.1 ≠ t.2}.ncard = 7 * 6 ∧
      (∀ A B : ℙ K W, A ≠ B → {C | ¬ OnOneLine A B C}.ncard = 7 - 3) ∧
      (∀ A B C : ℙ K W, ¬ OnOneLine A B C →
        {D | OnOneLine A B D ∨ OnOneLine A C D ∨ OnOneLine B C D}.ncard = 6 ∧
        {D | General A B C D}.ncard = 1) ∧
      (lists₄ K W).ncard = 7 * 6 * 4 * 1) ∧
    6 * 5 * 4 = 120 ∧ 7 - 3 = 4 ∧ 7 * 6 * 4 * 1 = 168 := by
  refine ⟨⟨fun K W _ _ _ hK hW => ?_, fun K W _ _ _ hK hW => ?_⟩,
    ⟨fun K W _ _ _ hW _ _ _ _ _ _ h h' => three_points hW hW h h',
      fun K W _ _ _ hW _ _ _ _ _ _ _ _ h h' => four_points hW hW h h'⟩, numbers_line, numbers_plane, by norm_num⟩
  · obtain ⟨P, Q, h⟩ := exists_frame 1 hW
    have h' : Frame ![P 0, P 1] Q := by
      convert h using 1
      ext i
      fin_cases i <;> rfl
    have b := maps_bijOn_line hW ((frame_two hW _ _ _).1 h')
    rw [← b.injOn.ncard_image, b.image_eq, (numbers_line K W hK hW).2]
  · obtain ⟨P, Q, h⟩ := exists_frame 2 hW
    have h' : Frame ![P 0, P 1, P 2] Q := by
      convert h using 1
      ext i
      fin_cases i <;> rfl
    have b := maps_bijOn_plane hW ((frame_three hW _ _ _ _).1 h')
    rw [← b.injOn.ncard_image, b.image_eq, (numbers_plane K W hK hW).2.2.2.2.2]

/-- If a projective map fixes four points of which no three lie on one line, it is the identity. -/
theorem General.eq_id {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (hW : finrank K W = 3)
    {A B C D : ℙ K W} (h : General A B C D) {g : ℙ K W → ℙ K W} (hg : IsProj g) (hA : g A = A)
    (hB : g B = B) (hC : g C = C) (hD : g D = D) : g = id :=
  h.ext hW hg isProj_id hA hB hC hD

/-- Two different lines of a plane contain four points of which no three lie on one line: two on each
line, and none of them is on both lines. -/
theorem exists_general {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (hW : finrank K W = 3)
    {l m : Set (ℙ K W)} (hl : IsLine K l) (hm : IsLine K m) (hlm : l ≠ m) :
    ∃ A ∈ l \ m, ∃ B ∈ l \ m, ∃ C ∈ m \ l, ∃ D ∈ m \ l, General A B C D := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  obtain ⟨U, hU, rfl⟩ := hl
  obtain ⟨V, hV, rfl⟩ := hm
  have hUV : U ≠ V := fun h => hlm (by rw [h])
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ U, u ∉ V := by
    by_contra! h
    exact hUV (Submodule.eq_of_le_of_finrank_eq h (by rw [hU, hV]))
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ V, v ∉ U := by
    by_contra! h
    exact hUV (Submodule.eq_of_le_of_finrank_eq h (by rw [hU, hV])).symm
  obtain ⟨z, hz, z0⟩ : ∃ z ∈ U ⊓ V, z ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
    have h2 := Submodule.finrank_le (U ⊔ V)
    rw [h, finrank_bot] at h1
    omega
  have hi : ∀ r s t : K, r • u + s • v + t • z = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
    intro r s t e
    have hs : s = 0 := by
      by_contra hs
      refine hv' ((U.smul_mem_iff hs).1 ?_)
      rw [show s • v = -(r • u + t • z) by linear_combination (norm := module) e]
      exact U.neg_mem (U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hz.1))
    have hr : r = 0 := by
      by_contra hr
      refine hu' ((V.smul_mem_iff hr).1 ?_)
      rw [show r • u = -(s • v + t • z) by linear_combination (norm := module) e]
      exact V.neg_mem (V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hz.2))
    subst hs hr
    exact ⟨rfl, rfl, by simpa [z0] using e⟩
  have u0 : u ≠ 0 := fun h => hu' (h ▸ V.zero_mem)
  have v0 : v ≠ 0 := fun h => hv' (h ▸ U.zero_mem)
  have hu2 : u + z ∉ V := fun h => hu' ((V.add_mem_iff_left hz.2).1 h)
  have hv2 : v + z ∉ U := fun h => hv' ((U.add_mem_iff_left hz.1).1 h)
  have uz0 : u + z ≠ 0 := fun h => hu2 (h ▸ V.zero_mem)
  have vz0 : v + z ≠ 0 := fun h => hv2 (h ▸ U.zero_mem)
  have mem : ∀ {w : W} (hw : w ≠ 0) (S : Submodule K W), Projectivization.mk K w hw ∈ flat S ↔ w ∈ S :=
    fun hw S => mk_mem_flat hw
  have pt : ∀ {w : W} (hw : w ≠ 0), IsPt (Projectivization.mk K w hw) w := fun hw => ⟨hw, rfl⟩
  refine ⟨.mk K u u0, ⟨(mem _ _).2 hu, fun h => hu' ((mem _ _).1 h)⟩, .mk K _ uz0,
    ⟨(mem _ _).2 (U.add_mem hu hz.1), fun h => hu2 ((mem _ _).1 h)⟩, .mk K v v0,
    ⟨(mem _ _).2 hv, fun h => hv' ((mem _ _).1 h)⟩, .mk K _ vz0,
    ⟨(mem _ _).2 (V.add_mem hv hz.2), fun h => hv2 ((mem _ _).1 h)⟩, ?_, ?_, ?_, ?_⟩
  · rw [onOneLine_iff hW (pt _) (pt _) (pt _), not_not, indep_three]
    intro r s t e
    obtain ⟨h1, h2, h3⟩ := hi (r + s) t s (by rw [← e]; module)
    exact ⟨by simpa [h3] using h1, h3, h2⟩
  · rw [onOneLine_iff hW (pt _) (pt _) (pt _), not_not, indep_three]
    intro r s t e
    obtain ⟨h1, h2, h3⟩ := hi (r + s) t (s + t) (by rw [← e]; module)
    have h4 : s = 0 := by simpa [h2] using h3
    exact ⟨by simpa [h4] using h1, h4, h2⟩
  · rw [onOneLine_iff hW (pt _) (pt _) (pt _), not_not, indep_three]
    intro r s t e
    obtain ⟨h1, h2, h3⟩ := hi r (s + t) t (by rw [← e]; module)
    exact ⟨h1, by simpa [h3] using h2, h3⟩
  · rw [onOneLine_iff hW (pt _) (pt _) (pt _), not_not, indep_three]
    intro r s t e
    obtain ⟨h1, h2, h3⟩ := hi r (s + t) (r + t) (by rw [← e]; module)
    have h4 : t = 0 := by simpa [h1] using h3
    exact ⟨h1, by simpa [h4] using h2, h4⟩

/-- The linear map of `(x, y) ↦ (x, y) + s`. -/
def shiftMap (s : ℝ × ℝ) : Vec ≃ₗ[ℝ] Vec where
  toFun w := (w.1, w.2 + w.1 • s)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' k w := by ext <;> simp <;> ring
  invFun w := (w.1, w.2 - w.1 • s)
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp

/-- The linear map of `(x, y) ↦ (λ x, μ y)`. -/
noncomputable def scaleMap (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) : Vec ≃ₗ[ℝ] Vec where
  toFun w := (w.1, r * w.2.1, s * w.2.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' k w := by ext <;> simp <;> ring
  invFun w := (w.1, r⁻¹ * w.2.1, s⁻¹ * w.2.2)
  left_inv w := by ext <;> simp [hr, hs]
  right_inv w := by ext <;> simp [hr, hs]

/-- The linear map of the turn `p ↦ s + turn p`. -/
def turnMap (s : ℝ × ℝ) : Vec ≃ₗ[ℝ] Vec where
  toFun w := (w.1, w.1 • s + turn w.2)
  map_add' v w := by ext <;> simp [turn] <;> ring
  map_smul' k w := by ext <;> simp [turn] <;> ring
  invFun w := (w.1, -turn (w.2 - w.1 • s))
  left_inv w := by ext <;> simp [turn]
  right_inv w := by ext <;> simp [turn]

theorem shift_aff (s p : ℝ × ℝ) : pmap (shiftMap s) (aff p) = aff (p + s) :=
  ((isPt_aff p).pmap _).eq (by simpa [shiftMap] using isPt_aff (p + s))

theorem shift_dir (s d : ℝ × ℝ) (hd : d ≠ 0) : pmap (shiftMap s) (dir d hd) = dir d hd :=
  ((isPt_dir d hd).pmap _).eq (by simpa [shiftMap] using isPt_dir d hd)

theorem scale_aff {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (x y : ℝ) :
    pmap (scaleMap r s hr hs) (aff (x, y)) = aff (r * x, s * y) :=
  ((isPt_aff (x, y)).pmap _).eq (isPt_aff (r * x, s * y))

theorem turn_aff (s p : ℝ × ℝ) : pmap (turnMap s) (aff p) = aff (s + turn p) :=
  ((isPt_aff p).pmap _).eq (by simpa [turnMap] using isPt_aff (s + turn p))

/-- The sum of the squares is `0` only for the zero vector, so a turn moves every other vector. -/
theorem turn_ne {u : ℝ × ℝ} (hu : u ≠ 0) : turn u ≠ u := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [turn] at h1 h2
  exact hu (Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith))

/-- `when-the-identity`, for the projective maps `g` of the real projective plane to itself. If `g` fixes
every point of two different lines, or the four corners of a square, it is the identity. In the other
three cases it need not be: for every line, for every three points that are not on one line, and for
every square there is a map with the given property that is not the identity.
Then the explanation. A map that fixes four points of which no three lie on one line is the identity,
and two different lines contain such points, two on each and none of them on both.
The homothety `(x, y) ↦ (λx, λy)` fixes all points at infinity. If `λ ≠ 1`, it fixes the point `(0, 0)`
too, but no other point of the plane; and a shift by `s ≠ 0` fixes all points at infinity and no point of
the plane. Every map `(x, y) ↦ (λx, μy)` with `λ, μ ≠ 0` fixes `(0, 0)` and the points at infinity of
the two axes, which are not on one line. For every square there is a map `p ↦ s + turn p`, a turn by a
right angle, that sends each corner to the next one and each side to the next side. -/
theorem when_the_identity :
    ((∀ l, IsLine ℝ l → ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧ (∀ P ∈ l, g P = P) ∧ g ≠ id) ∧
      (∀ l m, IsLine ℝ l → IsLine ℝ m → l ≠ m → ∀ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g →
        (∀ P ∈ l, g P = P) → (∀ P ∈ m, g P = P) → g = id) ∧
      (∀ A B C : ℙ ℝ Vec, ¬ OnOneLine A B C → ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧
        (g A = A ∧ g B = B ∧ g C = C) ∧ g ≠ id) ∧
      (∀ q, IsSquare q → ∀ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g → (∀ i, g (aff (q i)) = aff (q i)) →
        g = id) ∧
      (∀ q, IsSquare q → ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧
        g '' (aff '' Set.range q) = aff '' Set.range q ∧ g ≠ id)) ∧
    (∀ A B C D : ℙ ℝ Vec, General A B C D → ∀ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g →
      g A = A → g B = B → g C = C → g D = D → g = id) ∧
    (∀ l m : Set (ℙ ℝ Vec), IsLine ℝ l → IsLine ℝ m → l ≠ m →
      ∃ A ∈ l \ m, ∃ B ∈ l \ m, ∃ C ∈ m \ l, ∃ D ∈ m \ l, General A B C D) ∧
    (∀ r : ℝ, r ≠ 0 → ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧ (∀ x y, g (aff (x, y)) = aff (r * x, r * y)) ∧
      (∀ d hd, g (dir d hd) = dir d hd) ∧ (r ≠ 1 → ∀ p, g (aff p) = aff p ↔ p = (0, 0))) ∧
    (∀ s : ℝ × ℝ, s ≠ 0 → ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧ (∀ p, g (aff p) = aff (p + s)) ∧
      (∀ d hd, g (dir d hd) = dir d hd) ∧ ∀ p, g (aff p) ≠ aff p) ∧
    ((∀ r s : ℝ, r ≠ 0 → s ≠ 0 → ∃ g : ℙ ℝ Vec → ℙ ℝ Vec, IsProj g ∧
        (∀ x y, g (aff (x, y)) = aff (r * x, s * y)) ∧ g (aff (0, 0)) = aff (0, 0) ∧
        g (dir (1, 0) (by simp)) = dir (1, 0) (by simp) ∧
        g (dir (0, 1) (by simp)) = dir (0, 1) (by simp)) ∧
      ¬ OnOneLine (aff (0, 0)) (dir (1, 0) (by simp)) (dir (0, 1) (by simp))) ∧
    ∀ q, IsSquare q → ∃ (s : ℝ × ℝ) (g : ℙ ℝ Vec → ℙ ℝ Vec), IsProj g ∧
      (∀ p, g (aff p) = aff (s + turn p)) ∧ (∀ i, s + turn (q i) = q (i + 1)) ∧
      ∀ i, (fun p => s + turn p) '' segment ℝ (q i) (q (i + 1)) = segment ℝ (q (i + 1)) (q (i + 2)) := by
  have turned : ∀ q, IsSquare q → ∃ s : ℝ × ℝ, ∀ i, s + turn (q i) = q (i + 1) := by
    rintro _ ⟨p, u, -, rfl⟩
    refine ⟨p + u - turn p, fun i => ?_⟩
    fin_cases i <;> ext <;> simp [turn] <;> ring
  refine ⟨⟨fun l hl => ?_, fun l m hl hm hlm g hg h1 h2 => ?_, fun A B C _ => ?_,
    fun q hq g hg h => hq.general.eq_id finrank_vec hg (h 0) (h 1) (h 2) (h 3), fun q hq => ?_⟩,
    fun _ _ _ _ h g hg hA hB hC hD => h.eq_id finrank_vec hg hA hB hC hD,
    fun l m hl hm hlm => exists_general finrank_vec hl hm hlm, fun r hr => ?_, fun s hs => ?_,
    ⟨fun r s hr hs => ?_, ?_⟩, fun q hq => ?_⟩
  · obtain ⟨g, h1, h2, -, h3⟩ := exists_other finrank_vec two_ne_zero (by norm_num : (2 : ℝ) ≠ 1) hl
      (aff 0) isProj_id
    exact ⟨g, h1, h3, h2⟩
  · obtain ⟨A, hA, B, hB, C, hC, D, hD, h⟩ := exists_general finrank_vec hl hm hlm
    exact h.eq_id finrank_vec hg (h1 A hA.1) (h1 B hB.1) (h2 C hC.1) (h2 D hD.1)
  · obtain ⟨l, hl, hA, hB⟩ := exists_line finrank_vec A B
    obtain ⟨g, h1, h2, h3, h4⟩ := exists_other finrank_vec two_ne_zero (by norm_num : (2 : ℝ) ≠ 1) hl
      C isProj_id
    exact ⟨g, h1, ⟨h4 A hA, h4 B hB, h3⟩, h2⟩
  · obtain ⟨s, hs⟩ := turned q hq
    refine ⟨pmap (turnMap s), ⟨_, rfl⟩, ?_, fun e => ?_⟩
    · have h1 : pmap (turnMap s) ∘ aff ∘ q = (aff ∘ q) ∘ Equiv.addRight (1 : Fin 4) := by
        funext i
        simp [turn_aff, hs]
      rw [← Set.range_comp, ← Set.range_comp, h1, (Equiv.surjective _).range_comp]
    · have h1 := congrFun e (aff (q 0))
      rw [turn_aff, hs] at h1
      have h2 : q 1 = q 0 := aff_injective h1
      obtain ⟨p, u, hu, rfl⟩ := hq
      exact hu (by simpa using h2)
  · refine ⟨pmap (scaleMap r r hr hr), ⟨_, rfl⟩, scale_aff hr hr, fun d hd => ?_, fun h1 p => ?_⟩
    · exact ((isPt_dir d hd).pmap _).eq ((isPt_dir d hd).smul hr |> fun h => by
        convert h using 1
        ext <;> simp [scaleMap])
    · obtain ⟨x, y⟩ := p
      rw [scale_aff, aff_injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq, mul_left_eq_self₀,
        mul_left_eq_self₀]
      simp [h1]
  · refine ⟨pmap (shiftMap s), ⟨_, rfl⟩, shift_aff s, shift_dir s, fun p h => hs ?_⟩
    rw [shift_aff] at h
    simpa using aff_injective h
  · refine ⟨pmap (scaleMap r s hr hs), ⟨_, rfl⟩, scale_aff hr hs, ?_, ?_, ?_⟩
    · rw [scale_aff, mul_zero, mul_zero]
    · refine ((isPt_dir (1, 0) (by simp)).pmap _).eq ?_
      convert (isPt_dir (1, 0) (by simp)).smul hr using 1
      ext <;> simp [scaleMap]
    · refine ((isPt_dir (0, 1) (by simp)).pmap _).eq ?_
      convert (isPt_dir (0, 1) (by simp)).smul hs using 1
      ext <;> simp [scaleMap]
  · rw [onOneLine_iff finrank_vec (isPt_aff _) (isPt_dir _ _) (isPt_dir _ _), not_not, indep_three]
    intro r s t e
    simpa [Prod.ext_iff] using e
  · obtain ⟨s, hs⟩ := turned q hq
    refine ⟨s, pmap (turnMap s), ⟨_, rfl⟩, turn_aff s, hs, fun i => ?_⟩
    let G : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
      { toFun := fun p => s + turn p
        linear :=
          { toFun := turn
            map_add' := fun v w => by ext <;> simp [turn]; ring
            map_smul' := fun k w => by ext <;> simp [turn] }
        map_vadd' := fun p v => by ext <;> simp [turn] <;> ring }
    have h := image_segment ℝ G (q i) (q (i + 1))
    change (fun p => s + turn p) '' _ = segment ℝ (s + turn (q i)) (s + turn (q (i + 1))) at h
    rw [h, hs, hs, add_assoc]
    rfl

/-! ### Only the lines are promised -/

/-- Every bijection of `ℙ(W)` to itself that sends every line to a line is a projective map. -/
def OnlyProjective (K W : Type*) [Field K] [AddCommGroup W] [Module K W] : Prop :=
  ∀ f : ℙ K W → ℙ K W, Function.Bijective f → KeepsLines f → IsProj f

/-- If the field has no automorphism except the identity, this holds from dimension `2` on. -/
theorem onlyProjective_of_rigid {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (hW : 3 ≤ Module.rank K W) (h : ∀ σ : K ≃+* K, σ = RingEquiv.refl K) : OnlyProjective K W :=
  fun _ hb hl => Arche.Lessons.First.G1Infinity.LinesTwo.part_b hW h hb hl

section Coordinates
variable {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ)

/-- The automorphism `σ` applied to all coordinates of a vector. -/
def coords : (Fin n → K) →ₛₗ[(σ : K →+* K)] (Fin n → K) where
  toFun x i := σ (x i)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

theorem coords_bijective : Function.Bijective (coords σ n) :=
  ⟨fun _ _ e => funext fun i => σ.injective (congrFun e i), fun y =>
    ⟨fun i => σ.symm (y i), funext fun _ => σ.apply_symm_apply _⟩⟩

/-- The automorphism `σ` applied to all coordinates of a point. -/
def coordsMap : ℙ K (Fin n → K) → ℙ K (Fin n → K) :=
  Projectivization.map (coords σ n) (coords_bijective σ n).1

theorem isPt_coordsMap {P : ℙ K (Fin n → K)} {w : Fin n → K} (h : IsPt P w) :
    IsPt (coordsMap σ n P) (coords σ n w) := by
  obtain ⟨h0, rfl⟩ := h
  exact ⟨fun e => h0 ((coords_bijective σ n).1 (e.trans (map_zero _).symm)), rfl⟩

/-- If an automorphism is applied to all coordinates, lines go to lines. -/
theorem coordsMap_keeps : Function.Bijective (coordsMap σ n) ∧ KeepsLines (coordsMap σ n) := by
  have inj : Function.Injective (coordsMap σ n) := by
    intro P Q h
    obtain ⟨v, hv⟩ := IsPt.exists P
    obtain ⟨w, hw⟩ := IsPt.exists Q
    obtain ⟨c, hc, e⟩ := (isPt_coordsMap σ n hv).exists_smul (h ▸ isPt_coordsMap σ n hw)
    have h1 : w = σ.symm c • v := (coords_bijective σ n).1 (by
      rw [e, map_smulₛₗ]; simp)
    exact ((h1 ▸ hw).of_smul.eq hv).symm
  have lift : ∀ {y : Fin n → K} (hy : y ≠ 0), ∃ x, ∃ hx : x ≠ 0, coords σ n x = y ∧
      coordsMap σ n (.mk K x hx) = .mk K y hy := by
    intro y hy
    obtain ⟨x, rfl⟩ := (coords_bijective σ n).2 y
    have hx : x ≠ 0 := fun e => hy (by rw [e, map_zero])
    exact ⟨x, hx, rfl, rfl⟩
  refine ⟨⟨inj, fun Q => ?_⟩, ?_⟩
  · induction Q using Projectivization.ind with | h y hy =>
    obtain ⟨x, hx, -, h⟩ := lift hy
    exact ⟨_, h⟩
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨v, w, hi, hv, hw⟩ := exists_pair hU
    have hi' : LinearIndependent K ![coords σ n v, coords σ n w] := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      have h1 : σ.symm s • v + σ.symm t • w = 0 := (coords_bijective σ n).1 (by
        rw [map_add, map_smulₛₗ, map_smulₛₗ, map_zero, ← e]; simp)
      simpa using LinearIndependent.pair_iff.1 hi _ _ h1
    refine ⟨_, finrank_pair hi', Set.ext fun Q => ?_⟩
    induction Q using Projectivization.ind with | h y hy =>
    obtain ⟨x, hx, rfl, h⟩ := lift hy
    rw [← h, inj.mem_set_image, mk_mem_flat, h, mk_mem_flat, eq_span hU hi hv hw,
      Submodule.mem_span_pair, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨σ a, σ b, by rw [map_add, map_smulₛₗ, map_smulₛₗ]; rfl⟩
    · rintro ⟨a, b, e⟩
      refine ⟨σ.symm a, σ.symm b, (coords_bijective σ n).1 ?_⟩
      rw [← e, map_add, map_smulₛₗ, map_smulₛₗ]
      simp

/-- But if the automorphism is not the identity, no matrix does the same to all points. -/
theorem coordsMap_not_proj (hσ : σ ≠ RingEquiv.refl K) (n : ℕ) : ¬ IsProj (coordsMap σ (n + 2)) := by
  intro h
  let e : Fin (n + 2) → Fin (n + 2) → K := fun i => Pi.single i 1
  have he : ∀ i, coords σ (n + 2) (e i) = e i := fun i => by
    ext j
    by_cases hij : j = i <;> simp [coords, e, hij]
  have li : LinearIndependent K e := Pi.linearIndependent_single_one _ _
  have e0 : ∀ i, e i ≠ 0 := li.ne_zero
  have s0 : ∑ i, e i ≠ 0 := fun h => one_ne_zero (α := K)
    (Fintype.linearIndependent_iff.1 li (fun _ => 1) (by simpa using h) 0)
  have hs : IsPt (Projectivization.mk K _ s0) (∑ i, e i) := ⟨_, rfl⟩
  have hp : ∀ i, IsPt (Projectivization.mk K _ (e0 i)) (e i) := fun i => ⟨_, rfl⟩
  have hid : coordsMap σ (n + 2) = id := by
    refine Frame.ext (ι := Fin (n + 2)) (by simp) ⟨e, li, hp, hs⟩ h isProj_id (fun i => ?_) ?_
    · have := isPt_coordsMap σ _ (hp i)
      rw [he] at this
      exact this.eq (hp i)
    · have := isPt_coordsMap σ _ hs
      rw [map_sum, Finset.sum_congr rfl fun i _ => he i] at this
      exact this.eq hs
  refine hσ (RingEquiv.ext fun a => ?_)
  let w : Fin (n + 2) → K := fun i => if i = 0 then 1 else a
  have w0 : w ≠ 0 := fun h => by simpa [w] using congrFun h 0
  have hw : IsPt (Projectivization.mk K w w0) w := ⟨_, rfl⟩
  have h1 := isPt_coordsMap σ _ hw
  rw [hid] at h1
  obtain ⟨c, -, hc⟩ := hw.exists_smul h1
  have h2 := congrFun hc 0
  have h3 := congrFun hc 1
  simp only [coords, LinearMap.coe_mk, AddHom.coe_mk, w, Pi.smul_apply, smul_eq_mul] at h2 h3
  simp only [ite_true, map_one, mul_one] at h2
  simpa [← h2] using h3

/-- So a field with another automorphism does not have the property, in any dimension. -/
theorem not_onlyProjective (hσ : σ ≠ RingEquiv.refl K) (n : ℕ) :
    ¬ OnlyProjective K (Fin (n + 2) → K) := fun h =>
  coordsMap_not_proj σ hσ n (h _ (coordsMap_keeps σ _).1 (coordsMap_keeps σ _).2)

end Coordinates

/-- On a projective line every bijection fulfils the condition: there is only one line. -/
theorem keepsLines_of_line {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (hW : finrank K W = 2) {f : ℙ K W → ℙ K W} (hf : Function.Bijective f) : KeepsLines f := by
  have : FiniteDimensional K W := .of_finrank_pos (by omega)
  have all : ∀ s : Set (ℙ K W), IsLine K s ↔ s = Set.univ := by
    have h1 : flat (⊤ : Submodule K W) = Set.univ := Set.eq_univ_of_forall fun p => le_top (a := p.submodule)
    intro s
    constructor
    · rintro ⟨U, hU, rfl⟩
      rw [Submodule.eq_top_of_finrank_eq (hU.trans hW.symm), h1]
    · rintro rfl
      exact ⟨⊤, by rw [finrank_top, hW], h1.symm⟩
  intro s hs
  rw [all] at hs ⊢
  rw [hs, Set.image_univ, hf.2.range_eq]

/-- On the real projective line there is a bijection that is not a projective map: it exchanges two
points and leaves all others in their places. -/
theorem swap_not_proj : ∃ f : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ), Function.Bijective f ∧ ¬ IsProj f := by
  classical
  let p : ℝ → ℙ ℝ (Fin 2 → ℝ) := fun t => .mk ℝ ![1, t] fun h => by simpa using congrFun h 0
  have hp : Function.Injective p := by
    intro s t h
    have h1 : IsPt (p s) ![1, s] := ⟨_, rfl⟩
    have h2 : IsPt (p t) ![1, t] := ⟨_, rfl⟩
    obtain ⟨c, -, hc⟩ := (h ▸ h1 : IsPt (p t) _).exists_smul h2
    have h3 := congrFun hc 0
    have h4 := congrFun hc 1
    simp at h3 h4
    rw [h4, ← h3, one_mul]
  refine ⟨Equiv.swap (p 0) (p 1), Equiv.bijective _, fun h => ?_⟩
  have fix : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → Equiv.swap (p 0) (p 1) (p t) = p t := fun t h0 h1 =>
    Equiv.swap_apply_of_ne_of_ne (hp.ne h0) (hp.ne h1)
  have hf : Frame ![p 2, p 3] (p 4) := (frame_two (by simp) _ _ _).2
    ⟨hp.ne (by norm_num), hp.ne (by norm_num), hp.ne (by norm_num)⟩
  have hid : ⇑(Equiv.swap (p 0) (p 1)) = id := by
    refine Frame.ext (by simp) hf h isProj_id (fun i => ?_) (fix 4 (by norm_num) (by norm_num))
    fin_cases i
    exacts [fix 2 (by norm_num) (by norm_num), fix 3 (by norm_num) (by norm_num)]
  have := congrFun hid (p 0)
  rw [Equiv.swap_apply_left] at this
  exact one_ne_zero (hp this)

/-- In the field with `4` elements `x ↦ x²` is an automorphism, and it is not the identity. -/
theorem square_auto (K : Type*) [Field K] (hK : Nat.card K = 4) :
    ∃ σ : K ≃+* K, (∀ x, σ x = x ^ 2) ∧ σ ≠ RingEquiv.refl K := by
  have := Nat.finite_of_card_ne_zero (α := K) (by omega)
  have := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨n, hp', hn⟩ := FiniteField.card K p
  rw [← Nat.card_eq_fintype_card, hK] at hn
  have h2 : p = 2 := by
    have h1 : p ∣ 2 ^ 2 := by
      rw [show 2 ^ 2 = p ^ (n : ℕ) from hn]
      exact dvd_pow_self p n.ne_zero
    exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 (hp'.dvd_of_dvd_pow h1)
  subst h2
  have := Fact.mk Nat.prime_two
  let σ : K ≃+* K := RingEquiv.ofBijective (frobenius K 2)
    (Finite.injective_iff_bijective.1 (frobenius K 2).injective)
  refine ⟨σ, fun x => rfl, fun h => ?_⟩
  have h1 : ∀ x : K, x = 0 ∨ x = 1 := fun x => by
    have h3 : x ^ 2 = x := RingEquiv.congr_fun h x
    have h4 : x * (x - 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h4).imp id sub_eq_zero.1
  have h5 : (Set.univ : Set K) ⊆ {0, 1} := fun x _ => h1 x
  have h6 := Set.ncard_le_ncard h5
  rw [Set.ncard_univ, hK, Set.ncard_pair zero_ne_one] at h6
  omega

/-- `must-it-be-projective`. A bijection that sends every line to a line must be projective for the plane
over the real numbers and the space of dimension `3` over the rational numbers. It need not be for the
line over the real numbers, the plane over the complex numbers, and the plane over any field with `4`
elements (there is one).
Then the explanation. For every field and from dimension `2` on, each such map comes from a map `g` of
vectors that is linear up to an automorphism `σ` of the field. The real and the rational numbers have
only the identity as an automorphism. The conjugation is an automorphism of the complex numbers and
`x ↦ x²` one of each field with `4` elements, and neither is the identity. If such an automorphism is
applied to all coordinates, the map is a bijection and sends lines to lines, but it is not projective.
On a projective line over any field every bijection fulfils the condition; over the real numbers some
bijection is not projective. -/
theorem must_it_be_projective :
    (OnlyProjective ℝ (Fin 3 → ℝ) ∧ ¬ OnlyProjective ℝ (Fin 2 → ℝ) ∧ ¬ OnlyProjective ℂ (Fin 3 → ℂ) ∧
      OnlyProjective ℚ (Fin 4 → ℚ) ∧
      (∀ (K : Type*) [Field K], Nat.card K = 4 → ¬ OnlyProjective K (Fin 3 → K)) ∧
      Nat.card (GaloisField 2 2) = 4) ∧
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], 3 ≤ Module.rank K W →
      ∀ f : ℙ K W → ℙ K W, Function.Bijective f → KeepsLines f →
        ∃ (σ : K ≃+* K) (g : W → W), Function.Bijective g ∧ (∀ v w, g (v + w) = g v + g w) ∧
          (∀ (a : K) v, g (a • v) = σ a • g v) ∧ ∀ P w, IsPt P w → IsPt (f P) (g w)) ∧
    ((∀ σ : ℝ ≃+* ℝ, σ = RingEquiv.refl ℝ) ∧ (∀ σ : ℚ ≃+* ℚ, σ = RingEquiv.refl ℚ) ∧
      (∃ σ : ℂ ≃+* ℂ, (∀ z, σ z = star z) ∧ σ ≠ RingEquiv.refl ℂ) ∧
      ∀ (K : Type*) [Field K], Nat.card K = 4 →
        ∃ σ : K ≃+* K, (∀ x, σ x = x ^ 2) ∧ σ ≠ RingEquiv.refl K) ∧
    (∀ (K : Type*) [Field K] (σ : K ≃+* K), σ ≠ RingEquiv.refl K →
      ∃ f : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K),
        (∀ P w, IsPt P w → IsPt (f P) fun i => σ (w i)) ∧
        Function.Bijective f ∧ KeepsLines f ∧ ¬ IsProj f) ∧
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W], finrank K W = 2 →
      ∀ f : ℙ K W → ℙ K W, Function.Bijective f → KeepsLines f) ∧
    ∃ f : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ), Function.Bijective f ∧ ¬ IsProj f := by
  have aq : ∀ σ : ℚ ≃+* ℚ, σ = RingEquiv.refl ℚ := fun σ => RingEquiv.ext fun q => by
    simp
  have ar := Arche.Lessons.First.G1Affine.LinesConverse.aut_real
  have ac : ∃ σ : ℂ ≃+* ℂ, (∀ z, σ z = star z) ∧ σ ≠ RingEquiv.refl ℂ := by
    refine ⟨starRingAut, fun z => rfl, fun h => ?_⟩
    have h1 : star Complex.I = Complex.I := RingEquiv.congr_fun h Complex.I
    have h2 := congrArg Complex.im h1
    norm_num at h2
  refine ⟨⟨onlyProjective_of_rigid (by simp) ar, fun h => ?_, ?_, onlyProjective_of_rigid (by
      rw [rank_fin_fun]; exact_mod_cast (by norm_num : 3 ≤ 4)) aq, fun K _ hK => ?_, ?_⟩,
    fun K W _ _ _ hW f hb hl => ?_, ⟨ar, aq, ac, fun K _ hK => square_auto K hK⟩,
    fun K _ σ hσ => ⟨coordsMap σ 3, fun P w h => isPt_coordsMap σ 3 h, (coordsMap_keeps σ 3).1,
      (coordsMap_keeps σ 3).2, coordsMap_not_proj σ hσ 1⟩,
    fun K W _ _ _ hW f hf => keepsLines_of_line hW hf, swap_not_proj⟩
  · obtain ⟨f, hb, hf⟩ := swap_not_proj
    exact hf (h f hb (keepsLines_of_line (by simp) hb))
  · obtain ⟨σ, -, hσ⟩ := ac
    exact not_onlyProjective σ hσ 1
  · obtain ⟨σ, -, hσ⟩ := square_auto K hK
    exact not_onlyProjective σ hσ 1
  · rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  · obtain ⟨σ, g, h1, h2, h3, h4⟩ := Arche.Lessons.First.G1Infinity.LinesTwo.part_a hW hb hl
    refine ⟨σ, g, h1, h2, h3, ?_⟩
    rintro _ w ⟨hw, rfl⟩
    exact h4 w hw

/-- Over the real numbers a bijection of a projective plane that sends lines to lines is projective. -/
theorem onlyProjective_plane {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : finrank ℝ W = 3) :
    OnlyProjective ℝ W := by
  have : FiniteDimensional ℝ W := .of_finrank_pos (by omega)
  exact onlyProjective_of_rigid (by rw [← finrank_eq_rank, hW]; rfl)
    Arche.Lessons.First.G1Affine.LinesConverse.aut_real

/-- `fixed-corners`, answer yes: a bijection of the real projective plane that sends every line to a line
and fixes the four corners of a square is the identity. The steps of the explanation: over the real
numbers each bijection of a projective plane that sends lines to lines is a projective map, no three of
the four corners lie on one line, and the identity is the only projective map that fixes them. -/
theorem fixed_corners :
    (∀ q, IsSquare q → ∀ f : ℙ ℝ Vec → ℙ ℝ Vec, Function.Bijective f → KeepsLines f →
      (∀ i, f (aff (q i)) = aff (q i)) → f = id) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℝ W], finrank ℝ W = 3 → OnlyProjective ℝ W) ∧
    (∀ q, IsSquare q → General (aff (q 0)) (aff (q 1)) (aff (q 2)) (aff (q 3))) ∧
    ∀ q, IsSquare q → ∀ g : ℙ ℝ Vec → ℙ ℝ Vec,
      (IsProj g ∧ ∀ i, g (aff (q i)) = aff (q i)) ↔ g = id := by
  refine ⟨fun q hq f hb hl h => ?_, fun W _ _ hW => onlyProjective_plane hW, fun q hq => hq.general, fun q hq g => ⟨fun ⟨hg, h⟩ => ?_, ?_⟩⟩
  · have hf : IsProj f := onlyProjective_plane finrank_vec f hb hl
    exact hq.general.eq_id finrank_vec hf (h 0) (h 1) (h 2) (h 3)
  · exact hq.general.eq_id finrank_vec hg (h 0) (h 1) (h 2) (h 3)
  · rintro rfl
    exact ⟨isProj_id, fun _ => rfl⟩

end Arche.Drills.Items.BoatInThePainting
