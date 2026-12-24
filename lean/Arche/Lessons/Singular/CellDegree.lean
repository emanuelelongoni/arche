import Mathlib
import Arche.Lessons.Singular.CellChains

/-! The boundary of the cellular complex and degrees: top.cells.homology.proof, Step 4. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.CellDegree
open Pairs Chains CellPairs CellChains Function Set Topology
open Arche.Lessons.Cells.Complex (CW D D_le)
open Arche.Lessons.Singular.Homotopy (mapRel_comp mapRed_comp)
open Arche.Lessons.Singular.Excision (Sph Eu cn tl norm_cn tl_cn smul_cn cn_tl)
variable {R : Type} [CommRing R]

/-- A Hausdorff space with finitely many cells is a CW complex. -/
def finiteCW (X : Type) [TopologicalSpace X] [T2Space X] (Cell : ℕ → Type)
    [Finite (Σ n, Cell n)] (Φ : ∀ {n}, Cell n → C(D n,X))
    (cover : ∀ x, ∃ c : (Σ n, Cell n), ∃ z : D c.1, ‖z.1‖ < 1 ∧ Φ c.2 z = x)
    (inj : ∀ (c c' : Σ n, Cell n) (z : D c.1) (z' : D c'.1), ‖z.1‖ < 1 → ‖z'.1‖ < 1 →
      Φ c.2 z = Φ c'.2 z' → (⟨c,z⟩ : Σ c : (Σ n, Cell n), D c.1) = ⟨c',z'⟩)
    (border : ∀ {n} (e : Cell n) (z : D n), ‖z.1‖ = 1 →
      ∃ c : (Σ n, Cell n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Φ c.2 w = Φ e z) : CW.{0,0} X where
  Cell := Cell
  Φ := Φ
  cover := cover
  inj := inj
  border := border
  closed_attach := fun n A h₁ h₂ => by
    have : A = ⋃ c : {c : (Σ n, Cell n) // c.1 < n}, Φ c.1.2 '' (Φ c.1.2 ⁻¹' A) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨c,hc,w,_,rfl⟩ := h₁ x hx
        exact ⟨⟨c,hc⟩,w,hx,rfl⟩
      · rintro ⟨c,w,hw,rfl⟩; exact hw
    rw [this]
    exact isClosed_iUnion_of_finite fun c =>
      ((h₂ c.1.1 c.2 c.1.2).isCompact.image (Φ c.1.2).continuous).isClosed
  closed_union := fun A h => by
    obtain ⟨N,hN⟩ := (Set.finite_range fun c : (Σ n, Cell n) => c.1).bddAbove
    convert h (N+1) using 1
    refine (inter_eq_left.mpr fun x _ => ?_).symm
    obtain ⟨c,z,hz,e⟩ := cover x
    exact ⟨c,Nat.lt_succ_of_le (hN ⟨c,rfl⟩),z,hz,e⟩

/-! ### The sphere as a ball with its border shrunk to a point -/
/-- `D^m/S^(m-1) → S^m`: a continuous map onto the sphere that sends the border to one point and is
injective on the open ball otherwise. -/
structure Shrink (m : ℕ) where
  κ : C(D m,Sph (m+1))
  p : Sph (m+1)
  onto : Surjective κ
  border : ∀ z, κ z = p ↔ ‖z.1‖ = 1
  inj : ∀ z z', ‖z.1‖ < 1 → ‖z'.1‖ < 1 → κ z = κ z' → z = z'

/-- Such a map exists for `m ≥ 1`. -/
theorem shrink_exists (m : ℕ) (hm : 1 ≤ m) : Nonempty (Shrink m) := by
  have rt (z : D m) : 0 ≤ 1 - ‖z.1‖^2 := by
    have := D_le z; nlinarith [norm_nonneg z.1]
  have key (z : D m) : cn (2*‖z.1‖^2-1) ((2*√(1-‖z.1‖^2)) • z.1) ∈ Sph (m+1) := by
    rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_cn,norm_smul,
      Real.norm_of_nonneg (by positivity),mul_pow,mul_pow,Real.sq_sqrt (rt z)]
    ring
  have fst (h h' : ℝ) (y y' : Eu m) (e : cn h y = cn h' y') : h = h' ∧ y = y' := by
    refine ⟨?_,by rw [← tl_cn h y,e,tl_cn]⟩
    have := congrArg (fun x : Eu (m+1) => x.ofLp 0) e
    simpa [cn] using this
  have rad (z z' : D m) (h : 2*‖z.1‖^2-1 = 2*‖z'.1‖^2-1) : ‖z.1‖ = ‖z'.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  let i₀ : Fin m := ⟨0,hm⟩
  let one : D m := ⟨EuclideanSpace.single i₀ 1,by simp⟩
  have h1 : ‖one.1‖ = 1 := by simp [one]
  let κ : C(D m,Sph (m+1)) := ⟨fun z => ⟨_,key z⟩,Continuous.subtype_mk
    (Excision.continuous_cn.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) _⟩
  have at1 (z : D m) (h : ‖z.1‖ = 1) : (κ z).1 = cn 1 0 := by
    change cn _ _ = _
    rw [h]; norm_num
  refine ⟨⟨κ,κ one,fun x => ?_,fun z => ⟨fun h => ?_,fun h => ?_⟩,fun z z' h h' e => ?_⟩⟩
  · have hx : (x.1.ofLp 0)^2 + ‖tl x.1‖^2 = 1 := by
      rw [← norm_cn,cn_tl,mem_sphere_zero_iff_norm.mp x.2,one_pow]
    set a := x.1.ofLp 0
    set y := tl x.1
    have ha : a ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
    have ha' : -1 ≤ a := by nlinarith [sq_nonneg ‖y‖]
    rcases ha.lt_or_eq with h|h
    · set s := √((1-a)/2)
      have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs2 : s^2 = (1-a)/2 := Real.sq_sqrt (by linarith)
      have nz : ‖(2*s)⁻¹ • y‖^2 = (1+a)/2 := by
        rw [norm_smul,norm_inv,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,mul_pow,hs2]
        have : ‖y‖^2 = (1-a)*(1+a) := by linarith
        rw [this]
        have : 1 - a ≠ 0 := by linarith
        field_simp
      refine ⟨⟨(2*s)⁻¹ • y,mem_closedBall_zero_iff.mpr ?_⟩,Subtype.ext ?_⟩
      · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [nz]; linarith
      · change cn (2*‖(2*s)⁻¹ • y‖^2-1) ((2*√(1-‖(2*s)⁻¹ • y‖^2)) • (2*s)⁻¹ • y) = x.1
        rw [nz,show 1-(1+a)/2 = (1-a)/2 by ring,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,
          show 2*((1+a)/2)-1 = a by ring]
        exact cn_tl x.1
    · refine ⟨one,Subtype.ext ((at1 one h1).trans ?_)⟩
      have : y = 0 := by rw [h] at hx; simpa using hx
      rw [← cn_tl x.1]
      exact congrArg₂ cn h.symm this.symm
  · have := (fst _ _ _ _ (congrArg Subtype.val h)).1
    exact (rad z one this).trans h1
  · exact Subtype.ext ((at1 z h).trans (at1 one h1).symm)
  · obtain ⟨e₁,e₂⟩ := fst _ _ _ _ (congrArg Subtype.val e)
    have r := rad z z' e₁
    rw [r] at e₂
    have : 0 < 1 - ‖z'.1‖^2 := by nlinarith [norm_nonneg z'.1]
    exact Subtype.ext (smul_right_injective _ (by positivity : 2*√(1-‖z'.1‖^2) ≠ 0) e₂)

/-- The sphere with one cell of dimension `0` and one of dimension `m`. -/
def sphereCW {m : ℕ} (hm : 1 ≤ m) (s : Shrink m) : CW.{0,0} (Sph (m+1)) := by
  let Cell : ℕ → Type := fun k => PLift (k = 0) ⊕ PLift (k = m)
  have : Finite (Σ n, Cell n) := by
    refine Finite.of_injective (β := Bool) (fun c => c.2.isLeft) ?_
    rintro ⟨k,⟨⟨rfl⟩⟩|⟨⟨rfl⟩⟩⟩ ⟨k',⟨⟨rfl⟩⟩|⟨⟨rfl⟩⟩⟩ h <;> first | rfl | simp at h
  let Φ : ∀ {n}, Cell n → C(D n,Sph (m+1)) := fun {n} c => match c with
    | .inl _ => ContinuousMap.const _ s.p
    | .inr h => s.κ.comp ⟨fun z => (h.down ▸ z : D m),by obtain ⟨rfl⟩ := h; fun_prop⟩
  have point (z z' : D 0) : z = z' := Subtype.ext (Subsingleton.elim _ _)
  have zero (z : D 0) : ‖z.1‖ < 1 := by
    rw [Subsingleton.elim z.1 0,norm_zero]; exact one_pos
  refine finiteCW _ Cell Φ (fun x => ?_) ?_ ?_
  · obtain ⟨z,rfl⟩ := s.onto x
    rcases (D_le z).lt_or_eq with h|h
    · exact ⟨⟨m,.inr ⟨rfl⟩⟩,z,h,rfl⟩
    · exact ⟨⟨0,.inl ⟨rfl⟩⟩,⟨0,by simp⟩,zero _,((s.border z).mpr h).symm⟩
  · rintro ⟨k,⟨⟨rfl⟩⟩|⟨⟨rfl⟩⟩⟩ ⟨k',⟨⟨rfl⟩⟩|⟨⟨rfl⟩⟩⟩ z z' h h' e
    · rw [point z z']
    · exact absurd ((s.border z').mp e.symm) h'.ne
    · exact absurd ((s.border z).mp e) h.ne
    · rw [s.inj z z' h h' e]
  · rintro k (⟨⟨rfl⟩⟩|⟨⟨rfl⟩⟩) z h
    · exact absurd h (zero z).ne
    · exact ⟨⟨0,.inl ⟨rfl⟩⟩,hm,⟨0,by simp⟩,zero _,((s.border z).mpr h).symm⟩

lemma one_cell {X : Type} [TopologicalSpace X] (C : CW.{0,0} X) {m : ℕ} (e₀ : C.Cell m)
    (uni : ∀ e, e = e₀) (k : ℕ) : Bijective (char (R := R) C e₀ k) := by
  have b := cells (R := R) C m k
  constructor
  · intro x y h
    have := b.1 (a₁ := Finsupp.single e₀ x) (a₂ := Finsupp.single e₀ y) (by
      rw [Finsupp.lsum_single,Finsupp.lsum_single]; exact h)
    exact Finsupp.single_injective _ this
  · intro y
    obtain ⟨x,rfl⟩ := b.2 y
    refine ⟨x e₀,?_⟩
    have : x = Finsupp.single e₀ (x e₀) := by
      ext1 e; rw [uni e,Finsupp.single_eq_same]
    conv_rhs => rw [this,Finsupp.lsum_single]

/-- `κ` induces an isomorphism from `H(D^m,S^(m-1))` to `H(S^m,p)`. -/
lemma shrink_iso {m : ℕ} (hm : 1 ≤ m) (s : Shrink m) (k : ℕ) : Bijective (mapRel R s.κ
    (A := bor m) (B := {s.p}) (fun z hz => (s.border z).mpr hz) k) := by
  let C := sphereCW hm s
  have all : C.sk (m+1) = univ := eq_univ_of_forall fun x => by
    obtain ⟨z,rfl⟩ := s.onto x
    exact C.Φ_sk (n := m) (.inr ⟨rfl⟩) z
  have low : C.sk m = {s.p} := by
    ext x
    constructor
    · rintro ⟨⟨k,⟨⟨rfl⟩⟩|⟨⟨rfl⟩⟩⟩,h,z,_,rfl⟩
      · rfl
      · exact absurd h (lt_irrefl _)
    · rintro rfl
      exact ⟨⟨0,.inl ⟨rfl⟩⟩,hm,⟨0,by simp⟩,by simp,rfl⟩
  have uni : ∀ e : C.Cell m, e = .inr ⟨rfl⟩ := by
    rintro (⟨⟨h⟩⟩|⟨⟨h⟩⟩)
    · omega
    · rfl
  have c := one_cell (R := R) C (.inr ⟨rfl⟩) uni k
  -- Replace the skeletons by the sets they are.
  have go : ∀ (A B : Set (Sph (m+1))) (hA : A = univ) (hB : B = {s.p})
      (h₁ : Into (push R s.κ) (Pairs.all (Sing R (D m))) (within R A))
      (h₂ : Into (push R s.κ) (within R (bor m)) (within R B)),
      Bijective (map (push R s.κ) h₁ h₂ (k+1)) → Bijective (mapRel R s.κ
        (A := bor m) (B := {s.p}) (fun z hz => (s.border z).mpr hz) k) := by
    rintro _ _ rfl rfl h₁ h₂ h
    have t : within R (univ : Set (Sph (m+1))) ≤ Pairs.all _ := fun _ _ _ => trivial
    have t' : Pairs.all _ ≤ within R (univ : Set (Sph (m+1))) := fun _ _ _ =>
      (Finsupp.mem_supported R _).mpr fun _ _ _ => trivial
    have id : Bijective (inc t (le_refl (within R ({s.p} : Set (Sph (m+1))))) (k+1)) :=
      bijective_iff_has_inverse.mpr ⟨inc t' (le_refl _) (k+1),
        fun x => by obtain ⟨z,hz,rfl⟩ := rep x; rfl,fun x => by obtain ⟨z,hz,rfl⟩ := rep x; rfl⟩
    convert id.comp h using 1
    funext x; obtain ⟨z,hz,rfl⟩ := rep x; rfl
  exact go _ _ all low _ _ c

/-! ### The degree -/
section degree
variable {X : Type} [TopologicalSpace X] (C : CW.{0,0} X) {m : ℕ} (s : Shrink m)
open Classical in
/-- The map from `X^m` to the sphere that sends the complement of `e_β` to one point. -/
def pinch (β : C.Cell m) (x : W C m) : Sph (m+1) :=
  if h : ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = x then s.κ h.choose else s.p
lemma pinch_in (β : C.Cell m) (z : D m) : pinch C s β (ch C m β z) = s.κ z := by
  rcases (D_le z).lt_or_eq with h|h
  · have ex : ∃ w : D m, ‖w.1‖ < 1 ∧ ch C m β w = ch C m β z := ⟨z,h,rfl⟩
    rw [pinch,dite_eq_left ex]
    have q := op_inj C m (e := β) (e' := β) (z := ⟨ex.choose,ex.choose_spec.1.ne⟩) (z' := ⟨z,h.ne⟩)
      (Subtype.ext ex.choose_spec.2)
    exact congrArg s.κ (congrArg Subtype.val q.2)
  · rw [(s.border z).mpr h,pinch,dite_eq_right]
    rintro ⟨w,hw,e⟩
    exact hw.ne ((ch_low C m β w).mp (e ▸ (ch_low C m β z).mpr h))
lemma pinch_out {β : C.Cell m} {x : W C m} (h : ¬ ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = x) :
    pinch C s β x = s.p := dite_eq_right h
lemma pinch_low {β : C.Cell m} {x : W C m} (h : x ∈ low C m) : pinch C s β x = s.p :=
  pinch_out C s fun ⟨w,hw,e⟩ => hw.ne ((ch_low C m β w).mp (e ▸ h))
lemma pinch_other {β γ : C.Cell m} (h : γ ≠ β) (z : D m) : pinch C s β (ch C m γ z) = s.p := by
  rcases (D_le z).lt_or_eq with hz|hz
  · refine pinch_out C s fun ⟨w,hw,e⟩ => h ?_
    exact (op_inj C m (z := ⟨w,hw.ne⟩) (z' := ⟨z,hz.ne⟩) (Subtype.ext e)).1.symm
  · exact pinch_low C s ((ch_low C m γ z).mpr hz)
lemma continuous_pinch (β : C.Cell m) : Continuous (pinch C s β) := by
  refine continuous_iff_isClosed.mpr fun V hV => closed_W C m (fun k hk e => ?_) fun e => ?_
  · by_cases h : s.p ∈ V
    · have : {z : D k | ∃ h : C.Φ e z ∈ C.sk (m+1), (⟨_,h⟩ : W C m) ∈ pinch C s β ⁻¹' V} = univ :=
        eq_univ_of_forall fun z => ⟨C.sk_mono (by omega) (C.Φ_sk e z),by
          change pinch C s β _ ∈ V
          rw [pinch_low C s (C.sk_mono hk (C.Φ_sk e z))]; exact h⟩
      rw [this]; exact isClosed_univ
    · have : {z : D k | ∃ h : C.Φ e z ∈ C.sk (m+1), (⟨_,h⟩ : W C m) ∈ pinch C s β ⁻¹' V} = ∅ :=
        eq_empty_of_forall_notMem fun z ⟨q,hx⟩ => h (by
          change pinch C s β _ ∈ V at hx
          rwa [pinch_low C s (C.sk_mono hk (C.Φ_sk e z))] at hx)
      rw [this]; exact isClosed_empty
  · by_cases h : e = β
    · subst h
      have : ch C m e ⁻¹' (pinch C s e ⁻¹' V) = s.κ ⁻¹' V := by
        ext z; change pinch C s e (ch C m e z) ∈ V ↔ _; rw [pinch_in]; rfl
      rw [this]; exact hV.preimage s.κ.continuous
    · have : ch C m e ⁻¹' (pinch C s β ⁻¹' V) = (fun _ => s.p) ⁻¹' V := by
        ext z; change pinch C s β (ch C m e z) ∈ V ↔ _; rw [pinch_other C s h]; rfl
      rw [this]; exact hV.preimage continuous_const
/-- The same as a continuous map. -/
def pin (β : C.Cell m) : C(W C m,Sph (m+1)) := ⟨pinch C s β,continuous_pinch C s β⟩
/-- `X^m/(X^m ∖ e_β)` is the sphere: `pin` is a quotient map that identifies exactly the points
outside `e_β`. -/
theorem pin_quotient (β : C.Cell m) : IsQuotientMap (pin C s β) ∧ ∀ x y : W C m,
    pin C s β x = pin C s β y ↔ x = y ∨ ((¬ ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = x) ∧
      ¬ ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = y) := by
  constructor
  · have q : IsQuotientMap s.κ := s.κ.continuous.isClosedMap.isQuotientMap s.κ.continuous s.onto
    refine IsQuotientMap.of_comp (ch C m β).continuous (pin C s β).continuous ?_
    convert q using 1
    funext z; exact pinch_in C s β z
  · intro x y
    change pinch C s β x = pinch C s β y ↔ _
    constructor
    · intro h
      by_cases hx : ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = x <;>
        by_cases hy : ∃ z : D m, ‖z.1‖ < 1 ∧ ch C m β z = y
      · obtain ⟨z,hz,rfl⟩ := hx
        obtain ⟨w,hw,rfl⟩ := hy
        rw [pinch_in,pinch_in] at h
        exact .inl (by rw [s.inj z w hz hw h])
      · obtain ⟨z,hz,rfl⟩ := hx
        rw [pinch_in,pinch_out C s hy] at h
        exact absurd ((s.border z).mp h) hz.ne
      · obtain ⟨z,hz,rfl⟩ := hy
        rw [pinch_in,pinch_out C s hx] at h
        exact absurd ((s.border z).mp h.symm) hz.ne
      · exact .inr ⟨hx,hy⟩
    · rintro (rfl|⟨hx,hy⟩)
      · rfl
      · rw [pinch_out C s hx,pinch_out C s hy]

/-- The sphere in the ball. -/
def rim (m : ℕ) : C(Sph (m+1),D (m+1)) :=
  ⟨fun x => ⟨x.1,Metric.sphere_subset_closedBall x.2⟩,by fun_prop⟩
lemma rim_bor (x : Sph (m+1)) : rim m x ∈ bor (m+1) := mem_sphere_zero_iff_norm.mp x.2
/-- The attaching map `φ_α : S^m → X^m`. -/
def att (α : C.Cell (m+1)) : C(Sph (m+1),W C m) :=
  ⟨fun x => ⟨C.Φ α (rim m x),C.border_sk α _ (rim_bor x)⟩,by fun_prop⟩

/-- The coefficient at `e_β` is seen in the sphere. -/
lemma detect {γ : R ≃ₗ[R] HRel R (D m) (bor m) m} (b : Module.Basis (C.Cell m) R (Cel R C m))
    (hb : ∀ e, b e = char C e m (γ 1)) (β : C.Cell m) (y : HRel R (W C m) (low C m) m) :
    mapRel R (pin C s β) (A := low C m) (B := {s.p}) (fun _ h => pinch_low C s h) m y =
      b.repr (map (push R (val (C.sk (m+1)))) (val_into (C.sk (m+1)))
        (push_into (A := low C m) (B := C.sk m) _ fun _ h => h) (m+1) y) β •
        mapRel R s.κ (A := bor m) (B := {s.p}) (fun z hz => (s.border z).mpr hz) m (γ 1) := by
  classical
  obtain ⟨x,rfl⟩ := (partA (R := R) C m m).2 y
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero,FunLike.coe_zero,Pi.zero_apply,zero_smul]
  | add x x' h h' =>
    simp only [map_add,FunLike.coe_add,Pi.add_apply,add_smul]
    rw [h,h']
  | single e x =>
    obtain ⟨r,rfl⟩ := γ.surjective x
    have hr : γ r = r • γ 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [Finsupp.lsum_single]
    have h₁ : map (push R (val (C.sk (m+1)))) (val_into (C.sk (m+1)))
        (push_into (A := low C m) (B := C.sk m) _ fun x h => h) (m+1) (chs R C m e m (γ r)) =
        r • b e := by
      rw [hb,← map_smul,← hr]
      obtain ⟨z,hz,h⟩ := rep (γ r)
      rw [h]
      exact Small.cls_congr _ _ (push_comp (val (C.sk (m+1))) (ch C m e) (m+1) z)
    rw [h₁,map_smul,Module.Basis.repr_self,smul_apply,Finsupp.single_apply]
    have h₂ := mapRel_comp (R := R) (pin C s β) (ch C m e) (A := bor m) (B := low C m) (C := {s.p})
      (fun _ h => pinch_low C s h) (fun z hz => (ch_low C m e z).mpr hz) m (γ r)
    refine h₂.trans ?_
    split_ifs with h
    · subst h
      rw [smul_eq_mul,mul_one,← map_smul,← hr]
      obtain ⟨z,hz,h⟩ := rep (γ r)
      rw [h]
      refine Small.cls_congr _ _ (congrArg (fun q => (push R q).f (m+1) z) ?_)
      exact ContinuousMap.ext fun z => pinch_in C s _ z
    · rw [smul_zero,zero_smul]
      obtain ⟨z,hz,h'⟩ := rep (γ r)
      rw [h']
      refine (cls_zero _).mpr (Submodule.mem_sup_right ?_)
      refine push_into (R := R) ((pin C s β).comp (ch C m e)) (A := univ) (B := {s.p})
        (fun z _ => pinch_other C s (Ne.symm h) z) _ z ?_
      exact (Finsupp.mem_supported R _).mpr fun _ _ _ => trivial

lemma rim_surj (k : ℕ) (y) (hy : y ∈ (within R (bor (m+1))).S k) : ∃ x, psh R (rim m) k x = y := by
  refine supported_into (f := LinearMap.id) (S := LinearMap.range (psh R (rim m) k)) (fun σ hσ => ?_)
    y hy
  refine ⟨Finsupp.single ⟨fun t => ⟨(σ t).1,mem_sphere_zero_iff_norm.mpr (hσ t)⟩,by fun_prop⟩ 1,?_⟩
  rw [psh_single]; rfl
lemma rim_inj (k : ℕ) : Injective (psh R (rim m) k) :=
  Finsupp.mapDomain_injective fun σ τ h => by
    ext1 t
    exact Subtype.ext (congrArg (fun z : D (m+1) => z.1) (DFunLike.congr_fun h t))
/-- Part (c). For the generators `γ`, `γ'` and the identification `s` of `D^m/S^(m-1)` with the
sphere there is one sign `ε` for all complexes. -/
theorem partC {m : ℕ} (hm : 1 ≤ m) (s : Shrink m) (γ : ℤ ≃ₗ[ℤ] HRel ℤ (D m) (bor m) m)
    (γ' : ℤ ≃ₗ[ℤ] HRel ℤ (D (m+1)) (bor (m+1)) (m+1)) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (X : Type) [TopologicalSpace X] (C : CW.{0,0} X)
      (b : Module.Basis (C.Cell m) ℤ (Cel ℤ C m)), (∀ e, b e = char C e m (γ 1)) →
      ∀ (α : C.Cell (m+1)) (β : C.Cell m), ∃ c : ℤ,
        (∀ x, mapRed ℤ ((pin C s β).comp (att C α)) (m+1) x = c • x) ∧
        b.repr (dc ℤ C m (char C α (m+1) (γ' 1))) β = ε * c := by
  obtain ⟨(z : C(Δ (m+2),D (m+1)) →₀ ℤ),hz,gz⟩ := rep (γ' 1)
  -- The boundary of the chosen generator, as a cycle in the sphere.
  obtain ⟨w,hw⟩ := rim_surj (R := ℤ) (m := m) (m+1) (bd ℤ _ (m+1) z) hz.2
  have dw : bd ℤ _ m w = 0 := by
    apply rim_inj (R := ℤ) (m := m) m
    rw [map_zero,← psh_bd,hw,bdd]
  have hw' : w ∈ Z (all (Sing ℤ (Sph (m+1)))) (none _) (m+1) := ⟨trivial,dw⟩
  have gen (v : HRed ℤ (Sph (m+1)) (m+1)) : ∃ r : ℤ, v = r • cls (C := Sing ℤ (Sph (m+1))) hw' := by
    obtain ⟨(x : C(Δ (m+1),Sph (m+1)) →₀ ℤ),hx,rfl⟩ := rep v
    have dx : bd ℤ _ m x = 0 := hx.2
    have h0 : Subsingleton (HRed ℤ (D (m+1)) (m+1)) :=
      Excision.zero_of_convex (convex_closedBall (0 : Eu (m+1)) 1) ⟨0,by simp⟩ (.refl _) (m+1)
    have hx' : psh ℤ (rim m) (m+1) x ∈ Z (all (Sing ℤ (D (m+1)))) (none _) (m+1) :=
      ⟨trivial,by
        change bd ℤ _ m _ = 0
        rw [psh_bd,dx,map_zero]⟩
    obtain ⟨(u : C(Δ (m+2),D (m+1)) →₀ ℤ),_,(q : C(Δ (m+1),D (m+1)) →₀ ℤ),hq,e⟩ :=
      mem_B.mp ((cls_zero (C := Sing ℤ (D (m+1))) hx').mp (h0.elim _ _))
    obtain rfl : q = 0 := (Submodule.mem_bot ℤ).mp hq
    replace e : bd ℤ _ (m+1) u = psh ℤ (rim m) (m+1) x := (add_zero _).symm.trans e
    have hu : u ∈ Z (all (Sing ℤ (D (m+1)))) (within ℤ (bor (m+1))) (m+2) := by
      refine ⟨trivial,?_⟩
      change bd ℤ _ (m+1) u ∈ (within ℤ (bor (m+1))).S (m+1)
      rw [e]
      refine push_into (R := ℤ) (rim m) (A := univ) (fun x _ => rim_bor x) (m+1) x ?_
      exact (Finsupp.mem_supported ℤ _).mpr fun _ _ _ => trivial
    obtain ⟨r,hr⟩ := γ'.surjective (cls hu)
    have hr' : cls hu = cls (C := Sing ℤ (D (m+1))) (Submodule.smul_mem _ r hz) := by
      rw [← hr,show γ' r = r • γ' 1 by rw [← map_smul,smul_eq_mul,mul_one],gz]; rfl
    obtain ⟨(a : C(Δ (m+3),D (m+1)) →₀ ℤ),_,(b : C(Δ (m+2),D (m+1)) →₀ ℤ),hb,e'⟩ :=
      mem_B.mp ((cls_eq (C := Sing ℤ (D (m+1))) hu _).mp hr')
    replace e' : bd ℤ _ (m+2) a + b = u - r • z := e'
    obtain ⟨b,rfl⟩ := rim_surj (R := ℤ) (m := m) (m+2) b hb
    have f : bd ℤ _ (m+1) b = x - r • w := by
      apply rim_inj (R := ℤ) (m := m) (m+1)
      have := congrArg (bd ℤ _ (m+1)) e'
      rw [map_add,bdd,zero_add,psh_bd,map_sub,map_smul,e,← hw] at this
      rw [this,map_sub,map_smul]
    refine ⟨r,(cls_eq (C := Sing ℤ (Sph (m+1))) hx (Submodule.smul_mem _ r hw')).mpr
      (mem_B.mpr ⟨b,trivial,0,Submodule.zero_mem _,?_⟩)⟩
    exact (add_zero (M := C(Δ (m+1),Sph (m+1)) →₀ ℤ) _).trans f
  -- The passage from the sphere to the sphere with a point.
  let q : HRed ℤ (Sph (m+1)) (m+1) →ₗ[ℤ] HRel ℤ (Sph (m+1)) {s.p} m :=
    inc (le_refl _) (none_le _) (m+1)
  have qs : Surjective q := fun v => by
    have a : Subsingleton (H (within ℤ ({s.p} : Set (Sph (m+1)))) (none _) m) := by
      have := Homotopy.point (R := ℤ) (X := ({s.p} : Set (Sph (m+1)))) m
      exact (sub_bij_red (R := ℤ) ({s.p} : Set (Sph (m+1))) m).2.subsingleton
    exact (exact_right (P := all (Sing ℤ (Sph (m+1)))) (le_all (within ℤ {s.p})) (none_le _) m v).mp
      (a.elim _ _)
  let ω := mapRel ℤ s.κ (A := bor m) (B := {s.p}) (fun z hz => (s.border z).mpr hz) m (γ 1)
  let i := γ.trans (LinearEquiv.ofBijective _ (shrink_iso (R := ℤ) hm s m))
  have hi (r : ℤ) : i r = r • ω := by
    rw [show i r = r • i 1 by rw [← map_smul,smul_eq_mul,mul_one]]; rfl
  let ζ := cls (C := Sing ℤ (Sph (m+1))) hw'
  obtain ⟨ε,hε⟩ := i.surjective (q ζ)
  rw [hi] at hε
  have unit : ∃ r : ℤ, r * ε = 1 := by
    obtain ⟨v,hv⟩ := qs ω
    obtain ⟨r,rfl⟩ := gen v
    refine ⟨r,i.injective ?_⟩
    change q (r • ζ) = ω at hv
    rw [map_smul,← hε,smul_smul] at hv
    rw [hi,hi,one_smul,hv]
  refine ⟨ε,?_,fun X _ C b hb α β => ?_⟩
  · obtain ⟨r,hr⟩ := unit
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one r (by rw [mul_comm]; exact hr))
  let f := (pin C s β).comp (att C α)
  obtain ⟨c,hc⟩ := gen (mapRed ℤ f (m+1) ζ)
  refine ⟨c,fun x => ?_,?_⟩
  · obtain ⟨r,rfl⟩ := gen x
    rw [map_smul]
    exact (congrArg (r • ·) hc).trans (smul_comm _ _ _)
  let y : HRel ℤ (W C m) (low C m) m := cls (C := Sing ℤ (W C m)) (z := psh ℤ (att C α) (m+1) w)
    ⟨trivial,by
      change bd ℤ _ m (psh ℤ (att C α) (m+1) w) ∈ (within ℤ (low C m)).S m
      rw [psh_bd,dw,map_zero]; exact Submodule.zero_mem _⟩
  have h₁ : map (push ℤ (val (C.sk (m+1)))) (val_into (C.sk (m+1)))
      (push_into (A := low C m) (B := C.sk m) _ fun x h => h) (m+1) y =
      dc ℤ C m (char C α (m+1) (γ' 1)) := by
    rw [gz]
    refine Small.cls_congr _ _ ?_
    change psh ℤ _ (m+1) (psh ℤ _ (m+1) w) = bd ℤ _ (m+1) (psh ℤ (C.Φ α) (m+2) z)
    rw [psh_bd,← hw]
    exact (push_comp (val (C.sk (m+1))) (att C α) (m+1) w).trans
      (push_comp (C.Φ α) (rim m) (m+1) w).symm
  have h₂ := detect (R := ℤ) C s b hb β y
  rw [h₁] at h₂
  have h₃ : mapRel ℤ (pin C s β) (A := low C m) (B := {s.p}) (fun _ h => pinch_low C s h) m y =
      q (mapRed ℤ f (m+1) ζ) := Small.cls_congr _ _ (push_comp (pin C s β) (att C α) (m+1) w)
  rw [h₃,hc] at h₂
  change q (c • ζ) = _ • ω at h₂
  rw [map_smul,← hε,smul_smul] at h₂
  refine (i.injective ?_ : _ = _).trans (mul_comm c ε)
  exact ((hi _).trans h₂.symm).trans (hi _).symm
end degree
end Arche.Lessons.Singular.CellDegree
