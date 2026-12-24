import Mathlib
import Arche.Lessons.Singular.CellPairs
import Arche.Lessons.Singular.Layer
import Arche.Lessons.Simplicial.Euler

/-! The cellular complex and its homology: top.cells.homology.proof, Steps 1, 2, 3 and the first
half of Step 5. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.CellChains
open Pairs Chains CellPairs Function Set
open Arche.Lessons.Cells.Complex (CW D D_le)
open Arche.Lessons.Singular.Homotopy (mapRel_comp)
open Arche.Lessons.Simplicial.Euler (alt cancel)
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (C : CW.{0,0} X)

lemma sub_hom {M : Type} [AddCommGroup M] (h : ∀ x : M, x = 0) : Subsingleton M :=
  ⟨fun x y => (h x).trans (h y).symm⟩

variable (R) in
/-- The chains of the skeleton `X^(m-1)`. -/
abbrev sk (m : ℕ) : Sub (Sing R X) := within R (C.sk m)
lemma sk_mono {m l : ℕ} (h : m ≤ l) : sk R C m ≤ sk R C l := Small.within_mono (C.sk_mono h)
lemma sk_zero : C.sk 0 = ∅ := eq_empty_of_forall_notMem fun _ ⟨_,h,_⟩ => Nat.not_lt_zero _ h

/-! ### Part (a) -/
/-- `Φ_*` from the homology of `(D^n,S^(n-1))` to that of `(X^n,X^(n-1))`. -/
def char {n : ℕ} (e : C.Cell n) (k : ℕ) :
    HRel R (D n) (bor n) k →ₗ[R] H (sk R C (n+1)) (sk R C n) (k+1) :=
  map (push R (C.Φ e)) (P := all _) (P' := sk R C (n+1)) (Q := within R (bor n)) (Q' := sk R C n)
    (fun k x _ => by
      have := push_into (R := R) (C.Φ e) (A := univ) (B := C.sk (n+1)) (fun z _ => C.Φ_sk e z) k x
      refine this ?_
      exact (Finsupp.mem_supported R _).mpr fun _ _ _ => trivial)
    (push_into _ fun z hz => C.border_sk e z hz) (k+1)

/-- The homology of the pair is the direct sum over the cells. -/
theorem cells (n k : ℕ) : Bijective (Finsupp.lsum ℕ (R := R) fun e : C.Cell n => char (R := R) C e k) := by
  have a := partA (R := R) C n k
  have b := sub_bij (R := R) (S := C.sk (n+1)) (A := low C n) (B := C.sk n) (fun x h => h)
    (fun x h => ⟨C.sk_mono n.le_succ h,h⟩) (k+1)
  convert b.comp a using 1
  refine congrArg DFunLike.coe (?_ : _ = LinearMap.comp (map (push R (val (C.sk (n+1))))
    (val_into (C.sk (n+1))) (push_into (A := low C n) (B := C.sk n) _ fun x h => h) (k+1))
    (Finsupp.lsum ℕ (R := R) fun e : C.Cell n => chs R C n e k))
  refine Finsupp.lhom_ext fun e x => ?_
  rw [LinearMap.comp_apply,Finsupp.lsum_single,Finsupp.lsum_single]
  obtain ⟨z,hz,rfl⟩ := rep x
  exact Small.cls_congr _ _ (push_comp (val (C.sk (n+1))) (ch C n e) (k+1) z).symm

lemma bor_eq (n : ℕ) : (Subtype.val ⁻¹' Excision.Sph n : Set (Excision.Ball n)) = bor n := by
  ext z; simp
lemma ball (n : ℕ) : Nonempty (HRel R (D n) (bor n) n ≃ₗ[R] R) ∧
    ∀ k, k ≠ n → Subsingleton (HRel R (D n) (bor n) k) := bor_eq n ▸ Excision.ball_pair n

/-- The homology of `(X^n,X^(n-1))` is `0` outside the degree `n`. -/
theorem off {n k : ℕ} (h : k ≠ n) : Subsingleton (H (sk R C (n+1)) (sk R C n) (k+1)) := by
  have := (ball (R := R) n).2 k h
  exact (cells (R := R) C n k).2.subsingleton

variable (R) in
/-- The cellular chains `H_n(X^n,X^(n-1))`. -/
abbrev Cel (n : ℕ) := H (sk R C (n+1)) (sk R C n) (n+1)

/-- For a generator of `H_n(D^n,S^(n-1))` its images are a basis. -/
theorem cell_basis (n : ℕ) (γ : R ≃ₗ[R] HRel R (D n) (bor n) n) :
    ∃ b : Module.Basis (C.Cell n) R (Cel R C n), ∀ e, b e = char C e n (γ 1) := by
  let f : (C.Cell n →₀ R) ≃ₗ[R] Cel R C n := (Finsupp.mapRange.linearEquiv γ).trans
    (LinearEquiv.ofBijective _ (cells (R := R) C n n))
  refine ⟨.ofRepr f.symm,fun e => ?_⟩
  rw [Module.Basis.coe_ofRepr,LinearEquiv.symm_symm]
  change Finsupp.lsum ℕ (R := R) (fun e : C.Cell n => char (R := R) C e n)
    (Finsupp.mapRange.linearEquiv γ (Finsupp.single e 1)) = _
  rw [Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single,Finsupp.lsum_single]

/-! ### Step 2 -/
/-- `H_k(X^(m-1)) = 0` for `k ≥ m`. -/
lemma above (m k : ℕ) (h : m ≤ k) : Subsingleton (H (sk R C m) (sk R C 0) (k+1)) := by
  induction m with
  | zero => exact Layer.none_left le_rfl
  | succ m ih =>
    have a := ih (by omega)
    have b := off (R := R) C (n := m) (k := k) (by omega)
    refine sub_hom fun x => ?_
    obtain ⟨y,rfl⟩ := (exact_mid (sk_mono (R := R) C m.le_succ) (sk_mono C m.zero_le) (k+1) x).mp
      (b.elim _ _)
    rw [a.elim y 0,map_zero]
lemma stage {m k : ℕ} (h : k+2 ≤ m) : Bijective (inc (sk_mono (R := R) C m.le_succ)
    (le_refl (sk R C 0)) (k+1)) := by
  have a := off (R := R) C (n := m) (k := k+1) (by omega)
  have b := off (R := R) C (n := m) (k := k) (by omega)
  have g := sk_mono (R := R) C m.le_succ
  have l := sk_mono (R := R) C m.zero_le
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := (exact_left g l (k+1) x).mp hx
    rw [a.elim y 0,map_zero]
  · exact fun x => (exact_mid g l (k+1) x).mp (b.elim _ _)
lemma stages {m k N : ℕ} (h : k+2 ≤ m) (hN : m ≤ N) : Bijective (inc (sk_mono (R := R) C hN)
    (le_refl (sk R C 0)) (k+1)) := by
  induction N,hN using Nat.le_induction with
  | base => exact Small.inc_id _ _ _
  | succ N hN ih =>
    convert (stage (R := R) C (m := N) (k := k) (by omega)).comp ih using 1
    funext x; obtain ⟨z,hz,rfl⟩ := rep x; rfl

/-- A chain uses finitely many simplices, and their images are compact. -/
lemma finite_chain (k : ℕ) (x : C(Δ k,X) →₀ R) : ∃ N, ∀ M, N ≤ M → x ∈ (sk R C M).S k := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,fun _ _ => Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨N,h⟩ := hx
    obtain ⟨N',h'⟩ := hy
    exact ⟨max N N',fun M hM => Submodule.add_mem _ (h M (by omega)) (h' M (by omega))⟩
  | single σ r =>
    obtain ⟨N,h⟩ := Arche.Lessons.Cells.Skeleton.compact_skeleton C (isCompact_range σ.continuous)
    exact ⟨N+1,fun M hM => Finsupp.single_mem_supported R _ fun t => C.sk_mono hM (h ⟨t,rfl⟩)⟩

/-- `H_k(X^(m-1)) ≅ H_k(X)` for `k + 2 ≤ m`. -/
lemma whole {m k : ℕ} (h : k+2 ≤ m) : Bijective (inc (le_all (sk R C m))
    (le_refl (sk R C 0)) (k+1)) := by
  have g : ∀ {N} (hN : m ≤ N), ∀ x, inc (le_all (sk R C N)) (le_refl (sk R C 0)) (k+1)
      (inc (sk_mono (R := R) C hN) (le_refl (sk R C 0)) (k+1) x) =
        inc (le_all (sk R C m)) (le_refl (sk R C 0)) (k+1) x := fun hN x => by
    obtain ⟨z,hz,rfl⟩ := rep x; rfl
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨y,_,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp hx)
    obtain ⟨N,hN⟩ := finite_chain C _ y
    refine (stages C h (le_max_left m N)).1 ?_
    rw [map_zero]
    exact (cls_zero _).mpr (mem_B.mpr ⟨y,hN _ (le_max_right _ _),q,hq,e⟩)
  · intro x
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨N,hN⟩ := finite_chain C _ z
    obtain ⟨y,hy⟩ := (stages (R := R) C h (le_max_left m N)).2
      (cls (z := z) ⟨hN _ (le_max_right _ _),hz.2⟩)
    refine ⟨y,?_⟩
    rw [← g (le_max_left m N) y,hy]; rfl

/-! ### Step 3 -/
variable (R) in
/-- The connecting map `H_(n+1)(X^(n+1),X^n) → H_n(X^n)`. -/
abbrev par (n : ℕ) : Cel R C (n+1) →ₗ[R] H (sk R C (n+1)) (sk R C 0) (n+1) :=
  con (sk_mono C (n+1).le_succ) (sk_mono C (n+1).zero_le) (n+1)
variable (R) in
/-- The natural map `H_n(X^n) → H_n(X^n,X^(n-1))`. -/
abbrev nat (n : ℕ) : H (sk R C (n+1)) (sk R C 0) (n+1) →ₗ[R] Cel R C n :=
  inc (le_refl _) (sk_mono C n.zero_le) (n+1)
variable (R) in
/-- The boundary of the cellular complex. -/
def dc (n : ℕ) : Cel R C (n+1) →ₗ[R] Cel R C n := nat R C n ∘ₗ par R C n
variable (R) in
/-- The cycles; all chains in the degree `0`. -/
def Zc : ∀ n, Submodule R (Cel R C n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (dc R C n)

lemma par_nat (n : ℕ) (x) : par R C n (nat R C (n+1) x) = 0 :=
  (exact_right (sk_mono (R := R) C (n+1).le_succ) (sk_mono C (n+1).zero_le) (n+1) _).mpr ⟨x,rfl⟩
theorem dc_dc (n : ℕ) (x) : dc R C n (dc R C (n+1) x) = 0 := by
  change nat R C n (par R C n (nat R C (n+1) _)) = 0
  rw [par_nat,map_zero]
lemma nat_inj (n : ℕ) : Injective (nat R C n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (exact_mid (sk_mono (R := R) C n.le_succ) (sk_mono C n.zero_le) (n+1) x).mp hx
  rw [(above (R := R) C n n le_rfl).elim y 0,map_zero]
lemma nat_range (n : ℕ) : LinearMap.range (nat R C n) = Zc R C n := by
  cases n with
  | zero =>
    refine LinearMap.range_eq_top.mpr fun x => ⟨x,?_⟩
    obtain ⟨z,hz,rfl⟩ := rep x; rfl
  | succ n =>
    ext x
    refine Iff.trans (exact_right (sk_mono (R := R) C (n+1).le_succ)
      (sk_mono C (n+1).zero_le) (n+1) x).symm ?_
    change par R C n x = 0 ↔ nat R C n (par R C n x) = 0
    exact ⟨fun h => by rw [h,map_zero],fun h => nat_inj C n (h.trans (map_zero _).symm)⟩

/-- Part (b): the homology of the cellular complex. -/
theorem homology (n : ℕ) : Nonempty ((Zc R C n ⧸ (LinearMap.range (dc R C n)).comap (Zc R C n).subtype)
    ≃ₗ[R] HAbs R X n) := by
  let j : H (sk R C (n+1)) (sk R C 0) (n+1) ≃ₗ[R] Zc R C n :=
    (LinearEquiv.ofInjective _ (nat_inj C n)).trans (LinearEquiv.ofEq _ _ (nat_range C n))
  let t : H (sk R C (n+1)) (sk R C 0) (n+1) →ₗ[R] H (all (Sing R X)) (sk R C 0) (n+1) :=
    inc (le_all _) (le_refl _) (n+1)
  let s : H (sk R C (n+1)) (sk R C 0) (n+1) →ₗ[R] H (sk R C (n+2)) (sk R C 0) (n+1) :=
    inc (sk_mono C (n+1).le_succ) (le_refl _) (n+1)
  have w := whole (R := R) C (m := n+2) (k := n) le_rfl
  have ts (x) : t x = inc (le_all (sk R C (n+2))) (le_refl (sk R C 0)) (n+1) (s x) := by
    obtain ⟨z,hz,rfl⟩ := rep x; rfl
  have surj : Surjective t := fun y => by
    obtain ⟨y,rfl⟩ := w.2 y
    have := off (R := R) C (n := n+1) (k := n) (by omega)
    obtain ⟨x,rfl⟩ := (exact_mid (sk_mono (R := R) C (n+1).le_succ)
      (sk_mono C (n+1).zero_le) (n+1) y).mp (this.elim _ _)
    exact ⟨x,ts x⟩
  have ker : LinearMap.ker t = LinearMap.range (par R C n) := by
    ext x
    rw [LinearMap.mem_ker,ts]
    refine Iff.trans ⟨fun h => w.1 (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩ ?_
    exact exact_left (sk_mono (R := R) C (n+1).le_succ) (sk_mono C (n+1).zero_le) (n+1) x
  have im : (LinearMap.range (par R C n)).map j.toLinearMap =
      (LinearMap.range (dc R C n)).comap (Zc R C n).subtype := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩; exact ⟨y,rfl⟩
    · rintro ⟨y,hy⟩; exact ⟨_,⟨y,rfl⟩,Subtype.ext hy⟩
  have e := ((Submodule.Quotient.equiv _ _ j im).symm.trans (Submodule.quotEquivOfEq _ _ ker.symm)).trans
    (t.quotKerEquivOfSurjective surj)
  have z : HAbs R X n = H (all (Sing R X)) (sk R C 0) (n+1) := by
    unfold HAbs HRel sk; rw [sk_zero]
  have go : ∀ A : Set X, A = ∅ → (((Zc R C n ⧸ (LinearMap.range (dc R C n)).comap (Zc R C n).subtype)
      ≃ₗ[R] H (all (Sing R X)) (within R A) (n+1))) → Nonempty ((Zc R C n ⧸
        (LinearMap.range (dc R C n)).comap (Zc R C n).subtype) ≃ₗ[R] HAbs R X n) := by
    rintro _ rfl e; exact ⟨e⟩
  exact go _ (sk_zero C) e

/-! ### Part (d) -/
section field
open Module
variable {F : Type} [Field F] [∀ n, Finite (C.Cell n)]
lemma fin_basis (n : ℕ) : ∃ _ : Module.Basis (C.Cell n) F (Cel F C n), True :=
  ⟨(cell_basis (R := F) C n (ball n).1.some.symm).choose,trivial⟩
lemma fin_dim (n : ℕ) : Module.Finite F (Cel F C n) := by
  obtain ⟨b,_⟩ := fin_basis (F := F) C n; exact Module.Finite.of_basis b
lemma dim_cel (n : ℕ) : finrank F (Cel F C n) = Nat.card (C.Cell n) := by
  obtain ⟨b,_⟩ := fin_basis (F := F) C n; exact finrank_eq_nat_card_basis b
/-- The dimension of the boundaries in the degree `n - 1`. -/
def bdim (F : Type) [Field F] : ℕ → ℕ
  | 0 => 0
  | n+1 => finrank F (LinearMap.range (dc F C n))
lemma dim_step (n : ℕ) : Nat.card (C.Cell n) = bdim C F (n+1) + finrank F (HAbs F X n) + bdim C F n := by
  have := fun n => fin_dim (F := F) C n
  obtain ⟨e⟩ := homology (R := F) C n
  have le : LinearMap.range (dc F C n) ≤ Zc F C n := by
    cases n with
    | zero => exact le_top
    | succ n => rintro _ ⟨x,rfl⟩; exact dc_dc C n x
  have a := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (dc F C n)).comap (Zc F C n).subtype)
  rw [e.finrank_eq,(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at a
  have b : finrank F (Zc F C n) + bdim C F n = Nat.card (C.Cell n) := by
    rw [← dim_cel (F := F) C n]
    cases n with
    | zero => exact finrank_top F _
    | succ n =>
      rw [add_comm]
      exact LinearMap.finrank_range_add_finrank_ker (dc F C n)
  change _ + bdim C F (n+1) = _ at a
  omega
theorem partD (N : ℕ) (h : ∀ n, N ≤ n → IsEmpty (C.Cell n)) :
    (∀ n, finrank F (HAbs F X n) ≤ Nat.card (C.Cell n)) ∧
    ∑ n ∈ Finset.range N, (-1:ℤ)^n * Nat.card (C.Cell n) =
      ∑ n ∈ Finset.range N, (-1:ℤ)^n * finrank F (HAbs F X n) := by
  refine ⟨fun n => by have := dim_step (F := F) C n; omega,?_⟩
  refine cancel N (fun n => (Nat.card (C.Cell n) : ℤ)) (fun n => (finrank F (HAbs F X n) : ℤ))
    (fun n => (bdim C F n : ℤ)) (fun n => by exact_mod_cast dim_step C n) rfl ?_
  have := h N le_rfl
  have := dim_step (F := F) C N
  rw [Nat.card_of_isEmpty] at this
  exact_mod_cast (by omega : bdim C F N = 0)
end field
end Arche.Lessons.Singular.CellChains
