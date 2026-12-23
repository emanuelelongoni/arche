import Mathlib
import Arche.Lessons.Haar.Unitary

noncomputable section
namespace Arche.Lessons.Haar.Orthogonality
open Matrix MeasureTheory Measure Representation
open scoped ComplexConjugate

variable {G n m : Type} [Group G] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
abbrev MatRep (G n : Type) [Group G] [Fintype n] [DecidableEq n] := G →* Matrix n n ℂ

def rep (ρ : MatRep G n) : Representation ℂ G (n → ℂ) where
  toFun g := toLin' (ρ g)
  map_one' := by rw [map_one,toLin'_one]; rfl
  map_mul' x y := by rw [map_mul,toLin'_mul]; rfl

variable [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
  (ρ : MatRep G n) (σ : MatRep G m)

def twist (a : Matrix n m ℂ) (x : G) := ρ x * a * σ x⁻¹
def avg (a : Matrix n m ℂ) : Matrix n m ℂ := of fun i k => ∫ x, twist ρ σ a x i k ∂μ

omit [IsProbabilityMeasure μ] in
lemma intertwines (hr : Continuous ρ) (hs : Continuous σ) (a : Matrix n m ℂ) (g : G) :
    avg μ ρ σ a * σ g = ρ g * avg μ ρ σ a := by
  have ct : Continuous (twist ρ σ a) :=
    (hr.matrix_mul continuous_const).matrix_mul (hs.comp continuous_inv)
  have int (i k) : Integrable (fun x => twist ρ σ a x i k) μ :=
    (ct.matrix_elem i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (x) : twist ρ σ a (g*x) * σ g = ρ g * twist ρ σ a x := by
    unfold twist
    simp only [map_mul,_root_.mul_inv_rev,Matrix.mul_assoc]
    rw [← map_mul,inv_mul_cancel,map_one,Matrix.mul_one]
  ext i k
  calc
    _ = ∫ x, (twist ρ σ a x * σ g) i k ∂μ := by
      simp only [Matrix.mul_apply,avg,of_apply]
      rw [integral_finsetSum _ (fun j _ => (int i j).mul_const (σ g j k))]
      simp_rw [integral_mul_const]
    _ = ∫ x, (ρ g * twist ρ σ a x) i k ∂μ := by
      rw [← integral_mul_left_eq_self (fun x => (twist ρ σ a x * σ g) i k) g]
      simp_rw [eq]
    _ = _ := by
      simp only [Matrix.mul_apply,avg,of_apply]
      rw [integral_finsetSum _ (fun j _ => (int j k).const_mul (ρ g i j))]
      simp_rw [integral_const_mul]

def inter (hr : Continuous ρ) (hs : Continuous σ) (a : Matrix n m ℂ) :
    IntertwiningMap (rep σ) (rep ρ) where
  toLinearMap := toLin' (avg μ ρ σ a)
  isIntertwining' g := by
    change _ ∘ₗ toLin' (σ g) = toLin' (ρ g) ∘ₗ _
    rw [← toLin'_mul,← toLin'_mul,intertwines μ ρ σ hr hs]

omit [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
lemma entry (hu : ∀ x, σ x⁻¹ = (σ x)ᴴ) (i j : n) (k l : m) :
    avg μ ρ σ (single j l 1) i k = ∫ x, ρ x i j * conj (σ x k l) ∂μ := by
  simp [avg,twist,hu,Matrix.mul_apply,Matrix.single,ite_and]

omit [IsProbabilityMeasure μ] in
/-- top.haar.orthogonality.proof (a). Average a matrix unit, then apply Schur. -/
theorem different (hr : Continuous ρ) (hs : Continuous σ) (hu : ∀ x, σ x⁻¹ = (σ x)ᴴ)
    [(rep ρ).IsIrreducible] [(rep σ).IsIrreducible]
    [IsEmpty (Representation.Equiv (rep σ) (rep ρ))] (i j : n) (k l : m) :
    (∫ x, ρ x i j * conj (σ x k l) ∂μ) = 0 := by
  rw [← entry μ ρ σ hu]
  have z : inter μ ρ σ hr hs (single j l 1) = 0 := Subsingleton.elim _ _
  have e : avg μ ρ σ (single j l 1) = 0 := by
    apply toLin'.injective
    rw [map_zero]
    exact congrArg IntertwiningMap.toLinearMap z
  rw [e]; rfl

lemma traceAvg (hr : Continuous ρ) (a : Matrix n n ℂ) : (avg μ ρ ρ a).trace = a.trace := by
  have ct : Continuous (twist ρ ρ a) :=
    (hr.matrix_mul continuous_const).matrix_mul (hr.comp continuous_inv)
  have eq (x) : (twist ρ ρ a x).trace = a.trace := by
    unfold twist
    rw [trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
  calc
    _ = ∫ x, (twist ρ ρ a x).trace ∂μ := by
      simp only [trace,diag_apply,avg,of_apply]
      exact (integral_finsetSum _ (fun i _ => (ct.matrix_elem i i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    _ = _ := by simp [eq]

/-- top.haar.orthogonality.proof (b). The scalar intertwiner is determined by its trace. -/
theorem same (hr : Continuous ρ) (hu : ∀ x, ρ x⁻¹ = (ρ x)ᴴ)
    [(rep ρ).IsIrreducible] (i j k l : n) :
    (∫ x, ρ x i j * conj (ρ x k l) ∂μ) =
      if i = k ∧ j = l then 1 / (Fintype.card n : ℂ) else 0 := by
  let a : Matrix n n ℂ := single j l 1
  obtain ⟨c,hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := rep ρ)).2 (inter μ ρ ρ hr hr a)
  have scalar : avg μ ρ ρ a = c • (1 : Matrix n n ℂ) := by
    apply toLin'.injective
    rw [map_smul,toLin'_one]
    exact congrArg IntertwiningMap.toLinearMap hc.symm
  have h := traceAvg μ ρ hr a
  rw [scalar,trace_smul,trace_one,smul_eq_mul] at h
  have tr : a.trace = if j = l then 1 else 0 := by
    simp [a,trace,Matrix.single,ite_and,eq_comm]
  have : Nonempty n := ⟨i⟩
  have val := (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card n : ℂ) ≠ 0)).mpr
    (h.trans tr)
  rw [← entry μ ρ ρ hu]
  change avg μ ρ ρ a i k = _
  rw [scalar,val]
  by_cases e : i = k <;> by_cases d : j = l <;> simp [e,d]

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
lemma diagonal (hr : Continuous ρ) (hs : Continuous σ) :
    (∫ x, (ρ x).trace * conj (σ x).trace ∂μ) =
      ∑ i, ∑ k, ∫ x, ρ x i i * conj (σ x k k) ∂μ := by
  have int (i k) : Integrable (fun x => ρ x i i * conj (σ x k k)) μ :=
    ((hr.matrix_elem i i).mul (hs.matrix_elem k k).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [trace,diag_apply,_root_.map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => int i k))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => int i k)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Type}
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
  (r : ∀ i, MatRep G (d i))

def χ (a : ι → ℕ) (x : G) := ∑ i, (a i : ℂ) * (r i x).trace

variable (hc : ∀ i, Continuous (r i)) (hu : ∀ i x, r i x⁻¹ = (r i x)ᴴ)
  [∀ i, (rep (r i)).IsIrreducible]
  (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (rep (r j)) (rep (r i))))

include hc hu distinct

omit [Fintype ι] in
/-- top.haar.orthogonality.proof (c). Sum the diagonal coefficients. -/
theorem characters (i j : ι) :
    (∫ x, (r i x).trace * conj (r j x).trace ∂μ) = if i = j then 1 else 0 := by
  rw [diagonal μ _ _ (hc i) (hc j)]
  by_cases e : i = j
  · subst j
    simp_rw [same μ _ (hc i) (hu i)]
    simp [Fintype.card_ne_zero]
  · have := distinct i j e
    simp [different μ _ _ (hc i) (hc j) (hu j),e]

/-- top.haar.orthogonality.proof (c). Compute inner products of character sums
in multiplicity coordinates. -/
theorem multiplicities (a b : ι → ℕ) :
    (∫ x, χ r a x * conj (χ r b x) ∂μ) = ∑ i, (a i : ℂ) * b i := by
  let F := fun i j (x : G) => ((a i : ℂ) * (r i x).trace) * conj ((b j : ℂ) * (r j x).trace)
  have int (i j) : Integrable (F i j) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold F
    exact (continuous_const.mul (hc i).matrix_trace).mul
      (continuous_const.mul (hc j).matrix_trace).star
  have val (i j) : (∫ x, F i j x ∂μ) = (a i : ℂ) * b j * (if i = j then 1 else 0) := by
    rw [← characters μ r hc hu distinct i j,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [F]
    ring
  unfold χ
  simp only [_root_.map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => int i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => int i j)]
  change ∑ j, ∫ x, F i j x ∂μ = _
  simp [val]

include μ in
/-- top.haar.orthogonality.proof (c). The character determines each multiplicity. -/
theorem recover (a b : ι → ℕ) (eq : χ r a = χ r b) : a = b := by
  funext i
  have h := multiplicities μ r hc hu distinct a (fun j => if i = j then 1 else 0)
  rw [eq,multiplicities μ r hc hu distinct] at h
  simpa using h.symm

omit hc hu distinct in
/-- top.haar.orthogonality.proof (c). A sum of squares is one exactly
for a single constituent of multiplicity one. -/
lemma squares (a : ι → ℕ) : (∑ i, a i * a i) = 1 ↔ ∃ i, a = Pi.single i 1 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero :
      ∑ j, a j * a j ≠ 0)
    have le : a i * a i ≤ 1 := h ▸ Finset.single_le_sum (f := fun j => a j * a j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have ai : a i = 1 := by nlinarith [Nat.pos_of_ne_zero hi]
    refine ⟨i,?_⟩
    funext j
    by_cases e : j = i
    · simp [e,ai]
    have t := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j => a j * a j) (Finset.subset_univ {j,i}) (by intros; omega)
    rw [Finset.sum_pair e,h,ai] at t
    rw [Pi.single_eq_of_ne e]
    nlinarith
  · rintro ⟨i,rfl⟩
    simp [Pi.single_apply]

/-- top.haar.orthogonality.proof (c). The norm criterion for a representation
written as a sum of irreducibles with multiplicities a. -/
theorem oneConstituent (a : ι → ℕ) :
    (∫ x, χ r a x * conj (χ r a x) ∂μ) = 1 ↔ ∃ i, a = Pi.single i 1 := by
  rw [multiplicities μ r hc hu distinct,← squares]
  norm_cast
end Arche.Lessons.Haar.Orthogonality

namespace Arche.Lessons.Haar.Orthogonality
open Arche.Lessons.Haar.Unitary MeasureTheory Measure Module Matrix
open scoped ComplexConjugate ComplexOrder

structure Obj (G : Type) [Group G] [MetricSpace G] where
  V : Type
  [add : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  [dim : FiniteDimensional ℂ V]
  [nz : Nontrivial V]
  r : G →* (V →L[ℂ] V)
  cont : Continuous r

attribute [instance] Obj.add Obj.space Obj.dim Obj.nz
variable {G : Type} [Group G] [MetricSpace G]

namespace Obj
variable (X Y Z : Obj G)
def size := finrank ℂ X.V
def char (x : G) := LinearMap.trace ℂ X.V (alg X.r x)
def Irr := ∀ W : Submodule ℂ X.V, Stable (alg X.r) W → W = ⊥ ∨ W = ⊤
def Iso := ∃ e : X.V ≃ₗ[ℂ] Y.V, ∀ x v, e (X.r x v) = Y.r x (e v)

def sum : Obj G where
  V := X.V × Y.V
  r := { toFun := fun g => (X.r g).prodMap (Y.r g)
         map_one' := by rw [map_one,map_one]; rfl
         map_mul' := by intros; rw [map_mul,map_mul]; rfl }
  cont := continuous_clm_apply.mpr fun v =>
    (X.cont.clm_apply (continuous_const (y := v.1))).prodMk
      (Y.cont.clm_apply (continuous_const (y := v.2)))

def part (W : Submodule ℂ X.V) (st : Stable (alg X.r) W) (nz : W ≠ ⊥) : Obj G where
  V := W
  nz := Submodule.nontrivial_iff_ne_bot.mpr nz
  r := { toFun := fun g => (X.r g).restrict (st g)
         map_one' := by ext v; change X.r 1 v.val = v.val; rw [map_one]; rfl
         map_mul' := by
           intro x y
           ext v
           change X.r (x*y) v.val = X.r x (X.r y v.val)
           rw [map_mul]; rfl }
  cont := continuous_clm_apply.mpr fun v =>
    (X.cont.clm_apply (continuous_const (y := v.val))).subtype_mk _

lemma refl : X.Iso X := ⟨LinearEquiv.refl _ _,fun _ _ => rfl⟩
variable {X Y Z}
lemma Iso.symm (h : X.Iso Y) : Y.Iso X := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun x v => by apply e.injective; simp [he]⟩

lemma Iso.trans (h : X.Iso Y) (k : Y.Iso Z) : X.Iso Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.trans f,fun x v => by simp [he,hf]⟩

lemma Iso.sum {A B : Obj G} (h : X.Iso Y) (k : A.Iso B) : (X.sum A).Iso (Y.sum B) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.prodCongr f,fun x v => Prod.ext (he x v.1) (hf x v.2)⟩

lemma swap : (X.sum Y).Iso (Y.sum X) := ⟨LinearEquiv.prodComm _ _ _,fun _ _ => rfl⟩
lemma assoc : ((X.sum Y).sum Z).Iso (X.sum (Y.sum Z)) :=
  ⟨LinearEquiv.prodAssoc _ _ _ _,fun _ _ => rfl⟩

lemma Iso.char_eq (h : X.Iso Y) : X.char = Y.char := by
  obtain ⟨e,he⟩ := h
  funext x
  have eq : e.conj (alg X.r x) = alg Y.r x := by
    ext v
    change e (X.r x (e.symm v)) = Y.r x v
    rw [he,e.apply_symm_apply]
  unfold char
  rw [← eq,LinearMap.trace_conj']

lemma Iso.dim (h : X.Iso (Y.sum Z)) : Y.size < X.size ∧ Z.size < X.size := by
  obtain ⟨e,_⟩ := h
  have he : finrank ℂ X.V = finrank ℂ (Y.V × Z.V) := e.finrank_eq
  unfold size
  rw [he,finrank_prod]
  exact ⟨lt_add_of_pos_right _ finrank_pos,lt_add_of_pos_left _ finrank_pos⟩

lemma sumChar (x : G) : (X.sum Y).char x = X.char x + Y.char x :=
  LinearMap.trace_prodMap' (alg X.r x) (alg Y.r x)

omit [MetricSpace G] in
private lemma ortho {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : G →* End ℂ V) (B : InnerProductSpace.Core ℂ V)
    (inv : ∀ g v w, B.inner (a g v) (a g w) = B.inner v w) (W : Submodule ℂ V)
    (st : Stable a W) : ∃ U, Stable a U ∧ IsCompl W U := by
  let : InnerProductSpace.Core ℂ V := B
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore B.toCore
  refine ⟨Wᗮ,?_,Submodule.isCompl_orthogonal W⟩
  intro g v hv
  apply (W.mem_orthogonal _).mpr
  intro w hw
  have e := inv g (a g⁻¹ w) v
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at e
  exact e.trans ((W.mem_orthogonal _).mp hv _ (st _ _ hw))

omit [MetricSpace G] in
private lemma coords {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : G →* End ℂ V) (B : InnerProductSpace.Core ℂ V)
    (inv : ∀ g v w, B.inner (a g v) (a g w) = B.inner v w) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ x,
      LinearMap.toMatrix b b (a x⁻¹) = (LinearMap.toMatrix b b (a x))ᴴ := by
  let : InnerProductSpace.Core ℂ V := B
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore B.toCore
  let b := stdOrthonormalBasis ℂ V
  refine ⟨b.toBasis,fun x => ?_⟩
  rw [← LinearMap.toMatrix_adjoint]
  congr 1
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.adjoint_inner_right]
  have h := inv x u (a x⁻¹ v)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at h
  exact h.symm

variable [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
include μ in
lemma split (h : ¬ X.Irr) : ∃ Y Z : Obj G, X.Iso (Y.sum Z) := by
  unfold Irr at h
  push Not at h
  obtain ⟨W,st,nz,nt⟩ := h
  obtain ⟨B,hB⟩ := invariant X.r μ X.cont
  obtain ⟨U,hu,hc⟩ := ortho (alg X.r) B hB W st
  have ne : U ≠ ⊥ := fun e => nt (by simpa [e] using hc.sup_eq_top)
  refine ⟨X.part W st nz,X.part U hu ne,Iso.symm ⟨W.prodEquivOfIsCompl U hc,?_⟩⟩
  intro x v
  exact (map_add (X.r x) v.1.val v.2.val).symm

variable (X Y)

def pair (X Y : Obj G) := ∫ x, X.char x * conj (Y.char x) ∂μ

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma contMat {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℂ X.V) :
    Continuous (fun x => LinearMap.toMatrix b b (alg X.r x)) := by
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact ((b.coord i).continuous_of_finiteDimensional).comp (X.cont.clm_apply continuous_const)

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma contChar : Continuous X.char := by
  unfold char
  simp_rw [LinearMap.trace_eq_matrix_trace ℂ (finBasis ℂ X.V)]
  exact (contMat X _).matrix_trace

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
lemma int (X Y : Obj G) : Integrable (fun x => X.char x * conj (Y.char x)) μ :=
  (X.contChar.mul Y.contChar.star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable {X Y}
omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
lemma plus (h : X.Iso (Y.sum Z)) (A : Obj G) :
    pair μ X A = pair μ Y A + pair μ Z A := by
  unfold pair
  simp_rw [h.char_eq,sumChar,add_mul]
  exact integral_add (int μ Y A) (int μ Z A)

omit [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
lemma flip (X Y : Obj G) : pair μ X Y = conj (pair μ Y X) := by
  unfold pair
  rw [← integral_conj]
  simp [mul_comm]

omit [IsProbabilityMeasure μ] in
include μ in
lemma model (hx : X.Irr) :
    ∃ (a : MatRep G (Fin X.size)) (e : X.V ≃ₗ[ℂ] (Fin X.size → ℂ)),
      (∀ x v, e (X.r x v) = rep a x (e v)) ∧ Continuous a ∧
      (∀ x, a x⁻¹ = (a x)ᴴ) ∧ (∀ x, X.char x = (a x).trace) ∧
      (rep a).IsIrreducible := by
  obtain ⟨B,hB⟩ := invariant X.r μ X.cont
  obtain ⟨b,hb⟩ := coords (alg X.r) B hB
  let a : MatRep G (Fin X.size) := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (alg X.r)
  let e := b.equivFun
  have he (x v) : e (X.r x v) = rep a x (e v) :=
    (LinearMap.toMatrix_mulVec_repr b b (alg X.r x) v).symm
  refine ⟨a,e,he,contMat X b,hb,fun x => LinearMap.trace_eq_matrix_trace ℂ b _,?_⟩
  have : Nonempty (Fin X.size) := Fin.pos_iff_nonempty.mp finrank_pos
  have : Nontrivial (Subrepresentation (rep a)) := by
    refine ⟨⊥,⊤,fun h => ?_⟩
    exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  constructor
  intro W
  have st : Stable (alg X.r) (W.toSubmodule.comap e.toLinearMap) := by
    intro g v hv
    change e (X.r g v) ∈ W.toSubmodule
    rw [he]
    exact W.apply_mem_toSubmodule g hv
  have inj := Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
  rcases hx _ st with h|h
  · left
    apply Subrepresentation.ext
    apply inj
    change _ = Submodule.comap e.toLinearMap ⊥
    simpa using h
  · right
    apply Subrepresentation.ext
    apply inj
    exact h

lemma delta (hx : X.Irr) (hy : Y.Irr) :
    (X.Iso Y ∧ pair μ X Y = 1) ∨ (¬ X.Iso Y ∧ pair μ X Y = 0) := by
  have : Nonempty (Fin X.size) := Fin.pos_iff_nonempty.mp finrank_pos
  obtain ⟨a,e,he,ca,ua,ta,ia⟩ := model μ hx
  by_cases h : X.Iso Y
  · left
    refine ⟨h,?_⟩
    unfold pair
    simp_rw [← h.char_eq,ta]
    rw [diagonal μ a a ca ca]
    simp_rw [same μ a ca ua]
    simp [show X.size ≠ 0 from (show 0 < X.size from finrank_pos).ne']
  right
  refine ⟨h,?_⟩
  obtain ⟨b,d,hd,cb,ub,tb,ib⟩ := model μ hy
  have : IsEmpty (Representation.Equiv (rep b) (rep a)) := by
    constructor
    intro t
    apply h
    apply Iso.symm
    refine ⟨(d.trans t.toLinearEquiv).trans e.symm,fun x v => ?_⟩
    apply e.injective
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,hd,he]
    exact LinearMap.congr_fun (t.isIntertwining' x) (d v)
  unfold pair
  simp_rw [ta,tb]
  rw [diagonal μ a b ca cb]
  simp [different μ a b ca cb ub]
omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
lemma plusRight (h : X.Iso (Y.sum Z)) (A : Obj G) :
    pair μ A X = pair μ A Y + pair μ A Z := by
  rw [flip μ A X,plus μ h, map_add, ← flip, ← flip]

lemma nonneg (X Y : Obj G) : 0 ≤ (pair μ X Y).re := by
  by_cases hx : X.Irr
  · by_cases hy : Y.Irr
    · rcases delta μ hx hy with ⟨_,h⟩|⟨_,h⟩ <;> simp [h]
    obtain ⟨A,B,h⟩ := split μ hy
    rw [plusRight μ h,Complex.add_re]
    exact add_nonneg (nonneg X A) (nonneg X B)
  obtain ⟨A,B,h⟩ := split μ hx
  rw [plus μ h,Complex.add_re]
  exact add_nonneg (nonneg A Y) (nonneg B Y)
termination_by X.size + Y.size
decreasing_by all_goals have := h.dim; omega

lemma normBound (X : Obj G) : 1 ≤ (pair μ X X).re ∧ (¬ X.Irr → 2 ≤ (pair μ X X).re) := by
  by_cases hx : X.Irr
  · have eq := ((delta μ hx hx).resolve_right (fun k => k.1 X.refl)).2
    simp [eq,hx]
  obtain ⟨A,B,h⟩ := split μ hx
  have a := (normBound A).1
  have b := (normBound B).1
  rw [plus μ h,plusRight μ h,plusRight μ h]
  simp only [Complex.add_re]
  constructor
  · linarith [nonneg μ A B,nonneg μ B A]
  · intro _
    linarith [nonneg μ A B,nonneg μ B A]
termination_by X.size
decreasing_by all_goals have := h.dim; omega

/-- top.haar.orthogonality.proof (c), the norm criterion without a supplied
decomposition. The diagonal terms count constituents, cross terms count repetitions. -/
theorem irreducible (X : Obj G) : X.Irr ↔ pair μ X X = 1 := by
  constructor
  · intro h
    exact ((delta μ h h).resolve_right (fun k => k.1 X.refl)).2
  intro h
  by_contra hn
  have bd := (normBound μ X).2 hn
  rw [h,Complex.one_re] at bd
  norm_num at bd

def Has (X A : Obj G) := X.Iso A ∨ ∃ B, X.Iso (A.sum B)

omit [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma lift {A : Obj G} (h : X.Iso (Y.sum Z)) (k : Y.Has A) : ∃ B, X.Iso (A.sum B) := by
  rcases k with e|⟨B,e⟩
  · exact ⟨Z,h.trans (e.sum Z.refl)⟩
  exact ⟨B.sum Z,(h.trans (e.sum Z.refl)).trans assoc⟩

omit [IsProbabilityMeasure μ] in
include μ in
lemma first (X : Obj G) : ∃ A : Obj G, A.Irr ∧ X.Has A := by
  by_cases hx : X.Irr
  · exact ⟨X,hx,.inl X.refl⟩
  obtain ⟨B,C,h⟩ := split μ hx
  obtain ⟨A,ha,k⟩ := first B
  exact ⟨A,ha,.inr (lift h k)⟩
termination_by X.size
decreasing_by exact h.dim.1

lemma detect {A : Obj G} (ha : A.Irr) (X : Obj G) (hp : pair μ X A ≠ 0) : X.Has A := by
  by_cases hx : X.Irr
  · exact .inl ((delta μ hx ha).resolve_right (fun k => hp k.2)).1
  obtain ⟨B,C,h⟩ := split μ hx
  rw [plus μ h] at hp
  by_cases hb : pair μ B A = 0
  · rw [hb,zero_add] at hp
    exact .inr (lift (h.trans swap) (detect ha C hp))
  exact .inr (lift h (detect ha B hb))
termination_by X.size
decreasing_by all_goals have := h.dim; omega

include μ in
/-- top.haar.orthogonality.proof (c). Match one copy of an irreducible at a
time by its character inner product and cancel its character from the two sums. -/
theorem iso (X Y : Obj G) (eq : X.char = Y.char) : X.Iso Y := by
  have norm : pair μ X X = pair μ Y Y := by unfold pair; rw [eq]
  by_cases hx : X.Irr
  · have hy := (irreducible μ Y).mpr (norm.symm.trans ((irreducible μ X).mp hx))
    have e : pair μ X Y = 1 := by
      rw [← (irreducible μ Y).mp hy]
      unfold pair
      rw [eq]
    exact ((delta μ hx hy).resolve_right (fun k => one_ne_zero (e.symm.trans k.2))).1
  obtain ⟨B,C,h⟩ := split μ hx
  obtain ⟨A,ha,hA⟩ := first μ B
  obtain ⟨D,hd⟩ := lift h hA
  have hp : pair μ Y A ≠ 0 := by
    have e : pair μ Y A = pair μ X A := by unfold pair; rw [eq]
    rw [e,plus μ hd,(irreducible μ A).mp ha]
    intro he
    have := congrArg Complex.re he
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at this
    linarith [nonneg μ D A]
  rcases detect μ ha Y hp with he|⟨F,he⟩
  · have e : pair μ Y Y = pair μ A A := by unfold pair; rw [he.char_eq]
    exact False.elim (hx ((irreducible μ X).mpr (norm.trans (e.trans ((irreducible μ A).mp ha)))))
  have rest : D.char = F.char := by
    rw [hd.char_eq,he.char_eq] at eq
    funext x
    exact add_left_cancel (show A.char x + D.char x = A.char x + F.char x by
      simpa only [sumChar] using congrFun eq x)
  exact (hd.trans (A.refl.sum (iso D F rest))).trans he.symm
termination_by X.size
decreasing_by exact hd.dim.2
end Obj

open Obj

/-- top.haar.orthogonality.proof (a)–(c). Both matrix identities, the
orthonormality of inequivalent characters, the norm criterion and classification. -/
theorem orthogonality [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    (∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (ρ : MatRep G n) (σ : MatRep G m), Continuous ρ → Continuous σ →
      (∀ x, σ x⁻¹ = (σ x)ᴴ) → (rep ρ).IsIrreducible → (rep σ).IsIrreducible →
      IsEmpty (Representation.Equiv (rep σ) (rep ρ)) → ∀ i j k l,
        (∫ x, ρ x i j * conj (σ x k l) ∂μ) = 0) ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : MatRep G n), Continuous ρ →
      (∀ x, ρ x⁻¹ = (ρ x)ᴴ) → (rep ρ).IsIrreducible → ∀ i j k l,
        (∫ x, ρ x i j * conj (ρ x k l) ∂μ) =
          if i = k ∧ j = l then 1 / (Fintype.card n : ℂ) else 0) ∧
    (∀ X Y : Obj G, X.Irr → Y.Irr →
      (X.Iso Y ∧ pair μ X Y = 1) ∨ (¬ X.Iso Y ∧ pair μ X Y = 0)) ∧
    (∀ X : Obj G, X.Irr ↔ pair μ X X = 1) ∧
    (∀ X Y : Obj G, X.char = Y.char → X.Iso Y) := by
  refine ⟨?_,?_,fun _ _ => delta μ,irreducible μ,iso μ⟩
  · intro n m fn fm dn dm ρ σ hr hs hu ir is' ne
    exact different μ ρ σ hr hs hu
  · intro n fn dn ρ hr hu ir
    exact same μ ρ hr hu
end Arche.Lessons.Haar.Orthogonality
