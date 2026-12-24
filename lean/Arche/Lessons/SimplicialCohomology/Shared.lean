import Arche.Lessons.Simplicial.Boundary

/-! Chain complexes in degrees ≥ 0, their cochains, homology and cohomology, and the complex of
the oriented simplices of a finite simplicial complex, on top of the folder `Simplicial`.
There `C R K k` is spanned by the simplices with `k` vertices, so the chains of degree `n` are
`C R K (n+1)`. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Shared
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial

universe u v w
variable {R : Type} [CommRing R]

/-- A shortcut that Lean needs for quotients of spaces of linear functions. -/
instance dualGroup {M : Type u} [AddCommGroup M] [Module R M] : AddCommGroup (M →ₗ[R] R) :=
  LinearMap.addCommGroup

/-- A complex `⋯ → X 1 → X 0` of modules. -/
structure Cx (R : Type) [CommRing R] where
  X : ℕ → Type u
  [ac : ∀ n, AddCommGroup (X n)]
  [mo : ∀ n, Module R (X n)]
  bd : ∀ n, X (n+1) →ₗ[R] X n
  sq : ∀ n x, bd n (bd (n+1) x) = 0

attribute [instance] Cx.ac Cx.mo

namespace Cx
variable (D : Cx.{u} R)

/-- Cycles. In degree 0 every element is a cycle. -/
def Z : ∀ n, Submodule R (D.X n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (D.bd n)
/-- Boundaries. -/
def B (n : ℕ) : Submodule R (D.X n) := LinearMap.range (D.bd n)
/-- Homology. -/
abbrev H (n : ℕ) := D.Z n ⧸ (D.B n).comap (D.Z n).subtype

/-- Cochains: the linear functions on the elements of degree `n`. -/
abbrev Co (n : ℕ) := D.X n →ₗ[R] R
/-- The coboundary `δ f = f ∘ ∂`. -/
def δ (n : ℕ) : D.Co n →ₗ[R] D.Co (n+1) := (D.bd n).dualMap
@[simp] lemma δ_apply (n : ℕ) (f : D.Co n) (x : D.X (n+1)) : D.δ n f x = f (D.bd n x) := rfl
/-- Cocycles. -/
def ZC (n : ℕ) : Submodule R (D.Co n) := LinearMap.ker (D.δ n)
/-- Coboundaries. In degree 0 there is only 0. -/
def BC : ∀ n, Submodule R (D.Co n)
  | 0 => ⊥
  | n+1 => LinearMap.range (D.δ n)
/-- Cohomology. -/
abbrev HC (n : ℕ) := D.ZC n ⧸ (D.BC n).comap (D.ZC n).subtype

variable {D}
/-- The class of a cycle. -/
def hcl {n : ℕ} (z : D.Z n) : D.H n := Submodule.Quotient.mk z
/-- The class of a cocycle. -/
def ccl {n : ℕ} (f : D.ZC n) : D.HC n := Submodule.Quotient.mk f

lemma hcl_eq {n : ℕ} (z y : D.Z n) : hcl z = hcl y ↔ z.val - y.val ∈ D.B n :=
  Submodule.Quotient.eq _
lemma ccl_eq {n : ℕ} (f g : D.ZC n) : ccl f = ccl g ↔ f.val - g.val ∈ D.BC n :=
  Submodule.Quotient.eq _
lemma ccl_zero {n : ℕ} (f : D.ZC n) : ccl f = 0 ↔ f.val ∈ D.BC n :=
  Submodule.Quotient.mk_eq_zero _
lemma hcl_zero {n : ℕ} (f : D.Z n) : hcl f = 0 ↔ f.val ∈ D.B n :=
  Submodule.Quotient.mk_eq_zero _
lemma hcl_onto {n : ℕ} (x : D.H n) : ∃ z, hcl z = x := Submodule.Quotient.mk_surjective _ x
lemma ccl_onto {n : ℕ} (x : D.HC n) : ∃ z, ccl z = x := Submodule.Quotient.mk_surjective _ x

lemma mem_ZC {n : ℕ} {f : D.Co n} : f ∈ D.ZC n ↔ ∀ x, f (D.bd n x) = 0 := by
  rw [ZC, LinearMap.mem_ker, LinearMap.ext_iff]; rfl
lemma mem_BC {n : ℕ} {f : D.Co (n+1)} : f ∈ D.BC (n+1) ↔ ∃ g, D.δ n g = f := Iff.rfl

variable (C : Cx.{u} R) (D : Cx.{v} R) (A : Cx.{w} R)
/-- Linear maps in every degree that commute with the boundary. -/
structure Hom where
  f : ∀ n, C.X n →ₗ[R] D.X n
  comm : ∀ n x, D.bd n (f (n+1) x) = f n (C.bd n x)

variable {C D A}
def Hom.one : Hom C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
def Hom.comp (ψ : Hom D A) (φ : Hom C D) : Hom C A :=
  ⟨fun n => (ψ.f n).comp (φ.f n), fun n x => by simp [ψ.comm, φ.comm]⟩

lemma Hom.cycle (φ : Hom C D) : ∀ {n : ℕ} {z : C.X n}, z ∈ C.Z n → φ.f n z ∈ D.Z n
  | 0, _, _ => trivial
  | n+1, z, h => LinearMap.mem_ker.mpr (by
      rw [φ.comm, show C.bd n z = 0 from h, map_zero])

/-- The map on homology. -/
def Hom.onH (φ : Hom C D) (n : ℕ) : C.H n →ₗ[R] D.H n :=
  Submodule.mapQ _ _ (((φ.f n).comp (C.Z n).subtype).codRestrict (D.Z n)
    fun z => φ.cycle z.property) (by
      rintro z ⟨y, hy⟩
      exact ⟨φ.f (n+1) y, (φ.comm n y).trans (congrArg (φ.f n) hy)⟩)

lemma Hom.pull_cocycle (φ : Hom C D) {n : ℕ} {f : D.Co n} (h : f ∈ D.ZC n) :
    f.comp (φ.f n) ∈ C.ZC n :=
  mem_ZC.mpr fun x => by
    rw [LinearMap.comp_apply, ← φ.comm]; exact mem_ZC.mp h _

/-- The map on the cohomology of linear functions, in the opposite direction. -/
def Hom.onHC (φ : Hom C D) (n : ℕ) : D.HC n →ₗ[R] C.HC n :=
  Submodule.mapQ _ _ (((φ.f n).dualMap.comp (D.ZC n).subtype).codRestrict (C.ZC n)
    fun z => φ.pull_cocycle z.property) (by
      rintro z hz
      match n, z, hz with
      | 0, z, hz =>
        change (φ.f 0).dualMap z.val = 0
        rw [show z.val = 0 from hz, map_zero]
      | n+1, z, ⟨g, hg⟩ =>
        refine ⟨g.comp (φ.f n), ?_⟩
        ext x
        change g (φ.f n (C.bd n x)) = z.val (φ.f (n+1) x)
        rw [← φ.comm]
        exact LinearMap.congr_fun hg _)

lemma Hom.onH_cl (φ : Hom C D) {n : ℕ} (z : C.Z n) :
    φ.onH n (hcl z) = hcl ⟨φ.f n z.val, φ.cycle z.property⟩ := rfl
lemma Hom.onHC_cl (φ : Hom C D) {n : ℕ} (f : D.ZC n) :
    φ.onHC n (ccl f) = ccl ⟨f.val.comp (φ.f n), φ.pull_cocycle f.property⟩ := rfl

lemma Hom.onH_comp (ψ : Hom D A) (φ : Hom C D) (n : ℕ) (x : C.H n) :
    (ψ.comp φ).onH n x = ψ.onH n (φ.onH n x) := by
  obtain ⟨z, rfl⟩ := hcl_onto x; rfl
lemma Hom.onHC_comp (ψ : Hom D A) (φ : Hom C D) (n : ℕ) (x : A.HC n) :
    (ψ.comp φ).onHC n x = φ.onHC n (ψ.onHC n x) := by
  obtain ⟨z, rfl⟩ := ccl_onto x; rfl
lemma Hom.onH_one (n : ℕ) (x : C.H n) : (Hom.one (C := C)).onH n x = x := by
  obtain ⟨z, rfl⟩ := hcl_onto x; rfl
lemma Hom.onHC_one (n : ℕ) (x : C.HC n) : (Hom.one (C := C)).onHC n x = x := by
  obtain ⟨z, rfl⟩ := ccl_onto x; rfl

/-- Linear maps `h` with `∂h + h∂ = φ - ψ`. -/
structure Hty (φ ψ : Hom C D) where
  h : ∀ n, C.X n →ₗ[R] D.X (n+1)
  low : ∀ x, D.bd 0 (h 0 x) = φ.f 0 x - ψ.f 0 x
  high : ∀ n x, D.bd (n+1) (h (n+1) x) + h n (C.bd n x) = φ.f (n+1) x - ψ.f (n+1) x
end Cx

section chains
variable {V W : Type} [Finite V] [DecidableEq V] [Finite W] [DecidableEq W]

variable (R) in
/-- The oriented simplices of `K`, with the simplices of dimension `n` in degree `n`. -/
def chains (K : Complex V) : Cx.{0} R where
  X n := C R K (n+1)
  bd n := (diff R false (n+2)).restrict fun x hx => by
    have : (diff R false (n+2) : E R V →ₗ[R] E R V) = d R := by simp [diff]
    rw [this]; exact d_mem R hx
  sq n x := Subtype.ext (Boundary.square R false x.property)

@[simp] lemma bd_val {K : Complex V} (n : ℕ) (x : (chains R K).X (n+1)) :
    ((chains R K).bd n x).val = d R x.val := by
  change diff R false (n+2) x.val = _
  simp [diff]

variable (R) in
/-- The oriented simplex with the vertices in the list `l`. -/
def sx {K : Complex V} {n : ℕ} (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces) :
    (chains R K).X n := ⟨word R l, by rw [← hl]; exact gen R hK⟩
@[simp] lemma sx_val {K : Complex V} {n : ℕ} (l : List V) (hl : l.length = n+1)
    (hK : l.toFinset ∈ K.faces) : (sx R l hl hK).val = word R l := rfl

variable (R) in
/-- The homology of the folder `Simplicial` is the homology of this complex. -/
def bridge (K : Complex V) (n : ℕ) :
    Chains.H R K false (n+1) ≃ₗ[R] (chains R K).H n := by
  have low (x : E R V) (hx : x ∈ C R K (n+1)) :
      diff R false (n+1) x = 0 ↔ (⟨x, hx⟩ : (chains R K).X n) ∈ (chains R K).Z n := by
    cases n with
    | zero => exact ⟨fun _ => trivial, fun _ => by simp [diff]⟩
    | succ n =>
      exact (Subtype.ext_iff (a1 := (chains R K).bd n ⟨x, hx⟩) (a2 := 0)).symm
  let e : Chains.Z R K false (n+1) ≃ₗ[R] (chains R K).Z n :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, (low _ _).mp x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, (low _ x.val.property).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.Quotient.equiv _ _ e ?_
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, h⟩, rfl⟩
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  · rintro ⟨y, h⟩
    exact ⟨e.symm z, ⟨y.val, y.property, congrArg Subtype.val h⟩, e.apply_symm_apply z⟩

/-- The chain map of a simplicial map. -/
def pushHom {K : Complex V} {L : Complex W} {f : V → W} (hf : IsMap K L f) :
    Cx.Hom (chains R K) (chains R L) where
  f _ := ((push R f).toLinearMap).restrict fun _ hx => Boundary.preserves R hf hx
  comm _ x := Subtype.ext (Boundary.commute R f false x.property)

@[simp] lemma push_val {K : Complex V} {L : Complex W} {f : V → W} (hf : IsMap K L f)
    (n : ℕ) (x : (chains R K).X n) : ((pushHom hf).f n x).val = push R f x.val := rfl

/-- `bridge` respects the maps induced by simplicial maps. -/
lemma bridge_induced {K : Complex V} {L : Complex W} {f : V → W} (hf : IsMap K L f) (n : ℕ)
    (x : Chains.H R K false (n+1)) :
    bridge R L n (Boundary.induced R hf false (n+1) x) = (pushHom hf).onH n (bridge R K n x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z => rfl

/-- One oriented simplex for each face with `k` vertices gives a basis of the chains. -/
lemma wordBasis {K : Complex V} {k : ℕ} {ι : Type} (l : ι → List V)
    (hn : ∀ i, (l i).Nodup) (hK : ∀ i, (l i).toFinset ∈ K.faces) (hl : ∀ i, (l i).length = k)
    (one : ∀ i j, (l i).toFinset = (l j).toFinset → i = j)
    (all : ∀ s ∈ K.faces, s.card = k → ∃ i, (l i).toFinset = s) :
    ∃ b : Module.Basis ι R (C R K k), ∀ i, (b i).val = word R (l i) := by
  classical
  obtain ⟨o, ho⟩ : ∃ o : LinearOrder V, o.toDecidableEq = ‹DecidableEq V› := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    exact ⟨LinearOrder.lift' e e.injective, Subsingleton.elim _ _⟩
  subst ho
  let e : ι ≃ Face K k := Equiv.ofBijective
    (fun i => ⟨(l i).toFinset, hK i, (List.toFinset_card_of_nodup (hn i)).trans (hl i)⟩)
    ⟨fun i j h => one i j (congrArg Subtype.val h), fun s =>
      (all s.val s.property.1 s.property.2).imp fun _ h => Subtype.ext h⟩
  let c : ι → Rˣ := fun i => if word R (l i) = basis R (l i).toFinset then 1 else -1
  refine ⟨((faceBasis R K k).reindex e.symm).unitsSMul c, fun i => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  change c i • (faceBasis R K k (e i)).val = _
  rw [faceBasis_val]
  change c i • basis R (l i).toFinset = _
  by_cases h : word R (l i) = basis R (l i).toFinset
  · simp [c, h]
  · have g := (oriented R (hn i)).resolve_left h
    simp only [c, ite_eq_right h, g]
    simp

/-- The same for the complex of chains. -/
lemma sxBasis {K : Complex V} {n : ℕ} {ι : Type} (l : ι → List V)
    (hn : ∀ i, (l i).Nodup) (hK : ∀ i, (l i).toFinset ∈ K.faces) (hl : ∀ i, (l i).length = n+1)
    (one : ∀ i j, (l i).toFinset = (l j).toFinset → i = j)
    (all : ∀ s ∈ K.faces, s.card = n+1 → ∃ i, (l i).toFinset = s) :
    ∃ b : Module.Basis ι R ((chains R K).X n), ∀ i, b i = sx R (l i) (hl i) (hK i) := by
  obtain ⟨b, hb⟩ := wordBasis (R := R) l hn hK hl one all
  exact ⟨b, fun i => Subtype.ext (hb i)⟩

/-- A basis of oriented simplices, one for each face. -/
lemma someBasis (R : Type) [CommRing R] (K : Complex V) (n : ℕ) :
    ∃ b : Module.Basis {s : Finset V // s ∈ K.faces ∧ s.card = n+1} R ((chains R K).X n),
      ∀ s, b s = sx R s.val.toList (by simpa using s.property.2) (by simpa using s.property.1) :=
  sxBasis (fun s => s.val.toList) (fun s => s.val.nodup_toList)
    (fun s => by simpa using s.property.1) (fun s => by simpa using s.property.2)
    (fun i j h => Subtype.ext (by simpa using h))
    (fun s h g => ⟨⟨s, h, g⟩, by simp⟩)

/-- Two orders of the same vertices give the same oriented simplex up to the sign. -/
lemma sx_perm {K : Complex V} {n : ℕ} {l t : List V} (h : l.Perm t) (hl : l.length = n+1)
    (hK : l.toFinset ∈ K.faces) (ht : t.length = n+1) (hT : t.toFinset ∈ K.faces) :
    sx R l hl hK = sx R t ht hT ∨ sx R l hl hK = -sx R t ht hT :=
  (word_perm R h).imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)

/-- A property that is linear in the chain holds if it holds for the oriented simplices. -/
lemma C_induction {K : Complex V} {n : ℕ} {p : (chains R K).X n → Prop}
    (word : ∀ (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Nodup →
      p (sx R l hl hK))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y)) (smul : ∀ (r : R) x, p x → p (r • x))
    (x : (chains R K).X n) : p x := by
  obtain ⟨b, hb⟩ := someBasis R K n
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | zero => exact zero
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hb]
    exact word _ _ _ i.val.nodup_toList
  | add x y _ _ hx hy => exact add x y hx hy
  | smul r x _ hx => exact smul r x hx

lemma C_ext {K : Complex V} {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (chains R K).X n →ₗ[R] M}
    (h : ∀ (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Nodup →
      f (sx R l hl hK) = g (sx R l hl hK)) : f = g := by
  ext x
  refine C_induction (p := fun x => f x = g x) h (by simp) ?_ ?_ x
  · intro x y hx hy; rw [map_add, map_add, hx, hy]
  · intro r x hx; rw [map_smul, map_smul, hx]

lemma C_mono {K L : Complex V} (h : K.faces ⊆ L.faces) (k : ℕ) : C R K k ≤ C R L k :=
  Submodule.span_mono fun _ ⟨l, hl, hK, e⟩ => ⟨l, hl, h hK, e⟩

/-- A linear map sends a chain of `⟨σ⟩` into `Q` if it does so with the oriented simplices. -/
lemma mem_of_simplex {K : Complex V} {σ : Finset V} (hσ : σ ∈ K.faces) {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (h : (chains R K).X n →ₗ[R] M) (Q : Submodule R M)
    (hQ : ∀ (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Nodup →
      l.toFinset ⊆ σ → h (sx R l hl hK) ∈ Q)
    (x : (chains R K).X n) (hx : x.val ∈ C R (simplex σ) (n+1)) : h x ∈ Q := by
  have up : (simplex σ).faces ⊆ K.faces := fun _ ht => K.down hσ ht
  let i : (chains R (simplex σ)).X n →ₗ[R] (chains R K).X n :=
    Submodule.inclusion (C_mono up (n+1))
  have key : ∀ y : (chains R (simplex σ)).X n, h (i y) ∈ Q := by
    intro y
    refine C_induction (p := fun y => h (i y) ∈ Q) ?_ ?_ ?_ ?_ y
    · intro l hl hK hn
      exact hQ l hl (up hK) hn hK
    · simp
    · intro x y hx hy
      rw [map_add, map_add]; exact Q.add_mem hx hy
    · intro r x hx
      rw [map_smul, map_smul]; exact Q.smul_mem r hx
  exact key ⟨x.val, hx⟩

/-- The boundary of an oriented simplex is a chain of its faces. -/
lemma bd_simplex {K : Complex V} {n : ℕ} (l : List V) (hl : l.length = n+2)
    (hK : l.toFinset ∈ K.faces) :
    ((chains R K).bd n (sx R l hl hK)).val ∈ C R (simplex l.toFinset) (n+1) := by
  rw [bd_val]
  have := d_word R l (simplex l.toFinset) (Finset.Subset.refl _)
  rwa [hl] at this

section augmentation
variable {V : Type}

variable (R) in
/-- The coefficient of the empty word. -/
def unitPart : E R V →ₗ[R] R := (ExteriorAlgebra.algebraMapInv (R := R)).toLinearMap
variable (R) in
/-- The augmentation: the sum of the coefficients of the vertices. -/
def ep : E R V →ₗ[R] R := (unitPart R).comp (d R)

@[simp] lemma unitPart_one : unitPart R (1 : E R V) = 1 := by simp [unitPart]
@[simp] lemma unitPart_join (a : V) (x : E R V) : unitPart R (vtx R a * x) = 0 := by
  simp [unitPart, vtx, ExteriorAlgebra.algebraMapInv]
@[simp] lemma ep_one : ep R (1 : E R V) = 0 := by simp [ep]
lemma ep_join (a : V) (x : E R V) : ep R (vtx R a * x) = unitPart R x := by
  simp [ep, d_join]
@[simp] lemma ep_vtx (a : V) : ep R (vtx R a) = 1 := by
  simpa using ep_join (R := R) a (1 : E R V)
@[simp] lemma d_vtx (a : V) : d R (vtx R a) = 1 := by
  simpa using d_join R a (1 : E R V)
lemma word_one (a : V) : word R [a] = vtx R a := by simp [word]

variable [Finite V] [DecidableEq V]
lemma dd_zero {K : Complex V} {k : ℕ} {x : E R V} (hx : x ∈ C R K k) : d R (d R x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, _, _, rfl⟩ := hx; exact Boundary.twice R l
  | zero => simp
  | add x y _ _ u v => simp [u, v]
  | smul r x _ u => simp [u]

/-- On the vertices the boundary of the folder `Simplicial` with the empty simplex is the
augmentation. -/
lemma d_low {K : Complex V} (x : (chains R K).X 0) : d R x.val = ep R x.val • (1 : E R V) := by
  refine C_induction (p := fun x => d R x.val = ep R x.val • (1 : E R V)) ?_ ?_ ?_ ?_ x
  · intro l hl _ _
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [word_one]
  · change d R (0 : E R V) = ep R (0 : E R V) • _
    simp
  · intro x y hx hy
    change d R (x.val + y.val) = ep R (x.val + y.val) • _
    rw [map_add, map_add, hx, hy, add_smul]
  · intro r x hx
    change d R (r • x.val) = ep R (r • x.val) • _
    rw [map_smul, map_smul, hx, smul_assoc]

lemma ep_bd {K : Complex V} (x : (chains R K).X 1) : ep R ((chains R K).bd 0 x).val = 0 := by
  rw [bd_val, ep, LinearMap.comp_apply, dd_zero x.property, map_zero]
end augmentation

end chains
end Arche.Lessons.SimplicialCohomology.Shared
