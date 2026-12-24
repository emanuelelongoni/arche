import Arche.Lessons.ExactSequences.LongExact

/-! Common definitions of the family `mod-homological`: projective resolutions as sequences of
modules, and `Tor` and `Ext` as kernels modulo images (`mod.homological.resolution`). -/

noncomputable section

namespace Arche.Lessons.Homological.SharedA

open Function TensorProduct
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u v w

/-! ### Homology of three modules in a row -/

section ThreeTerms

variable {R : Type*} [Ring R]
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
variable {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module R A'] [Module R B'] [Module R C']

/-- The class of a cycle. -/
def cls (a : A →ₗ[R] B) (b : B →ₗ[R] C) (x : B) (hx : b x = 0) : homology a b :=
  (boundaries a b).mkQ ⟨x, hx⟩

theorem exists_cls (a : A →ₗ[R] B) (b : B →ₗ[R] C) (z : homology a b) :
    ∃ x hx, cls a b x hx = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := (boundaries a b).mkQ_surjective z
  exact ⟨x, hx, rfl⟩

theorem cls_eq (a : A →ₗ[R] B) (b : B →ₗ[R] C) {x y : B} {hx : b x = 0} {hy : b y = 0} :
    cls a b x hx = cls a b y hy ↔ ∃ t, a t = x - y :=
  Submodule.Quotient.eq (boundaries a b)

theorem cls_eq_zero (a : A →ₗ[R] B) (b : B →ₗ[R] C) {x : B} {hx : b x = 0} :
    cls a b x hx = 0 ↔ ∃ t, a t = x :=
  Submodule.Quotient.mk_eq_zero (boundaries a b)

/-- There is no homology where the row is exact. -/
theorem subsingleton_of_exact (a : A →ₗ[R] B) (b : B →ₗ[R] C) (h : Exact a b) :
    Subsingleton (homology a b) := by
  refine ⟨fun y z => ?_⟩
  have zero (z : homology a b) : z = 0 := by
    obtain ⟨x, hx, rfl⟩ := exists_cls a b z
    exact (cls_eq_zero a b).mpr ((h x).mp hx)
  rw [zero y, zero z]

theorem exact_of_subsingleton (a : A →ₗ[R] B) (b : B →ₗ[R] C) (ab : ∀ x, b (a x) = 0)
    (h : Subsingleton (homology a b)) : Exact a b := by
  intro x
  constructor
  · intro hx
    exact (cls_eq_zero a b (hx := hx)).mp (Subsingleton.elim _ _)
  · rintro ⟨y, rfl⟩
    exact ab y

/-- A map of the middle modules that respects cycles and boundaries acts on homology. -/
def homologyMap (a : A →ₗ[R] B) (b : B →ₗ[R] C) (a' : A' →ₗ[R] B') (b' : B' →ₗ[R] C')
    (v : B →ₗ[R] B') (hk : ∀ x, b x = 0 → b' (v x) = 0) (hr : ∀ x, ∃ y, a' y = v (a x)) :
    homology a b →ₗ[R] homology a' b' :=
  (boundaries a b).mapQ (boundaries a' b') (v.restrict (p := b.ker) (q := b'.ker) hk) (by
    rintro ⟨x, hx⟩ ⟨t, ht⟩
    obtain ⟨y, hy⟩ := hr t
    exact ⟨y, hy.trans (congrArg v ht)⟩)

@[simp] theorem homologyMap_cls (a : A →ₗ[R] B) (b : B →ₗ[R] C) (a' : A' →ₗ[R] B')
    (b' : B' →ₗ[R] C') (v : B →ₗ[R] B') (hk hr) (x : B) (hx : b x = 0) :
    homologyMap a b a' b' v hk hr (cls a b x hx) = cls a' b' (v x) (hk x hx) := rfl

theorem homology_hom_ext {a : A →ₗ[R] B} {b : B →ₗ[R] C} {D : Type*} [AddCommGroup D]
    [Module R D] {f g : homology a b →ₗ[R] D}
    (h : ∀ x hx, f (cls a b x hx) = g (cls a b x hx)) : f = g := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls a b z
  exact h x hx

/-- Homotopic maps agree on homology. -/
theorem homologyMap_eq (a : A →ₗ[R] B) (b : B →ₗ[R] C) (a' : A' →ₗ[R] B') (b' : B' →ₗ[R] C')
    (v v' : B →ₗ[R] B') (hk hr hk' hr') (h : B →ₗ[R] A') (k : C →ₗ[R] B')
    (e : v - v' = a' ∘ₗ h + k ∘ₗ b) :
    homologyMap a b a' b' v hk hr = homologyMap a b a' b' v' hk' hr' := by
  refine homology_hom_ext fun x hx => ?_
  rw [homologyMap_cls, homologyMap_cls, cls_eq]
  refine ⟨h x, ?_⟩
  have := LinearMap.congr_fun e x
  simpa [hx] using this.symm

/-- An equivalence of rows gives an equivalence of homology. -/
def homologyEquiv (a : A →ₗ[R] B) (b : B →ₗ[R] C) (a' : A' →ₗ[R] B') (b' : B' →ₗ[R] C')
    (p : A ≃ₗ[R] A') (q : B ≃ₗ[R] B') (r : C ≃ₗ[R] C')
    (l : ∀ x, a' (p x) = q (a x)) (m : ∀ x, b' (q x) = r (b x)) :
    homology a b ≃ₗ[R] homology a' b' :=
  LinearEquiv.ofLinearMap
    (homologyMap a b a' b' q (fun x hx => by simp [m, hx]) fun x => ⟨p x, l x⟩)
    (homologyMap a' b' a b q.symm
      (fun x hx => r.injective (by
        rw [← m, LinearEquiv.coe_toLinearMap, q.apply_symm_apply, hx, map_zero]))
      fun x => ⟨p.symm x, q.injective (by rw [← l]; simp)⟩)
    (homology_hom_ext fun x hx => by simp)
    (homology_hom_ext fun x hx => by simp)

end ThreeTerms

/-! ### Choices one after the other -/

/-- Dependent choice in the form that is used for resolutions. -/
theorem exists_seq {α : ℕ → Type*} (good : ∀ n, α n → Prop) (r : ∀ n, α n → α (n + 1) → Prop)
    (a : α 0) (h : good 0 a) (step : ∀ n a, good n a → ∃ b, good (n + 1) b ∧ r n a b) :
    ∃ s : ∀ n, α n, s 0 = a ∧ ∀ n, r n (s n) (s (n + 1)) := by
  choose next hn hr using step
  let t : ∀ n, {a : α n // good n a} := fun n =>
    Nat.rec ⟨a, h⟩ (fun n b => ⟨next n b.1 b.2, hn n b.1 b.2⟩) n
  exact ⟨fun n => (t n).1, rfl, fun n => hr n _ (t n).2⟩

/-! ### Resolutions -/

variable (R : Type u) [CommRing R]

/-- A projective resolution `⋯ → X 1 → X 0 → M → 0`. -/
structure Resolution (M : Type v) [AddCommGroup M] [Module R M] where
  X : ℕ → Type w
  [grp : ∀ n, AddCommGroup (X n)]
  [mod : ∀ n, Module R (X n)]
  [proj : ∀ n, Module.Projective R (X n)]
  d : ∀ n, X (n + 1) →ₗ[R] X n
  ε : X 0 →ₗ[R] M
  surj : Surjective ε
  exact₀ : Exact (d 0) ε
  exact : ∀ n, Exact (d (n + 1)) (d n)

attribute [instance] Resolution.grp Resolution.mod Resolution.proj

variable {R}
variable {M : Type*} [AddCommGroup M] [Module R M]

namespace Resolution

/-- The map out of degree `n`; it is zero in degree `0`. -/
def low (P : Resolution R M) : ∀ n, P.X n →ₗ[R] P.X (n - 1)
  | 0 => 0
  | n + 1 => P.d n

@[simp] theorem low_zero (P : Resolution R M) : P.low 0 = 0 := rfl
@[simp] theorem low_succ (P : Resolution R M) (n : ℕ) : P.low (n + 1) = P.d n := rfl

theorem low_comp_d (P : Resolution R M) (n : ℕ) : P.low n ∘ₗ P.d n = 0 := by
  cases n with
  | zero => simp
  | succ n => exact (P.exact n).linearMap_comp_eq_zero

theorem d_comp_d (P : Resolution R M) (n : ℕ) : P.d n ∘ₗ P.d (n + 1) = 0 :=
  (P.exact n).linearMap_comp_eq_zero

/-- `P` has length `n` if the modules beyond degree `n` are zero. -/
def LengthLE (P : Resolution R M) (n : ℕ) : Prop := ∀ i, n < i → Subsingleton (P.X i)

end Resolution

variable (N : Type*) [AddCommGroup N] [Module R N]

/-- `Tor_n(M,N)` computed by the resolution `P` of `M`: the homology of `P ⊗ N`. -/
abbrev Tor (P : Resolution R M) (n : ℕ) : Type _ :=
  homology ((P.d n).rTensor N) ((P.low n).rTensor N)

/-- `Ext^n(M,N)` computed by the resolution `P` of `M`: the homology of `Hom(P,N)`. -/
abbrev Ext (P : Resolution R M) (n : ℕ) : Type _ :=
  homology (LinearMap.lcomp R N (P.low n)) (LinearMap.lcomp R N (P.d n))

/-! ### Free resolutions exist -/

section Existence

variable (R) in
/-- The successive kernels. -/
def kernels (M : Type (max u v)) [AddCommGroup M] [Module R M] : ℕ → ModuleCat.{max u v} R
  | 0 => ModuleCat.of R M
  | n + 1 => ModuleCat.of R
      (Finsupp.linearCombination R (id : kernels M n → kernels M n)).ker

variable (R) in
/-- Map a free module onto `M`, then a free module onto the kernel, and so on. -/
def freeResolution (M : Type (max u v)) [AddCommGroup M] [Module R M] :
    Resolution.{u, max u v, max u v} R M where
  X n := kernels R M n →₀ R
  d n := (Submodule.subtype _).comp
    (Finsupp.linearCombination R (id : kernels R M (n + 1) → kernels R M (n + 1)))
  ε := Finsupp.linearCombination R (id : kernels R M 0 → kernels R M 0)
  surj := Finsupp.linearCombination_id_surjective R (kernels R M 0)
  exact₀ x := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_id_surjective R (kernels R M 1) ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (Finsupp.linearCombination R (id : kernels R M 1 → kernels R M 1) y).property
  exact n x := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Finsupp.linearCombination_id_surjective R (kernels R M (n + 2))
        ⟨x, Subtype.ext hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact congrArg Subtype.val
        (Finsupp.linearCombination R (id : kernels R M (n + 2) → kernels R M (n + 2)) y).property

end Existence

/-! ### Exact sequences that end in a given module -/

variable (R) in
/-- An exact sequence `⋯ → X 1 → X 0 → M → 0` of arbitrary modules. -/
structure LeftSequence (M : Type v) [AddCommGroup M] [Module R M] where
  X : ℕ → Type w
  [grp : ∀ n, AddCommGroup (X n)]
  [mod : ∀ n, Module R (X n)]
  d : ∀ n, X (n + 1) →ₗ[R] X n
  ε : X 0 →ₗ[R] M
  surj : Surjective ε
  exact₀ : Exact (d 0) ε
  exact : ∀ n, Exact (d (n + 1)) (d n)

attribute [instance] LeftSequence.grp LeftSequence.mod

namespace LeftSequence

/-- An exact sequence of projective modules is a resolution. -/
def toResolution (S : LeftSequence R M) (h : ∀ n, Module.Projective R (S.X n)) :
    Resolution R M where
  X := S.X
  d := S.d
  ε := S.ε
  surj := S.surj
  exact₀ := S.exact₀
  exact := S.exact

/-- The modules `⋯, 0, 0, A`. -/
def selfX (A : Type w) : ℕ → Type w
  | 0 => A
  | _ + 1 => PUnit

instance (A : Type w) [AddCommGroup A] : ∀ n, AddCommGroup (selfX A n)
  | 0 => inferInstanceAs (AddCommGroup A)
  | _ + 1 => (PUnit.addCommGroup : AddCommGroup PUnit.{w + 1})

instance (A : Type w) [AddCommGroup A] [Module R A] : ∀ n, Module R (selfX A n)
  | 0 => inferInstanceAs (Module R A)
  | _ + 1 => (PUnit.module : Module R PUnit.{w + 1})

instance (A : Type w) (n : ℕ) : Subsingleton (selfX A (n + 1)) :=
  inferInstanceAs (Subsingleton PUnit.{w + 1})

/-- The sequence `⋯ → 0 → 0 → M → M → 0`. -/
def self (M : Type w) [AddCommGroup M] [Module R M] : LeftSequence.{u, w, w} R M where
  X := selfX M
  d _ := 0
  ε := (LinearMap.id : M →ₗ[R] M)
  surj := surjective_id
  exact₀ _ := ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  exact _ _ := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩

/-- The modules `⋯, X 1, X 0, A`. -/
def consX (A : Type w) (X : ℕ → Type w) : ℕ → Type w
  | 0 => A
  | n + 1 => X n

instance (A : Type w) (X : ℕ → Type w) [AddCommGroup A] [∀ n, AddCommGroup (X n)] :
    ∀ n, AddCommGroup (consX A X n)
  | 0 => inferInstanceAs (AddCommGroup A)
  | n + 1 => inferInstanceAs (AddCommGroup (X n))

instance (A : Type w) (X : ℕ → Type w) [AddCommGroup A] [∀ n, AddCommGroup (X n)] [Module R A]
    [∀ n, Module R (X n)] : ∀ n, Module R (consX A X n)
  | 0 => inferInstanceAs (Module R A)
  | n + 1 => inferInstanceAs (Module R (X n))

/-- Begin with a surjection `p : A → M` and continue with a sequence for its kernel. -/
def cons {A : Type w} [AddCommGroup A] [Module R A] (p : A →ₗ[R] M) (hp : Surjective p)
    (S : LeftSequence.{u, w, w} R p.ker) : LeftSequence R M where
  X := consX A S.X
  d
    | 0 => p.ker.subtype ∘ₗ S.ε
    | n + 1 => S.d n
  ε := p
  surj := hp
  exact₀ x := ⟨fun h => (S.surj ⟨x, h⟩).imp fun _ hy => congrArg Subtype.val hy,
    fun ⟨y, hy⟩ => hy ▸ (S.ε y).property⟩
  exact
    | 0 => fun x => ⟨fun h => (S.exact₀ x).mp (Subtype.ext h),
        fun h => congrArg Subtype.val ((S.exact₀ x).mpr h)⟩
    | n + 1 => S.exact n

/-- Leave out the module `X 0`: a sequence for the kernel of `X 0 → M`. -/
def tail (S : LeftSequence R M) : LeftSequence R S.ε.ker where
  X n := S.X (n + 1)
  d n := S.d (n + 1)
  ε := (S.d 0).codRestrict S.ε.ker fun x => S.exact₀.apply_apply_eq_zero x
  surj := fun ⟨x, hx⟩ => ((S.exact₀ x).mp hx).imp fun _ hy => Subtype.ext hy
  exact₀ x := by
    rw [← S.exact 0 x]
    exact Subtype.ext_iff
  exact n := S.exact (n + 1)

end LeftSequence

/-- A projective module is its own resolution. -/
def Resolution.self (M : Type w) [AddCommGroup M] [Module R M] [Module.Projective R M] :
    Resolution.{u, w, w} R M :=
  (LeftSequence.self M).toResolution fun
    | 0 => inferInstanceAs (Module.Projective R M)
    | n + 1 => by
      have : Subsingleton ((LeftSequence.self (R := R) M).X (n + 1)) :=
        inferInstanceAs (Subsingleton (LeftSequence.selfX M (n + 1)))
      have := Module.Free.of_subsingleton R ((LeftSequence.self (R := R) M).X (n + 1))
      infer_instance

theorem Resolution.self_length (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Projective R M] : (Resolution.self (R := R) M).LengthLE 0
  | 0, h => absurd h (lt_irrefl 0)
  | n + 1, _ => inferInstanceAs (Subsingleton (LeftSequence.selfX M (n + 1)))

/-- A resolution of length `n` gives no `Tor` beyond degree `n`. -/
theorem tor_of_length {P : Resolution R M} {n : ℕ} (h : P.LengthLE n) {i : ℕ} (hi : n < i) :
    Subsingleton (Tor N P i) := by
  have := h i hi
  exact subsingleton_of_exact _ _ fun x => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
    fun _ => (congrArg _ (Subsingleton.elim x 0)).trans (map_zero _)⟩

/-- A resolution of length `n` gives no `Ext` beyond degree `n`. -/
theorem ext_of_length {P : Resolution R M} {n : ℕ} (h : P.LengthLE n) {i : ℕ} (hi : n < i) :
    Subsingleton (Ext N P i) := by
  have := h i hi
  exact subsingleton_of_exact _ _ fun x => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
    fun _ => (congrArg _ (Subsingleton.elim x 0)).trans (map_zero _)⟩

end Arche.Lessons.Homological.SharedA
