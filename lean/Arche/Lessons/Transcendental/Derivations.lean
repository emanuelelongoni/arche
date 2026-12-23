import Arche.Lessons.Transcendental.Basis
import Arche.Lessons.Transcendental.DerivationExtension
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Kaehler.Basic

/-! Derivations of a finitely generated extension `L/K` and separable generation. -/

namespace Arche.Lessons.Transcendental.Derivations
open IntermediateField Module DerivationExtension
open Cardinal (mk)

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The field `E(c)`, again as a field between `K` and `L`. -/
noncomputable abbrev adj (E : IntermediateField K L) (c : L) : IntermediateField K L :=
  (E⟮c⟯).restrictScalars K

lemma le_adj (E : IntermediateField K L) (c : L) : E ≤ adj E c :=
  fun y hy => (E⟮c⟯).algebraMap_mem ⟨y, hy⟩

lemma mem_adj (E : IntermediateField K L) (c : L) : c ∈ adj E c := mem_adjoin_simple_self E c

/-- `L = E(c₁,…,c_k)`, and each `c_i` is separable over `E(c₁,…,c_{i-1})`. -/
def SepChain : IntermediateField K L → List L → Prop
  | E, [] => E = ⊤
  | E, c :: l => IsSeparable E c ∧ SepChain (adj E c) l

/-- `L = E(c₁,…,c_k)`. -/
def Generates (E : IntermediateField K L) (l : List L) : Prop := E ⊔ adjoin K {x | x ∈ l} = ⊤

lemma Generates.tail {E : IntermediateField K L} {c : L} {l : List L} (h : Generates E (c :: l)) :
    Generates (adj E c) l := by
  rw [Generates, eq_top_iff] at h ⊢
  refine h.trans (sup_le ((le_adj E c).trans le_sup_left) (adjoin_le_iff.mpr fun x hx => ?_))
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (le_sup_left : adj E x ≤ _) (mem_adj E x)
  · exact (le_sup_right : adjoin K {x | x ∈ l} ≤ _) (subset_adjoin K _ hx)

/-- An element that is separable over `E` is separable over `E(c)`. -/
lemma tower_top {E M : Type*} [Field E] [Field M] [Algebra E M] (c : M) {y : M}
    (h : IsSeparable E y) : IsSeparable E⟮c⟯ y := IsSeparable.tower_top _ h

/-- If all elements of `L` are separable over `E`, every list of generators is such a chain. -/
lemma sepChain_of_separable (l : List L) (E : IntermediateField K L) (hl : Generates E l)
    (hs : ∀ y : L, IsSeparable E y) : SepChain E l := by
  induction l generalizing E with
  | nil => simpa [Generates, SepChain] using hl
  | cons c l ih =>
    exact ⟨hs c, ih (adj E c) hl.tail fun y => tower_top c (hs y)⟩

/-! ### Step 1 -/

/-- Step 1: the numbers of extensions of an embedding multiply along `E ⊆ E(c) ⊆ L`, and the
number for `E(c)` is `[E(c) : E]` if `c` is separable. -/
lemma count_step {E M : Type*} [Field E] [Field M] [Algebra E M] {c : M} (hc : IsSeparable E c)
    (fd : FiniteDimensional E⟮c⟯ M) (h : Field.finSepDegree E⟮c⟯ M = finrank E⟮c⟯ M) :
    FiniteDimensional E M ∧ Field.finSepDegree E M = finrank E M := by
  have fc : FiniteDimensional E E⟮c⟯ := adjoin.finiteDimensional hc.isIntegral
  have h1 := (finSepDegree_adjoin_simple_eq_finrank_iff E M c hc.isIntegral.isAlgebraic).mpr hc
  refine ⟨Module.Finite.trans E⟮c⟯ M, ?_⟩
  rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic E E⟮c⟯ M, h1, h, finrank_mul_finrank]

/-- Step 1: if the inclusion of `E` has `[M : E]` extensions to `M`, then it has `[E(y) : E]`
extensions to `E(y)`, and so `y` is separable. -/
lemma separable_of_count {E M : Type*} [Field E] [Field M] [Algebra E M]
    (fd : FiniteDimensional E M) (hc : Field.finSepDegree E M = finrank E M) (y : M) :
    IsSeparable E y := by
  have alg : IsAlgebraic E y := Algebra.IsAlgebraic.isAlgebraic y
  have fy : FiniteDimensional E⟮y⟯ M := FiniteDimensional.right E E⟮y⟯ M
  have h1 := finSepDegree_adjoin_simple_le_finrank E M y alg
  have h2 := Field.finSepDegree_le_finrank E⟮y⟯ M
  rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic E E⟮y⟯ M,
    ← finrank_mul_finrank E E⟮y⟯ M] at hc
  refine (finSepDegree_adjoin_simple_eq_finrank_iff E M y alg).mp (h1.antisymm ?_)
  have pos : 0 < finrank E⟮y⟯ M := finrank_pos
  by_contra hlt
  exact absurd hc (Nat.mul_lt_mul_of_lt_of_le (not_le.mp hlt) h2 pos).ne

/-- Step 1, the count: the inclusion of `E` has exactly `[L : E]` extensions to `L`. -/
lemma count (l : List L) (E : IntermediateField K L) (h : SepChain E l) :
    FiniteDimensional E L ∧ Field.finSepDegree E L = finrank E L := by
  induction l generalizing E with
  | nil =>
    have hE : E = ⊤ := h
    subst hE
    have h1 : finrank (⊤ : IntermediateField K L) L = 1 := IntermediateField.finrank_top
    have fd : FiniteDimensional (⊤ : IntermediateField K L) L :=
      FiniteDimensional.of_finrank_pos (by omega)
    refine ⟨fd, le_antisymm (Field.finSepDegree_le_finrank _ _) ?_⟩
    rw [h1]
    exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := h
    obtain ⟨fd, hcount⟩ := ih (adj E c) hl
    exact count_step hc fd hcount

/-- Step 1: every element of `L` is separable over `E`. -/
theorem separable_of_chain {l : List L} {E : IntermediateField K L} (h : SepChain E l) (y : L) :
    IsSeparable E y := by
  obtain ⟨fd, hc⟩ := count l E h
  exact separable_of_count fd hc y

/-! ### Extending derivations through a chain -/

/-- A derivation on `E` extends through a chain of separable elements to exactly one on `L`. -/
lemma extend_chain (l : List L) (E : IntermediateField K L) (h : SepChain E l)
    (D : Derivation ℤ E L) : ∃! D' : Derivation ℤ L L, ∀ y : E, D' y = D y := by
  induction l generalizing E with
  | nil =>
    have hE : E = ⊤ := h
    subst hE
    let f : L →+ L :=
      { toFun := fun y => D ⟨y, mem_top⟩
        map_zero' := D.map_zero
        map_add' := fun a b => D.map_add ⟨a, mem_top⟩ ⟨b, mem_top⟩ }
    refine ⟨Derivation.mk' f.toIntLinearMap fun a b => D.leibniz ⟨a, mem_top⟩ ⟨b, mem_top⟩,
      fun y => rfl, fun D₂ h₂ => Derivation.ext fun y => h₂ ⟨y, mem_top⟩⟩
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := h
    obtain ⟨D₁, h₁, hu₁⟩ := (derivation_extension D c).2.1 hc.isIntegral.isAlgebraic hc
    obtain ⟨D', h', hu'⟩ := ih (adj E c) hl D₁
    refine ⟨D', fun y => (h' ⟨y, le_adj E c y.2⟩).trans (h₁ y), fun D₂ h₂ => hu' D₂ fun y => ?_⟩
    -- the restriction of `D₂` to `E(c)` extends `D`, so it is `D₁`
    let R : Derivation ℤ E⟮c⟯ L :=
      Derivation.mk' (D₂.toLinearMap.toAddMonoidHom.comp
        (algebraMap E⟮c⟯ L).toAddMonoidHom).toIntLinearMap fun a b => D₂.leibniz a b
    exact DFunLike.congr_fun (hu₁ R fun a => h₂ a) y

/-- The rules for sums, products and quotients determine a derivation from its values on
generators. -/
lemma zero_on_adjoin (D : Derivation ℤ L L) (hK : ∀ k : K, D (algebraMap K L k) = 0) {S : Set L}
    (hS : ∀ x ∈ S, D x = 0) {y : L} (hy : y ∈ adjoin K S) : D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap k => exact hK k
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

/-! ### Step 2 -/

/-- Step 2: if `0` is the only derivation on `L` that is `0` on `E`, then each generator is
separable over the field generated by `E` and those before it. -/
lemma sepChain_of_no_derivation (l : List L) (E : IntermediateField K L) (hl : Generates E l)
    (hD : ∀ D : Derivation ℤ L L, (∀ y : E, D y = 0) → D = 0) : SepChain E l := by
  induction l generalizing E with
  | nil => simpa [Generates, SepChain] using hl
  | cons c l ih =>
    -- all generators after `c` are separable, so `c` is the last one that can fail
    have hchain := ih (adj E c) hl.tail fun D h => hD D fun y => h ⟨y, le_adj E c y.2⟩
    refine ⟨?_, hchain⟩
    by_contra hc
    obtain ⟨D₁, h₁, h₁'⟩ : ∃ D₁ : Derivation ℤ E⟮c⟯ L,
        Extends (0 : Derivation ℤ E L) D₁ ∧ D₁ (AdjoinSimple.gen E c) = 1 := by
      by_cases ha : IsAlgebraic E c
      · exact ((derivation_extension (0 : Derivation ℤ E L) c).2.2 ha hc rfl 1).exists
      · exact ((derivation_extension (0 : Derivation ℤ E L) c).1 ha 1).exists
    obtain ⟨D, h, -⟩ := extend_chain l (adj E c) hchain D₁
    have h0 : D = 0 := hD D fun y => (h ⟨y, le_adj E c y.2⟩).trans (h₁ y)
    have h1 : D c = 1 := (h ⟨c, mem_adj E c⟩).trans h₁'
    rw [h0] at h1
    exact zero_ne_one h1

/-- Step 2: then `L` is finite over `E`, and all its elements are separable over `E`. -/
theorem separable_of_no_derivation {l : List L} {E : IntermediateField K L} (hl : Generates E l)
    (hD : ∀ D : Derivation ℤ L L, (∀ y : E, D y = 0) → D = 0) :
    FiniteDimensional E L ∧ ∀ y : L, IsSeparable E y :=
  have h := sepChain_of_no_derivation l E hl hD
  ⟨(count l E h).1, separable_of_chain h⟩

/-! ### Step 3 -/

/-- Step 3: on `K(S)`, for a finite subset `S` of a basis, the values on `S` can be prescribed. -/
lemma prescribe {B : Set L} (hB : AlgebraicIndependent K ((↑) : B → L)) (w : L → L) {S : Set L}
    (hS : S.Finite) (hSB : S ⊆ B) :
    ∃ D : Derivation ℤ (adjoin K S) L, (∀ k : K, D (algebraMap K (adjoin K S) k) = 0) ∧
      ∀ (b : L) (hb : b ∈ S), D ⟨b, subset_adjoin K S hb⟩ = w b := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, fun _ => rfl, fun b hb => absurd hb (Set.notMem_empty b)⟩
  | @insert b S hbS _ ih =>
    obtain ⟨D, hK, hD⟩ := ih ((Set.subset_insert b S).trans hSB)
    have tr := Basis.transcendental_rest hB ((Set.subset_insert b S).trans hSB)
      (hSB (Set.mem_insert b S)) hbS
    obtain ⟨D', ⟨h, h'⟩, -⟩ := (derivation_extension D b).1 tr (w b)
    have e : adjoin K (insert b S) = adj (adjoin K S) b := by
      rw [adj, adjoin_adjoin_left, Set.union_singleton]
    suffices H : ∀ (E : IntermediateField K L), E = adj (adjoin K S) b →
        ∀ hE : ∀ c ∈ insert b S, c ∈ E, ∃ D : Derivation ℤ E L,
          (∀ k : K, D (algebraMap K E k) = 0) ∧
          ∀ (c : L) (hc : c ∈ insert b S), D ⟨c, hE c hc⟩ = w c from
      H _ e fun c hc => subset_adjoin K _ hc
    rintro E rfl hE
    refine ⟨D', fun k => (h (algebraMap K (adjoin K S) k)).trans (hK k), fun c hc => ?_⟩
    rcases hc with rfl | hc
    · exact h'
    · exact (h ⟨c, subset_adjoin K S hc⟩).trans (hD c hc)

/-- A derivation that is `0` on `K` is linear over `K`. -/
def toK (D : Derivation ℤ L L) (h : ∀ k : K, D (algebraMap K L k) = 0) : Derivation K L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun k x => by
        rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, RingHom.id_apply, smul_eq_mul,
          Algebra.smul_def] }
    D.leibniz

/-- The values of a derivation on a family of elements. -/
def values {ι : Type*} (a : ι → L) : Derivation K L L →ₗ[L] (ι → L) where
  toFun D i := D (a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `L/K` is separably generated: all elements of `L` are separable over `K(B)` for some
transcendence basis `B`. -/
def SeparablyGenerated (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  ∃ B : Set L, IsTranscendenceBasis K ((↑) : B → L) ∧ ∀ y : L, IsSeparable (adjoin K B) y

section
variable {m : ℕ} (a : Fin m → L) (ha : adjoin K (Set.range a) = ⊤)

include ha in
lemma generates (E : IntermediateField K L) : Generates E (List.ofFn a) := by
  have : {x | x ∈ List.ofFn a} = Set.range a := by
    ext x; exact List.mem_ofFn
  rw [Generates, this, ha, sup_top_eq]

include ha in
/-- A transcendence basis is finite. -/
lemma basis_finite {B : Set L} (hB : IsTranscendenceBasis K ((↑) : B → L)) : B.Finite :=
  (Basis.independent_card_le (Set.finite_range a)
    (fun x => by rw [ha]; exact isAlgebraic_algebraMap (⟨x, mem_top⟩ : (⊤ : IntermediateField K L)))
    hB.1).1

include ha in
/-- Step 3: for a separating basis `B` the values on `B` give an isomorphism from `Der_K(L)`. -/
theorem values_bijective {B : Set L} (hB : IsTranscendenceBasis K ((↑) : B → L))
    (hs : ∀ y : L, IsSeparable (adjoin K B) y) :
    Function.Bijective (values (K := K) ((↑) : B → L)) := by
  classical
  have chain := sepChain_of_separable (List.ofFn a) (adjoin K B) (generates a ha _) hs
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro D hD
    have h0 (y : adjoin K B) : D.restrictScalars ℤ (y : L) = 0 :=
      zero_on_adjoin _ (fun k => D.map_algebraMap k) (fun x hx => congrFun hD ⟨x, hx⟩) y.2
    have := (extend_chain _ _ chain 0).unique (y₁ := D.restrictScalars ℤ) (y₂ := 0) h0 fun _ => rfl
    exact Derivation.ext fun x => DFunLike.congr_fun this x
  · intro w
    obtain ⟨D, hK, hD⟩ := prescribe hB.1 (fun x => if h : x ∈ B then w ⟨x, h⟩ else 0)
      (basis_finite a ha hB) subset_rfl
    obtain ⟨D', h', -⟩ := extend_chain _ _ chain D
    refine ⟨toK D' fun k => (h' (algebraMap K (adjoin K B) k)).trans (hK k), funext fun b => ?_⟩
    refine (h' ⟨b, subset_adjoin K B b.2⟩).trans ((hD b b.2).trans ?_)
    simp

include ha in
/-- Step 3: `dim Der_K(L) = |B|`. -/
theorem rank_of_separating {B : Set L} (hB : IsTranscendenceBasis K ((↑) : B → L))
    (hs : ∀ y : L, IsSeparable (adjoin K B) y) :
    Module.rank L (Derivation K L L) = mk B := by
  have := (basis_finite a ha hB).fintype
  rw [(LinearEquiv.ofBijective _ (values_bijective a ha hB hs)).rank_eq, rank_fun', Cardinal.mk_fintype]

include ha in
/-- Step 4: a derivation is determined by its values on the generators. -/
lemma values_injective : Function.Injective (values (K := K) a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  refine Derivation.ext fun y => zero_on_adjoin (D.restrictScalars ℤ)
    (fun k => D.map_algebraMap k) (S := Set.range a) ?_ (ha ▸ mem_top)
  rintro _ ⟨i, rfl⟩
  exact congrFun hD i

end

/-- Step 4, linear algebra: if the coordinates `e_i` together are injective on `V`, then `dim V`
of them are already injective. -/
lemma choose_coordinates {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {ι : Type*} [Finite ι] (e : V →ₗ[L] (ι → L)) (he : Function.Injective e) :
    ∃ S : Set ι, S.ncard = finrank L V ∧ ∀ v : V, (∀ i ∈ S, e v i = 0) → v = 0 := by
  let f : ι → Dual L V := fun i => (LinearMap.proj i).comp e
  obtain ⟨κ, c, hc, hspan, hli⟩ := exists_linearIndependent' L f
  have htop : Submodule.span L (Set.range f) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span L (Set.range f))]
    have : (Submodule.span L (Set.range f)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      exact he ((funext fun i => hv (f i) (Submodule.subset_span ⟨i, rfl⟩)).trans e.map_zero.symm)
    rw [this, Submodule.dualAnnihilator_bot]
  have := Finite.of_injective c hc
  have := Fintype.ofFinite κ
  refine ⟨Set.range c, ?_, fun v hv => he ?_⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hc, Set.ncard_univ, Nat.card_eq_fintype_card,
      ← finrank_span_eq_card hli, hspan, htop, finrank_top, Subspace.dual_finrank_eq]
  · have hall : ∀ g ∈ Submodule.span L (Set.range (f ∘ c)), g v = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg => obtain ⟨k, rfl⟩ := hg; exact hv (c k) ⟨k, rfl⟩
      | zero => rfl
      | add g g' _ _ hg hg' => rw [LinearMap.add_apply, hg, hg', add_zero]
      | smul r g _ hg => rw [LinearMap.smul_apply, hg, smul_zero]
    rw [hspan, htop] at hall
    rw [map_zero]
    exact funext fun i => hall (f i) Submodule.mem_top

/-- Step 4: `dim Der_K(L)` of the generators generate a field over which all of `L` is separable. -/
theorem exists_separating {m : ℕ} (a : Fin m → L) (ha : adjoin K (Set.range a) = ⊤) :
    ∃ T : Set L, T.Finite ∧ mk T ≤ Module.rank L (Derivation K L L) ∧
      ∀ y : L, IsSeparable (adjoin K T) y := by
  have inj := values_injective a ha
  have fd : FiniteDimensional L (Derivation K L L) := Module.Finite.of_injective _ inj
  obtain ⟨S, hS, hS'⟩ := choose_coordinates _ inj
  have hT : (a '' S).Finite := Set.toFinite _
  refine ⟨a '' S, hT, ?_, (separable_of_no_derivation (generates a ha (adjoin K (a '' S))) ?_).2⟩
  · rw [← finrank_eq_rank, ← hS, ← Set.cast_ncard hT]
    exact_mod_cast Set.ncard_image_le (Set.toFinite S)
  · intro D hD
    have hK (k : K) : D (algebraMap K L k) = 0 := hD (algebraMap K (adjoin K (a '' S)) k)
    have := hS' (toK D hK) fun i hi => hD ⟨a i, subset_adjoin K _ ⟨i, hi, rfl⟩⟩
    exact Derivation.ext fun x => DFunLike.congr_fun this x

/-- The property that defines the space of differentials `d : L → Ω`. -/
def IsUniversal {Ω : Type v} [AddCommGroup Ω] [Module L Ω] [Module K Ω]
    (d : Derivation K L Ω) : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]
    (D : Derivation K L V), ∃! φ : Ω →ₗ[L] V, ∀ x, D x = φ (d x)

/-- Step 5: `Der_K(L)` is the dual space of `Ω`. -/
noncomputable def dualEquiv {Ω : Type v} [AddCommGroup Ω] [Module L Ω] [Module K Ω]
    [IsScalarTower K L Ω] (d : Derivation K L Ω) (hd : IsUniversal d) :
    Dual L Ω ≃ₗ[L] Derivation K L L :=
  LinearEquiv.ofBijective
    { toFun := fun φ => φ.compDer d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun φ ψ h => (hd L (φ.compDer d)).unique (fun _ => rfl) fun x => DFunLike.congr_fun h x,
      fun D => by
        obtain ⟨φ, hφ, -⟩ := hd L D
        exact ⟨φ, Derivation.ext fun x => (hφ x).symm⟩⟩

/-- `fld.transcendental.derivations.proof`. Let `L = K(a₁,…,a_m)`.
(a) `trdeg (L/K) ≤ dim Der_K(L) ≤ m`.
(b) `trdeg (L/K) = dim Der_K(L)` if and only if `L/K` is separably generated.
(c) The space of differentials has the same dimension as `Der_K(L)`. -/
theorem derivations {m : ℕ} (a : Fin m → L) (ha : adjoin K (Set.range a) = ⊤) :
    (Algebra.trdeg K L ≤ Module.rank L (Derivation K L L) ∧
      Module.rank L (Derivation K L L) ≤ m) ∧
    (Algebra.trdeg K L = Module.rank L (Derivation K L L) ↔ SeparablyGenerated K L) ∧
    (∀ (Ω : Type v) [AddCommGroup Ω] [Module L Ω] [Module K Ω] [IsScalarTower K L Ω]
      (d : Derivation K L Ω), IsUniversal d →
        Module.rank L Ω = Module.rank L (Derivation K L L)) := by
  have inj := values_injective a ha
  have fd : FiniteDimensional L (Derivation K L L) := Module.Finite.of_injective _ inj
  obtain ⟨T, hTf, hT, hTs⟩ := exists_separating a ha
  obtain ⟨B, -, hBT, hB⟩ := Basis.exists_basis (Set.empty_subset T)
    ((algebraicIndependent_empty_iff _ _).mpr (algebraMap K L).injective)
    fun x => (hTs x).isIntegral.isAlgebraic
  have hle : mk B ≤ mk T := Cardinal.mk_le_mk_of_subset hBT
  refine ⟨⟨?_, ?_⟩, ⟨fun h => ?_, ?_⟩, fun Ω _ _ _ _ d hd => ?_⟩
  · rw [← Basis.card_eq_trdeg hB]; exact hle.trans hT
  · have := LinearMap.rank_le_of_injective _ inj
    rwa [rank_fun', Fintype.card_fin] at this
  · -- the subset has as many elements as the whole set, so it is the whole set
    have hcard : mk T ≤ mk B := by rw [Basis.card_eq_trdeg hB, h]; exact hT
    have e : B = T := by
      refine Set.eq_of_subset_of_ncard_le hBT ?_ hTf
      rw [← Set.cast_ncard hTf, ← Set.cast_ncard (hTf.subset hBT)] at hcard
      exact_mod_cast hcard
    exact ⟨B, hB, e ▸ hTs⟩
  · rintro ⟨C, hC, hs⟩
    rw [rank_of_separating a ha hC hs, Basis.card_eq_trdeg hC]
  · have e := dualEquiv d hd
    have : FiniteDimensional L (Dual L Ω) := Module.Finite.equiv e.symm
    have : FiniteDimensional L Ω := Module.finite_dual_iff L |>.mp this
    rw [← e.rank_eq, ← finrank_eq_rank, ← finrank_eq_rank, Subspace.dual_finrank_eq]

/-- Part (c) for Mathlib's space of differentials `Ω[L⁄K]`. -/
theorem rank_kaehler {m : ℕ} (a : Fin m → L) (ha : adjoin K (Set.range a) = ⊤) :
    Module.rank L (Ω[L⁄K]) = Module.rank L (Derivation K L L) := by
  refine (derivations a ha).2.2 (Ω[L⁄K]) (KaehlerDifferential.D K L) fun V _ _ _ _ D =>
    ⟨D.liftKaehlerDifferential, fun x => (D.liftKaehlerDifferential_comp_D x).symm, fun φ hφ => ?_⟩
  exact Derivation.liftKaehlerDifferential_unique _ _
    (Derivation.ext fun x => (hφ x).symm.trans (D.liftKaehlerDifferential_comp_D x).symm)

/-- The last remark of the statement: in characteristic `0` equality always holds. -/
theorem trdeg_eq_of_charZero [CharZero K] {m : ℕ} (a : Fin m → L)
    (ha : adjoin K (Set.range a) = ⊤) :
    Algebra.trdeg K L = Module.rank L (Derivation K L L) := by
  refine (derivations a ha).2.1.mpr ?_
  obtain ⟨B, -, -, hB⟩ := Basis.exists_basis (Set.empty_subset (Set.univ : Set L))
    ((algebraicIndependent_empty_iff _ _).mpr (algebraMap K L).injective)
    fun x => Basis.isAlgebraic_mem (Set.mem_univ x)
  refine ⟨B, hB, fun y => ?_⟩
  have := ((Basis.isBasis_iff.mp hB).2 y).isIntegral
  exact (minpoly.irreducible this).separable

end Arche.Lessons.Transcendental.Derivations
