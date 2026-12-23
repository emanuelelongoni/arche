import Arche.Lessons.Sheaves.Shared
import Arche.Lessons.Sheaves.Arcs

/-! Certificate for `top.sheaves.nerve.proof`: for a cover with connected intersections the Čech
complex of a constant sheaf is the complex of alternating simplicial cochains of the nerve. -/

namespace Arche.Lessons.Sheaves.Nerve
open TopologicalSpace Equiv

/-! ### Simplicial cochains -/

/-- A finite simplicial complex with vertices in `{0, …, m-1}`. -/
structure Complex (m : ℕ) where
  faces : Set (Finset (Fin m))
  nonempty : ∀ {s}, s ∈ faces → s.Nonempty
  down : ∀ {s t}, s ∈ faces → t ⊆ s → t.Nonempty → t ∈ faces

variable {m : ℕ} (K : Complex m) (R : Type) [CommRing R] {n : ℕ}

/-- The lists `(i_0, …, i_n)` of the vertices of a simplex, possibly with repetitions. -/
abbrev Complex.List (K : Complex m) (n : ℕ) :=
  {i : Fin (n + 1) → Fin m // Finset.univ.image i ∈ K.faces}

lemma image_perm (i : Fin n → Fin m) (s : Perm (Fin n)) :
    Finset.univ.image (i ∘ s) = Finset.univ.image i := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨a, h⟩ => ⟨s a, h⟩, fun ⟨a, h⟩ => ⟨s.symm a, by simpa using h⟩⟩

variable {R} in
/-- The values of a function on the lists of simplices, `0` on all other lists. -/
noncomputable def ext (f : K.List n → R) (i : Fin (n + 1) → Fin m) : R := by
  classical exact if h : Finset.univ.image i ∈ K.faces then f ⟨i, h⟩ else 0

variable {K R}

lemma ext_of_mem (f : K.List n → R) (i : K.List n) : ext K f i.1 = f i := dite_eq_left i.2

lemma ext_of_notMem (f : K.List n → R) {i : Fin (n + 1) → Fin m}
    (h : Finset.univ.image i ∉ K.faces) : ext K f i = 0 := dite_eq_right h

variable (K R)

/-- `C^n(K; R)`: functions on the lists of simplices that change their sign when two vertices are
exchanged and are `0` when two vertices are equal. -/
def cochains (n : ℕ) : AddSubgroup (K.List n → R) where
  carrier := {f | (∀ (i : K.List n) (a b : Fin (n + 1)), a ≠ b →
      f ⟨i.1 ∘ swap a b, by rw [image_perm]; exact i.2⟩ = -f i) ∧
    ∀ (i : K.List n) (a b : Fin (n + 1)), a ≠ b → i.1 a = i.1 b → f i = 0}
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ => rfl⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun i a b h => by simp [hf.1 i a b h, hg.1 i a b h, add_comm],
      fun i a b h e => by simp [hf.2 i a b h e, hg.2 i a b h e]⟩
  neg_mem' := fun {f} hf =>
    ⟨fun i a b h => by simp [hf.1 i a b h], fun i a b h e => by simp [hf.2 i a b h e]⟩

variable {K R}

lemma ext_alt {f : K.List n → R} (hf : f ∈ cochains K R n) : Alt (ext K f) := by
  constructor
  · intro i a b h
    by_cases hi : Finset.univ.image i ∈ K.faces
    · rw [ext_of_mem f ⟨i, hi⟩, ← hf.1 ⟨i, hi⟩ a b h]
      exact ext_of_mem f ⟨i ∘ swap a b, _⟩
    · rw [ext_of_notMem f hi, ext_of_notMem f (by rwa [image_perm]), neg_zero]
  · intro i a b h e
    by_cases hi : Finset.univ.image i ∈ K.faces
    · rw [ext_of_mem f ⟨i, hi⟩, hf.2 ⟨i, hi⟩ a b h e]
    · exact ext_of_notMem f hi

/-- A simplex without one vertex of its list. -/
def face (i : K.List (n + 1)) (k : Fin (n + 2)) : K.List n :=
  ⟨k.removeNth i.1, K.down i.2 (by
    intro x hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.univ_nonempty.image _)⟩

lemma altSum_ext (f : K.List n → R) (i : K.List (n + 1)) :
    altSum (ext K f) i.1 = ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • f (face i k) :=
  Finset.sum_congr rfl fun k _ => by rw [← ext_of_mem f (face i k)]; rfl

variable (K R)

/-- The simplicial differential
`(δ f)[v_0, …, v_{n+1}] = ∑ (-1)^k f[v_0, …, \hat{v_k}, …, v_{n+1}]`. -/
def d (n : ℕ) : cochains K R n →+ cochains K R (n + 1) where
  toFun f := ⟨fun i => ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • f.1 (face i k), by
    have h := (ext_alt f.2).altSum
    refine ⟨fun i a b hab => ?_, fun i a b hab e => ?_⟩
    · dsimp only
      rw [← altSum_ext, ← altSum_ext]
      exact h.1 i.1 a b hab
    · dsimp only
      rw [← altSum_ext]
      exact h.2 i.1 a b hab e⟩
  map_zero' := by ext i; simp
  map_add' f g := by ext i; simp [smul_add, Finset.sum_add_distrib]

lemma d_apply (f : cochains K R n) (i : K.List (n + 1)) :
    (d K R n f).1 i = ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • f.1 (face i k) := rfl

/-- The coboundaries of degree `n`. -/
def cobound : ∀ n, AddSubgroup (cochains K R n)
  | 0 => ⊥
  | n + 1 => (d K R n).range

/-- The simplicial cohomology `H^n(K; R)`. -/
abbrev HS (n : ℕ) := (d K R n).ker ⧸ (cobound K R n).addSubgroupOf (d K R n).ker

/-! ### The nerve -/

variable {X : Type} [TopologicalSpace X] (U : Fin m → Opens X)

/-- The nerve: the sets `{i_0, …, i_n}` with `U_{i_0} ∩ ⋯ ∩ U_{i_n} ≠ ∅`. -/
def nerve : Complex m where
  faces := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i}
  nonempty h := h.1
  down h hst ht := ⟨ht, h.2.imp fun _ hx i hi => hx i (hst hi)⟩

variable {U}

lemma list_mem_nerve {i : Fin (n + 1) → Fin m} :
    Finset.univ.image i ∈ (nerve U).faces ↔ ∃ x, x ∈ inter U i := by
  constructor
  · rintro ⟨-, x, hx⟩
    exact ⟨x, mem_inter.2 fun k => hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  · rintro ⟨x, hx⟩
    refine ⟨Finset.univ_nonempty.image _, x, fun j hj => ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    exact mem_inter.1 hx k

/-- Step 1: a function on the simplices as a family of constant functions. -/
noncomputable def Φ (R : Type) [CommRing R] (U : Fin m → Opens X) (n : ℕ) :
    cochains (nerve U) R n →+ C (constantSheaf X R) U n where
  toFun f := ⟨fun i => ⟨fun _ => ext _ f.1 i, IsLocallyConstant.const _⟩,
    fun i a b h => Subtype.ext (funext fun _ => (ext_alt f.2).1 i a b h),
    fun i a b h e => Subtype.ext (funext fun _ => (ext_alt f.2).2 i a b h e)⟩
  map_zero' := by
    refine Subtype.ext (funext fun i => Subtype.ext (funext fun x => ?_))
    change ext _ (0 : (nerve U).List n → R) i = 0
    simp [ext]
  map_add' f g := by
    refine Subtype.ext (funext fun i => Subtype.ext (funext fun x => ?_))
    change ext _ (f.1 + g.1) i = ext _ f.1 i + ext _ g.1 i
    by_cases h : Finset.univ.image i ∈ (nerve U).faces
    · rw [ext_of_mem _ ⟨i, h⟩, ext_of_mem _ ⟨i, h⟩, ext_of_mem _ ⟨i, h⟩]; rfl
    · rw [ext_of_notMem _ h, ext_of_notMem _ h, ext_of_notMem _ h, add_zero]

/-- Step 1: every cochain consists of constants, since a locally constant function on a connected
set is constant. -/
lemma Φ_bijective (hc : ∀ (n : ℕ) (i : Fin (n + 1) → Fin m),
    (inter U i : Set X) = ∅ ∨ IsConnected (inter U i : Set X)) (n : ℕ) :
    Function.Bijective (Φ R U n) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext i
    obtain ⟨x, hx⟩ := list_mem_nerve.1 i.2
    have := congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val h) i.1)) ⟨x, hx⟩
    exact (ext_of_mem f.1 i).symm.trans (this.trans (ext_of_mem g.1 i))
  · intro c
    have const : ∀ i (x y : inter U i), (c.1 i).1 x = (c.1 i).1 y := by
      intro i x y
      have hp : IsConnected (inter U i : Set X) :=
        (hc n i).resolve_left fun h => (h ▸ x.2 : x.1 ∈ (∅ : Set X))
      have : PreconnectedSpace (inter U i) := isPreconnected_iff_preconnectedSpace.1 hp.2
      exact IsLocallyConstant.apply_eq_of_preconnectedSpace (c.1 i).2 x y
    choose p hp using fun i : (nerve U).List n => list_mem_nerve.1 i.2
    refine ⟨⟨fun i => (c.1 i.1).1 ⟨p i, hp i⟩, fun i a b h => ?_, fun i a b h e => ?_⟩, ?_⟩
    · dsimp only
      rw [c.2.1 i.1 a b h]
      exact congrArg Neg.neg (const _ _ _)
    · dsimp only
      rw [c.2.2 i.1 a b h e]; rfl
    · refine Subtype.ext (funext fun i => Subtype.ext (funext fun x => ?_))
      have hi : Finset.univ.image i ∈ (nerve U).faces := list_mem_nerve.2 ⟨x.1, x.2⟩
      exact (ext_of_mem _ (⟨i, hi⟩ : (nerve U).List n)).trans (const _ _ _)

/-- Step 1: `δ` is given by the same formula, since restriction does not change a constant. -/
lemma Φ_d (f : cochains (nerve U) R n) :
    Φ R U (n + 1) (d (nerve U) R n f) = δ (constantSheaf X R) U n (Φ R U n f) := by
  refine Subtype.ext (funext fun i => Subtype.ext (funext fun x => ?_))
  have hi : Finset.univ.image i ∈ (nerve U).faces := list_mem_nerve.2 ⟨x.1, x.2⟩
  refine Eq.trans ?_ (δ_val (Φ R U n f) x).symm
  refine (ext_of_mem _ (⟨i, hi⟩ : (nerve U).List (n + 1))).trans ?_
  rw [d_apply, ← altSum_ext]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_of_mem _ (inter_removeNth_le U i k x.2)]
  rfl

/-- The isomorphism on cohomology. -/
lemma exists_iso (hc : ∀ (n : ℕ) (i : Fin (n + 1) → Fin m),
    (inter U i : Set X) = ∅ ∨ IsConnected (inter U i : Set X)) (n : ℕ) :
    Nonempty (H (constantSheaf X R) U n ≃+ HS (nerve U) R n) := by
  let e := fun n => AddEquiv.ofBijective (Φ R U n) (Φ_bijective R hc n)
  have he : ∀ n f, e (n + 1) (d (nerve U) R n f) = δ (constantSheaf X R) U n (e n f) :=
    fun n f => Φ_d R f
  have hker : ∀ f, f ∈ (d (nerve U) R n).ker ↔ e n f ∈ (δ (constantSheaf X R) U n).ker := by
    intro f
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← he, map_eq_zero_iff _ (e (n + 1)).injective]
  have hB : ∀ f, f ∈ cobound (nerve U) R n ↔ e n f ∈ B (constantSheaf X R) U n := by
    intro f
    cases n with
    | zero => exact (map_eq_zero_iff _ (e 0).injective).symm
    | succ n =>
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨e n g, (he n g).symm⟩
      · rintro ⟨g, hg⟩
        refine ⟨(e n).symm g, (e (n + 1)).injective ?_⟩
        rw [he, (e n).apply_symm_apply, hg]
  let k : (d (nerve U) R n).ker ≃+ (δ (constantSheaf X R) U n).ker :=
    { toFun := fun f => ⟨e n f.1, (hker f.1).1 f.2⟩
      invFun := fun g => ⟨(e n).symm g.1, (hker _).2 (by rw [(e n).apply_symm_apply]; exact g.2)⟩
      left_inv := fun f => Subtype.ext ((e n).symm_apply_apply f.1)
      right_inv := fun f => Subtype.ext ((e n).apply_symm_apply f.1)
      map_add' := fun f g => Subtype.ext (map_add (e n) f.1 g.1) }
  refine ⟨(QuotientAddGroup.congr _ _ k ?_).symm⟩
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (hB f.1).1 hf
  · intro hg
    refine ⟨k.symm g, (hB _).2 ?_, k.apply_symm_apply g⟩
    have h : e n (k.symm g).1 = g.1 := congrArg Subtype.val (k.apply_symm_apply g)
    exact (congrArg (· ∈ B (constantSheaf X R) U n) h).mpr hg

/-! ### The border of a triangle -/

section Triangle
variable {K : Complex 3} (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
include hK

lemma pair_mem (a b : Fin 3) : Finset.univ.image ![a, b] ∈ K.faces := by
  rw [hK]
  revert a b
  decide

/-- The number `f_{ab}`. -/
def ent (f : K.List 1 → ℤ) (a b : Fin 3) : ℤ := f ⟨![a, b], pair_mem hK a b⟩

lemma ent_symm {f : K.List 1 → ℤ} (hf : f ∈ cochains K ℤ 1) (a b : Fin 3) :
    ent hK f b a = -ent hK f a b := by
  rw [ent, ent, ← hf.1 ⟨![a, b], pair_mem hK a b⟩ 0 1 (by decide)]
  congr 2
  funext k; fin_cases k <;> rfl

lemma ent_self {f : K.List 1 → ℤ} (hf : f ∈ cochains K ℤ 1) (a : Fin 3) : ent hK f a a = 0 :=
  hf.2 ⟨![a, a], pair_mem hK a a⟩ 0 1 (by decide) rfl

omit hK in
lemma eq_pair (i : Fin 2 → Fin 3) : i = ![i 0, i 1] := by funext k; fin_cases k <;> rfl

omit hK in
lemma swap_two : ∀ a b : Fin 2, a ≠ b → swap a b = swap (0 : Fin 2) 1 := by decide

omit hK in
lemma eq_two (i : Fin 2 → Fin 3) (a b : Fin 2) (h : a ≠ b) (e : i a = i b) : i 0 = i 1 := by
  fin_cases a <;> fin_cases b
  · exact (h rfl).elim
  · exact e
  · exact e.symm
  · exact (h rfl).elim

omit hK in
lemma d_zero_apply (g : cochains K ℤ 0) (i : K.List 1) :
    (d K ℤ 0 g).1 i = g.1 (face i 0) - g.1 (face i 1) := by
  rw [d_apply, Fin.sum_univ_two]; simp [sub_eq_add_neg]

/-- All cochains of degree `1` are cocycles: a simplex with three different vertices is missing. -/
lemma all_cocycles (f : cochains K ℤ 1) : d K ℤ 1 f = 0 := by
  ext i
  have h : ¬ Function.Injective i.1 := fun h => ((hK _).1 i.2).2
    (Finset.image_univ_of_surjective (Finite.surjective_of_injective h))
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, e, hab⟩ := h
  exact (d K ℤ 1 f).2.2 i a b hab e

/-- The sum `f_{12} + f_{23} + f_{31}` of the triple of a cochain. -/
def total : (d K ℤ 1).ker →+ ℤ :=
  AddMonoidHom.mk' (fun f => ent hK f.1.1 0 1 + ent hK f.1.1 1 2 + ent hK f.1.1 2 0) fun f g => by
    change (ent hK f.1.1 0 1 + ent hK g.1.1 0 1) + (ent hK f.1.1 1 2 + ent hK g.1.1 1 2)
      + (ent hK f.1.1 2 0 + ent hK g.1.1 2 0) = _
    ring

lemma total_surjective : Function.Surjective (total hK) := by
  intro t
  let M : Fin 3 → Fin 3 → ℤ := ![![0, 0, -t], ![0, 0, 0], ![t, 0, 0]]
  have h1 : ∀ a b, M b a = -M a b := by intro a b; fin_cases a <;> fin_cases b <;> simp [M]
  have h2 : ∀ a, M a a = 0 := by intro a; fin_cases a <;> simp [M]
  let f : K.List 1 → ℤ := fun i => M (i.1 0) (i.1 1)
  have hf : f ∈ cochains K ℤ 1 := by
    refine ⟨fun i a b h => ?_, fun i a b h e => ?_⟩
    · have : swap a b = swap (0 : Fin 2) 1 := swap_two a b h
      simp only [f, this, Function.comp, swap_apply_left, swap_apply_right]
      exact h1 _ _
    · have : i.1 0 = i.1 1 := eq_two i.1 a b h e
      simp only [f, this, h2]
  refine ⟨⟨⟨f, hf⟩, all_cocycles hK _⟩, ?_⟩
  change M 0 1 + M 1 2 + M 2 0 = t
  simp [M]

/-- The coboundaries are the triples with the sum `0`. -/
lemma total_ker : (total hK).ker = (cobound K ℤ 1).addSubgroupOf (d K ℤ 1).ker := by
  ext f
  have single : ∀ a : Fin 3, Finset.univ.image (fun _ : Fin 1 => a) ∈ K.faces := by
    intro a; rw [hK]; revert a; decide
  constructor
  · intro hf
    have hs : ent hK f.1.1 0 1 + ent hK f.1.1 1 2 + ent hK f.1.1 2 0 = 0 := hf
    let c : Fin 3 → ℤ := ![0, ent hK f.1.1 0 1, ent hK f.1.1 0 1 + ent hK f.1.1 1 2]
    have hc : ∀ a b, c b - c a = ent hK f.1.1 a b := by
      have h10 := ent_symm hK f.1.2 0 1
      have h21 := ent_symm hK f.1.2 1 2
      have h02 := ent_symm hK f.1.2 2 0
      have h0 := ent_self hK f.1.2
      intro a b
      fin_cases a <;> fin_cases b <;> simp [c, h0] <;> linarith
    let g : cochains K ℤ 0 := ⟨fun i => c (i.1 0),
      fun _ a b h => (h (Subsingleton.elim (α := Fin 1) a b)).elim,
      fun _ a b h => (h (Subsingleton.elim (α := Fin 1) a b)).elim⟩
    refine ⟨g, ?_⟩
    ext i
    rw [d_zero_apply]
    refine (hc (i.1 0) (i.1 1)).trans ?_
    exact congrArg f.1.1 (Subtype.ext (eq_pair i.1).symm)
  · rintro ⟨g, hg⟩
    have h : ∀ a b, ent hK f.1.1 a b = g.1 ⟨fun _ => b, single b⟩ - g.1 ⟨fun _ => a, single a⟩ := by
      intro a b
      have : f.1 = d K ℤ 0 g := hg.symm
      rw [ent, this, d_zero_apply]
      refine congrArg₂ (· - ·) (congrArg g.1 (Subtype.ext (funext fun k => ?_)))
        (congrArg g.1 (Subtype.ext (funext fun k => ?_))) <;>
      · rw [Subsingleton.elim (α := Fin 1) k 0]; rfl
    change ent hK f.1.1 0 1 + ent hK f.1.1 1 2 + ent hK f.1.1 2 0 = 0
    rw [h, h, h]; ring

/-- Step 2: `H^1(∂Δ²; ℤ) ≅ ℤ`. -/
lemma triangle : Nonempty (HS K ℤ 1 ≃+ ℤ) :=
  ⟨(QuotientAddGroup.quotientAddEquivOfEq (total_ker hK).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (total hK) (total_surjective hK))⟩

end Triangle

/-- Step 2: the nerve of the three arcs is the border of a triangle. -/
lemma arcs_nerve (s : Finset (Fin 3)) :
    s ∈ (nerve Arcs.arc).faces ↔ s.Nonempty ∧ s ≠ Finset.univ := by
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx⟩ rfl
    exact Arcs.arc_triple x fun j => hx j (Finset.mem_univ j)
  · obtain ⟨c, hc⟩ : ∃ c, c ∉ s := by simpa [Finset.eq_univ_iff_forall] using h
    obtain ⟨z, hz⟩ := Arcs.exists_opposite c
    exact ⟨z, fun i hi => hz i fun h' => hc (h' ▸ hi)⟩

/-- Certifies `top.sheaves.nerve.proof`: if all members of a finite open cover are nonempty and all
intersections are empty or connected, then `Ȟ^n(U, R_X) ≅ H^n(N; R)` for the nerve `N`, every
commutative ring `R` and all `n`. The circle has a cover by three open arcs of this kind, whose nerve
is the border of a triangle, and `Ȟ^1(U, ℤ_X) ≅ ℤ`. -/
theorem certify :
    (∀ (X : Type) [TopologicalSpace X] (m : ℕ) (U : Fin m → Opens X), ⨆ i, U i = ⊤ →
      (∀ i, (U i : Set X).Nonempty) →
      (∀ (n : ℕ) (i : Fin (n + 1) → Fin m),
        (inter U i : Set X) = ∅ ∨ IsConnected (inter U i : Set X)) →
      ∀ (R : Type) [CommRing R] (n : ℕ),
        Nonempty (H (constantSheaf X R) U n ≃+ HS (nerve U) R n)) ∧
    ∃ U : Fin 3 → Opens Circle, ⨆ i, U i = ⊤ ∧ (∀ i, (U i : Set Circle).Nonempty) ∧
      (∀ (n : ℕ) (i : Fin (n + 1) → Fin 3),
        (inter U i : Set Circle) = ∅ ∨ IsConnected (inter U i : Set Circle)) ∧
      (∀ s, s ∈ (nerve U).faces ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧
      Nonempty (H (constantSheaf Circle ℤ) U 1 ≃+ ℤ) := by
  refine ⟨fun X _ m U _ _ hc R _ n => exists_iso R hc n, Arcs.arc, Arcs.arc_cover, fun i => ?_,
    ?_, arcs_nerve, ?_⟩
  · obtain ⟨z, hz⟩ := Arcs.exists_opposite (i + 1)
    exact ⟨z, hz i (by clear hz; revert i; decide)⟩
  · exact fun n i => (Set.eq_empty_or_nonempty _).imp_right fun h =>
      ⟨h, Arcs.arc_preconnected i n.succ_pos⟩
  · obtain ⟨e⟩ := exists_iso (U := Arcs.arc) ℤ (fun n i =>
      (Set.eq_empty_or_nonempty _).imp_right fun h => ⟨h, Arcs.arc_preconnected i n.succ_pos⟩) 1
    obtain ⟨e'⟩ := triangle arcs_nerve
    exact ⟨e.trans e'⟩

end Arche.Lessons.Sheaves.Nerve
