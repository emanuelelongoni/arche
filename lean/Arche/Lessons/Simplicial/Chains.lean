import Mathlib

/-! A face family includes the empty face for augmentation. The actual
vertices are the singleton faces, so subcomplexes share an ambient type.
Index k counts vertices (classical degree k - 1). -/
noncomputable section
namespace Arche.Lessons.Simplicial.Chains

structure Complex (V : Type) [Finite V] where
  faces : Set (Finset V)
  empty : ∅ ∈ faces
  down : ∀ {s t}, s ∈ faces → t ⊆ s → t ∈ faces

variable {V W : Type} [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
variable (R : Type) [CommRing R]

abbrev E (V : Type) := ExteriorAlgebra R (V →₀ R)
def vtx (a : V) : E R V := ExteriorAlgebra.ι R (Finsupp.single a 1)
def word : List V → E R V
  | [] => 1
  | a :: l => vtx R a * word l

def C (K : Complex V) (k : ℕ) : Submodule R (E R V) :=
  Submodule.span R {x | ∃ l : List V, l.length = k ∧ l.toFinset ∈ K.faces ∧ word R l = x}

lemma gen {K : Complex V} {l : List V} (h : l.toFinset ∈ K.faces) :
    word R l ∈ C R K l.length :=
  Submodule.subset_span ⟨l,rfl,h,rfl⟩

def d : E R V →ₗ[R] E R V :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (V →₀ R)))
    (Finsupp.linearCombination R (fun _ => (1 : R)))

omit [Finite V] [DecidableEq V] in
@[simp] lemma d_one : d R (1 : E R V) = 0 := by
  simp [d]

omit [Finite V] [DecidableEq V] in
lemma d_join (a : V) (x : E R V) :
    d R (vtx R a * x) = x - vtx R a * d R x := by
  simpa [d, vtx, ExteriorAlgebra.ι] using CliffordAlgebra.contractLeft_ι_mul
    (Q := (0 : QuadraticForm R (V →₀ R)))
    (Finsupp.linearCombination R (fun _ => (1 : R))) (Finsupp.single a 1) x

lemma join_mem {K L : Complex V} {k : ℕ} (a : V)
    (h : ∀ s ∈ K.faces, s.card ≤ k → insert a s ∈ L.faces)
    {x : E R V} (hx : x ∈ C R K k) : vtx R a * x ∈ C R L (k+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl,hl,rfl⟩ := hx
    apply gen R (l := a :: l)
    rw [List.toFinset_cons]
    exact h _ hl (List.toFinset_card_le _)
  | zero => simp
  | add x y _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
  | smul r x _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ r u

def simplex (s : Finset V) : Complex V :=
  ⟨{t | t ⊆ s}, Finset.empty_subset _, fun h g => Finset.Subset.trans g h⟩

lemma d_word (l : List V) (K : Complex V) (hl : l.toFinset ∈ K.faces) :
    d R (word R l) ∈ C R K (l.length - 1) := by
  induction l generalizing K with
  | nil => simp [word]
  | cons a l ih =>
    rw [word, d_join, List.length_cons, Nat.add_sub_cancel]
    rw [List.toFinset_cons] at hl
    apply Submodule.sub_mem _ (gen R (K.down hl (Finset.subset_insert _ _)))
    cases l with
    | nil => simp [word]
    | cons b t =>
      exact join_mem R (K := simplex (b :: t).toFinset) a
        (fun _ hs _ => K.down hl (Finset.insert_subset_insert a hs))
        (ih _ (Finset.Subset.refl _))

lemma d_mem {K : Complex V} {k : ℕ} {x : E R V} (hx : x ∈ C R K k) :
    d R x ∈ C R K (k-1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl,hl,rfl⟩ := hx
    exact d_word R l K hl
  | zero => simp
  | add x y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
  | smul r x _ u => rw [map_smul]; exact Submodule.smul_mem _ r u

def diff (red : Bool) (k : ℕ) : E R V →ₗ[R] E R V :=
  if red = true ∨ 1 < k then d R else 0

def Z (K : Complex V) (red : Bool) (k : ℕ) :=
  C R K k ⊓ LinearMap.ker (diff R red k)

def B (K : Complex V) (red : Bool) (k : ℕ) :=
  (C R K (k+1)).map (diff R red (k+1))

abbrev H (K : Complex V) (red : Bool) (k : ℕ) :=
  (Z R K red k) ⧸ (B R K red k).comap (Z R K red k).subtype

def IsMap (K : Complex V) (L : Complex W) (f : V → W) :=
  ∀ s ∈ K.faces, s.image f ∈ L.faces

def push (f : V → W) : E R V →ₐ[R] E R W :=
  ExteriorAlgebra.map (Finsupp.linearCombination R (fun a => Finsupp.single (f a) (1 : R)))

end Arche.Lessons.Simplicial.Chains

namespace Arche.Lessons.Simplicial.Chains
variable {V : Type} (R : Type) [CommRing R]

lemma word_perm {l t : List V} (h : l.Perm t) :
    word R l = word R t ∨ word R l = -word R t := by
  induction h with
  | nil => exact .inl rfl
  | cons a _ ih =>
    rw [word, word]
    rcases ih with h|h <;> simp [h]
  | swap a b t =>
    right
    simp only [word, ← mul_assoc]
    rw [show vtx R b * vtx R a = -(vtx R a * vtx R b) from
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul]
  | trans _ _ u v =>
    rcases u with h|h <;> rcases v with g|g <;> simp [h,g]

lemma word_zero {l : List V} (h : ¬ l.Nodup) : word R l = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨p,t,rfl⟩ := List.append_of_mem ha
      have hp := (List.perm_middle (a := a) (l₁ := p) (l₂ := t)).cons a
      have z : word R (a :: a :: (p ++ t)) = 0 := by
        rw [word, word, ← mul_assoc, show vtx R a * vtx R a = 0 from
          ExteriorAlgebra.ι_sq_zero _, zero_mul]
      rcases word_perm R hp with e|e <;> simpa [z] using e
    · rw [word, ih (fun hl => h (List.nodup_cons.mpr ⟨ha,hl⟩)), mul_zero]

variable [LinearOrder V]
def ordered (s : Finset V) := List.ofFn (s.orderEmbOfFin rfl)
@[simp] lemma ordered_set (s : Finset V) : (ordered s).toFinset = s := by
  ext x
  simp only [ordered, List.mem_toFinset, List.mem_ofFn]
  change x ∈ Set.range (s.orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin, Finset.mem_coe]

def basis : Module.Basis (Finset V) R (E R V) :=
  (Finsupp.basisSingleOne : Module.Basis V R (V →₀ R)).ExteriorAlgebra

lemma canonical (s : Finset V) : basis R s = word R (ordered s) := by
  have prod (l : List V) : word R l = (l.map (vtx R)).prod := by
    induction l <;> simp_all [word]
  rw [basis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : s.card = s.card),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, prod, ordered, List.map_ofFn]
  rfl

lemma oriented {l : List V} (h : l.Nodup) :
    word R l = basis R l.toFinset ∨ word R l = -basis R l.toFinset := by
  rw [canonical]
  apply word_perm
  apply (List.perm_ext_iff_of_nodup h (List.nodup_ofFn.mpr (l.toFinset.orderEmbOfFin rfl).injective)).mpr
  intro a
  change a ∈ l ↔ a ∈ ordered l.toFinset
  rw [← List.mem_toFinset (l := ordered _), ordered_set, List.mem_toFinset]

variable [Finite V]
abbrev Face (K : Complex V) (k : ℕ) := {s : Finset V // s ∈ K.faces ∧ s.card = k}

lemma basis_mem {K : Complex V} {s : Finset V} (hs : s ∈ K.faces) :
    basis R s ∈ C R K s.card := by
  rw [canonical]
  simpa [show (ordered s).length = s.card by simp [ordered]] using
    gen R (K := K) (l := ordered s) (by rwa [ordered_set])

lemma span_faces (K : Complex V) (k : ℕ) :
    Submodule.span R (Set.range (fun s : Face K k => basis R s.val)) = C R K k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    have hh := basis_mem R (K := K) s.property.1
    rw [s.property.2] at hh
    exact hh
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl,h,rfl⟩
  by_cases hn : l.Nodup
  · have hb : basis R l.toFinset ∈ Submodule.span R
        (Set.range (fun s : Face K l.length => basis R s.val)) :=
      Submodule.subset_span ⟨⟨_,h,List.toFinset_card_of_nodup hn⟩,rfl⟩
    rcases oriented R hn with g|g
    · rwa [g]
    · rw [g]; exact Submodule.neg_mem _ hb
  · rw [word_zero R hn]; exact Submodule.zero_mem _

def faceBasis (K : Complex V) (k : ℕ) : Module.Basis (Face K k) R (C R K k) :=
  (Module.Basis.span ((basis R).linearIndependent.comp
    (fun s : Face K k => s.val) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (span_faces R K k))

@[simp] lemma faceBasis_val (K : Complex V) (k : ℕ) (s : Face K k) :
    (faceBasis R K k s).val = basis R s.val := by
  simp [faceBasis]

end Arche.Lessons.Simplicial.Chains
