import Mathlib
import Arche.Lessons.ExactSequences.Five

/-! Complexes, subcomplexes and the homology of a pair of subcomplexes, by representatives.
The index `k` counts vertices, as in `Arche.Lessons.Simplicial.Chains`: the module `M k` has the
classical degree `k - 1`, and `M 0` is the place of the augmentation. -/
noncomputable section
namespace Arche.Lessons.Singular.Pairs
open Function
universe u v w

/-- A complex of modules `… → M 2 → M 1 → M 0`. -/
structure Cx (R : Type v) [CommRing R] where
  M : ℕ → Type u
  [grp : ∀ k, AddCommGroup (M k)]
  [mod : ∀ k, Module R (M k)]
  d : ∀ k, M (k+1) →ₗ[R] M k
  dd : ∀ k x, d k (d (k+1) x) = 0
attribute [instance] Cx.grp Cx.mod

variable {R : Type v} [CommRing R]

/-- A subcomplex. -/
structure Sub (C : Cx.{u} R) where
  S : ∀ k, Submodule R (C.M k)
  cl : ∀ k x, x ∈ S (k+1) → C.d k x ∈ S k

/-- A map of complexes. -/
structure Hom (C : Cx.{u} R) (D : Cx.{w} R) where
  f : ∀ k, C.M k →ₗ[R] D.M k
  comm : ∀ k x, D.d k (f (k+1) x) = f k (C.d k x)

variable {C : Cx.{u} R} {D : Cx.{w} R}

def Hom.id (C : Cx.{u} R) : Hom C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

instance : LE (Sub C) := ⟨fun P Q => ∀ k, P.S k ≤ Q.S k⟩
def all (C : Cx.{u} R) : Sub C := ⟨fun _ => ⊤, fun _ _ _ => trivial⟩
def none (C : Cx.{u} R) : Sub C := ⟨fun _ => ⊥, fun k x h => by
  rw [(Submodule.mem_bot R).mp h, map_zero]; exact Submodule.zero_mem _⟩
def meet (P Q : Sub C) : Sub C :=
  ⟨fun k => P.S k ⊓ Q.S k, fun k x h => ⟨P.cl k x h.1, Q.cl k x h.2⟩⟩
def join (P Q : Sub C) : Sub C := ⟨fun k => P.S k ⊔ Q.S k, fun k x h => by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.add_mem_sup (P.cl k a ha) (Q.cl k b hb)⟩

lemma le_refl (P : Sub C) : P ≤ P := fun _ => le_rfl
lemma none_le (P : Sub C) : none C ≤ P := fun _ => bot_le
lemma le_all (P : Sub C) : P ≤ all C := fun _ => le_top

/-- Chains of `P` whose boundary lies in `Q`. -/
def Z (P Q : Sub C) : ∀ k, Submodule R (C.M k)
  | 0 => P.S 0
  | k+1 => P.S (k+1) ⊓ (Q.S k).comap (C.d k)

/-- Boundaries of chains of `P`, up to chains of `Q`. -/
def B (P Q : Sub C) (k : ℕ) : Submodule R (C.M k) := (P.S (k+1)).map (C.d k) ⊔ Q.S k

/-- The homology of `P / Q` for `Q ≤ P`, by representatives. -/
abbrev H (P Q : Sub C) (k : ℕ) := Z P Q k ⧸ (B P Q k).comap (Z P Q k).subtype

variable {P Q A : Sub C} {P' Q' A' : Sub D} {k : ℕ}

def cls {z : C.M k} (h : z ∈ Z P Q k) : H P Q k := Submodule.Quotient.mk ⟨z,h⟩

lemma rep (x : H P Q k) : ∃ (z : C.M k) (h : z ∈ Z P Q k), x = cls h := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact ⟨x.val,x.property,rfl⟩

lemma cls_zero {z : C.M k} (h : z ∈ Z P Q k) : cls h = 0 ↔ z ∈ B P Q k :=
  Submodule.Quotient.mk_eq_zero ((B P Q k).comap (Z P Q k).subtype)

lemma cls_eq {z w : C.M k} (h : z ∈ Z P Q k) (g : w ∈ Z P Q k) :
    cls h = cls g ↔ z - w ∈ B P Q k :=
  Submodule.Quotient.eq ((B P Q k).comap (Z P Q k).subtype)

lemma Z_le : Z P Q k ≤ P.S k := by
  cases k
  · exact le_rfl
  · exact inf_le_left

lemma dZ {k : ℕ} {x : C.M (k+1)} (h : x ∈ P.S (k+1)) (hQ : C.d k x ∈ A.S k) :
    C.d k x ∈ Z A Q k := by
  cases k with
  | zero => exact hQ
  | succ k => exact ⟨hQ, by change C.d k (C.d (k+1) x) ∈ Q.S k; rw [C.dd]; exact Submodule.zero_mem _⟩

lemma mem_B {z : C.M k} : z ∈ B P Q k ↔ ∃ x ∈ P.S (k+1), ∃ q ∈ Q.S k, C.d k x + q = z := by
  rw [B, Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,q,hq,e⟩; exact ⟨x,hx,q,hq,e⟩
  · rintro ⟨x,hx,q,hq,e⟩; exact ⟨_,⟨x,hx,rfl⟩,q,hq,e⟩

/-- `f` sends `P` into `P'`. -/
def Into (f : Hom C D) (P : Sub C) (P' : Sub D) := ∀ k, ∀ x ∈ P.S k, f.f k x ∈ P'.S k

lemma Into.Z {f : Hom C D} (hP : Into f P P') (hQ : Into f Q Q') {z : C.M k}
    (h : z ∈ Z P Q k) : f.f k z ∈ Z P' Q' k := by
  cases k with
  | zero => exact hP _ _ h
  | succ k =>
    refine ⟨hP _ _ h.1, ?_⟩
    change D.d k _ ∈ Q'.S k
    rw [f.comm]
    exact hQ _ _ h.2

lemma Into.B {f : Hom C D} (hP : Into f P P') (hQ : Into f Q Q') {z : C.M k}
    (h : z ∈ B P Q k) : f.f k z ∈ B P' Q' k := by
  obtain ⟨x,hx,q,hq,rfl⟩ := mem_B.mp h
  exact mem_B.mpr ⟨_,hP _ _ hx,_,hQ _ _ hq,by rw [f.comm,map_add]⟩

/-- The map on the homology of pairs. -/
def map (f : Hom C D) (hP : Into f P P') (hQ : Into f Q Q') (k : ℕ) :
    H P Q k →ₗ[R] H P' Q' k :=
  Submodule.mapQ _ _ ((f.f k).restrict (fun _ h => hP.Z hQ h)) (fun _ h => hP.B hQ h)

@[simp] lemma map_cls (f : Hom C D) (hP : Into f P P') (hQ : Into f Q Q')
    {z : C.M k} (h : z ∈ Z P Q k) : map f hP hQ k (cls h) = cls (hP.Z hQ h) := rfl

lemma into_id (h : P ≤ A) : Into (Hom.id C) P A := fun k _ hx => h k hx

/-- The map induced by inclusions. -/
abbrev inc {P Q A E : Sub C} (h : P ≤ A) (g : Q ≤ E) (k : ℕ) : H P Q k →ₗ[R] H A E k :=
  map (Hom.id C) (into_id h) (into_id g) k

/-- Homotopic maps agree on homology: `∂h + h∂ = g - f` with `h` compatible with the pairs. -/
theorem homotopic (f g : Hom C D) (hP : Into f P P') (hQ : Into f Q Q')
    (gP : Into g P P') (gQ : Into g Q Q') (h : ∀ k, C.M k →ₗ[R] D.M (k+1))
    (h₀ : ∀ x, D.d 0 (h 0 x) = g.f 0 x - f.f 0 x)
    (h₁ : ∀ k x, D.d (k+1) (h (k+1) x) + h k (C.d k x) = g.f (k+1) x - f.f (k+1) x)
    (p : ∀ k, ∀ x ∈ P.S k, h k x ∈ P'.S (k+1)) (q : ∀ k, ∀ x ∈ Q.S k, h k x ∈ Q'.S (k+1))
    (k : ℕ) : map f hP hQ k = map g gP gQ k := by
  ext x
  obtain ⟨z,hz,e⟩ := rep (Submodule.Quotient.mk x)
  change map f hP hQ k (Submodule.Quotient.mk x) = map g gP gQ k (Submodule.Quotient.mk x)
  rw [e,map_cls,map_cls]
  symm
  apply (cls_eq _ _).mpr
  apply mem_B.mpr
  cases k with
  | zero => exact ⟨h 0 z,p _ _ hz,0,Submodule.zero_mem _,by rw [h₀,add_zero]⟩
  | succ k => exact ⟨h _ z,p _ _ hz.1,h k (C.d k z),q _ _ hz.2,h₁ k z⟩

/-- An injective map that sends `P` onto `P'` and `Q` onto `Q'` gives isomorphisms. -/
theorem bij_of_image (f : Hom C D) (hP : Into f P P') (hQ : Into f Q Q')
    (inj : ∀ k, Injective (f.f k)) (sP : ∀ k, ∀ y ∈ P'.S k, ∃ x ∈ P.S k, f.f k x = y)
    (sQ : ∀ k, ∀ y ∈ Q'.S k, ∃ x ∈ Q.S k, f.f k x = y) (k : ℕ) :
    Bijective (map f hP hQ k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨a,ha,b,hb,e⟩ := mem_B.mp ((cls_zero _).mp hx)
    obtain ⟨a,ha',rfl⟩ := sP _ a ha
    obtain ⟨b,hb',rfl⟩ := sQ _ b hb
    refine (cls_zero _).mpr (mem_B.mpr ⟨a,ha',b,hb',inj k ?_⟩)
    rw [map_add,← f.comm]
    exact e
  · intro y
    obtain ⟨z,hz,rfl⟩ := rep y
    obtain ⟨x,hx,rfl⟩ := sP _ z (Z_le hz)
    refine ⟨cls (z := x) ?_,rfl⟩
    cases k with
    | zero => exact hx
    | succ k =>
      refine ⟨hx,?_⟩
      obtain ⟨q,hq,e⟩ := sQ _ _ hz.2
      rw [f.comm] at e
      change C.d k x ∈ Q.S k
      rw [← inj k e]
      exact hq

/-! ### The sequence of a triple -/

/-- The connecting map: the class of `z` with `∂z` in `A` goes to the class of `∂z`. -/
def con (_g : A ≤ P) (_l : Q ≤ A) (k : ℕ) : H P A (k+1) →ₗ[R] H A Q k :=
  Submodule.mapQ _ _ ((C.d k).restrict (p := Z P A (k+1)) (q := Z A Q k)
    (fun _ h => dZ h.1 h.2)) (by
      intro x hx
      obtain ⟨y,_,a,ha,e⟩ := mem_B.mp (show x.val ∈ B P A (k+1) from hx)
      refine mem_B.mpr ⟨a,ha,0,Submodule.zero_mem _,?_⟩
      change _ = C.d k x.val
      rw [← e,map_add,C.dd,zero_add,add_zero])

@[simp] lemma con_cls (g : A ≤ P) (l : Q ≤ A) {z : C.M (k+1)} (h : z ∈ Z P A (k+1)) :
    con g l k (cls h) = cls (dZ h.1 h.2) := rfl

section exact
variable (g : A ≤ P) (l : Q ≤ A)

theorem exact_mid (k : ℕ) : Exact (inc g (le_refl Q) k) (inc (le_refl P) l k) := by
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  constructor
  · intro h
    obtain ⟨y,hy,a,ha,e⟩ := mem_B.mp ((cls_zero _).mp h)
    have e : C.d k y + a = z := e
    have az : a ∈ Z A Q k := by
      cases k with
      | zero => exact ha
      | succ k =>
        refine ⟨ha,?_⟩
        have := hz.2
        rw [← e] at this
        simpa [C.dd] using this
    refine ⟨cls az,(cls_eq _ _).mpr (mem_B.mpr ⟨-y,Submodule.neg_mem _ hy,0,
      Submodule.zero_mem _,?_⟩)⟩
    change C.d k (-y) + 0 = a - z
    rw [← e,map_neg]; abel
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩ := rep y
    rw [← hy]
    exact (cls_zero _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,a,Z_le ha,by simp [Hom.id]⟩)

theorem exact_right (k : ℕ) : Exact (inc (le_refl P) l (k+1)) (con g l k) := by
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  constructor
  · intro h
    obtain ⟨a,ha,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp h)
    have e : C.d k a + q = C.d k z := e
    refine ⟨cls (z := z - a) ⟨Submodule.sub_mem _ hz.1 (g _ ha),?_⟩,?_⟩
    · change C.d k (z - a) ∈ Q.S k
      rw [map_sub,← e,add_sub_cancel_left]; exact hq
    · refine (cls_eq _ _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,-a,Submodule.neg_mem _ ha,?_⟩)
      change _ = z - a - z
      rw [map_zero]; abel
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩ := rep y
    rw [← hy]
    exact (cls_zero _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,_,ha.2,by simp [Hom.id]⟩)

theorem exact_left (k : ℕ) : Exact (con g l k) (inc g (le_refl Q) k) := by
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  constructor
  · intro h
    obtain ⟨y,hy,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp h)
    have e : C.d k y + q = z := e
    have hd : C.d k y ∈ A.S k := by
      rw [← add_sub_cancel_right (C.d k y) q,e]
      exact Submodule.sub_mem _ (Z_le hz) (l _ hq)
    refine ⟨cls (z := y) ⟨hy,hd⟩,(cls_eq _ _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,-q,
      Submodule.neg_mem _ hq,?_⟩)⟩
    change _ = C.d k y - z
    rw [← e,map_zero]; abel
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩ := rep y
    rw [← hy]
    exact (cls_zero _).mpr (mem_B.mpr ⟨a,ha.1,0,Submodule.zero_mem _,add_zero _⟩)

/-- The sequence ends with a surjective map in the lowest degree. -/
theorem end_surj : Surjective (inc (le_refl P) l 0) := by
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  exact ⟨cls (z := z) hz,rfl⟩
end exact

/-! ### The five lemma for maps of triples -/
section five
variable (f : Hom C D) (hP : Into f P P') (hA : Into f A A') (hQ : Into f Q Q')
  (g : A ≤ P) (l : Q ≤ A) (g' : A' ≤ P') (l' : Q' ≤ A')

lemma sq₁ (x) : map f hP hQ k (inc g (le_refl Q) k x) = inc g' (le_refl Q') k (map f hA hQ k x) := by
  obtain ⟨z,hz,rfl⟩ := rep x; rfl
lemma sq₂ (x) : map f hP hA k (inc (le_refl P) l k x) = inc (le_refl P') l' k (map f hP hQ k x) := by
  obtain ⟨z,hz,rfl⟩ := rep x; rfl
lemma sq₃ (x) : map f hA hQ k (con g l k x) = con g' l' k (map f hP hA (k+1) x) := by
  obtain ⟨z,hz,rfl⟩ := rep x
  simp only [con_cls,map_cls]
  congr 1
  exact (f.comm _ _).symm

private lemma toZero {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {f : M →ₗ[R] N} (h : Surjective f) : Exact f (0 : N →ₗ[R] PUnit.{1}) :=
  fun x => ⟨fun _ => h x, fun _ => rfl⟩

include g l g' l' in
/-- Isomorphisms for `(A,Q)` and `(P,Q)` give isomorphisms for `(P,A)`. -/
theorem five_rel (h₁ : ∀ k, Bijective (map f hA hQ k)) (h₂ : ∀ k, Bijective (map f hP hQ k))
    (k : ℕ) : Bijective (map f hP hA k) := by
  cases k with
  | zero =>
    exact ExactSequences.Five.chase _ _ _ (0 : PUnit.{1} →ₗ[R] PUnit.{1})
      _ _ _ (0 : PUnit.{1} →ₗ[R] PUnit.{1}) _ _ _ LinearMap.id LinearMap.id
      (exact_mid g l 0) (toZero (end_surj l)) (toZero fun _ => ⟨0,rfl⟩ )
      (exact_mid g' l' 0) (toZero (end_surj l')) (toZero fun _ => ⟨0,rfl⟩)
      (sq₁ f hP hA hQ g g') (sq₂ f hP hA hQ l l') (fun _ => rfl) (fun _ => rfl)
      (h₁ 0).2 (h₂ 0) bijective_id injective_id
  | succ k =>
    exact ExactSequences.Five.chase _ _ _ _ _ _ _ _ _ _ _ _ _
      (exact_mid g l _) (exact_right g l k) (exact_left g l k)
      (exact_mid g' l' _) (exact_right g' l' k) (exact_left g' l' k)
      (sq₁ f hP hA hQ g g') (sq₂ f hP hA hQ l l') (sq₃ f hP hA hQ g l g' l')
      (sq₁ f hP hA hQ g g') (h₁ _).2 (h₂ _) (h₁ _) (h₂ _).1

include g l g' l' in
/-- Isomorphisms for `(A,Q)` and `(P,A)` give isomorphisms for `(P,Q)`. -/
theorem five_mid (h₁ : ∀ k, Bijective (map f hA hQ k)) (h₂ : ∀ k, Bijective (map f hP hA k))
    (k : ℕ) : Bijective (map f hP hQ k) := by
  cases k with
  | zero =>
    exact ExactSequences.Five.chase _ _ _ (0 : _ →ₗ[R] PUnit.{1})
      _ _ _ (0 : _ →ₗ[R] PUnit.{1}) _ _ _ _ LinearMap.id
      (exact_left g l 0) (exact_mid g l 0) (toZero (end_surj l))
      (exact_left g' l' 0) (exact_mid g' l' 0) (toZero (end_surj l'))
      (sq₃ f hP hA hQ g l g' l') (sq₁ f hP hA hQ g g') (sq₂ f hP hA hQ l l') (fun _ => rfl)
      (h₂ 1).2 (h₁ 0) (h₂ 0) injective_id
  | succ k =>
    exact ExactSequences.Five.chase _ _ _ _ _ _ _ _ _ _ _ _ _
      (exact_left g l _) (exact_mid g l _) (exact_right g l _)
      (exact_left g' l' _) (exact_mid g' l' _) (exact_right g' l' _)
      (sq₃ f hP hA hQ g l g' l') (sq₁ f hP hA hQ g g') (sq₂ f hP hA hQ l l')
      (sq₃ f hP hA hQ g l g' l') (h₂ _).2 (h₁ _) (h₂ _) (h₁ _).1

include g l g' l' in
/-- Isomorphisms for `(P,Q)` and `(P,A)` give isomorphisms for `(A,Q)`. -/
theorem five_sub (h₁ : ∀ k, Bijective (map f hP hQ k)) (h₂ : ∀ k, Bijective (map f hP hA k))
    (k : ℕ) : Bijective (map f hA hQ k) :=
  ExactSequences.Five.chase _ _ _ _ _ _ _ _ _ _ _ _ _
    (exact_right g l k) (exact_left g l k) (exact_mid g l k)
    (exact_right g' l' k) (exact_left g' l' k) (exact_mid g' l' k)
    (sq₂ f hP hA hQ l l') (sq₃ f hP hA hQ g l g' l') (sq₁ f hP hA hQ g g')
    (sq₂ f hP hA hQ l l') (h₁ _).2 (h₂ _) (h₁ _) (h₂ _).1
end five
end Arche.Lessons.Singular.Pairs
