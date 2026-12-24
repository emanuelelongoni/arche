import Mathlib
import Arche.Lessons.Singular.Pairs

/-! Cochain complexes, their cohomology by representatives, the long exact sequence of a short
exact one, and the dual of an exact complex of projective modules
(top.singular.cohomology.proof, Step 1 and the algebra of Step 5). -/
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Cochains
open Function Arche.Lessons.Singular.Pairs
universe u v w w'

/-- A cochain complex `M 0 → M 1 → …`. -/
structure Co (R : Type v) [CommRing R] where
  M : ℕ → Type u
  [grp : ∀ k, AddCommGroup (M k)]
  [mod : ∀ k, Module R (M k)]
  δ : ∀ k, M k →ₗ[R] M (k+1)
  δδ : ∀ k x, δ (k+1) (δ k x) = 0
attribute [instance] Co.grp Co.mod

variable {R : Type v} [CommRing R]

structure CoHom (A : Co.{u} R) (B : Co.{w} R) where
  f : ∀ k, A.M k →ₗ[R] B.M k
  comm : ∀ k x, B.δ k (f k x) = f (k+1) (A.δ k x)

variable {A : Co.{u} R} {B : Co.{w} R} {C : Co.{w'} R}

/-- Coboundaries. -/
def Bd (A : Co.{u} R) : ∀ k, Submodule R (A.M k)
  | 0 => ⊥
  | k+1 => LinearMap.range (A.δ k)

/-- Cohomology: cocycles modulo coboundaries. -/
abbrev HH (A : Co.{u} R) (k : ℕ) :=
  LinearMap.ker (A.δ k) ⧸ (Bd A k).comap (LinearMap.ker (A.δ k)).subtype

variable {k : ℕ}
def cl {z : A.M k} (h : A.δ k z = 0) : HH A k := Submodule.Quotient.mk ⟨z,h⟩

lemma rep (x : HH A k) : ∃ (z : A.M k) (h : A.δ k z = 0), x = cl h := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact ⟨x.val,x.property,rfl⟩

lemma cl_zero {z : A.M k} (h : A.δ k z = 0) : cl h = 0 ↔ z ∈ Bd A k :=
  Submodule.Quotient.mk_eq_zero ((Bd A k).comap (LinearMap.ker (A.δ k)).subtype)
lemma cl_eq {z w : A.M k} (h : A.δ k z = 0) (g : A.δ k w = 0) : cl h = cl g ↔ z - w ∈ Bd A k :=
  Submodule.Quotient.eq ((Bd A k).comap (LinearMap.ker (A.δ k)).subtype)
lemma cl_congr {z w : A.M k} (h : A.δ k z = 0) (g : A.δ k w = 0) (e : z = w) : cl h = cl g := by
  subst e; rfl
lemma cl_add {z w : A.M k} (h : A.δ k z = 0) (g : A.δ k w = 0) :
    cl h + cl g = cl (z := z + w) (by rw [map_add,h,g,add_zero]) := rfl
lemma cl_smul (r : R) {z : A.M k} (h : A.δ k z = 0) :
    r • cl h = cl (z := r • z) (by rw [map_smul,h,smul_zero]) := rfl

lemma Bd_map (f : CoHom A B) {z : A.M k} (h : z ∈ Bd A k) : f.f k z ∈ Bd B k := by
  cases k with
  | zero => rw [(Submodule.mem_bot R).mp h,map_zero]; exact Submodule.zero_mem _
  | succ k => obtain ⟨y,rfl⟩ := h; exact ⟨f.f k y,f.comm k y⟩

/-- The induced map. -/
def hm (f : CoHom A B) (k : ℕ) : HH A k →ₗ[R] HH B k :=
  Submodule.mapQ _ _ ((f.f k).restrict (p := LinearMap.ker (A.δ k)) (q := LinearMap.ker (B.δ k))
    fun x h => by
      change B.δ k (f.f k x) = 0
      rw [f.comm,show A.δ k x = 0 from h,map_zero]) fun _ h => Bd_map f h

lemma hm_coc (f : CoHom A B) {z : A.M k} (h : A.δ k z = 0) : B.δ k (f.f k z) = 0 := by
  rw [f.comm,h,map_zero]
@[simp] lemma hm_cl (f : CoHom A B) {z : A.M k} (h : A.δ k z = 0) :
    hm f k (cl h) = cl (hm_coc f h) := rfl

lemma hm_zero (f : CoHom A B) {z : A.M k} (h : A.δ k z = 0) :
    hm f k (cl h) = 0 ↔ f.f k z ∈ Bd B k := cl_zero (hm_coc f h)

/-- Chain homotopic maps agree. -/
theorem hm_homotopic (f g : CoHom A B) (h : ∀ k, A.M (k+1) →ₗ[R] B.M k)
    (h₀ : ∀ x, g.f 0 x - f.f 0 x = h 0 (A.δ 0 x))
    (h₁ : ∀ k x, g.f (k+1) x - f.f (k+1) x = B.δ k (h k x) + h (k+1) (A.δ (k+1) x)) (k : ℕ) :
    hm f k = hm g k := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  symm
  refine (cl_eq _ _).mpr ?_
  cases k with
  | zero =>
    change g.f 0 z - f.f 0 z ∈ _
    rw [h₀,hz,map_zero]; exact Submodule.zero_mem _
  | succ k =>
    change g.f (k+1) z - f.f (k+1) z ∈ _
    rw [h₁,hz,map_zero,add_zero]; exact ⟨_,rfl⟩

/-! ### The long exact sequence -/
/-- `0 → A → B → C → 0` is exact in each degree. -/
structure Short (j : CoHom A B) (p : CoHom B C) : Prop where
  inj : ∀ k, Injective (j.f k)
  ex : ∀ k, Exact (j.f k) (p.f k)
  surj : ∀ k, Surjective (p.f k)

section les
variable {j : CoHom A B} {p : CoHom B C} (s : Short j p)
include s

lemma Short.pull (k : ℕ) (c : C.M k) (h : C.δ k c = 0) :
    ∃ (b : B.M k) (a : A.M (k+1)), p.f k b = c ∧ j.f (k+1) a = B.δ k b ∧ A.δ (k+1) a = 0 := by
  obtain ⟨b,rfl⟩ := s.surj k c
  rw [p.comm] at h
  obtain ⟨a,ha⟩ := (s.ex (k+1) _).mp h
  refine ⟨b,a,rfl,ha,s.inj _ ?_⟩
  rw [← j.comm,ha,B.δδ,map_zero]

/-- The class of `a` depends only on that of `c`. -/
lemma Short.indep (k : ℕ) {b : B.M k} {a : A.M (k+1)} (e : j.f (k+1) a = B.δ k b)
    (h : p.f k b ∈ Bd C k) : a ∈ Bd A (k+1) := by
  have red (b' : B.M k) (h' : p.f k b' = 0) (e' : B.δ k b' = B.δ k b) : a ∈ Bd A (k+1) := by
    obtain ⟨a',rfl⟩ := (s.ex k _).mp h'
    exact ⟨a',s.inj _ (by rw [← j.comm,e',e])⟩
  cases k with
  | zero => exact red b ((Submodule.mem_bot R).mp h) rfl
  | succ k =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨d,rfl⟩ := s.surj k c
    refine red (b - B.δ k d) ?_ ?_
    · rw [map_sub,← hc,p.comm,sub_self]
    · rw [map_sub,B.δδ,sub_zero]

/-- The connecting map with its rule: if `b` lifts the cocycle `c` and `a = δ b`, then `[c] ↦ [a]`. -/
theorem Short.connecting (k : ℕ) : ∃ D : HH C k →ₗ[R] HH A (k+1),
    ∀ (b : B.M k) (a : A.M (k+1)) (hc : C.δ k (p.f k b) = 0) (_ : j.f (k+1) a = B.δ k b)
      (ha : A.δ (k+1) a = 0), D (cl hc) = cl ha := by
  choose b a hb ha hz using s.pull k
  have key (c h) (b' : B.M k) (a' : A.M (k+1)) (hb' : p.f k b' = c)
      (ha' : j.f (k+1) a' = B.δ k b') (hz' : A.δ (k+1) a' = 0) : cl (hz c h) = cl hz' :=
    (cl_eq _ _).mpr (s.indep k (b := b c h - b') (by rw [map_sub,map_sub,ha,ha'])
      (by rw [map_sub,hb,hb',sub_self]; exact Submodule.zero_mem _))
  let D₀ : LinearMap.ker (C.δ k) →ₗ[R] HH A (k+1) := {
    toFun := fun c => cl (hz c.1 c.2)
    map_add' := fun c c' => (key _ _ (b c.1 c.2 + b c'.1 c'.2) (a c.1 c.2 + a c'.1 c'.2)
      ((map_add _ _ _).trans (congrArg₂ _ (hb _ _) (hb _ _)))
      ((map_add _ _ _).trans ((congrArg₂ _ (ha _ _) (ha _ _)).trans (map_add _ _ _).symm)) _).trans (cl_add _ _).symm
    map_smul' := fun r c => (key _ _ (r • b c.1 c.2) (r • a c.1 c.2)
      ((map_smul _ _ _).trans (congrArg _ (hb _ _)))
      ((map_smul _ _ _).trans ((congrArg _ (ha _ _)).trans (map_smul _ _ _).symm)) _).trans (cl_smul _ _).symm }
  refine ⟨Submodule.liftQ _ D₀ fun c hc => ?_,fun b' a' hc e hz' => key _ _ b' a' rfl e hz'⟩
  exact (cl_zero _).mpr (s.indep k (ha c.1 c.2) ((hb c.1 c.2).symm ▸ hc))

/-- mod.exact.long for cochain complexes. -/
theorem Short.long : ∃ D : ∀ k, HH C k →ₗ[R] HH A (k+1),
    (∀ k (b : B.M k) (a : A.M (k+1)) (hc : C.δ k (p.f k b) = 0) (_ : j.f (k+1) a = B.δ k b)
      (ha : A.δ (k+1) a = 0), D k (cl hc) = cl ha) ∧
    (∀ k, Exact (hm j k) (hm p k)) ∧ (∀ k, Exact (hm p k) (D k)) ∧
    (∀ k, Exact (D k) (hm j (k+1))) ∧ Injective (hm j 0) := by
  choose D rule using s.connecting
  refine ⟨D,rule,fun k x => ?_,fun k x => ?_,fun k x => ?_,?_⟩
  · obtain ⟨z,hz,rfl⟩ := rep x
    constructor
    · intro h
      have h := (hm_zero p hz).mp h
      have red (y : B.M k) (hy : p.f k y = 0) (dy : B.δ k y = 0) (e : z - y ∈ Bd B k) :
          cl hz ∈ Set.range (hm j k) := by
        obtain ⟨a,rfl⟩ := (s.ex k _).mp hy
        refine ⟨cl (z := a) (s.inj _ (by rw [← j.comm,dy,map_zero])),?_⟩
        exact ((cl_eq _ _).mpr e).symm
      cases k with
      | zero => exact red z ((Submodule.mem_bot R).mp h) hz (by rw [sub_self]; exact Submodule.zero_mem _)
      | succ k =>
        obtain ⟨c,hc⟩ := h
        obtain ⟨d,rfl⟩ := s.surj k c
        exact red (z - B.δ k d) (by rw [map_sub,← hc,p.comm,sub_self])
          (by rw [map_sub,hz,B.δδ,sub_zero]) (by rw [sub_sub_cancel]; exact ⟨d,rfl⟩)
    · rintro ⟨y,hy⟩
      obtain ⟨a,ha,rfl⟩ := rep y
      rw [← hy]
      exact (hm_zero p (hm_coc j ha)).mpr (by rw [(s.ex k _).mpr ⟨a,rfl⟩]; exact Submodule.zero_mem _)
  · obtain ⟨c,hc,rfl⟩ := rep x
    obtain ⟨b,a,rfl,ha,hz⟩ := s.pull k c hc
    rw [rule k b a hc ha hz]
    constructor
    · intro h
      obtain ⟨a',e⟩ := (cl_zero _).mp h
      have hb : B.δ k (b - j.f k a') = 0 := by rw [map_sub,← ha,← e,j.comm,sub_self]
      refine ⟨cl hb,cl_congr _ _ ?_⟩
      change p.f k (b - j.f k a') = _
      rw [map_sub,(s.ex k _).mpr ⟨a',rfl⟩,sub_zero]
    · rintro ⟨y,hy⟩
      obtain ⟨b',hb',rfl⟩ := rep y
      refine (cl_zero _).mpr (s.indep k (b := b - b') (by rw [map_sub,hb',sub_zero,ha]) ?_)
      rw [map_sub]
      exact (cl_eq _ _).mp hy.symm
  · obtain ⟨a,ha,rfl⟩ := rep x
    constructor
    · intro h
      obtain ⟨b,e⟩ := (cl_zero _).mp h
      have hc : C.δ k (p.f k b) = 0 := by rw [p.comm,e]; exact (s.ex _ _).mpr ⟨a,rfl⟩
      exact ⟨cl hc,rule k b a hc e.symm ha⟩
    · rintro ⟨y,hy⟩
      obtain ⟨c,hc,rfl⟩ := rep y
      obtain ⟨b,a',rfl,ha',hz⟩ := s.pull k c hc
      rw [← hy,rule k b a' hc ha' hz]
      exact (cl_zero _).mpr ⟨b,ha'.symm⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := rep x
    refine (cl_zero _).mpr ((Submodule.mem_bot R).mpr (s.inj 0 ?_))
    rw [(Submodule.mem_bot R).mp ((hm_zero j ha).mp hx),map_zero]

/-- If `A` has no cohomology, then `B` and `C` have the same. -/
theorem Short.bij_right (h : ∀ k (x : HH A k), x = 0) (k : ℕ) : Bijective (hm p k) := by
  obtain ⟨D,_,h₁,h₂,_,_⟩ := s.long
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (h₁ k x).mp hx
    rw [h k y,map_zero]
  · exact fun x => (h₂ k x).mp (h _ _)
/-- If `C` has no cohomology, then `A` and `B` have the same. -/
theorem Short.bij_left (h : ∀ k (x : HH C k), x = 0) (k : ℕ) : Bijective (hm j k) := by
  obtain ⟨D,_,h₁,_,h₃,h₄⟩ := s.long
  constructor
  · cases k with
    | zero => exact h₄
    | succ k =>
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h₃ k x).mp hx
      rw [h k y,map_zero]
  · exact fun x => (h₁ k x).mp (h _ _)
end les

/-! ### The dual of an exact complex of projective modules -/
section dual
variable {E : Cx.{u} R}

/-- Step 1: the maps `s` with `∂s + s∂ = 1`. -/
theorem contraction [∀ k, Module.Projective R (E.M k)] (h₀ : Surjective (E.d 0))
    (h : ∀ k x, E.d k x = 0 → ∃ y, E.d (k+1) y = x) :
    ∃ s : ∀ k, E.M k →ₗ[R] E.M (k+1), (∀ x, E.d 0 (s 0 x) = x) ∧
      ∀ k x, E.d (k+1) (s (k+1) x) + s k (E.d k x) = x := by
  let Good (k : ℕ) (s : E.M k →ₗ[R] E.M (k+1)) : Prop := ∀ x, E.d k (s (E.d k x)) = E.d k x
  obtain ⟨s₀,hs₀⟩ := Module.projective_lifting_property (E.d 0) LinearMap.id h₀
  have hs₀ (x) : E.d 0 (s₀ x) = x := LinearMap.congr_fun hs₀ x
  have step (k) (s : {s // Good k s}) : ∃ t : {t // Good (k+1) t},
      ∀ x, E.d (k+1) (t.1 x) + s.1 (E.d k x) = x := by
    let g : E.M (k+1) →ₗ[R] LinearMap.ker (E.d k) :=
      (LinearMap.id - s.1 ∘ₗ E.d k).codRestrict _ fun x => by
        change E.d k (x - s.1 (E.d k x)) = 0
        rw [map_sub,s.2,sub_self]
    let f : E.M (k+2) →ₗ[R] LinearMap.ker (E.d k) := (E.d (k+1)).codRestrict _ (E.dd k)
    obtain ⟨t,ht⟩ := Module.projective_lifting_property f g (by
      rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := h k x hx
      exact ⟨y,rfl⟩)
    have ht (x) : E.d (k+1) (t x) = x - s.1 (E.d k x) :=
      congrArg Subtype.val (LinearMap.congr_fun ht x)
    exact ⟨⟨t,fun x => by rw [ht,E.dd,map_zero,sub_zero]⟩,fun x => by rw [ht,sub_add_cancel]⟩
  choose next hnext using step
  let s (k : ℕ) : {s // Good k s} := Nat.rec ⟨s₀,fun _ => hs₀ _⟩ (fun k s => next k s) k
  exact ⟨fun k => (s k).1,hs₀,fun k => hnext k (s k)⟩

/-- Cocycles on an exact complex of projective modules are coboundaries. -/
theorem dual_exact [∀ k, Module.Projective R (E.M k)] (h₀ : Surjective (E.d 0))
    (h : ∀ k x, E.d k x = 0 → ∃ y, E.d (k+1) y = x) :
    (∀ f : E.M 0 →ₗ[R] R, f ∘ₗ E.d 0 = 0 → f = 0) ∧
    ∀ k (f : E.M (k+1) →ₗ[R] R), f ∘ₗ E.d (k+1) = 0 → ∃ g : E.M k →ₗ[R] R, g ∘ₗ E.d k = f := by
  obtain ⟨s,_,hs⟩ := contraction h₀ h
  constructor
  · intro f hf
    ext x
    obtain ⟨y,rfl⟩ := h₀ x
    exact LinearMap.congr_fun hf y
  · intro k f hf
    refine ⟨f ∘ₗ s k,LinearMap.ext fun x => ?_⟩
    have := congrArg f (hs k x)
    rw [map_add,show f (E.d (k+1) _) = 0 from LinearMap.congr_fun hf _,zero_add] at this
    exact this

/-! Step 5: a complex with one homology module `R`, by a mapping cone. -/
variable (m : ℕ) (z : E.M m)

/-- The cycle `z`, placed in degree `m`. -/
def zz (k : ℕ) : E.M k := if h : m = k then h ▸ z else 0
lemma zz_self : zz m z m = z := by simp [zz]
lemma zz_ne {k : ℕ} (h : m ≠ k) : zz m z k = 0 := by simp [zz,h]
lemma zz_cycle (hz : z ∈ Z (all E) (none E) m) (k : ℕ) : E.d k (zz m z (k+1)) = 0 := by
  by_cases h : m = k+1
  · subst h
    rw [zz_self]
    exact (Submodule.mem_bot R).mp hz.2
  · rw [zz_ne m z h,map_zero]

/-- The mapping cone of `R[m] → E`, `1 ↦ z`. -/
def cone (hz : z ∈ Z (all E) (none E) m) : Cx R where
  M k := E.M k × (PLift (k = m+1) → R)
  d k := LinearMap.prod (E.d k ∘ₗ LinearMap.fst R _ _ +
    (∑ h : PLift (k+1 = m+1), (LinearMap.toSpanSingleton R _ (zz m z k)) ∘ₗ
      LinearMap.proj h ∘ₗ LinearMap.snd R _ _)) 0
  dd k x := by
    refine Prod.ext ?_ rfl
    simp [E.dd,zz_cycle m z hz]

lemma cone_d (hz : z ∈ Z (all E) (none E) m) (k) (x : E.M (k+1)) (r : PLift (k+1 = m+1) → R) :
    (cone m z hz).d k (x,r) = (E.d k x + (∑ h, r h) • zz m z k,0) := by
  refine Prod.ext ?_ rfl
  change E.d k x + (∑ h : PLift (k+1 = m+1), (LinearMap.toSpanSingleton R _ (zz m z k)) ∘ₗ
      LinearMap.proj h ∘ₗ LinearMap.snd R _ _) (x,r) = _
  rw [LinearMap.sum_apply,Finset.sum_smul]
  rfl

variable [∀ k, Module.Projective R (E.M k)]
instance (hz : z ∈ Z (all E) (none E) m) (k) : Module.Projective R ((cone m z hz).M k) :=
  inferInstanceAs (Module.Projective R (E.M k × (PLift (k = m+1) → R)))

/-- Suppose that `[z]` generates the homology in degree `m` freely and that there is no other
homology. Then a cocycle `f` is a coboundary if `f z = 0`, and `f z = 1` occurs. -/
theorem one_homology (hz : z ∈ Z (all E) (none E) m)
    (gen : ∀ x ∈ Z (all E) (none E) m, ∃ r : R, x - r • z ∈ Singular.Pairs.B (all E) (none E) m)
    (free : ∀ r : R, r • z ∈ Singular.Pairs.B (all E) (none E) m → r = 0)
    (other : ∀ k, k ≠ m → ∀ x ∈ Z (all E) (none E) k, x ∈ Singular.Pairs.B (all E) (none E) k) :
    (∀ f : E.M 0 →ₗ[R] R, f ∘ₗ E.d 0 = 0 → f (zz m z 0) = 0 → f = 0) ∧
    (∀ k (f : E.M (k+1) →ₗ[R] R), f ∘ₗ E.d (k+1) = 0 → f (zz m z (k+1)) = 0 →
      ∃ g : E.M k →ₗ[R] R, g ∘ₗ E.d k = f) ∧
    ∃ f : E.M m →ₗ[R] R, f ∘ₗ E.d m = 0 ∧ f z = 1 := by
  have bd {k} {x : E.M k} (h : x ∈ Singular.Pairs.B (all E) (none E) k) : ∃ y, E.d k y = x := by
    obtain ⟨y,_,q,hq,e⟩ := mem_B.mp h
    rw [(Submodule.mem_bot R).mp hq,add_zero] at e
    exact ⟨y,e⟩
  -- each cycle of `E` is a boundary in the cone
  have fill (k) (x : E.M k) (hx : x ∈ Z (all E) (none E) k) (r₀ : PLift (k = m+1) → R)
      (hr : r₀ = 0) : ∃ y, (cone m z hz).d k y = (x,r₀) := by
    subst hr
    by_cases h : m = k
    · subst h
      obtain ⟨r,hr⟩ := gen x hx
      obtain ⟨y,hy⟩ := bd hr
      refine ⟨(y,fun _ => r),(cone_d _ _ _ _ _ _).trans (Prod.ext ?_ rfl)⟩
      simp [hy,zz_self]
    · obtain ⟨y,hy⟩ := bd (other k (Ne.symm h) x hx)
      exact ⟨(y,0),(cone_d _ _ _ _ _ _).trans (Prod.ext (by simp [hy]) rfl)⟩
  have h₀ : Surjective ((cone m z hz).d 0) := by
    rintro ⟨x,r⟩
    exact fill 0 x trivial r (funext fun h => absurd h.down (by omega))
  have h₁ : ∀ k x, (cone m z hz).d k x = 0 → ∃ y, (cone m z hz).d (k+1) y = x := by
    rintro k ⟨x,r⟩ hx
    rw [cone_d] at hx
    have hx : E.d k x + (∑ h, r h) • zz m z k = 0 := congrArg Prod.fst hx
    have hr : r = 0 := by
      funext h
      obtain rfl : k = m := by have := h.down; omega
      have s : (∑ h, r h) = r h := by
        rw [Fintype.sum_eq_single h fun g hg => absurd (Subsingleton.elim g h) hg]
      rw [zz_self,s] at hx
      refine free _ (mem_B.mpr ⟨-x,trivial,0,Submodule.zero_mem _,?_⟩)
      rw [add_zero,map_neg,neg_eq_iff_add_eq_zero,hx]
    refine fill (k+1) x ⟨trivial,?_⟩ r hr
    subst hr
    exact (Submodule.mem_bot R).mpr (by simpa using hx)
  obtain ⟨d₀,d₁⟩ := dual_exact h₀ h₁
  have lift (k) (f : E.M k →ₗ[R] R) (hf : f ∘ₗ E.d k = 0) (h : f (zz m z k) = 0) :
      (f ∘ₗ LinearMap.fst R _ (PLift (k = m+1) → R)) ∘ₗ (cone m z hz).d k = 0 := by
    apply LinearMap.ext
    rintro ⟨x,r⟩
    refine (congrArg (f ∘ₗ LinearMap.fst R _ (PLift (k = m+1) → R)) (cone_d m z hz k x r)).trans ?_
    have := LinearMap.congr_fun hf x
    change f (_ + _) = 0
    rw [map_add,map_smul,h,smul_zero,add_zero]
    exact this
  refine ⟨fun f hf h => ?_,fun k f hf h => ?_,?_⟩
  · have := d₀ _ (lift 0 f hf h)
    ext x
    exact LinearMap.congr_fun this (x,0)
  · obtain ⟨g,hg⟩ := d₁ k _ (lift (k+1) f hf h)
    refine ⟨g ∘ₗ LinearMap.inl R _ _,LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun hg (x,0)
    replace this := (congrArg g (cone_d _ _ _ _ _ _)).symm.trans this
    change g (_ + (∑ h, (0 : R)) • _,0) = _ at this
    rw [Finset.sum_const_zero,zero_smul,add_zero] at this
    exact this
  · let c : (cone m z hz).M (m+1) →ₗ[R] R :=
      LinearMap.proj (φ := fun _ : PLift (m+1 = m+1) => R) ⟨rfl⟩ ∘ₗ LinearMap.snd R _ _
    obtain ⟨g,hg⟩ := d₁ m c (by
      apply LinearMap.ext
      rintro ⟨x,r⟩
      exact (congrArg c (cone_d _ _ _ _ _ _)).trans rfl)
    refine ⟨g ∘ₗ LinearMap.inl R _ _,LinearMap.ext fun x => ?_,?_⟩
    · have := LinearMap.congr_fun hg (x,0)
      replace this := (congrArg g (cone_d _ _ _ _ _ _)).symm.trans this
      change g (_ + (∑ h, (0 : R)) • _,0) = _ at this
      rw [Finset.sum_const_zero,zero_smul,add_zero] at this
      exact this
    · have := LinearMap.congr_fun hg (0,fun _ => 1)
      replace this := (congrArg g (cone_d _ _ _ _ _ _)).symm.trans this
      rw [zz_self,map_zero,zero_add,Fintype.sum_eq_single ⟨rfl⟩ fun g hg =>
        absurd (Subsingleton.elim g ⟨rfl⟩) hg,one_smul] at this
      exact this
end dual
end Arche.Lessons.CharacteristicClasses.Cochains
