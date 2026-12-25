import Arche.Lessons.UniversalAlgebra.Free

/-! # Homomorphisms, quotients and the homomorphism theorem

Algebras of an arbitrary signature, as defined in `Arche.Lessons.UniversalAlgebra.Free`. -/

namespace Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.UniversalAlgebra.Free
universe s u v w x

variable {σ : Signature.{s}}

/-! ## What homomorphisms carry -/

/-- Step 1. The identity map. -/
def idHom (A : Alg.{s,u} σ) : Hom A A := ⟨fun a => a, fun _ _ => rfl⟩

/-- Step 2. The inverse of a bijective homomorphism is a homomorphism. -/
lemma exists_inverse {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f : Hom A B)
    (hf : Function.Bijective f) :
    ∃ k : Hom B A, (∀ a, k (f a) = a) ∧ ∀ b, f (k b) = b := by
  obtain ⟨k, hl, hr⟩ := Function.bijective_iff_has_inverse.mp hf
  refine ⟨⟨k, fun c b => ?_⟩, hl, hr⟩
  -- with `a i = k (b i)`, apply `k` to both sides of `f (s a) = s b`
  have h : f (A.op c fun i => k (b i)) = B.op c b := by
    rw [f.map_op]
    exact congrArg _ (funext fun i => hr (b i))
  rw [← h]
  exact hl _

/-- Step 3. The image of a subalgebra. -/
def image {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f : Hom A B) (U : Subalg A) : Subalg B where
  set := f '' U.set
  closed c b h := by
    choose a ha hb using h
    exact ⟨A.op c a, U.closed c a ha, by rw [f.map_op]; exact congrArg _ (funext hb)⟩

/-- Step 3. The inverse image of a subalgebra. -/
def preimage {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f : Hom A B) (V : Subalg B) : Subalg A where
  set := f ⁻¹' V.set
  closed c a h := by
    change f (A.op c a) ∈ V.set
    rw [f.map_op]
    exact V.closed c _ h

/-- Step 4. The intersection of a family of subalgebras. -/
def interAlg {A : Alg.{s,u} σ} {I : Type x} (U : I → Subalg A) : Subalg A where
  set := ⋂ i, (U i).set
  closed c a h := Set.mem_iInter.mpr fun i => (U i).closed c a fun j => Set.mem_iInter.mp (h j) i

/-- Step 5. The set on which two homomorphisms agree. -/
def agree {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f g : Hom A B) : Subalg A where
  set := {a | f a = g a}
  closed c a h := by
    change f (A.op c a) = g (A.op c a)
    rw [f.map_op, g.map_op]
    exact congrArg _ (funext h)

/-- `alg.structures.homomorphisms.proof`. Composites and inverses of homomorphisms, images, inverse
images and intersections of subalgebras, and the subalgebra on which two homomorphisms agree. -/
theorem homomorphisms {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {C : Alg.{s,w} σ} (f g : Hom A B)
    (h : Hom B C) :
    ((∃ k : Hom A A, ∀ a, k a = a) ∧ (∃ k : Hom A C, ∀ a, k a = h (f a)) ∧
      (Function.Bijective f → ∃ k : Hom B A, (∀ a, k (f a) = a) ∧ ∀ b, f (k b) = b)) ∧
    ((∀ U : Subalg A, ∃ W : Subalg B, W.set = f '' U.set) ∧
      ∀ V : Subalg B, ∃ W : Subalg A, W.set = f ⁻¹' V.set) ∧
    ((∀ (I : Type x) (U : I → Subalg A), ∃ W : Subalg A, W.set = ⋂ i, (U i).set) ∧
      ∀ (I : Type x) (U : I → Subalg A), IsEmpty I → ⋂ i, (U i).set = Set.univ) ∧
    (∃ E : Subalg A, E.set = {a | f a = g a}) ∧
    ∀ S : Set A, (∀ U : Subalg A, S ⊆ U.set → U.set = Set.univ) → (∀ a ∈ S, f a = g a) →
      f = g := by
  refine ⟨⟨⟨idHom A, fun _ => rfl⟩, ⟨h.comp f, fun _ => rfl⟩, exists_inverse f⟩,
    ⟨fun U => ⟨image f U, rfl⟩, fun V => ⟨preimage f V, rfl⟩⟩,
    ⟨fun I U => ⟨interAlg U, rfl⟩, fun I U _ => Set.iInter_of_empty _⟩, ⟨agree f g, rfl⟩, ?_⟩
  intro S hS hfg
  have hE : (agree f g).set = Set.univ := hS _ hfg
  ext a
  exact (Set.eq_univ_iff_forall.mp hE a : a ∈ (agree f g).set)

/-! ## Quotients -/

/-- The relation respects all operations. -/
def Respects (A : Alg.{s,u} σ) (r : Setoid A) : Prop :=
  ∀ c a b, (∀ i, r (a i) (b i)) → r (A.op c a) (A.op c b)

/-- The operations `op` on the set of classes make the projection a homomorphism. -/
def ProjHom (A : Alg.{s,u} σ) (r : Setoid A)
    (op : ∀ c : σ.Sym, (Fin (σ.places c) → Quotient r) → Quotient r) : Prop :=
  ∃ p : Hom A ⟨Quotient r, op⟩, ∀ a, p a = Quotient.mk r a

/-- Step 1. The projection forces the operations. -/
lemma ProjHom.op_eq {A : Alg.{s,u} σ} {r : Setoid A}
    {op : ∀ c : σ.Sym, (Fin (σ.places c) → Quotient r) → Quotient r} (h : ProjHom A r op)
    (c : σ.Sym) (a : Fin (σ.places c) → A) :
    op c (fun i => Quotient.mk r (a i)) = Quotient.mk r (A.op c a) := by
  obtain ⟨p, hp⟩ := h
  have e := p.map_op c a
  simp only [hp] at e
  exact e.symm

/-- Step 1. If the projection is a homomorphism, the relation is a congruence. -/
lemma ProjHom.respects {A : Alg.{s,u} σ} {r : Setoid A}
    {op : ∀ c : σ.Sym, (Fin (σ.places c) → Quotient r) → Quotient r} (h : ProjHom A r op) :
    Respects A r := by
  intro c a b hab
  apply Quotient.exact (s := r)
  rw [← h.op_eq, ← h.op_eq]
  exact congrArg _ (funext fun i => Quotient.sound (hab i))

/-- Step 2. A congruence gives operations; they do not depend on the names of the classes. -/
lemma exists_projHom {A : Alg.{s,u} σ} {r : Setoid A} (h : Respects A r) :
    ∃ op, ProjHom A r op := by
  refine ⟨fun c q => Quotient.mk r (A.op c fun i => (q i).out),
    ⟨fun a => Quotient.mk r a, fun c a => ?_⟩, fun _ => rfl⟩
  exact Quotient.sound (h c _ _ fun i => r.symm (Quotient.mk_out (a i)))

/-- The test in one place `i`, with arbitrary elements in the other places. -/
def OnePlace (A : Alg.{s,u} σ) (r : Setoid A) : Prop :=
  ∀ (c : σ.Sym) (i : Fin (σ.places c)) (d : Fin (σ.places c) → A) (a b : A), r a b →
    r (A.op c (Function.update d i a)) (A.op c (Function.update d i b))

/-- Step 3. One place at a time. -/
lemma respects_iff_onePlace {A : Alg.{s,u} σ} {r : Setoid A} : Respects A r ↔ OnePlace A r := by
  constructor
  · intro h c i d a b hab
    refine h c _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hab
    · simp [hj]
  · intro h c a b hab
    -- the chain: after `k` changes the first `k` entries are those of `b`
    have chain : ∀ k ≤ σ.places c,
        r (A.op c a) (A.op c fun i => if i.1 < k then b i else a i) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let i : Fin (σ.places c) := ⟨k, hk⟩
        have e1 : (fun j : Fin (σ.places c) => if j.1 < k then b j else a j) =
            Function.update (fun j => if j.1 < k then b j else a j) i (a i) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [i]
          · simp [hj]
        have e2 : (fun j : Fin (σ.places c) => if j.1 < k + 1 then b j else a j) =
            Function.update (fun j => if j.1 < k then b j else a j) i (b i) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [i]
          · have : j.1 ≠ k := fun h => hj (Fin.ext h)
            have : j.1 < k + 1 ↔ j.1 < k := by omega
            simp [hj, this]
        have step := h c i (fun j => if j.1 < k then b j else a j) (a i) (b i) (hab i)
        rw [← e1, ← e2] at step
        exact r.trans (ih (by omega)) step
    simpa using chain _ le_rfl

/-- `alg.structures.quotient.proof`. (a) The set of classes carries operations for which the
projection is a homomorphism if and only if the relation is a congruence, and the operations are
then determined; (b) a congruence may be tested in one place at a time. -/
theorem quotient (A : Alg.{s,u} σ) (r : Setoid A) :
    ((∃ op, ProjHom A r op) ↔ ∃ α : Cong A, ∀ a b, α.rel a b ↔ r a b) ∧
    (∀ op, ProjHom A r op → ∀ c a,
      op c (fun i => Quotient.mk r (a i)) = Quotient.mk r (A.op c a)) ∧
    (∀ op op', ProjHom A r op → ProjHom A r op' → op = op') ∧
    ((∃ α : Cong A, ∀ a b, α.rel a b ↔ r a b) ↔ OnePlace A r) := by
  have cong : (∃ α : Cong A, ∀ a b, α.rel a b ↔ r a b) ↔ Respects A r :=
    ⟨fun ⟨α, h⟩ c a b hab => (h _ _).mp (α.respects c a b fun i => (h _ _).mpr (hab i)),
      fun h => ⟨⟨r, r.iseqv, h⟩, fun _ _ => Iff.rfl⟩⟩
  refine ⟨?_, fun op h => h.op_eq, ?_, cong.trans respects_iff_onePlace⟩
  · rw [cong]
    exact ⟨fun ⟨_, h⟩ => h.respects, exists_projHom⟩
  · intro op op' h h'
    funext c q
    -- every class has the form `[a]`
    have hq : q = fun i => Quotient.mk r (q i).out := funext fun i => (Quotient.out_eq (q i)).symm
    rw [hq, h.op_eq, h'.op_eq]

/-! ## The homomorphism theorem -/

/-- Inclusion of congruences. -/
instance (A : Alg.{s,u} σ) : LE (Cong A) := ⟨fun α β => ∀ a b, α.rel a b → β.rel a b⟩

lemma cong_le_iff {A : Alg.{s,u} σ} {α β : Cong A} :
    α ≤ β ↔ ∀ a b, α.rel a b → β.rel a b := Iff.rfl

lemma cong_ext {A : Alg.{s,u} σ} {α β : Cong A} (h : ∀ a b, α.rel a b ↔ β.rel a b) : α = β := by
  obtain ⟨r, _, _⟩ := α
  obtain ⟨t, _, _⟩ := β
  obtain rfl : r = t := funext fun a => funext fun b => propext (h a b)
  rfl

lemma cong_le_antisymm {A : Alg.{s,u} σ} {α β : Cong A} (h : α ≤ β) (k : β ≤ α) : α = β :=
  cong_ext fun a b => ⟨h a b, k a b⟩

/-- Step 1. Each congruence is the kernel of its projection. -/
lemma ker_proj {A : Alg.{s,u} σ} (α : Cong A) : ker α.proj = α := cong_ext α.proj_eq

/-- Step 2. The values of a factorisation are forced. -/
lemma factor_unique {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {α : Cong A} {f : Hom A B}
    {F G : Hom α.quotient B} (hF : ∀ a, F (α.proj a) = f a) (hG : ∀ a, G (α.proj a) = f a) :
    F = G := by
  ext q
  obtain ⟨a, rfl⟩ := α.proj_surjective q
  exact (hF a).trans (hG a).symm

/-- Step 2. A factorisation exists exactly if `α ⊆ ker f`. -/
lemma exists_factor_iff {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (α : Cong A) (f : Hom A B) :
    (∃ F : Hom α.quotient B, ∀ a, F (α.proj a) = f a) ↔ α ≤ ker f := by
  constructor
  · rintro ⟨F, hF⟩ a b hab
    change f a = f b
    rw [← hF a, ← hF b, (α.proj_eq a b).mpr hab]
  · exact fun h => ⟨α.factor f h, fun _ => rfl⟩

/-- Step 2. The image of the factorisation. -/
lemma factor_range {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {α : Cong A} {f : Hom A B}
    {F : Hom α.quotient B} (hF : ∀ a, F (α.proj a) = f a) : Set.range F = Set.range f := by
  have e : (f : A → B) = F ∘ α.proj := funext fun a => (hF a).symm
  rw [e, α.proj_surjective.range_comp]

/-- Step 3. Injectivity of the factorisation. -/
lemma factor_injective_iff {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {α : Cong A} {f : Hom A B}
    {F : Hom α.quotient B} (hF : ∀ a, F (α.proj a) = f a) :
    Function.Injective F ↔ α = ker f := by
  have hα : α ≤ ker f := (exists_factor_iff α f).mp ⟨F, hF⟩
  constructor
  · intro inj
    refine cong_le_antisymm hα fun a b (hab : f a = f b) => (α.proj_eq a b).mp (inj ?_)
    rw [hF, hF, hab]
  · intro e q q' h
    obtain ⟨a, rfl⟩ := α.proj_surjective q
    obtain ⟨b, rfl⟩ := α.proj_surjective q'
    rw [hF, hF] at h
    refine (α.proj_eq a b).mpr ?_
    rw [e]
    exact h

/-- Step 4. If `α` is the kernel of `f`, then `[a] ↦ f a` is an isomorphism onto the image. -/
lemma iso_range {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {α : Cong A} {f : Hom A B} (h : α = ker f) :
    ∃ F : Hom α.quotient f.range.alg, Function.Bijective F ∧ ∀ a, (F (α.proj a)).1 = f a := by
  obtain ⟨F, hF⟩ := (exists_factor_iff α f).mpr (h ▸ fun _ _ => id)
  have inj := (factor_injective_iff hF).mpr h
  have ran := factor_range hF
  refine ⟨⟨fun q => ⟨F q, ran.subset (Set.mem_range_self q)⟩, fun c q => Subtype.ext (F.map_op c q)⟩,
    ⟨fun q q' e => inj (congrArg Subtype.val e), ?_⟩, hF⟩
  rintro ⟨b, hb⟩
  have hb' : b ∈ Set.range F := ran.superset hb
  obtain ⟨q, rfl⟩ := hb'
  exact ⟨q, rfl⟩

/-- `alg.structures.first.proof`. (a) Kernels are congruences and every congruence is the kernel of
its projection; (b) when a homomorphism passes to the classes, with uniqueness, image and
injectivity; (c) `A/ker f ≅ f(A)`. -/
theorem first {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} (f : Hom A B) :
    ((∃ κ : Cong A, ∀ a b, κ.rel a b ↔ f a = f b) ∧
      ∀ α : Cong A, ∀ a b, α.rel a b ↔ α.proj a = α.proj b) ∧
    (∀ α : Cong A,
      ((∃ F : Hom α.quotient B, ∀ a, F (α.proj a) = f a) ↔ α ≤ ker f) ∧
      ∀ F : Hom α.quotient B, (∀ a, F (α.proj a) = f a) →
        (∀ G : Hom α.quotient B, (∀ a, G (α.proj a) = f a) → G = F) ∧
        Set.range F = Set.range f ∧ (Function.Injective F ↔ α = ker f)) ∧
    ∃ F : Hom (ker f).quotient f.range.alg,
      Function.Bijective F ∧ ∀ a, (F ((ker f).proj a)).1 = f a :=
  ⟨⟨⟨ker f, fun _ _ => Iff.rfl⟩, fun α a b => (α.proj_eq a b).symm⟩,
    fun α => ⟨exists_factor_iff α f, fun _ hF =>
      ⟨fun _ hG => factor_unique hG hF, factor_range hF, factor_injective_iff hF⟩⟩,
    iso_range rfl⟩

end Arche.Lessons.First.W2Structures.Basic
