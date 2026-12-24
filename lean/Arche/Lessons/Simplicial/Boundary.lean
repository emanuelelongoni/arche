import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} (R : Type) [CommRing R]

-- Group the pairs of deletions by whether the first vertex is deleted.
lemma twice (l : List V) : d R (d R (word R l)) = 0 := by
  induction l with
  | nil => simp [word]
  | cons a t ih => rw [word, d_join, map_sub, d_join, ih, mul_zero, sub_zero, sub_self]

lemma repeated (a : V) (middle tail : List V) :
    word R (a :: (middle ++ a :: tail)) = 0 := by
  induction middle with
  | nil =>
    simp only [List.nil_append, word, ← mul_assoc]
    rw [show vtx R a * vtx R a = 0 from ExteriorAlgebra.ι_sq_zero _, zero_mul]
  | cons b l ih =>
    rw [List.cons_append, word, word, ← mul_assoc,
      show vtx R a * vtx R b = -(vtx R b * vtx R a) from
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
      neg_mul, mul_assoc, ← word, ih, mul_zero, neg_zero]

lemma onWord (f : V → W) (l : List V) :
    push R f (word R l) = word R (l.map f) := by
  induction l with
  | nil => simp [word]
  | cons a t ih =>
    rw [word, map_mul, ih, List.map_cons, word]
    simp [push, vtx]

-- Only deletion of b survives after prefixing its image. Each intervening
-- letter contributes a minus from deletion and a minus from moving f b.
lemma survivor (f : V → W) (m t : List V) (b : V) :
    vtx R (f b) * push R f (d R (word R (m ++ b :: t))) =
      push R f (word R (m ++ b :: t)) := by
  have v (x : V) : push R f (vtx R x) = vtx R (f x) := by simp [push,vtx]
  induction m with
  | nil =>
    rw [List.nil_append,word,d_join,map_sub,map_mul,v,mul_sub,← mul_assoc,
      show vtx R (f b) * vtx R (f b) = 0 from ExteriorAlgebra.ι_sq_zero _,
      zero_mul,sub_zero,map_mul,v]
  | cons c m ih =>
    have zero : vtx R (f b) * push R f (word R (m ++ b :: t)) = 0 := by
      rw [onWord,List.map_append,List.map_cons]
      exact repeated R _ _ _
    rw [List.cons_append,word,d_join,map_sub,map_mul,v,mul_sub,zero,zero_sub,
      ← mul_assoc,show vtx R (f b) * vtx R (f c) = -(vtx R (f c) * vtx R (f b)) from
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
      neg_mul,neg_neg,mul_assoc,ih,map_mul,v]

lemma commuteWord (f : V → W) (l : List V) :
    d R (push R f (word R l)) = push R f (d R (word R l)) := by
  induction l with
  | nil => simp [word]
  | cons a t ih =>
    have v : push R f (vtx R a) = vtx R (f a) := by simp [push,vtx]
    by_cases ha : f a ∈ t.map f
    · obtain ⟨b,hb,e⟩ := List.mem_map.mp ha
      obtain ⟨m,u,rfl⟩ := List.append_of_mem hb
      have z : push R f (word R (a :: (m ++ b :: u))) = 0 := by
        rw [onWord,List.map_cons,List.map_append,List.map_cons,e,repeated]
      rw [z,map_zero,word,d_join,map_sub,map_mul,v,← e,survivor,sub_self]
    · rw [word,map_mul,v,d_join,ih,d_join,map_sub,map_mul,v]

-- In the duplicate case all terms retaining both copies vanish.
lemma duplicateCancellation (f : V → W) (p m t : List V) (a b : V) (h : f a = f b) :
    push R f (d R (word R (p ++ a :: (m ++ b :: t)))) = 0 := by
  rw [← commuteWord, onWord, List.map_append, List.map_cons, List.map_append,
    List.map_cons, h]
  suffices word R (p.map f ++ f b :: (m.map f ++ f b :: t.map f)) = 0 by rw [this, map_zero]
  induction p with
  | nil => exact repeated R _ _ _
  | cons c p ih => rw [List.map_cons, List.cons_append, word, ih, mul_zero]

variable [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
variable {K : Complex V} {L : Complex W} {k : ℕ}

/-- top.simplicial.boundary.proof (a), including augmentation. -/
theorem square (red : Bool) {x : E R V} (hx : x ∈ C R K k) :
    diff R red (k-1) (diff R red k x) = 0 := by
  unfold diff
  split_ifs <;> try simp
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl,_,rfl⟩ := hx
    exact twice R l
  | zero => simp
  | add x y _ _ u v => simp [u,v]
  | smul r x _ u => simp [u]

variable {f : V → W}

lemma preserves (hf : IsMap K L f) {x : E R V} (hx : x ∈ C R K k) :
    push R f x ∈ C R L k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl,h,rfl⟩ := hx
    rw [onWord]
    exact Submodule.subset_span ⟨l.map f, List.length_map _, by
      rw [show (l.map f).toFinset = l.toFinset.image f by ext; simp]
      exact hf _ h, rfl⟩
  | zero => simp
  | add x y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
  | smul r x _ u => rw [map_smul]; exact Submodule.smul_mem _ r u

omit [Finite W] [DecidableEq W] in
/-- top.simplicial.boundary.proof (b), the chain identity. -/
theorem commute (f : V → W) (red : Bool) {x : E R V} (hx : x ∈ C R K k) :
    diff R red k (push R f x) = push R f (diff R red k x) := by
  unfold diff
  split_ifs <;> try simp
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl,_,rfl⟩ := hx
    exact commuteWord R f l
  | zero => simp
  | add x y _ _ u v => simp [u,v]
  | smul r x _ u => simp [u]

/-- top.simplicial.boundary.proof (b), induced map on classes. -/
def induced (hf : IsMap K L f) (red : Bool) (k : ℕ) :
    H R K red k →ₗ[R] H R L red k := by
  let g : Z R K red k →ₗ[R] Z R L red k :=
    ((push R f).toLinearMap.comp (Z R K red k).subtype).codRestrict _ fun x =>
      ⟨preserves R hf x.property.1, LinearMap.mem_ker.mpr (by
        change diff R red k (push R f x.val) = 0
        rw [commute R f red x.property.1, LinearMap.mem_ker.mp x.property.2, map_zero])⟩
  apply Submodule.mapQ _ _ g
  intro x hx
  obtain ⟨y,hy,he⟩ := (show x.val ∈ B R K red k from hx)
  exact ⟨push R f y, preserves R hf hy, (commute R f red hy).trans (congrArg (push R f) he)⟩

end Arche.Lessons.Simplicial.Boundary

namespace Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Simplicial.Chains
variable {V R : Type} [CommRing R] [Finite V] [LinearOrder V]
  {K L : Complex V} {k : ℕ} {r : Bool} {x : E R V}

lemma supports : x ∈ C R K k ↔
    ∀ s ∈ ((basis R).repr x).support, s ∈ K.faces ∧ s.card = k := by
  rw [← span_faces,show Set.range (fun s : Face K k => basis R s.val) =
    (basis R) '' {s | s ∈ K.faces ∧ s.card = k} by
      ext y
      exact ⟨by rintro ⟨a,rfl⟩; exact ⟨_,a.property,rfl⟩,
        by rintro ⟨a,h,rfl⟩; exact ⟨⟨a,h⟩,rfl⟩⟩,Module.Basis.mem_span_image]
  rfl

lemma monoC (h : K.faces ⊆ L.faces) : C R K k ≤ C R L k :=
  fun _ hx => supports.mpr fun s hs => ⟨h (supports.mp hx s hs).1,(supports.mp hx s hs).2⟩

lemma dz (r : Bool) (hx : x ∈ C R K (k+1)) :
    diff R r (k+1) x ∈ Z R K r k := by
  refine ⟨?_,LinearMap.mem_ker.mpr (square R r hx)⟩
  unfold diff
  split
  · exact d_mem R hx
  · simp

def liftZ (h : K.faces ⊆ L.faces) (x : Z R K r k) : Z R L r k :=
  ⟨x.val,monoC h x.property.1,x.property.2⟩

def cls (x : Z R K r k) : H R K r k := Submodule.Quotient.mk x
lemma zeroClass (z : Z R K r k) : cls z = 0 ↔ z.val ∈ B R K r k :=
  Submodule.Quotient.mk_eq_zero ((B R K r k).comap (Z R K r k).subtype)

lemma same (z w : Z R K r k) : cls z = cls w ↔ z.val - w.val ∈ B R K r k :=
  Submodule.Quotient.eq ((B R K r k).comap (Z R K r k).subtype)

def incl (R : Type) [CommRing R] (h : K.faces ⊆ L.faces) (r : Bool) (k : ℕ) :
    H R K r k →ₗ[R] H R L r k :=
  Submodule.mapQ _ _ (LinearMap.mk (AddHom.mk (liftZ h) (fun _ _ => rfl)) (fun _ _ => rfl))
    (by
      intro z hz
      obtain ⟨y,hy,e⟩ := (show z.val ∈ B R K r k from hz)
      exact ⟨_,monoC h hy,e⟩)

@[simp] lemma incl_cls (h : K.faces ⊆ L.faces) (z : Z R K r k) :
    incl R h r k (cls z) = cls (liftZ h z) := rfl
end Arche.Lessons.Simplicial.Boundary

namespace Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Simplicial.Chains
/-- top.simplicial.boundary.proof. Both chain identities and the action on classes. -/
theorem certificate {V W : Type} [Finite V] [Finite W] [LinearOrder V] [LinearOrder W]
    (R : Type) [CommRing R] {K : Complex V} {L : Complex W} {f : V → W}
    (hf : IsMap K L f) (r : Bool) (k : ℕ) :
    (∀ x ∈ C R K k, diff R r (k-1) (diff R r k x) = 0) ∧
    (∀ x ∈ C R K k, diff R r k (push R f x) = push R f (diff R r k x)) ∧
    ∃ F : H R K r k →ₗ[R] H R L r k, ∀ z : Z R K r k,
      ∃ w : Z R L r k, w.val = push R f z.val ∧ F (cls z) = cls w := by
  refine ⟨fun _ h => square R r h,fun _ h => commute R f r h,induced R hf r k,?_⟩
  intro z
  exact ⟨⟨_,preserves R hf z.property.1,LinearMap.mem_ker.mpr (by
    rw [commute R f r z.property.1,LinearMap.mem_ker.mp z.property.2,map_zero])⟩,rfl,rfl⟩
end Arche.Lessons.Simplicial.Boundary
