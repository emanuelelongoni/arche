import Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
import Mathlib.Algebra.Module.ZMod

/-!
# Choosing in the model with rings of r bags

The common development in Shared includes the symmetric forcing
theorem, ZF for the symmetric extension and the affine quotient
construction. Here we implement the order and the full symmetry group
from the lesson. The proof uses all countable transitive ground models
of ZF with well-ordering and all generic filters over them.

Steps 2 and 4 use a single graph for a family of invariant functions
and its displacement relation. A finite condition separates the
marked balls, so an unordered set of them determines their positions.
The comparison of two such sets uses the first differing sequence.
-/

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.OnePrime

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}

/-! ## The ground group on triples -/

namespace Indices
open Shared.Collection

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}

abbrev Ball (r : ℕ) := ℕ × ZMod r × ℕ
abbrev Perm (r : ℕ) := Equiv.Perm (Ball r)

def color (i : ZMod r) : M := num i.val
def ix (i : Ball r) : M := pr (num i.1) (pr (color i.2.1) (num i.2.2))

lemma color_inj : Function.Injective (color (M := M) (r := r)) := by
  intro i j h
  exact ZMod.val_injective r (num_inj h)

lemma ix_inj : Function.Injective (ix (M := M) (r := r)) := by
  rintro ⟨n,i,j⟩ ⟨m,k,l⟩ h
  obtain ⟨u,v⟩ := pr_inj.mp h
  obtain ⟨s,t⟩ := pr_inj.mp v
  obtain rfl : n = m := num_inj u
  obtain rfl : i = k := color_inj s
  obtain rfl : j = l := num_inj t
  rfl

lemma numbers (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] :
    SmallIn (Set.range (num (M := M))) :=
  ⟨om,fun _ => mem_om.trans (exists_congr fun _ => eq_comm)⟩

lemma colors (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn (Set.range (color (M := M) (r := r))) := of_finite (Set.finite_range _)

lemma indices (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn (Set.range (ix (M := M) (r := r))) := by
  have t := Shared.prod (numbers M) (Shared.prod (colors M r) (numbers M))
  refine Eq.mp (congrArg SmallIn ?_) t
  ext a
  constructor
  · rintro ⟨_,⟨n,rfl⟩,_,⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨(n,i,j),rfl⟩
  · rintro ⟨⟨n,i,j⟩,rfl⟩
    exact ⟨_,⟨n,rfl⟩,_,⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,rfl⟩

def edges (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (π : Perm r) : Set M :=
  Set.range fun i => pr (ix i) (ix (π i))
abbrev Coded (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (π : Perm r) :=
  SmallIn (edges M π)

variable {π σ : Perm r} {i j : Ball r}

lemma edge : pr (ix i) (ix j) ∈ edges M π ↔ π i = j := by
  constructor
  · rintro ⟨k,w⟩
    obtain ⟨h,l⟩ := pr_inj.mp w
    rw [← ix_inj h,ix_inj l]
  · rintro rfl; exact ⟨_,rfl⟩

lemma give_code {R : M → M → Prop}
    (d : Dfb Set.univ fun v : Fin 2 → M => R (v 0) (v 1))
    (h : ∀ i j, R (ix i) (ix j) ↔ π i = j) : Coded M π := by
  let S := (Shared.prod (indices M r) (indices M r)).filter
    (p := fun w => ∃ a b, w = pr a b ∧ R a b) (by dfb [d.comp₂ ?_ ?_])
  refine Eq.mp (congrArg SmallIn ?_) S
  ext w
  constructor
  · rintro ⟨⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,a,b,e,t⟩
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    exact edge.mpr ((h i j).mp t)
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩,_,_,rfl,(h _ _).mpr rfl⟩

lemma coded_one : Coded M (1 : Perm r) :=
  give_code (R := Eq) (by dfb) fun _ _ => ix_inj.eq_iff

lemma coded_mul (h : Coded M π) (k : Coded M σ) : Coded M (π*σ) := by
  refine give_code (R := fun x y => ∃ z, pr x z ∈ edges M σ ∧ pr z y ∈ edges M π)
    (by dfb [dfb_mem h ?_,dfb_mem k ?_]) ?_
  intro i j
  constructor
  · rintro ⟨_,⟨a,e⟩,u⟩
    obtain ⟨p,rfl⟩ := pr_inj.mp e
    rw [Equiv.Perm.mul_apply,← ix_inj p]
    exact edge.mp u
  · rintro rfl; exact ⟨ix (σ i),edge.mpr rfl,edge.mpr rfl⟩

lemma coded_inv (h : Coded M π) : Coded M π⁻¹ := by
  refine give_code (R := fun x y => pr y x ∈ edges M π) (by dfb [dfb_mem h ?_]) ?_
  intro i j
  rw [edge,Equiv.Perm.inv_eq_iff_eq,eq_comm]

/-- The finite list of exceptions is itself available in M. -/
lemma coded_finite (h : {i | π i ≠ i}.Finite) : Coded M π := by
  let A := ix (M := M) '' {i | π i ≠ i}
  let R := (fun i => (pr (ix i) (ix (π i)) : M)) '' {i | π i ≠ i}
  have d : SmallIn A := of_finite (h.image _)
  have e : SmallIn R := of_finite (h.image _)
  refine give_code (R := fun x y => (¬ x ∈ A ∧ x = y) ∨ pr x y ∈ R)
    (by dfb [dfb_mem d ?_,dfb_mem e ?_]) ?_
  intro i j
  constructor
  · rintro (⟨m,t⟩|⟨a,_,t⟩)
    · rw [← ix_inj t]; by_contra v; exact m ⟨i,v,rfl⟩
    · obtain ⟨u,v⟩ := pr_inj.mp t; rw [← ix_inj u,ix_inj v]
  · rintro rfl
    by_cases w : π i = i
    · left; refine ⟨?_,by rw [w]⟩
      rintro ⟨k,m,t⟩; exact m (ix_inj t ▸ w : π k = k)
    · exact .inr ⟨i,w,rfl⟩

end Indices

namespace Turns
open Indices Shared.Collection

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}

def Shifts (π : Perm r) (z : ℕ → ZMod r) :=
  ∀ i, (π i).1 = i.1 ∧ (π i).2.1 = i.2.1 + z i.1

def groupOf (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    Subgroup (Perm r) where
  carrier := {π | Coded M π ∧ ∃ z, Shifts π z}
  one_mem' := ⟨coded_one,0,fun _ => ⟨rfl,by simp⟩⟩
  mul_mem' := by
    rintro π σ ⟨v,z,e⟩ ⟨w,u,f⟩
    refine ⟨coded_mul v w,z+u,fun i => ?_⟩
    rw [Equiv.Perm.mul_apply,(e _).1,(e _).2,(f _).1,(f _).2,Pi.add_apply,add_assoc,add_comm (u _)]
    exact ⟨rfl,rfl⟩
  inv_mem' := by
    rintro π ⟨v,z,e⟩
    refine ⟨coded_inv v,-z,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [show π⁻¹ (π j) = j from π.symm_apply_apply j,(e _).1,(e _).2,Pi.neg_apply,add_neg_cancel_right]
    exact ⟨rfl,rfl⟩

abbrev Gr (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :=
  ↥(groupOf M r)

variable {g h : Gr M r} {i j : Ball r}

def act (g : Gr M r) := g.val
def tag (g : Gr M r) : M := obj g.property.1
def turn (g : Gr M r) : ℕ → ZMod r := fun n => (act g (n,0,0)).2.1

lemma shift (g : Gr M r) : Shifts (act g) (turn g) := by
  obtain ⟨z,f⟩ := g.property.2
  have t : turn g = z := by
    funext n
    exact (f (n,0,0)).2.trans (zero_add _)
  rw [t]; exact f

lemma ring (g : Gr M r) (i : Ball r) : (act g i).1 = i.1 := (shift g i).1
lemma bag (g : Gr M r) (i : Ball r) : (act g i).2.1 = i.2.1 + turn g i.1 := (shift g i).2

lemma act_mul (g h : Gr M r) (i : Ball r) : act (g*h) i = act g (act h i) := rfl
lemma act_one (i : Ball r) : act (1 : Gr M r) i = i := rfl
lemma act_cancel (g : Gr M r) (i : Ball r) : act g⁻¹ (act g i) = i := (act g).symm_apply_apply i
lemma act_uncancel (g : Gr M r) (i : Ball r) : act g (act g⁻¹ i) = i := (act g).apply_symm_apply i

lemma turn_mul (g h : Gr M r) : turn (g*h) = turn g + turn h := by
  funext n
  unfold turn
  rw [act_mul,bag,ring,Pi.add_apply,add_comm]
  rfl

lemma turn_one : turn (1 : Gr M r) = 0 := rfl
lemma turn_inv (g : Gr M r) : turn g⁻¹ = -turn g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← turn_mul,inv_mul_cancel,turn_one]

lemma step_iff : (pr (ix i : M) (ix j)).1 ∈ (tag g).1 ↔ act g i = j := by
  rw [tag,mem_obj]; exact edge

lemma tag_inj : Function.Injective (tag (M := M) (r := r)) := by
  intro g h e
  apply Subtype.ext; apply Equiv.ext
  intro i
  exact (step_iff (g := g)).mp (by rw [e]; exact step_iff.mpr rfl)

lemma tag_mem (g : Gr M r) {w : M} :
    w.1 ∈ (tag g).1 ↔ ∃ i, pr (ix i) (ix (act g i)) = w := by
  rw [tag,mem_obj]; rfl

lemma tag_move (g : Gr M r) (x y : M) :
    (pr x y).1 ∈ (tag g).1 ↔ ∃ i, ix i = x ∧ ix (act g i) = y := by
  rw [tag_mem]
  exact exists_congr fun _ => pr_inj

def Pure (g : Gr M r) := turn g = 0

lemma pure_iff : Pure g ↔ ∀ i, (act g i).2.1 = i.2.1 := by
  refine ⟨fun h i => by rw [bag,show turn g = 0 from h]; simp,fun h => ?_⟩
  exact funext fun n => h (n,0,0)

end Turns

namespace Bijections
open Indices Shared.Collection

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}

def Vars (r : ℕ) [NeZero r] (x : M) := x ∈ Set.range (ix (M := M) (r := r))

lemma dfVars (r : ℕ) [NeZero r] {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => Vars r (f v) := dfb_mem (indices M r) h

def Bij (r : ℕ) [NeZero r] (t : M) :=
  (∀ w : M, w.1 ∈ t.1 → ∃ x y : M, w = pr x y ∧ Vars r x ∧ Vars r y) ∧
  (∀ x : M, Vars r x → ∃ y : M, (pr x y).1 ∈ t.1) ∧
  (∀ y : M, Vars r y → ∃ x : M, (pr x y).1 ∈ t.1) ∧
  (∀ x y z : M, (pr x y).1 ∈ t.1 → (pr x z).1 ∈ t.1 → y = z) ∧
  (∀ x y z : M, (pr y x).1 ∈ t.1 → (pr z x).1 ∈ t.1 → y = z)

lemma dfBij (r : ℕ) [NeZero r] {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun v => Bij r (f v) := by
  refine Dfb.comp₁ (p := Bij r) ?_ h
  unfold Bij
  dfb [dfVars r ?_]

lemma bij_of_graph {π : Perm r} (t : M) (e : ∀ x : M, x.1 ∈ t.1 ↔ x ∈ edges M π) :
    Bij r t := by
  have E {a b : M} (h : (pr a b).1 ∈ t.1) : ∃ i, ix i = a ∧ ix (π i) = b := by
    obtain ⟨i,u⟩ := (e _).mp h
    exact ⟨i,pr_inj.mp u⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w h
    obtain ⟨i,rfl⟩ := (e _).mp h
    exact ⟨_,_,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨ix (π i),(e _).mpr ⟨i,rfl⟩⟩
  · rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := π.surjective j
    exact ⟨ix i,(e _).mpr ⟨i,rfl⟩⟩
  · intro x y z v w
    obtain ⟨i,rfl,rfl⟩ := E v
    obtain ⟨j,u,rfl⟩ := E w
    rw [ix_inj u]
  · intro x y z v w
    obtain ⟨i,rfl,rfl⟩ := E v
    obtain ⟨j,rfl,u⟩ := E w
    rw [π.injective (ix_inj u)]

lemma graph_of_bij {t : M} (h : Bij r t) : ∃ π : Perm r, ∀ x : M, x.1 ∈ t.1 ↔ x ∈ edges M π := by
  have E {a b : M} (w : (pr a b).1 ∈ t.1) : Vars r a ∧ Vars r b := by
    obtain ⟨_,_,e,m,n⟩ := h.1 _ w
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e; exact ⟨m,n⟩
  have H (i : Ball r) : ∃ j : Ball r, (pr (ix i : M) (ix j)).1 ∈ t.1 := by
    obtain ⟨b,w⟩ := h.2.1 (ix i) ⟨_,rfl⟩
    obtain ⟨j,rfl⟩ := (E w).2; exact ⟨j,w⟩
  choose f hf using H
  have u : Function.Injective f := by
    intro i j e
    have m := hf i; rw [e] at m
    exact ix_inj (h.2.2.2.2 _ _ _ m (hf j))
  have v : Function.Surjective f := by
    intro j
    obtain ⟨a,w⟩ := h.2.2.1 (ix j) ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := (E w).1
    exact ⟨i,ix_inj (h.2.2.2.1 _ _ _ (hf i) w)⟩
  refine ⟨Equiv.ofBijective f ⟨u,v⟩,fun x => ?_⟩
  constructor
  · intro m
    obtain ⟨_,_,rfl,⟨i,rfl⟩,⟨j,rfl⟩⟩ := h.1 _ m
    exact edge.mpr (ix_inj (h.2.2.2.1 _ _ _ (hf i) m))
  · rintro ⟨i,rfl⟩; exact hf i

lemma small_bij (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn {t : M | Bij r t} := by
  refine cut (subsets (Shared.prod (indices M r) (indices M r))) (dfBij r (.proj _)) ?_
  intro t h w m
  obtain ⟨x,y,e,i,j⟩ := h.1 w m
  exact ⟨x,i,y,j,e⟩

end Bijections

namespace GroupCodes
open Indices Shared.Collection Turns Bijections

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}

def pluses (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : Set M :=
  Set.range fun u : ZMod r × ZMod r => pr (color u.1) (pr (color u.2) (color (u.1+u.2)))

lemma plus_code {i k : ZMod r} {z : M} :
    pr (color i) (pr z (color k)) ∈ pluses M r ↔ ∃ j : ZMod r, color j = z ∧ i+j = k := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨t,u⟩ := pr_inj.mp h
    obtain ⟨v,w⟩ := pr_inj.mp u
    obtain rfl : a = i := color_inj t
    exact ⟨b,v,color_inj w⟩
  · rintro ⟨j,rfl,rfl⟩
    exact ⟨(i,j),rfl⟩

def Rules (r : ℕ) [NeZero r] (t n z : M) :=
  ∀ i j m k l : M, (pr (pr n (pr i j)) (pr m (pr k l))).1 ∈ t.1 →
    m = n ∧ pr i (pr z k) ∈ pluses M r

lemma dfRules (r : ℕ) [NeZero r] {f g h : (α → M) → M} (i : DfbF Set.univ f)
    (j : DfbF Set.univ g) (k : DfbF Set.univ h) :
    Dfb Set.univ fun w => Rules r (f w) (g w) (h w) := by
  have v : SmallIn (pluses M r) := of_finite (Set.finite_range _)
  refine Dfb.comp₃ (p := Rules r) ?_ i j k
  unfold Rules; dfb [dfb_mem v ?_]

lemma rules_of {π : Perm r} {t : M} {z : ℕ → ZMod r}
    (e : ∀ x : M, x.1 ∈ t.1 ↔ x ∈ edges M π) (s : Shifts π z) {n : M} {x : M}
    (f : ∀ k, num k = n → color (z k) = x) : Rules r t n x := by
  intro i j m k l a
  obtain ⟨b,v⟩ := (e _).mp a
  obtain ⟨v₁,v₂⟩ := pr_inj.mp v
  obtain ⟨w₁,w₂⟩ := pr_inj.mp v₁
  obtain ⟨y₁,y₂⟩ := pr_inj.mp v₂
  obtain ⟨u,_⟩ := pr_inj.mp w₂
  obtain ⟨o,_⟩ := pr_inj.mp y₂
  change num b.1 = n at w₁
  change num (π b).1 = m at y₁
  rw [← y₁,(s b).1,w₁,← u,← o]
  exact ⟨rfl,plus_code.mpr ⟨z b.1,f _ w₁,(s b).2.symm⟩⟩

lemma of_rules {π : Perm r} {t x : M} {i : Ball r}
    (e : ∀ a : M, a.1 ∈ t.1 ↔ a ∈ edges M π) (s : Rules r t (num i.1) x) :
    (π i).1 = i.1 ∧ ∃ c : ZMod r, color c = x ∧ i.2.1 + c = (π i).2.1 := by
  obtain ⟨v,w⟩ := s (color i.2.1) (num i.2.2) (num (π i).1) (color (π i).2.1)
    (num (π i).2.2) ((e _).mpr ⟨i,rfl⟩)
  exact ⟨num_inj v,plus_code.mp w⟩

lemma all_rules {π : Perm r} {t : M} (e : ∀ a : M, a.1 ∈ t.1 ↔ a ∈ edges M π) :
    (∀ n : M, ∃ x : M, Rules r t n x) ↔ ∃ z, Shifts π z := by
  constructor
  · intro j
    choose x d using j
    let z (n : ℕ) := (π (n,0,0)).2.1
    have q (n : ℕ) : color (z n) = x (num n) := by
      obtain ⟨c,u,v⟩ := (of_rules (i := (n,0,0)) e (d _)).2
      have l : c = z n := (zero_add c).symm.trans v
      rwa [← l]
    refine ⟨z,fun i => ?_⟩
    obtain ⟨h,c,u,v⟩ := of_rules (i := i) e (d _)
    exact ⟨h,by rw [← color_inj (u.trans (q _).symm),v]⟩
  · rintro ⟨z,s⟩ n
    by_cases h : ∃ k, num k = n
    · obtain ⟨k,rfl⟩ := h
      exact ⟨_,rules_of e s (x := color (z k)) (by intro l m; rw [num_inj m])⟩
    · exact ⟨zero,rules_of e s (fun k a => (h ⟨k,a⟩).elim)⟩

lemma small_group (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn (Set.range (tag (M := M) (r := r))) := by
  have v := (small_bij M r).filter (p := fun t => ∀ n : M, ∃ x : M, Rules r t n x)
    (by dfb [dfRules r ?_ ?_ ?_])
  refine Eq.mp (congrArg SmallIn ?_) v
  ext t
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨π,k⟩ := graph_of_bij i
    let g : Gr M r := ⟨π,⟨⟨t,k⟩,(all_rules k).mp j⟩⟩
    exact ⟨g,ext_iff'.mpr (fun x => (tag_mem g).trans (k x).symm)⟩
  · rintro ⟨g,rfl⟩
    have e : ∀ x : M, x.1 ∈ (tag g).1 ↔ x ∈ edges M (act g) := fun x => tag_mem g
    exact ⟨bij_of_graph _ e,(all_rules e).mpr ⟨_,shift g⟩⟩

def PureD (r : ℕ) [NeZero r] (t : M) := ∀ n : M, Rules r t n (color (0 : ZMod r))

lemma dfPure (r : ℕ) [NeZero r] {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun w => PureD r (f w) := by
  refine Dfb.comp₁ (p := PureD r) ?_ h
  unfold PureD; dfb [dfRules r ?_ ?_ ?_,DfbF.const (Set.mem_univ _)]

lemma pureD {g : Gr M r} : PureD r (tag g) ↔ Pure g := by
  have e : ∀ x : M, x.1 ∈ (tag g).1 ↔ x ∈ edges M (act g) := fun x => tag_mem g
  constructor
  · intro v
    apply pure_iff.mpr
    intro i
    obtain ⟨c,u,h⟩ := (of_rules (i := i) e (v _)).2
    rw [← h,color_inj u,add_zero]
  · intro v n; exact rules_of e (shift g) (by intro k _; rw [show turn g = 0 from v]; rfl)

end GroupCodes

/-! ## The finite Cohen conditions and their translates -/

namespace Cells
open Indices Shared.Collection Turns Bijections GroupCodes

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}

abbrev Bit := Fin 2
abbrev Cell (r : ℕ) := Ball r × ℕ × Bit

def base (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : M :=
  obj (indices M r)
def P (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : M :=
  ⟨_,cohen_mem (base M r).2⟩
def L (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : M :=
  ⟨_,cohenLe_mem (base M r).2⟩

abbrev Good (r : ℕ) [NeZero r] (p : M) := p.1 ∈ (P M r).1
abbrev Below (r : ℕ) [NeZero r] (p q : M) := Le (P M r) (L M r) p q

def cell (z : Cell r) : M := pr (pr (ix z.1) (num z.2.1)) (num z.2.2.val)
def entries (r : ℕ) [NeZero r] (p : M) : Set (Cell r) := {z | (cell z : M).1 ∈ p.1}
abbrev At (p : M) (i : Ball r) (n : ℕ) (b : Bit) := (i,n,b) ∈ entries r p
def Single (s : Set (Cell r)) :=
  ∀ i n b d, (i,n,b) ∈ s → (i,n,d) ∈ s → b = d

lemma bit0 : (num 0 : M).1 = ∅ := by simp [num]
lemma bit1 : (num 1 : M).1 = {∅} := by simp [num,suc]
lemma bit_mem (b : Bit) : (num b.val : M).1 ∈ two := by
  fin_cases b
  · simp [two,bit0]
  · simp [two,bit1]

lemma as_bit {b : ZFSet.{u}} (w : b ∈ two) : ∃ i : Bit, (num i.val : M).1 = b := by
  simp only [two,mem_insert_iff,mem_singleton] at w
  rcases w with rfl|rfl
  · exact ⟨0,bit0⟩
  · exact ⟨1,bit1⟩

lemma cell_inj : Function.Injective (cell (M := M) (r := r)) := by
  rintro ⟨i,n,b⟩ ⟨j,m,d⟩ h
  obtain ⟨u,v⟩ := pr_inj.mp h
  obtain ⟨s,t⟩ := pr_inj.mp u
  obtain rfl : i = j := ix_inj s
  obtain rfl : n = m := num_inj t
  obtain rfl : b = d := Fin.ext (num_inj v)
  rfl

lemma cell_mem (z : Cell r) : (cell z : M).1 ∈ cells (base M r).1 :=
  mem_cells.mpr ⟨(ix z.1 : M).1,mem_obj.mpr ⟨_,rfl⟩,(num z.2.1 : M).1,
    (mem_om (x := num z.2.1)).mpr ⟨_,rfl⟩,_,bit_mem z.2.2,rfl⟩

lemma raw {w : ZFSet.{u}} (m : w ∈ cells (base M r).1) :
    ∃ z : Cell r, (cell z : M).1 = w := by
  obtain ⟨_,a,n,b,e,t,rfl⟩ := mem_cells.mp m
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := (val_obj (h := indices M r)).mp a
  obtain ⟨l,h⟩ := (mem_om (x := el (y := (om : M)) b)).mp b
  obtain ⟨o,rfl⟩ := as_bit (M := M) t
  have v : n = (num l : M).1 := congrArg Subtype.val h
  exact ⟨(i,l,o),by rw [v]; rfl⟩

lemma from_good (m : Good r p) {w : ZFSet.{u}} (h : w ∈ p.1) :
    ∃ z ∈ entries r p, (cell z : M).1 = w := by
  obtain ⟨z,rfl⟩ := raw (M := M) (r := r) ((mem_cohen.mp m).1 h)
  exact ⟨z,h,rfl⟩

lemma fin_entries (m : Good r p) : (entries r p).Finite :=
  (mem_cohen.mp m).2.1.preimage (f := fun z => (cell z : M).1)
    (Subtype.val_injective.comp cell_inj).injOn

lemma single (m : Good r p) : Single (entries r p) := by
  intro i n b d v w
  exact Fin.ext (num_inj (M := M) (Subtype.ext ((mem_cohen.mp m).2.2
    (pr (ix i : M) (num n)).1 (num b.val : M).1 (num d.val : M).1 v w)))

lemma below : Below r p q ↔ Good r p ∧ Good r q ∧ entries r q ⊆ entries r p := by
  rw [Below,P,L,CohenOrder.le_iff (base M r).2]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  constructor
  · exact fun f _ v => f v
  · intro f w m
    obtain ⟨z,t,rfl⟩ := from_good (r := r) (p := q) h m
    exact f t

lemma by_cells (m : Good r p) (n : Good r q) (e : entries r p = entries r q) : p = q := by
  apply Subtype.ext; apply ZFSet.ext; intro z
  constructor
  · intro h; obtain ⟨c,v,rfl⟩ := from_good m h; rw [e] at v; exact v
  · intro h; obtain ⟨c,v,rfl⟩ := from_good n h; rw [← e] at v; exact v

lemma of_cells {s : Set (Cell r)} (v : s.Finite) (w : Single s) :
    ∃ p : M, Good r p ∧ entries r p = s := by
  let k := of_finite (v.image (cell (M := M)))
  let p := obj k
  have E {a : ZFSet.{u}} : a ∈ p.1 ↔ ∃ z ∈ s, (cell z : M).1 = a := by
    rw [val_obj (h := k)]
    exact ⟨by rintro ⟨_,⟨z,t,rfl⟩,rfl⟩; exact ⟨z,t,rfl⟩,
      by rintro ⟨z,t,rfl⟩; exact ⟨_,⟨z,t,rfl⟩,rfl⟩⟩
  refine ⟨p,mem_cohen.mpr ⟨?_,?_,?_⟩,?_⟩
  · intro a h; obtain ⟨z,_,rfl⟩ := E.mp h; exact cell_mem z
  · exact (v.image (fun z => (cell z : M).1)).subset fun _ h => E.mp h
  · intro a d e h l
    obtain ⟨⟨i,n,b⟩,m,q⟩ := E.mp h
    obtain ⟨⟨j,o,c⟩,k',u⟩ := E.mp l
    obtain ⟨x,t⟩ := pair_inj.mp q
    obtain ⟨y,o'⟩ := pair_inj.mp u
    have z : pr (ix i : M) (num n) = pr (ix j) (num o) := Subtype.ext (x.trans y.symm)
    obtain ⟨v₁,v₂⟩ := pr_inj.mp z
    obtain rfl := ix_inj v₁
    obtain rfl := num_inj v₂
    obtain rfl := w i n b c m k'
    exact t.symm.trans o'
  · ext z
    change (cell z : M).1 ∈ p.1 ↔ _
    rw [E]
    exact ⟨by rintro ⟨a,m,e⟩; rwa [← cell_inj (Subtype.ext e)],fun m => ⟨z,m,rfl⟩⟩

end Cells

namespace Condition
open Indices Shared.Collection Turns Bijections GroupCodes Cells

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}

def moveCell (g : Gr M r) (z : Cell r) : Cell r := (act g z.1,z.2)

lemma act_exists (g : Gr M r) (m : Good r p) :
    ∃ q : M, Good r q ∧ entries r q = moveCell g '' entries r p := by
  apply of_cells ((fin_entries m).image _)
  rintro i n b d ⟨⟨j,l,c⟩,s,e⟩ ⟨⟨k,t,o⟩,v,w⟩
  change (act g j,l,c) = (i,n,b) at e
  change (act g k,t,o) = (i,n,d) at w
  simp only [Prod.mk.injEq] at e w
  obtain ⟨rfl,rfl,rfl⟩ := e
  obtain ⟨y,rfl,rfl⟩ := w
  obtain rfl := (act g).injective y
  exact single m _ _ _ _ s v

open Classical in
def push (g : Gr M r) (p : M) : M :=
  if h : Good r p then (act_exists g h).choose else zero

lemma push_info (g : Gr M r) (h : Good r p) :
    Good r (push g p) ∧ entries r (push g p) = moveCell g '' entries r p := by
  rw [push,dite_eq_left h]
  exact (act_exists g h).choose_spec
lemma push_good (g : Gr M r) (h : Good r p) : Good r (push g p) := (push_info g h).1

lemma push_at (g : Gr M r) (h : Good r p) :
    At (push g p) (act g i) n d ↔ At p i n d := by
  unfold At
  rw [(push_info g h).2]
  constructor
  · rintro ⟨⟨j,l,c⟩,s,e⟩
    change (act g j,l,c) = (act g i,n,d) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨v,rfl,rfl⟩ := e
    rwa [← (act g).injective v]
  · exact fun m => ⟨(i,n,d),m,rfl⟩

lemma push_one (m : Good r p) : push (1 : Gr M r) p = p := by
  refine by_cells (push_good _ m) m ?_
  ext ⟨i,n,b⟩
  exact push_at 1 m

lemma push_mul (g h : Gr M r) (m : Good r p) : push (g*h) p = push g (push h p) := by
  refine by_cells (push_good _ m) (push_good _ (push_good _ m)) ?_
  rw [(push_info _ m).2,(push_info _ (push_good _ m)).2,(push_info _ m).2,Set.image_image]
  rfl

lemma push_le (g : Gr M r) (l : Below r p q) : Below r (push g p) (push g q) := by
  obtain ⟨m,n,e⟩ := below.mp l
  exact below.mpr ⟨push_good _ m,push_good _ n,by
    rw [(push_info _ m).2,(push_info _ n).2]; exact Set.image_mono e⟩

def Carries (r : ℕ) [NeZero r] (t p q : M) :=
  Good r p ∧ Good r q ∧ ∀ x y n b : M, (pr x y).1 ∈ t.1 →
    ((pr (pr x n) b).1 ∈ p.1 ↔ (pr (pr y n) b).1 ∈ q.1)

lemma carried (g : Gr M r) : Carries r (tag g) p q ↔ Good r p ∧ push g p = q := by
  constructor
  · rintro ⟨m,t,u⟩
    refine ⟨m,by_cells (push_good g m) t ?_⟩
    ext ⟨i,n,b⟩
    obtain ⟨j,rfl⟩ := (act g).surjective i
    exact (push_at g m).trans (u (ix j) (ix (act g j)) (num n) (num b.val) (step_iff.mpr rfl))
  · rintro ⟨m,rfl⟩
    refine ⟨m,push_good _ m,fun x y n b e => ?_⟩
    obtain ⟨i,rfl,rfl⟩ := (tag_move g x y).mp e
    have split_cell {p : M} (h : Good r p) {i : Ball r}
        (u : (pr (pr (ix i : M) n) b).1 ∈ p.1) : ∃ k : ℕ, ∃ d : Bit, num k = n ∧ num d.val = b := by
      obtain ⟨⟨_,k,d⟩,_,e⟩ := from_good h u
      obtain ⟨v,w⟩ := pr_inj.mp (Subtype.ext e)
      exact ⟨k,d,(pr_inj.mp v).2,w⟩
    constructor
    · intro u; obtain ⟨k,d,rfl,rfl⟩ := split_cell m u
      exact (push_at g m (i := i) (n := k) (d := d)).mpr u
    · intro u; obtain ⟨k,d,rfl,rfl⟩ := split_cell (push_good g m) u
      exact (push_at g m (i := i) (n := k) (d := d)).mp u

lemma dfCarries (r : ℕ) [NeZero r] {x y z : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) :
    Dfb Set.univ fun w => Carries r (x w) (y w) (z w) := by
  refine Dfb.comp₃ (p := Carries r) ?_ i j k
  unfold Carries Good; dfb [DfbF.const (Set.mem_univ _)]

class GroundAC (M : ZFSet.{u}) : Prop where
  countable : (M : Set ZFSet.{u}).Countable
  choice : M ⊨ wellOrdering

/-- All coded permutations as specified in the construction. -/
def sys (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : System M (Ball r) (Gr M r) where
  P := P M r
  L := L M r
  ground := CohenOrder.ground (base M r).2
  countable := GroundAC.countable
  wellOrder := GroundAC.choice
  idx := ix
  inj := ix_inj
  indices := indices M r
  tag := tag
  unique := tag_inj
  group := small_group M r
  run := (groupOf M r).subtype
  cp := push
  cp_one := fun _ h => push_one h
  cp_mul := fun g h _ m => push_mul g h m
  cp_in := fun g _ m => push_good g m
  cp_le := fun g _ _ m => push_le g m
  actionD := by
    refine Dfb.congr (p := fun v => v 0 ∈ Set.range (tag (M := M) (r := r)) ∧
      (pr (v 1) (v 2)).1 ∈ (v 0).1) ?_ ?_
    · dfb [dfb_mem (small_group M r) ?_]
    · intro v
      constructor
      · rintro ⟨g,e,t⟩; exact ⟨⟨g,e⟩,by rw [← e]; exact (tag_move g _ _).mpr t⟩
      · rintro ⟨⟨g,e⟩,t⟩; rw [← e] at t; exact ⟨g,e,(tag_move g _ _).mp t⟩
  condD := by
    refine Dfb.congr (p := fun v => v 0 ∈ Set.range (tag (M := M) (r := r)) ∧
      Carries r (v 0) (v 1) (v 2)) ?_ ?_
    · dfb [dfb_mem (small_group M r) ?_,dfCarries r ?_ ?_ ?_]
    · intro v
      constructor
      · rintro ⟨g,e,t⟩; exact ⟨⟨g,e⟩,by rw [← e]; exact (carried g).mpr t⟩
      · rintro ⟨⟨g,e⟩,t⟩; rw [← e] at t; exact ⟨g,e,(carried g).mp t⟩

end Condition

/-! ## Extending a partial movement of balls -/

namespace Extend
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}

lemma from_turn {π : Perm r} (h : Coded M π) {z : ℕ → ZMod r} (w : Shifts π z) :
    ∃ g : Gr M r, act g = π ∧ turn g = z := by
  refine ⟨⟨π,⟨h,z,w⟩⟩,rfl,funext fun n => ?_⟩
  exact (w (n,0,0)).2.trans (zero_add _)

lemma swap (i j : Ball r) (s : i.1 = j.1) (t : i.2.1 = j.2.1) :
    ∃ g : Gr M r, act g = Equiv.swap i j ∧ Pure g := by
  refine from_turn (z := 0) (coded_finite ?_) ?_
  · refine (Set.finite_singleton i |>.insert j).subset ?_
    intro k h
    by_contra v
    exact h (Equiv.swap_apply_of_ne_of_ne (fun e => v (by simp [e])) (fun e => v (by simp [e])))
  · intro k
    by_cases v : k = i
    · subst k; simp [s,t]
    by_cases w : k = j
    · subst k; simp [s,t]
    simp [Equiv.swap_apply_of_ne_of_ne v w]

lemma extend (E : Set (Ball r)) (f : E.Finite) (τ : Ball r → Ball r) (u : Set.InjOn τ E)
    (e : ∀ i ∈ E, (τ i).1 = i.1 ∧ (τ i).2.1 = i.2.1) :
    ∃ g : Gr M r, Pure g ∧ ∀ i ∈ E, act g i = τ i := by
  induction E,f using Set.Finite.induction_on with
  | empty => exact ⟨1,turn_one,by simp⟩
  | @insert a s i _ ih =>
    obtain ⟨g,k,l⟩ := ih (u.mono (Set.subset_insert _ _)) (fun b m => e _ (.inr m))
    obtain ⟨y,z⟩ := e a (.inl rfl)
    obtain ⟨h,w,b⟩ := swap (M := M) (act g a) (τ a) ((ring g a).trans y.symm)
      ((pure_iff.mp k a).trans z.symm)
    refine ⟨h*g,show turn (h*g) = 0 by rw [turn_mul,show turn g = 0 from k,
      show turn h = 0 from b,zero_add],?_⟩
    rintro x (rfl|m)
    · rw [act_mul,w,Equiv.swap_apply_left]
    · have r : x ≠ a := by rintro rfl; exact i m
      have n : act g x ≠ τ a := fun p => r (u (.inr m) (.inl rfl) ((l x m).symm.trans p))
      rw [act_mul,w,Equiv.swap_apply_of_ne_of_ne ((act g).injective.ne r) n,l x m]

def Active (r : ℕ) [NeZero r] (p : M) := Prod.fst '' entries r p
lemma active_fin (m : Good r p) : (Active r p).Finite := (fin_entries m).image _
lemma active {p : M} (h : At p i n d) : i ∈ Active r p := ⟨(i,n,d),h,rfl⟩

lemma fresh (f : E.Finite) (s : F.Finite) (A : Set (Ball r)) (t : A.Finite) :
    ∃ g : Gr M r, Pure g ∧ (∀ i ∈ E, act g i = i) ∧ ∀ i ∈ A, i ∉ E → act g i ∉ F := by
  classical
  obtain ⟨N,v⟩ := ((f.union s).image (fun i => i.2.2)).bddAbove
  have large (j : Ball r) (u : j ∈ E ∪ F) : j.2.2 ≤ N := v ⟨j,u,rfl⟩
  let τ (i : Ball r) : Ball r := if i ∈ E then i else (i.1,i.2.1,i.2.2+N+1)
  have out (i : Ball r) (h : i ∉ E) : τ i ∉ E ∪ F := by
    intro b
    have d := large (τ i) b
    simp [τ,h] at d
  have inj : Function.Injective τ := by
    intro i j e
    by_cases b : i ∈ E
    · rw [show τ i = i by simp [τ,b] ] at e
      by_cases c : j ∈ E
      · simpa [τ,c] using e
      · exact (out j c (by rw [← e]; exact .inl b)).elim
    by_cases c : j ∈ E
    · rw [show τ j = j by simp [τ,c] ] at e
      exact (out i b (by rw [e]; exact .inl c)).elim
    simp [τ,b,c] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  obtain ⟨g,v',w⟩ := extend (M := M) (E ∪ A) (f.union t) τ inj.injOn
    (by intro i _; unfold τ; split <;> exact ⟨rfl,rfl⟩)
  exact ⟨g,v',fun i m => by rw [w i (.inl m)]; simp [τ,m],
    fun i m n h => out i n (.inr (w i (.inr m) ▸ h))⟩

def rotation (n : ℕ) (u : ZMod r) : Perm r where
  toFun i := if i.1 = n then (n,i.2.1+u,i.2.2) else i
  invFun i := if i.1 = n then (n,i.2.1-u,i.2.2) else i
  left_inv := by
    rintro ⟨k,s,t⟩; by_cases h : k = n
    · subst k; simp
    · simp [h]
  right_inv := by
    rintro ⟨k,s,t⟩; by_cases h : k = n
    · subst k; simp
    · simp [h]

lemma code_rotation (n : ℕ) (u : ZMod r) : Coded M (rotation n u) := by
  let R (x y : M) := ∃ k i j : M, x = pr k (pr i j) ∧
    ((k ≠ num n ∧ x = y) ∨ ∃ l, k = num n ∧ pr i (pr (color u) l) ∈ pluses M r ∧ y = pr k (pr l j))
  have v : SmallIn (pluses M r) := of_finite (Set.finite_range _)
  refine give_code (R := R) (by unfold R; dfb [dfb_mem v ?_,DfbF.const (Set.mem_univ _)]) ?_
  rintro ⟨k,i,j⟩ ⟨m,s,t⟩
  constructor
  · rintro ⟨a,b,c,e,o⟩
    obtain ⟨rfl,w⟩ := pr_inj.mp e
    obtain ⟨rfl,rfl⟩ := pr_inj.mp w
    rcases o with ⟨l,rfl'⟩|⟨d,l,f,h⟩
    · have y : k ≠ n := fun a => l (a ▸ rfl)
      rw [← ix_inj rfl']
      simp [rotation,y]
    · obtain rfl : k = n := num_inj l
      obtain ⟨z,o⟩ := pr_inj.mp h
      obtain ⟨a,b⟩ := pr_inj.mp o
      rw [← a] at f
      obtain ⟨w,d',v'⟩ := plus_code.mp f
      obtain rfl := color_inj d'
      obtain rfl : m = k := num_inj z
      obtain rfl : t = j := num_inj b
      simp [rotation,v']
  · intro l
    refine ⟨num k,color i,num j,rfl,?_⟩
    rw [← l]
    by_cases v : k = n
    · subst k
      exact .inr ⟨color (i+u),rfl,plus_code.mpr ⟨_,rfl,rfl⟩,by simp [rotation,ix]⟩
    · exact .inl ⟨fun h => v (num_inj h),by simp [rotation,v]⟩

lemma spin (n : ℕ) (u : ZMod r) :
    ∃ g : Gr M r, act g = rotation n u ∧ turn g = fun k => if k = n then u else 0 := by
  apply from_turn (code_rotation _ _)
  rintro ⟨k,s,t⟩; by_cases h : k = n
  · subst k; simp [rotation]
  · simp [rotation,h]

end Extend

namespace Movement
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

abbrev InG (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r]
    (G : ZFSet.{u}) := Generic (P M r) (L M r) G

def Seen (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (G : ZFSet.{u})
    (i : Ball r) (n : ℕ) (d : Bit) := ∃ p : M, p.1 ∈ G ∧ At p i n d

def Fits (G : ZFSet.{u}) (p : M) (E : Set (Ball r)) :=
  ∀ i ∈ E, ∀ n d, At p i n d → Seen M G i n d

omit [GroundAC M] in
lemma fits (h : p.1 ∈ G) (E : Set (Ball r)) : Fits G p E :=
  fun _ _ _ _ u => ⟨p,h,u⟩

omit [GroundAC M] in
lemma visible (hG : InG M r G) (i : Seen M G j n d) (k : Seen M G j n e) : d = e := by
  obtain ⟨p,s,u⟩ := i
  obtain ⟨q,t,v⟩ := k
  obtain ⟨w,m,a,b⟩ := hG.directed _ _ s t
  exact single (r := r) (p := w) (hG.subset m) j n d e ((below.mp a).2.2 u) ((below.mp b).2.2 v)

omit [GroundAC M] in
lemma gather (hG : InG M r G) {s : Set (Cell r)} (t : s.Finite)
    (h : ∀ z ∈ s, Seen M G z.1 z.2.1 z.2.2) : ∃ q : M, q.1 ∈ G ∧ s ⊆ entries r q := by
  induction s,t using Set.Finite.induction_on with
  | empty => obtain ⟨p,m⟩ := hG.nonempty; exact ⟨p,m,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨x,m,v⟩ := h a (.inl rfl)
    obtain ⟨y,n,f⟩ := ih (fun z k => h z (.inr k))
    obtain ⟨q,i,u,w⟩ := hG.directed _ _ m n
    exact ⟨q,i,Set.insert_subset ((below.mp u).2.2 v) (f.trans (below.mp w).2.2)⟩

omit [GroundAC M] in
lemma in_filter (hG : InG M r G) (m : Good r p) :
    p.1 ∈ G ↔ Fits G p (Set.univ : Set (Ball r)) := by
  refine ⟨fun h => fits h _,fun h => ?_⟩
  obtain ⟨q,t,v⟩ := gather hG (fin_entries m) (fun z u => h z.1 trivial _ _ u)
  exact hG.up _ _ t (below.mpr ⟨hG.subset t,m,v⟩)

omit [GroundAC M] in
lemma merge (s : Good r p) (t : Good r q)
    (h : ∀ i : Ball r, ∀ n d e, At p i n d → At q i n e → d = e) :
    ∃ a : M, Below r a p ∧ Below r a q := by
  obtain ⟨a,m,v⟩ := of_cells (M := M) ((fin_entries s).union (fin_entries t)) (by
    rintro i n d e (u|u) (v|v)
    · exact single s _ _ _ _ u v
    · exact h i n d e u v
    · exact (h i n _ _ v u).symm
    · exact single t _ _ _ _ u v)
  exact ⟨a,below.mpr ⟨m,s,by rw [v]; exact Set.subset_union_left⟩,
    below.mpr ⟨m,t,by rw [v]; exact Set.subset_union_right⟩⟩

lemma df_move_set (m : Good r p) (f : E.Finite) :
    Dfb Set.univ fun v : Fin 1 → M => ∃ g : Gr M r, Pure g ∧
      Fix (sys M r) g E ∧ Below r (v 0) (push g p) := by
  obtain ⟨x,_,e⟩ := code (sys M r) f
  refine Dfb.congr (p := fun v => ∃ t q : M, t ∈ Set.range (tag (M := M) (r := r)) ∧
    PureD r t ∧ FixD (sys M r) t x ∧ Carries r t p q ∧ Below r (v 0) q) ?_ ?_
  · unfold Below
    dfb [dfb_mem (small_group M r) ?_,dfPure r ?_,dfFix (sys M r) ?_ ?_,dfCarries r ?_ ?_ ?_,dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_,DfbF.const (Set.mem_univ _)]
  · intro v
    constructor
    · rintro ⟨g,b,c,d⟩
      exact ⟨_,_,⟨g,rfl⟩,pureD.mpr b,fixing.mpr (by rw [e]; exact c),(carried g).mpr ⟨m,rfl⟩,d⟩
    · rintro ⟨_,_,⟨g,rfl⟩,b,c,d,t⟩
      obtain ⟨_,rfl⟩ := (carried g).mp d
      have h := (fixing (B := sys M r) (g := g)).mp c
      rw [e] at h
      exact ⟨g,pureD.mp b,h,t⟩

/-- If the visible cells of p on E are right, move all other
coordinates within their bags until all cells are right. -/
lemma move (hG : InG M r G) (m : Good r p) (f : E.Finite) (t : Fits G p E) :
    ∃ g : Gr M r, Pure g ∧ Fix (sys M r) g E ∧ (push g p).1 ∈ G := by
  obtain ⟨q,v,w⟩ := gather hG ((fin_entries m).subset (Set.sep_subset (entries r p)
    (fun z => z.1 ∈ E))) (fun z u => t z.1 u.2 _ _ u.1)
  let R (s : M) := ∃ g : Gr M r, Pure g ∧ Fix (sys M r) g E ∧ Below r s (push g p)
  have D : DenseBelow (P M r) (L M r) R q := by
    intro b l
    obtain ⟨u,_,j⟩ := below.mp l
    obtain ⟨g,i,o,k⟩ := fresh (M := M) f (active_fin u) _ (active_fin m)
    have h : ∀ a : Ball r, ∀ n d e, At (push g p) a n d → At b a n e → d = e := by
      intro a n d e y z
      obtain ⟨a,rfl⟩ := (act g).surjective a
      have r' := (push_at g m).mp y
      have va : a ∈ E := by
        by_contra l'
        exact k a (active r') l' (active z)
      rw [o a va] at z
      exact single u _ _ _ _ (j (w (show (a,n,d) ∈ _ from ⟨r',va⟩))) z
    obtain ⟨s,w',l'⟩ := merge (push_good g m) u h
    exact ⟨s,l',g,i,o,w'⟩
  obtain ⟨s,j,g,t,k,l⟩ := hG.meets_below (CohenOrder.ground (base M r).2)
    (F := R) (df_move_set m f) v D
  exact ⟨g,t,k,hG.up _ _ j l⟩

lemma move_after (hG : InG M r G) (m : Good r p) (f : E.Finite) (g : Gr M r)
    (t : ∀ i ∈ E, ∀ n d, At p i n d → Seen M G (act g i) n d) :
    ∃ h : Gr M r, turn h = turn g ∧ (∀ i ∈ E, act h i = act g i) ∧ (push h p).1 ∈ G := by
  obtain ⟨k,b,c,d⟩ := move hG (push_good g m) (f.image (act g)) (by
    rintro _ ⟨i,u,rfl⟩ n d v
    exact t i u _ _ ((push_at g m).mp v))
  exact ⟨k*g,by rw [turn_mul,show turn k = 0 from b,zero_add],
    fun i u => c _ ⟨i,u,rfl⟩,by rwa [push_mul k g m]⟩

end Movement

/-! ## The generic function, sequences, bags and rings -/

namespace Rows
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

omit [GroundAC M] in
lemma add_entry (m : Good r p) (i : Ball r) (n : ℕ) (d : Bit)
    (u : ∀ b, ¬ At p i n b) :
    ∃ q : M, Below r q p ∧ entries r q = insert (i,n,d) (entries r p) := by
  obtain ⟨q,t,v⟩ := of_cells (M := M) ((fin_entries m).insert (i,n,d)) (by
    rintro j k a b (h|h) (l|l)
    · exact congrArg (fun z : Cell r => z.2.2) (h.trans l.symm)
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      exact (u b l).elim
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj l |>.imp_right Prod.mk.inj
      exact (u a h).elim
    · exact single m _ _ _ _ h l)
  exact ⟨q,below.mpr ⟨t,m,by rw [v]; exact Set.subset_insert _ _⟩,v⟩

omit [GroundAC M] in
lemma total (hG : InG M r G) (i : Ball r) (n : ℕ) : ∃ d, Seen M G i n d := by
  obtain ⟨a,m⟩ := hG.nonempty
  let R (p : M) := At p i n 0 ∨ At p i n 1
  have d : Dfb Set.univ fun v : Fin 1 → M => R (v 0) := by
    exact .or (.mem (.const (Set.mem_univ _)) (.proj _)) (.mem (.const (Set.mem_univ _)) (.proj _))
  have hg := CohenOrder.ground (base M r).2
  obtain ⟨p,hp,u|u⟩ := hG.meets_below hg (F := R) d m (by
    intro p l
    by_cases v : ∃ b, At p i n b
    · obtain ⟨b,t⟩ := v
      refine ⟨p,hg.le_refl l.1,?_⟩
      fin_cases b; exact .inl t; exact .inr t
    · obtain ⟨q,o,k⟩ := add_entry (r := r) (p := p) l.1 i n 0 (not_exists.mp v)
      exact ⟨q,o,.inl (by unfold At; rw [k]; exact .inl rfl)⟩)
  · exact ⟨0,p,hp,u⟩
  · exact ⟨1,p,hp,u⟩

omit [GroundAC M] in
lemma apart (hG : InG M r G) (v : i ≠ j) :
    ∃ p : M, p.1 ∈ G ∧ ∃ n, At p i n 0 ∧ At p j n 1 := by
  obtain ⟨a,m⟩ := hG.nonempty
  let R (p : M) := ∃ n : ℕ, At p i n 0 ∧ At p j n 1
  have d : Dfb Set.univ fun w : Fin 1 → M => R (w 0) := by
    refine Dfb.congr (p := fun w => ∃ k : M, k.1 ∈ (om : M).1 ∧
      (pr (pr (ix i : M) k) (num 0)).1 ∈ (w 0).1 ∧ (pr (pr (ix j : M) k) (num 1)).1 ∈ (w 0).1) ?_ ?_
    · dfb [DfbF.const (Set.mem_univ _)]
    · intro w
      exact ⟨by rintro ⟨n,t⟩; exact ⟨_,mem_om.mpr ⟨n,rfl⟩,t⟩,by
        rintro ⟨k,s,t⟩; obtain ⟨n,rfl⟩ := mem_om.mp s; exact ⟨n,t⟩⟩
  refine hG.meets_below (CohenOrder.ground (base M r).2) (F := R) d m ?_
  intro p l
  have w : Good r p := l.1
  obtain ⟨N,t⟩ := ((fin_entries w).image (fun z => z.2.1)).bddAbove
  have free (k : Ball r) (b : Bit) : ¬At p k (N+1) b :=
    fun h => (Nat.not_succ_le_self N) (t ⟨(k,N+1,b),h,rfl⟩)
  obtain ⟨q,u,f⟩ := add_entry w i (N+1) 0 (free _)
  obtain ⟨s,o,k⟩ := add_entry (p := q) u.1 j (N+1) 1 (by
    intro b; unfold At; rw [f]; rintro (e|e)
    · exact v (congrArg Prod.fst e.symm)
    · exact free _ _ e)
  exact ⟨s,(CohenOrder.ground (base M r).2).le_trans o u,N+1,
    by unfold At; rw [k,f]; exact .inr (.inl rfl),by unfold At; rw [k]; exact .inl rfl⟩

open Classical in
def digits (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (G : ZFSet.{u})
    (i : Ball r) (n : ℕ) : Bit := if Seen M G i n 1 then 1 else 0

omit [GroundAC M] in
lemma seen_iff (hG : InG M r G) : Seen M G i n d ↔ digits M G i n = d := by
  have t : Seen M G i n (digits M G i n) := by
    unfold digits
    split
    · assumption
    · rename_i h
      obtain ⟨b,v⟩ := total hG i n
      fin_cases b; exact v; exact (h v).elim
  exact ⟨visible hG t,fun e => e ▸ t⟩

omit [GroundAC M] in
lemma digits_inj (hG : InG M r G) :
    Function.Injective (digits (r := r) M G) := by
  intro i j e
  by_contra v
  obtain ⟨p,m,n,u,f⟩ := apart hG v
  have e₁ : digits M G i n = 0 := (seen_iff hG).mp ⟨p,m,u⟩
  have e₂ : digits M G j n = 1 := (seen_iff hG).mp ⟨p,m,f⟩
  rw [e,e₂] at e₁; contradiction

def Separated (p : M) (E : Set (Ball r)) :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∃ n, At p i n 0 ∧ At p j n 1

omit [GroundAC M] in
lemma refine_finite (hG : InG M r G) {s : Set α} (f : s.Finite) {R : α → M → Prop}
    (t : ∀ i ∈ s, ∃ p : M, p.1 ∈ G ∧ R i p)
    (u : ∀ i ∈ s, ∀ p q, Below r q p → R i p → R i q) (m : p.1 ∈ G) :
    ∃ q : M, q.1 ∈ G ∧ Below r q p ∧ ∀ i ∈ s, R i q := by
  have hg := CohenOrder.ground (base M r).2
  induction s,f using Set.Finite.induction_on with
  | empty => exact ⟨p,m,hg.le_refl (hG.subset m),by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,v,w⟩ := t a (.inl rfl)
    obtain ⟨c,z,o,l⟩ := ih (fun i e => t i (.inr e)) (fun i e => u i (.inr e))
    obtain ⟨q,y,d,e⟩ := hG.directed _ _ v z
    refine ⟨q,y,hg.le_trans e o,?_⟩
    rintro a' (rfl|k)
    · exact u _ (.inl rfl) _ _ d w
    · exact u _ (.inr k) _ _ e (l _ k)

omit [GroundAC M] in
lemma separate_balls (hG : InG M r G) (f : E.Finite) (m : p.1 ∈ G) :
    ∃ q : M, q.1 ∈ G ∧ Below r q p ∧ Separated q E := by
  let R (a : Ball r × Ball r) (p : M) := a.1 ≠ a.2 → ∃ n, At p a.1 n 0 ∧ At p a.2 n 1
  obtain ⟨q,v,w,t⟩ := refine_finite hG (f.prod f) (R := R) (by
    rintro ⟨i,j⟩ _
    by_cases h : i = j
    · exact ⟨p,m,fun l => (l h).elim⟩
    · obtain ⟨x,b,c⟩ := apart hG h; exact ⟨x,b,fun _ => c⟩)
    (by rintro i _ x y l k d; obtain ⟨n,a,b⟩ := k d; exact ⟨n,(below.mp l).2.2 a,(below.mp l).2.2 b⟩) m
  exact ⟨q,v,w,fun i a j b => t (i,j) ⟨a,b⟩⟩

omit [GroundAC M] in
lemma separated (hG : InG M r G) (m : p.1 ∈ G) (s : Separated p E)
    (v : (push g p).1 ∈ G) (u : i ∈ E) (w : act g i ∈ E) : act g i = i := by
  by_contra t
  obtain ⟨n,f,k⟩ := s i u _ w (Ne.symm t)
  exact zero_ne_one (visible hG (d := 0) (e := 1) (j := act g i) (n := n)
    ⟨_,v,(push_at g (p := p) (hG.subset m)).mpr f⟩ ⟨_,m,k⟩)

end Rows

namespace Balls
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

def bits (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] : Set M :=
  Set.range fun b : Bit => (num b.val : M)

lemma small_bits (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] :
    SmallIn (bits M) := of_finite (Set.finite_range _)

def rowQ (r : ℕ) [NeZero r] (t b p : M) := Good r p ∧ ∃ n d : M, n.1 ∈ (om : M).1 ∧
  d ∈ bits M ∧ (pr (pr t n) d).1 ∈ p.1 ∧ b = opn (P M r) (chk (P M r) n) (chk (P M r) d)

def point (r : ℕ) [NeZero r] (n : ℕ) (d : Bit) : M :=
  opn (P M r) (chk (P M r) (num n)) (chk (P M r) (num d.val))

omit [GroundAC M] in
lemma drowQ (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    Dfb Set.univ fun v : Fin 3 → M => rowQ r (v 0) (v 1) (v 2) := by
  unfold rowQ Cells.Good
  dfb [dfb_mem (small_bits M) ?_,dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_,DfbF.const (Set.mem_univ _)]

omit [GroundAC M] in
lemma row_iff : rowQ r (ix i) b p ↔ Good r p ∧ ∃ n d, At p i n d ∧ b = point r n d := by
  constructor
  · rintro ⟨v,x,_,m,⟨d,rfl⟩,s,t⟩
    obtain ⟨n,rfl⟩ := mem_om.mp m
    exact ⟨v,n,d,s,t⟩
  · rintro ⟨v,n,d,s,rfl⟩
    exact ⟨v,num n,num d.val,mem_om.mpr ⟨n,rfl⟩,⟨d,rfl⟩,s,rfl⟩

lemma hs_point (n : ℕ) (d : Bit) : HS (sys M r) (point r n d) :=
  (checked (sys M r) (num n)).ordered (checked _ (num d.val))

lemma ren_point (g : Gr M r) (n : ℕ) (d : Bit) :
    ren (sys M r) g (point r n d) = point r n d := by
  exact (ren_opn g (check_name (sys M r) (num n)) (check_name _ (num d.val))).trans
    (by rw [ren_chk,ren_chk]; rfl)

lemma row_move (g : Gr M r) (k : rowQ r (ix i) b p) :
    rowQ r (ix (act g i)) (ren (sys M r) g b) (push g p) := by
  obtain ⟨v,n,d,s,rfl⟩ := row_iff.mp k
  exact row_iff.mpr ⟨push_good g v,n,d,(push_at g v).mpr s,ren_point g n d⟩

lemma row_exists (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M] (i : Ball r) :
    ∃ a : M, HS (sys M r) a ∧ Built (rowQ r (ix i)) a := by
  let R (n d a : M) := a = opn (P M r) (chk (P M r) n) (chk (P M r) d)
  have S := image₂ (R := R) (numbers M) (small_bits M)
    (by unfold R; dfb [dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_]) (by
      intro _ _ _ _ _ _ e f; exact e.trans f.symm)
  obtain ⟨a,u,_,k,_⟩ := buildHS (B := sys M r) (Q := rowQ r (ix i))
    (Dfb.comp₃ (p := rowQ r) (drowQ M r) (.const (Set.mem_univ _)) (.proj _) (.proj _)) (obj S)
    (by
      intro b p m
      obtain ⟨h,n,d,_,rfl⟩ := row_iff.mp m
      exact ⟨rank_lt_of_mem ((mem_obj (h := S) (x := point r n d)).mpr ⟨_,⟨n,rfl⟩,_,⟨d,rfl⟩,rfl⟩),hs_point n d,h⟩)
    (Set.finite_singleton i) (by
      intro g v b p h
      have t := row_move g h
      rwa [show act g i = i from v _ rfl] at t)
  exact ⟨a,u,k⟩

def rowName (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M] (i : Ball r) : M :=
  (row_exists M i).choose

lemma row_hs (i : Ball r) : HS (sys M r) (rowName M i) := (row_exists M i).choose_spec.1
lemma row_spec (i : Ball r) : Built (rowQ r (ix i)) (rowName M i) := (row_exists M i).choose_spec.2

lemma row_ren (g : Gr M r) (i : Ball r) :
    ren (sys M r) g (rowName M i) = rowName M (act g i) :=
  ren_built (row_hs _).name (row_spec _) (row_spec _) (fun _ _ m => row_move g m)
    (fun _ _ m => by have t := row_move g⁻¹ m; rwa [act_cancel] at t) (row_hs _).name

omit [GroundAC M] in
lemma row_defined (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (k : DfbF Set.univ y) : Dfb Set.univ fun w => Built (rowQ r (x w)) (y w) :=
  dfBuilt _ (drowQ M r) h k

/-- Each ball is the actual graph of its binary sequence. -/
def X (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (G : ZFSet.{u}) (i : Ball r) := val G (rowName M i).1

lemma X_mem (hG : InG M r G) {z : ZFSet.{u}} :
    z ∈ X M G i ↔ ∃ n, pair (num n : M).1 (num (digits M G i n).val : M).1 = z := by
  have v (n : ℕ) (d : Bit) : val G (point r n d : M).1 = pair (num n : M).1 (num d.val : M).1 := by
    unfold point; rw [val_opn hG]
    exact congrArg₂ pair (val_check (generic_meet hG) _) (val_check (generic_meet hG) _)
  rw [X,(row_spec i).mem]
  constructor
  · rintro ⟨b,p,m,u,rfl⟩
    obtain ⟨_,n,d,w,rfl⟩ := row_iff.mp u
    exact ⟨n,by rw [(seen_iff (i := i) (n := n) (d := d) hG).mp ⟨p,m,w⟩,v]⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨p,m,w⟩ := (seen_iff (i := i) (n := n) hG).mpr rfl
    exact ⟨_,p,m,row_iff.mpr ⟨hG.subset m,n,_,w,rfl⟩,v _ _⟩

lemma read (hG : InG M r G) :
    pair (num n : M).1 (num d.val : M).1 ∈ X M G i ↔ digits M G i n = d := by
  rw [X_mem hG]
  constructor
  · rintro ⟨k,w⟩
    obtain ⟨s,t⟩ := pair_inj.mp w
    obtain rfl : k = n := num_inj (M := M) (Subtype.ext s)
    exact Fin.ext (num_inj (M := M) (Subtype.ext t))
  · rintro rfl; exact ⟨n,rfl⟩

lemma X_inj (hG : InG M r G) : Function.Injective (X (r := r) M G) := by
  intro i j e
  apply digits_inj hG; funext n
  exact (read hG).mp (by rw [e]; exact (read hG).mpr rfl)

end Balls

namespace Bags
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

variable {k l : ZMod r}

def bagRows (r : ℕ) [NeZero r] (t : M) : Set M :=
  {a | ∃ n k j : M, t = pr n k ∧ j.1 ∈ (om : M).1 ∧ Built (rowQ r (pr n (pr k j))) a}

omit [GroundAC M] in
lemma dBagRows (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    Dfb Set.univ fun w : Fin 2 → M => w 1 ∈ bagRows r (w 0) := by
  simp only [bagRows,Set.mem_ofPred_eq]
  dfb [row_defined r ?_ ?_,DfbF.const (Set.mem_univ _)]

lemma bag_rows : a ∈ bagRows r (pr (num n) (color k)) ↔ ∃ j, rowName M (n,k,j) = a := by
  constructor
  · rintro ⟨_,_,j,e,m,t⟩
    obtain ⟨rfl,rfl⟩ := pr_inj.mp e
    obtain ⟨b,rfl⟩ := mem_om.mp m
    exact ⟨b,(row_spec (n,k,b)).unique t⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,_,num j,rfl,mem_om.mpr ⟨j,rfl⟩,row_spec (n,k,j)⟩

lemma bag_small (n : ℕ) (k : ZMod r) :
    SmallIn (bagRows r (pr (num n : M) (color k))) := by
  let R (j a : M) := Built (rowQ r (pr (num n) (pr (color k) j))) a
  have t := Collection.image (R := R) (numbers M)
    (by unfold R; dfb [row_defined r ?_ ?_,DfbF.const (Set.mem_univ _)])
    (fun _ _ _ _ e f => Built.unique e f)
  refine Eq.mp (congrArg SmallIn ?_) t
  ext a
  constructor
  · rintro ⟨_,⟨j,rfl⟩,e⟩; exact bag_rows.mpr ⟨j,(row_spec (n,k,j)).unique e⟩
  · intro l
    obtain ⟨j,rfl⟩ := bag_rows.mp l
    exact ⟨_,⟨j,rfl⟩,row_spec (n,k,j)⟩

lemma bag_move (g : Gr M r) (m : a ∈ bagRows r (pr (num n) (color k))) :
    ren (sys M r) g a ∈ bagRows r (pr (num n) (color (k + turn g n))) := by
  obtain ⟨j,rfl⟩ := bag_rows.mp m
  rw [row_ren,bag_rows]
  exact ⟨_,congrArg (rowName M) (Prod.ext (ring g (n,k,j)).symm
    (Prod.ext (bag g (n,k,j)).symm rfl))⟩

omit [GroundAC M] in
lemma still (g : Gr M r) (v : act g i = i) : turn g i.1 = 0 := by
  have e := bag g i
  rw [v] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma bag_exists (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (n : ℕ) (k : ZMod r) :
    ∃ b : M, HS (sys M r) b ∧ Built (Full (sys M r) (bagRows r (pr (num n) (color k)))) b := by
  refine full_exists (bag_small _ _) ?_ (Set.finite_singleton (n,k,0)) ?_
  · intro b m; obtain ⟨_,rfl⟩ := bag_rows.mp m; exact row_hs _
  · intro g f b m
    have e : turn g n = 0 := still g (i := (n,k,0)) (f _ rfl)
    simpa only [e,add_zero] using bag_move g m

def bagName (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (n : ℕ) (k : ZMod r) : M := (bag_exists M n k).choose

lemma bag_hs (n : ℕ) (k : ZMod r) : HS (sys M r) (bagName M n k) :=
  (bag_exists M n k).choose_spec.1
lemma bag_spec (n : ℕ) (k : ZMod r) :
    Built (Full (sys M r) (bagRows r (pr (num n) (color k)))) (bagName M n k) :=
  (bag_exists M n k).choose_spec.2

lemma bag_ren (g : Gr M r) (n : ℕ) (k : ZMod r) :
    ren (sys M r) g (bagName M n k) = bagName M n (k + turn g n) := by
  refine ren_full (bag_hs _ _) (bag_spec _ _) (bag_hs _ _) (bag_spec _ _) (fun _ => bag_move g) ?_
  intro x t
  simpa only [turn_inv,Pi.neg_apply,add_neg_cancel_right] using bag_move g⁻¹ t

lemma dfBag (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (j : DfbF Set.univ y) :
    Dfb Set.univ fun v => Built (Full (sys M r) (bagRows r (x v))) (y v) :=
  dfFull (sys M r) _ (dBagRows M r) h j

def Bag (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (G : ZFSet.{u}) (n : ℕ) (k : ZMod r) := val G (bagName M n k).1

lemma bag_mem (hG : InG M r G) {z : ZFSet.{u}} :
    z ∈ Bag M G n k ↔ ∃ j, X M G (n,k,j) = z := by
  rw [Bag,(bag_spec n k).full hG]
  exact ⟨by rintro ⟨a,m,rfl⟩; obtain ⟨j,rfl⟩ := bag_rows.mp m; exact ⟨j,rfl⟩,
    by rintro ⟨j,rfl⟩; exact ⟨_,bag_rows.mpr ⟨j,rfl⟩,rfl⟩⟩

lemma bag_eq (hG : InG M r G) {m : ℕ} (e : Bag M G n k = Bag M G m l) : n = m ∧ k = l := by
  have t : X M G (n,k,0) ∈ Bag M G m l := by rw [← e]; exact (bag_mem hG).mpr ⟨0,rfl⟩
  obtain ⟨j,v⟩ := (bag_mem hG).mp t
  obtain ⟨b,c⟩ := Prod.mk.inj (X_inj hG v.symm)
  exact ⟨b,(Prod.mk.inj c).1⟩

end Bags

namespace Rings
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

def bags (r : ℕ) [NeZero r] (t : M) : Set M :=
  {b | ∃ k ∈ Set.range (color (M := M) (r := r)),
    Built (Full (sys M r) (bagRows r (pr t k))) b}

lemma dBags (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : Dfb Set.univ fun v : Fin 2 → M => v 1 ∈ bags r (v 0) := by
  simp only [bags,Set.mem_ofPred_eq]
  dfb [dfb_mem (colors M r) ?_,dfBag r ?_ ?_]

lemma in_bags : a ∈ bags r (num n) ↔ ∃ k : ZMod r, bagName M n k = a := by
  constructor
  · rintro ⟨_,⟨k,rfl⟩,e⟩; exact ⟨k,(bag_spec _ _).unique e⟩
  · rintro ⟨k,rfl⟩; exact ⟨_,⟨k,rfl⟩,bag_spec n k⟩

lemma bags_finite (n : ℕ) : (bags r (num n : M)).Finite := by
  apply (Set.finite_range (fun k : ZMod r => bagName M n k)).subset
  exact fun _ => in_bags.mp

lemma ring_exists (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] (n : ℕ) :
    ∃ b : M, HS (sys M r) b ∧ Built (Full (sys M r) (bags r (num n))) b := by
  refine full_exists (of_finite (bags_finite _)) ?_ Set.finite_empty ?_
  · intro b m; obtain ⟨k,rfl⟩ := in_bags.mp m; exact bag_hs n k
  · intro g _ b m
    obtain ⟨k,rfl⟩ := in_bags.mp m
    exact in_bags.mpr ⟨_,(bag_ren g n k).symm⟩

def ringName (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] (n : ℕ) : M := (ring_exists M r n).choose

lemma ring_hs (n : ℕ) : HS (sys M r) (ringName M r n) :=
  (ring_exists M r n).choose_spec.1
lemma ring_spec (r : ℕ) [NeZero r] (n : ℕ) :
    Built (Full (sys M r) (bags r (num n))) (ringName M r n) :=
  (ring_exists M r n).choose_spec.2

lemma ring_ren (g : Gr M r) (n : ℕ) : ren (sys M r) g (ringName M r n) = ringName M r n := by
  have t (g : Gr M r) (a : M) (m : a ∈ bags r (num n)) :
      ren (sys M r) g a ∈ bags r (num n) := by
    obtain ⟨k,rfl⟩ := in_bags.mp m
    exact in_bags.mpr ⟨_,(bag_ren g n k).symm⟩
  exact ren_full (ring_hs _) (ring_spec _ _) (ring_hs _) (ring_spec _ _) (t g) (t g⁻¹)

lemma dfRing (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (j : DfbF Set.univ y) :
    Dfb Set.univ fun v => Built (Full (sys M r) (bags r (x v))) (y v) :=
  dfFull (sys M r) _ (dBags M r) h j

def T (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] (G : ZFSet.{u}) (n : ℕ) := val G (ringName M r n).1

lemma T_mem (hG : InG M r G) {z : ZFSet.{u}} :
    z ∈ T M r G n ↔ ∃ k : ZMod r, Bag M G n k = z := by
  rw [T,(ring_spec r n).full hG]
  exact ⟨by rintro ⟨a,m,rfl⟩; obtain ⟨k,rfl⟩ := in_bags.mp m; exact ⟨k,rfl⟩,
    by rintro ⟨k,rfl⟩; exact ⟨_,in_bags.mpr ⟨k,rfl⟩,rfl⟩⟩

lemma T_card (hG : InG M r G) (n : ℕ) :
    (T M r G n : Set ZFSet.{u}).Finite ∧ (T M r G n : Set ZFSet.{u}).ncard = r := by
  have e : (T M r G n : Set ZFSet.{u}) = Set.range (fun k : ZMod r => Bag M G n k) :=
    Set.ext fun _ => T_mem hG
  rw [e]
  have u : Function.Injective (fun k : ZMod r => Bag M G n k) :=
    fun _ _ h => (bag_eq hG h).2
  exact ⟨Set.finite_range _,by rw [Set.ncard_range_of_injective u,Nat.card_eq_fintype_card,ZMod.card]⟩

lemma sequence (hG : InG M r G) :
    ∃ t ∈ N (sys M r) G, ∀ z, z ∈ t ↔ ∃ n : ℕ, pair (num n : M).1 (T M r G n) = z := by
  let Q (n b : M) := ∃ y : M, Built (Full (sys M r) (bags r n)) y ∧
    b = opn (P M r) (chk (P M r) n) y
  let S := {b | ∃ n ∈ Set.range (num (M := M)), Q n b}
  have s : SmallIn S := by
    refine Collection.image (R := Q) (numbers M) ?_ ?_
    · unfold Q; dfb [dfRing r ?_ ?_,dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_]
    · rintro a _ b c ⟨x,v,rfl⟩ ⟨y,w,rfl⟩; rw [v.unique w]
  let V (n : ℕ) := opn (P M r) (chk (P M r) (num n)) (ringName M r n)
  have E {b : M} : b ∈ S ↔ ∃ n, V n = b := by
    constructor
    · rintro ⟨_,⟨n,rfl⟩,y,v,rfl⟩
      exact ⟨n,by rw [← (ring_spec r n).unique v]⟩
    · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,_,ring_spec r n,rfl⟩
  have H (n : ℕ) : HS (sys M r) (V n) := (checked _ _).ordered (ring_hs _)
  obtain ⟨a,u,o⟩ := full_exists (B := sys M r) s (by intro b h; obtain ⟨n,rfl⟩ := E.mp h; exact H n)
    Set.finite_empty (by
      intro g _ b h
      obtain ⟨n,rfl⟩ := E.mp h
      refine E.mpr ⟨n,?_⟩
      have j := ren_opn g (check_name (sys M r) (num n)) (ring_hs n).name
      rw [ren_chk,ring_ren] at j
      exact j.symm)
  have val_n (n : ℕ) : val G (V n).1 = pair (num n : M).1 (T M r G n) := by
    unfold V
    rw [val_opn hG]
    exact congrArg (fun x => pair x (T M r G n)) (val_check (generic_meet hG) _)
  refine ⟨_,u.atG G,fun z => (o.full hG).trans ?_⟩
  exact ⟨by rintro ⟨b,h,rfl⟩; obtain ⟨n,rfl⟩ := E.mp h; exact ⟨n,(val_n n).symm⟩,
    by rintro ⟨n,rfl⟩; exact ⟨_,E.mpr ⟨n,rfl⟩,val_n n⟩⟩

end Rings

/-! ## Step 1. The ring with no supported choice -/

namespace Negative
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Shared.Choice

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

/-- The sequence as a graph, with exact finite sizes and no selector.
Stating this with raw sets also makes the conclusion independent of
the particular definition of indexed family used below. -/
def SequenceObstruction (D : ZFSet.{u}) (r : ℕ) (T : ℕ → ZFSet.{u}) :=
  (∃ t ∈ D, ∀ z, z ∈ t ↔ ∃ n : ℕ, pair (n : Ordinal.{u}).toZFSet (T n) = z) ∧
  (∀ n, (T n : Set ZFSet.{u}).Finite ∧ (T n : Set ZFSet.{u}).ncard = r) ∧
  ¬ ∃ t ∈ D, ∀ n : ℕ, ∃! b, pair (n : Ordinal.{u}).toZFSet b ∈ t ∧ b ∈ T n

lemma turn_bag (hG : InG M r G) (hr : 1 < r) {t : ZFSet.{u}} (w : t ∈ N (sys M r) G)
    (sel : ∀ n : ℕ, ∃! b, pair (num n : M).1 b ∈ t ∧ b ∈ T M r G n) : False := by
  let : Fact (1 < r) := ⟨hr⟩
  obtain ⟨a,u,rfl⟩ := inN.mp w
  obtain ⟨E,f,b⟩ := u.sym
  obtain ⟨n,l⟩ := (f.image Prod.fst).exists_notMem
  obtain ⟨y,⟨v,j⟩,k⟩ := sel n
  obtain ⟨c,rfl⟩ := (T_mem hG).mp j
  let name (c : ZMod r) := opn (P M r) (chk (P M r) (num n)) (bagName M n c)
  have hn (c : ZMod r) : HS (sys M r) (name c) := (checked _ _).ordered (bag_hs _ _)
  have ev (c : ZMod r) : val G (name c).1 = pair (num n : M).1 (Bag M G n c) := by
    unfold name; rw [val_opn hG]
    exact congrArg (fun x => pair x (Bag M G n c)) (val_check (generic_meet hG) _)
  obtain ⟨p,hp,q⟩ := local_mem (hn c).name u.name G hG (by dsimp only; rwa [ev])
  obtain ⟨g,i,d⟩ := spin (M := M) n (1 : ZMod r)
  have st (j : Ball r) (m : j ∈ E) : act g j = j := by
    have e : j.1 ≠ n := fun z => l ⟨j,m,z⟩
    rw [i]; simp [rotation,e]
  obtain ⟨h,s,o,m⟩ := move_after hG (p := p) (hG.subset hp) f g (by
    intro i y a d t
    rw [st i y]; exact ⟨p,hp,t⟩)
  have moved : ren (sys M r) h (name c) = name (c+1) := by
    have z := ren_opn h (check_name (sys M r) (num n)) (bag_hs n c).name
    simp only [ren_chk,bag_ren,s,d,↓reduceIte] at z
    exact z
  have fixed : ren (sys M r) h a = a := b h (fun i y => (o i y).trans (st i y))
  have v' : val (pull (sys M r) h G) (name c).1 ∈ val (pull (sys M r) h G) a.1 :=
    q.move h (hG.subset hp) G hG m
  rw [val_pull h (hn c).name,val_pull h u.name,moved,fixed,ev] at v'
  have r' := k _ ⟨v',(T_mem hG).mpr ⟨c+1,rfl⟩⟩
  exact one_ne_zero (add_left_cancel ((bag_eq hG r').2.trans (add_zero c).symm))

theorem obstruction (hG : InG M r G) (hr : 1 < r) :
    SequenceObstruction (N (sys M r) G) r (T M r G) := by
  refine ⟨?_,T_card hG,?_⟩
  · simpa only [num_val] using sequence hG
  · rintro ⟨t,m,v⟩
    exact turn_bag hG hr m (by simpa only [num_val] using v)

omit [GroundAC M] [NeZero r] in
lemma no_choice {U : ℕ → ZFSet.{u}} (w : SequenceObstruction M r U) : ¬ ChoiceIn M r := by
  intro h
  obtain ⟨⟨t,m,v⟩,s,d⟩ := w
  let a : M := ⟨t,m⟩
  let R (x y : M) := (pr x y).1 ∈ a.1
  have E {n : ℕ} {y : ZFSet.{u}} : pair (num n : M).1 y ∈ t ↔ U n = y := by
    rw [v]
    constructor
    · rintro ⟨k,w⟩
      rw [← num_val (M := M)] at w
      obtain ⟨e,b⟩ := pair_inj.mp w
      obtain rfl : k = n := num_inj (M := M) (Subtype.ext e)
      exact b
    · rintro rfl; exact ⟨n,by rw [num_val]⟩
  have u (n : ℕ) : U n ∈ M := (comp_mem (z := a) (E (n := n) |>.mpr rfl)).2
  obtain ⟨f,k,b⟩ := choose_defined (I := om) (R := R)
    (by unfold R; dfb [DfbF.const (Set.mem_univ _)]) (by
      intro x i; obtain ⟨n,rfl⟩ := mem_om.mp i
      exact ⟨⟨_,u n⟩,E.mpr rfl,fun _ l => Subtype.ext (E.mp l).symm⟩)
  have f_n (n : ℕ) : U n = (f (num n)).1 := E.mp (b _ (mem_om.mpr ⟨n,rfl⟩))
  obtain ⟨g,i,l⟩ := h om f k (by
    intro x j; obtain ⟨n,rfl⟩ := mem_om.mp j
    rw [sizeIn_iff,← f_n n]; exact s n)
  apply d
  refine ⟨_,(obj i).2,fun n => ?_⟩
  rw [← num_val (M := M)]
  have p : (num n : M).1 ∈ (om : M).1 := mem_om.mpr ⟨n,rfl⟩
  refine ⟨(g (num n)).1,⟨i.application.mpr ⟨p,rfl⟩,by rw [f_n]; exact l _ p⟩,?_⟩
  rintro y ⟨j,_⟩
  have l' : y ∈ M := (comp_mem (z := obj i) j).2
  exact congrArg Subtype.val ((i.application (x := num n) (y := ⟨y,l'⟩)).mp j).2.symm

theorem multiples (hG : InG M r G) (hr : 1 < r) {m : ℕ} (u : r ∣ m) :
    letI : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
    letI := ZF.models_zf (B := sys M r) hG
    ¬ ChoiceIn (N (sys M r) G) m := by
  obtain ⟨l,rfl⟩ := u
  let : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
  let zf := ZF.models_zf (B := sys M r) hG
  exact fun h => no_choice (obstruction hG hr) (project h)

end Negative

/-! ## Step 2. Invariant partial functions and their ordinal labels -/

namespace Coherence
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

/-! Encode invariant functions by local presentations (a,p,E).
At the translate indexed by g the output is (g a)_G whenever g p is
in the filter. Coherence says these outputs agree when only positions
off E within the bags were changed. -/

def Coherent (a p : M) (E : Set (Ball r)) :=
  ∀ g : Gr M r, Pure g → Fix (sys M r) g E →
    ∀ K, InG M r K → p.1 ∈ K → (push g p).1 ∈ K →
      val K a.1 = val K (ren (sys M r) g a).1

lemma coherent_of_support (s : Supports (sys M r) a E) (p : M) : Coherent a p E := by
  intro g _ k _ _ _ _
  rw [s g k]

lemma Coherent.shrink (u : Coherent a p E) (m : Below r q p) : Coherent a q E :=
  fun g v k _ hG j o => u g v k _ hG (hG.up _ _ j m) (hG.up _ _ o (push_le g m))

lemma Coherent.translate (u : Coherent a p E) (v : HS (sys M r) a) (m : Good r p) (h : Gr M r) :
    Coherent (ren (sys M r) h a) (push h p) (act h '' E) := by
  intro g s f K hK t w
  let k := h⁻¹*g*h
  have pure : Pure k := by
    unfold Turns.Pure k
    rw [turn_mul,turn_mul,turn_inv,show turn g = 0 from s,add_zero,neg_add_cancel]
  have fixed : Fix (sys M r) k E := by
    intro i y
    change act h⁻¹ (act g (act h i)) = i
    rw [show act g (act h i) = act h i from f _ ⟨i,y,rfl⟩,act_cancel]
  have hk : h*k = g*h := by unfold k; group
  have z : (push k p).1 ∈ pull (sys M r) h K := by
    apply mem_pull.mpr
    refine ⟨push_good k m,?_⟩
    change (push h (push k p)).1 ∈ K
    rw [← push_mul _ _ m,hk,push_mul _ _ m]; exact w
  have y := u k pure fixed _ (pulled (B := sys M r) hK h) (mem_pull.mpr ⟨m,t⟩) z
  rwa [val_pull h v.name,val_pull h (v.rename k).name,← ren_mul _ _ v.name,hk,ren_mul _ _ v.name] at y

lemma Coherent.agree (u : Coherent a p E) (v : HS (sys M r) a) (m : Good r p)
    (hG : InG M r G) (s : (push g p).1 ∈ G) (t : (push h p).1 ∈ G)
    (f : ∀ i ∈ E, act g i = act h i) (j : turn g = turn h) :
    val G (ren (sys M r) g a).1 = val G (ren (sys M r) h a).1 := by
  have k := u.translate v m g
  have b : Pure (h*g⁻¹) := by unfold Turns.Pure; rw [turn_mul,turn_inv,j,add_neg_cancel]
  have c : Fix (sys M r) (h*g⁻¹) (act g '' E) := by
    rintro _ ⟨i,w,rfl⟩
    change act h (act g⁻¹ (act g i)) = act g i
    rw [act_cancel,f i w]
  have d := k (h*g⁻¹) b c G hG s (by
    rw [← push_mul _ _ m,inv_mul_cancel_right]; exact t)
  rwa [← ren_mul _ _ v.name,inv_mul_cancel_right] at d

/-- This predicate has no external generic filter parameter. -/
def CoherenceD (r : ℕ) [NeZero r] (a p e : M) :=
  ∀ t b y : M, t ∈ Set.range (tag (M := M) (r := r)) → PureD r t →
    FixD (sys M r) t e → Graphs.Rel (sys M r) t a b → Carries r t p y →
    ∀ q : M, Below r q p → Below r q y → EqF (P M r) (L M r) a b q

lemma dCoh (r : ℕ) [NeZero r] {x y z : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) :
    Dfb Set.univ fun w => CoherenceD r (x w) (y w) (z w) := by
  refine Dfb.comp₃ (p := CoherenceD r) ?_ i j k
  unfold CoherenceD Below
  dfb [dfb_mem (small_group M r) ?_,dfPure r ?_,dfFix (sys M r) ?_ ?_,dfRel (sys M r) ?_ ?_ ?_,dfCarries r ?_ ?_ ?_,dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_,dfb_EqF (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_]

lemma coh_iff (v : HS (sys M r) a) (m : Good r p) :
    CoherenceD r a p b ↔ Coherent a p (pts (sys M r) b) := by
  constructor
  · intro j g y z K hK t w
    obtain ⟨q,hq,i,l⟩ := hK.directed _ _ t w
    have d := j _ _ _ ⟨g,rfl⟩ (pureD.mpr y) (fixing.mpr z) (spec g v.name)
      ((carried g).mpr ⟨m,rfl⟩) q i l
    exact (sat_eq v.name (v.rename g).name).mpr d K hK hq
  · rintro j _ x y ⟨g,rfl⟩ d f e c q i l
    obtain rfl := (lookup (g := g) v.name).mp e
    obtain ⟨_,rfl⟩ := (carried g).mp c
    exact (sat_eq v.name (v.rename g).name).mp fun K hK w =>
      j g (pureD.mp d) (fixing.mp f) _ hK (hK.up _ _ w i) (hK.up _ _ w l)

end Coherence

namespace Intersection
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

lemma patch (hG : InG M r G) (m : p.1 ∈ G) (v : (push g p).1 ∈ G) (y : Pure g)
    (u : E.Finite) (w : F.Finite) (s : Separated p (E ∪ F))
    (l : Fix (sys M r) g (E ∩ F)) :
    ∃ h : Gr M r, Pure h ∧ (push h p).1 ∈ G ∧ (∀ i ∈ E, act h i = act g i) ∧ Fix (sys M r) h F := by
  classical
  let τ (i : Ball r) := if i ∈ F then i else act g i
  have st (i : Ball r) (j : i ∈ F) : τ i = i := by simp [τ,j]
  have ok (i : Ball r) (j : i ∈ E) : τ i = act g i := by
    by_cases c : i ∈ F
    · exact (st _ c).trans (l i ⟨j,c⟩).symm
    · simp [τ,c]
  have mixed (i j : Ball r) (a : i ∈ E) (b : j ∈ F) (e : τ i = τ j) : i = j := by
    rw [ok i a,st j b] at e
    exact (separated hG m s v (.inl a) (by rw [e]; exact .inr b)).symm.trans e
  have inj : Set.InjOn τ (E ∪ F) := by
    rintro i (a|a) j (b|b) e
    · rw [ok _ a,ok _ b] at e; exact (act g).injective e
    · exact mixed i j a b e
    · exact (mixed j i b a e.symm).symm
    · rwa [st _ a,st _ b] at e
  obtain ⟨k,d,e⟩ := Extend.extend (M := M) (E ∪ F) (u.union w) τ inj (by
    rintro i (a|a)
    · rw [ok _ a]; exact ⟨ring g _,pure_iff.mp y _⟩
    · rw [st _ a]; exact ⟨rfl,rfl⟩)
  obtain ⟨h,t,c,j⟩ := move_after hG (p := p) (hG.subset m) (u.union w) k (by
    rintro i (a|a) n d z
    · rw [e _ (.inl a),ok _ a]
      exact ⟨_,v,(push_at g (p := p) (hG.subset m)).mpr z⟩
    · rw [e _ (.inr a),st _ a]
      exact ⟨_,m,z⟩)
  exact ⟨h,t.trans d,j,fun i a => by rw [c _ (.inl a),e _ (.inl a),ok _ a],
    fun i a => (c _ (.inr a)).trans ((e _ (.inr a)).trans (st _ a))⟩

lemma common (hG : InG M r G) (v : p.1 ∈ G) (w : q.1 ∈ G)
    (u : HS (sys M r) a) (z : HS (sys M r) b) (e : val G a.1 = val G b.1)
    (f : E.Finite) (k : F.Finite) (i : Coherent a p E) (j : Coherent b q F) :
    ∃ s : M, s.1 ∈ G ∧ Separated s (E ∩ F) ∧ Coherent a s (E ∩ F) := by
  obtain ⟨o,m,d⟩ := local_eq u.name z.name G hG e
  obtain ⟨l,h,t₁,t₂⟩ := hG.directed _ _ v w
  obtain ⟨x,g,t₃,t₄⟩ := hG.directed _ _ h m
  have hg := (sys M r).ground
  obtain ⟨s,rs,t,c⟩ := separate_balls hG (f.union k) (p := x) g
  have t' := hg.le_trans t t₃
  have A := i.shrink (hg.le_trans t' t₁)
  have B := j.shrink (hg.le_trans t' t₂)
  have C := d.mono (hg.le_trans t t₄)
  refine ⟨s,rs,fun a m b n => c a (.inl m.1) b (.inr n.2),?_⟩
  intro γ y fix K hK a' b'
  obtain ⟨ρ,p',q',o',u'⟩ := patch hK a' b' y f k c fix
  have n : Good r s := hK.subset a'
  have eq : val (pull (sys M r) ρ K) a.1 = val (pull (sys M r) ρ K) b.1 :=
    C.move ρ n K hK q'
  rw [val_pull ρ u.name,val_pull ρ z.name] at eq
  exact (C K hK a').trans ((B ρ p' u' K hK a' q').trans (eq.symm.trans
    (A.agree u n hK q' b' o' (Eq.trans p' (Eq.symm y)))))

omit [GroundAC M] in
lemma separated_move (m : Good r p) (s : Separated p E) (g : Gr M r) :
    Separated (push g p) (act g '' E) := by
  rintro _ ⟨i,u,rfl⟩ _ ⟨j,v,rfl⟩ h
  obtain ⟨n,k,t⟩ := s i u j v (fun e => h (congrArg (act g) e))
  exact ⟨n,(push_at g m).mpr k,(push_at g m).mpr t⟩

omit [GroundAC M] in
/-- Prescribing different prefixes eliminates any ambiguity in
matching positions when the two sets of balls agree. -/
lemma matching (hG : InG M r G) (m : Good r p) (s : Separated p E)
    (v : (push g p).1 ∈ G) (w : (push h p).1 ∈ G) (e : act g '' E = act h '' E) :
    ∀ i ∈ E, act g i = act h i := by
  intro i t
  obtain ⟨j,l,o⟩ := (show act g i ∈ act h '' E by rw [← e]; exact ⟨i,t,rfl⟩)
  by_cases k : i = j
  · subst j; exact o.symm
  obtain ⟨n,a,b⟩ := s i t j l k
  have f : Seen M G (act h j) n 1 := ⟨_,w,(push_at h m).mpr b⟩
  rw [o] at f
  exact (zero_ne_one (visible hG ⟨_,v,(push_at g m).mpr a⟩ f)).elim

end Intersection

namespace Places
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

structure Recipe (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] where
  a : M
  p : M
  E : Set (Ball r)
  hs : HS (sys M r) a
  cond : Good r p
  fin : E.Finite
  sep : Separated p E
  coh : Coherent a p E

namespace Recipe

variable (A : Recipe M r)

def live (G : ZFSet.{u}) (F : Set (Ball r)) (g : Gr M r) :=
  (push g A.p).1 ∈ G ∧ act g '' A.E = F

def out (G : ZFSet.{u}) (g : Gr M r) := val G (ren (sys M r) g A.a).1

lemma agree (hG : InG M r G) (v : A.live G F g) (w : A.live G F h) :
    ∀ i ∈ A.E, act g i = act h i :=
  matching hG A.cond A.sep v.1 w.1 (v.2.trans w.2.symm)

lemma same (hG : InG M r G) (v : A.live G F g) (w : A.live G F h) (e : turn g = turn h) :
    A.out G g = A.out G h :=
  A.coh.agree A.hs A.cond hG v.1 w.1 (A.agree hG v w) e

lemma image_fix (hG : InG M r G) (v : A.live G F g) (w : A.live G F h) :
    Fix (sys M r) (h*g⁻¹) F := by
  intro i m
  rw [← v.2] at m
  obtain ⟨j,l,rfl⟩ := m
  change act h (act g⁻¹ (act g j)) = _
  rw [act_cancel,A.agree hG v w _ l]

lemma base_fix (hG : InG M r G) (v : A.live G F g) (w : A.live G F h) :
    Fix (sys M r) (g⁻¹*h) A.E := by
  intro i m
  change act g⁻¹ (act h i) = _
  rw [← A.agree hG v w i m,act_cancel]

lemma translated (g : Gr M r) : Coherent (ren (sys M r) g A.a) (push g A.p) (act g '' A.E) :=
  A.coh.translate A.hs A.cond g

lemma lift_live (v : A.live G F g) (k : Gr M r) (f : Fix (sys M r) k F)
    (w : (push k (push g A.p)).1 ∈ G) : A.live G F (k*g) := by
  refine ⟨by rwa [push_mul k g A.cond],?_⟩
  refine Eq.trans (Set.image_congr ?_) v.2
  intro i m
  exact f _ (by rw [← v.2]; exact ⟨i,m,rfl⟩)

/-- Each vector of turns fixing the marked positions is available. -/
lemma move_live (hG : InG M r G) (v : A.live G F g) {d : Gr M r}
    (l : Fix (sys M r) d A.E) :
    ∃ h, A.live G F h ∧ turn h = turn g + turn d := by
  obtain ⟨h,t,f,u⟩ := move_after hG A.cond A.fin (g*d) (by
    intro i m n b k
    rw [act_mul,show act d i = i from l _ m]
    exact ⟨_,v.1,(push_at g A.cond).mpr k⟩)
  refine ⟨h,⟨u,Eq.trans (Set.image_congr ?_) v.2⟩,t.trans (turn_mul _ _)⟩
  intro i m
  rw [f _ m,act_mul,show act d i = i from l _ m]

/-- Equality of outputs is stable under adding a common displacement. -/
lemma parallel (hG : InG M r G) {g' h' : Gr M r}
    (v : A.live G F g) (w : A.live G F h) (v' : A.live G F g') (w' : A.live G F h')
    (e : A.out G g = A.out G h)
    (d : turn g' - turn g = turn h' - turn h) : A.out G g' = A.out G h' := by
  obtain ⟨p,m,s⟩ := local_eq (A.hs.rename g).name (A.hs.rename h).name G hG e
  obtain ⟨q,y,k,l⟩ := hG.directed _ _ v.1 w.1
  obtain ⟨t,z,u,b⟩ := hG.directed _ _ y m
  have f : F.Finite := v.2 ▸ A.fin.image (act g)
  have st := A.image_fix hG v v'
  obtain ⟨c,o,i,j⟩ := move_after hG (p := t) (hG.subset z) f (g'*g⁻¹) (by
    intro a m n x r'
    rw [show act (g'*g⁻¹) a = a from st _ m]
    exact ⟨_,z,r'⟩)
  have fix : Fix (sys M r) c F := fun a m => (i _ m).trans (st _ m)
  have hg := (sys M r).ground
  have a₁ := A.lift_live v c fix (hG.up _ _ j (push_le c (hg.le_trans u k)))
  have a₂ := A.lift_live w c fix (hG.up _ _ j (push_le c (hg.le_trans u l)))
  have e' : val (pull (sys M r) c G) (ren (sys M r) g A.a).1 =
      val (pull (sys M r) c G) (ren (sys M r) h A.a).1 :=
    (s.mono b).move c (hG.subset z) G hG j
  rw [val_pull c (A.hs.rename g).name,val_pull c (A.hs.rename h).name,
    ← ren_mul _ _ A.hs.name,← ren_mul _ _ A.hs.name] at e'
  have k' : turn c = turn g' - turn g := by rw [o,turn_mul,turn_inv,sub_eq_add_neg]
  exact (A.same hG v' a₁ (by rw [turn_mul,k',sub_add_cancel])).trans
    (e'.trans (A.same hG a₂ w' (by rw [turn_mul,k',d,sub_add_cancel])))

lemma on_support (hG : InG M r G) (v : A.live G F g) (w : A.live G F h)
    {S : Set (Ball r)} (u : S.Finite) (b : Supports (sys M r) A.a S)
    (e : ∀ i ∈ S, turn g i.1 = turn h i.1) : A.out G g = A.out G h := by
  let τ := act h * (act g)⁻¹
  have t (i : Ball r) : τ (act g i) = act h i := by
    change act h (act g⁻¹ (act g i)) = _; rw [act_cancel]
  have z : ∀ i ∈ act g '' (S ∪ A.E), (τ i).1 = i.1 ∧ (τ i).2.1 = i.2.1 := by
    rintro _ ⟨i,m,rfl⟩
    rw [t]
    rcases m with l|l
    · rw [ring,ring,bag,bag,e i l]; exact ⟨rfl,rfl⟩
    · rw [A.agree hG v w i l]; exact ⟨rfl,rfl⟩
  have fs := u.union A.fin
  obtain ⟨k,d,l⟩ := Extend.extend (M := M) _ (fs.image (act g)) τ τ.injective.injOn z
  have step (i : Ball r) (m : i ∈ S ∪ A.E) : act (k*g) i = act h i :=
    (l _ ⟨i,m,rfl⟩).trans (t i)
  obtain ⟨c,o,i,j⟩ := move_after hG A.cond fs (k*g) (by
    intro x y n b r'
    rw [step _ y]; exact ⟨_,w.1,(push_at h A.cond).mpr r'⟩)
  have ih (x : Ball r) (y : x ∈ S ∪ A.E) : act c x = act h x := (i x y).trans (step _ y)
  have liveC : A.live G F c :=
    ⟨j,(Set.image_congr (fun _ m => ih _ (.inr m))).trans w.2⟩
  have s : ren (sys M r) (h⁻¹*c) A.a = A.a := b _ (by
    intro x y
    change act h⁻¹ (act c x) = _
    rw [ih _ (.inl y),act_cancel])
  have eq : ren (sys M r) c A.a = ren (sys M r) h A.a := by
    have r' := congrArg (ren (sys M r) h) s
    rwa [← ren_mul _ _ A.hs.name,mul_inv_cancel_left] at r'
  refine (A.same hG v liveC (by rw [o,turn_mul,show turn k = 0 from d,zero_add])).trans ?_
  unfold out; rw [eq]

def orbit (G : ZFSet.{u}) (F : Set (Ball r)) : Set ZFSet.{u} :=
  {y | ∃ g, A.live G F g ∧ A.out G g = y}

lemma orbit_fin (hG : InG M r G) (F : Set (Ball r)) : (A.orbit G F).Finite := by
  classical
  obtain ⟨S,u,b⟩ := A.hs.sym
  let : Fintype S := u.fintype
  let L (g : Gr M r) : S → ZMod r := fun i => turn g i.val.1
  let pick (y : A.orbit G F) := y.property.choose
  have hp (y : A.orbit G F) : A.live G F (pick y) ∧ A.out G (pick y) = y.val := y.property.choose_spec
  have inj : Function.Injective (fun y => L (pick y)) := by
    intro y z e
    exact Subtype.ext ((hp y).2.symm.trans ((A.on_support hG (hp y).1 (hp z).1 u b
      (fun i m => congrFun e ⟨i,m⟩)).trans (hp z).2))
  exact Set.finite_coe_iff.mp (Finite.of_injective _ inj)

end Recipe

end Places

/-! ## Coding the descriptions and their displacements in the symmetric model -/

namespace Catalog
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

variable {S : Set M} {x y : M}

structure Numbering (S : Set M) where
  graph : M
  good : ∀ w : M, w.1 ∈ graph.1 → ∃ j a : M, w = pr j a ∧ j.1.IsOrdinal ∧ a ∈ S
  single : ∀ j b c : M, (pr j b).1 ∈ graph.1 → (pr j c).1 ∈ graph.1 → b = c
  total : ∀ a ∈ S, ∃ j : M, (pr j a).1 ∈ graph.1

def numbering (s : SmallIn S) : Numbering S :=
  let v := enumerate GroundAC.choice (obj s)
  ⟨v.choose,by
    intro w m
    obtain ⟨j,a,k,l,u⟩ := v.choose_spec.1 w m
    exact ⟨j,a,k,l,mem_obj.mp u⟩,
    v.choose_spec.2.1,fun a m => v.choose_spec.2.2 a (mem_obj.mpr m)⟩

abbrev Numbering.atN (v : Numbering S) (x y : M) := (pr x y).1 ∈ v.graph.1

omit [GroundAC M] in
lemma Numbering.info (v : Numbering S) (t : v.atN x y) : x.1.IsOrdinal ∧ y ∈ S := by
  obtain ⟨j,a,k,l,u⟩ := v.good _ t
  obtain ⟨rfl,rfl⟩ := pr_inj.mp k; exact ⟨l,u⟩

omit [GroundAC M] in
lemma Numbering.domain (v : Numbering S) : SmallIn {x | ∃ y, v.atN x y} := dom v.graph

def masks (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : Set M := {e | IndexSet (sys M r) e}

lemma small_masks (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : SmallIn (masks M r) :=
  cut (subsets (indices M r)) (dfIndex (sys M r) (.proj _)) (fun _ m => m.2)

def tuples (S : Set M) (r : ℕ) [NeZero r] := {w : M | ∃ a ∈ S, ∃ z ∈
  {t : M | ∃ p ∈ setOfM (P M r), ∃ e ∈ masks M r, t = pr p e}, w = pr a z}

lemma small_tuples (s : SmallIn S) (r : ℕ) [NeZero r] : SmallIn (tuples S r) :=
  Shared.prod s (Shared.prod (inside (P M r)) (small_masks M r))

structure Book (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] where
  names : Set M
  small : SmallIn names
  hs : ∀ a ∈ names, HS (sys M r) a
  closed : ∀ a ∈ names, ∀ g, ren (sys M r) g a ∈ names
  ids : Numbering (tuples names r)
  tags : Numbering (Set.range (tag (M := M) (r := r)))

lemma book (h : HS (sys M r) a) : ∃ L : Book M r, ∀ b, Dom a b → b ∈ L.names := by
  have t : ∀ b ∈ {b | Dom a b}, HS (sys M r) b := fun _ m => h.down m
  have k := small_spread (dom a) t
  exact ⟨⟨_,k,spread_hs t,fun _ m g => spread_closed t g m,numbering (small_tuples k r),
    numbering (small_group M r)⟩,fun b m => within (t b m) m⟩

namespace Book
variable (L : Book M r)

def entry (l : M) (A : Recipe M r) :=
  A.a ∈ L.names ∧ ∃ e : M, IndexSet (sys M r) e ∧ pts (sys M r) e = A.E ∧
    L.ids.atN l (pr A.a (pr A.p e))

lemma exists_entry (A : Recipe M r) (u : A.a ∈ L.names) : ∃ l : M, L.entry l A := by
  obtain ⟨e,v,o⟩ := code (sys M r) A.fin
  obtain ⟨l,z⟩ := L.ids.total (pr A.a (pr A.p e)) ⟨_,u,_,⟨_,A.cond,_,v,rfl⟩,rfl⟩
  exact ⟨l,u,e,v,o,z⟩

lemma index_ord {A : Recipe M r} (h : L.entry x A) : x.1.IsOrdinal := by
  obtain ⟨_,_,_,_,m⟩ := h; exact (L.ids.info m).1

lemma entry_unique {A B : Recipe M r} (h : L.entry x A) (w : L.entry x B) : A = B := by
  obtain ⟨_,e,_,v,m⟩ := h
  obtain ⟨_,f,_,t,n⟩ := w
  obtain ⟨o,j⟩ := pr_inj.mp (L.ids.single _ _ _ m n)
  obtain ⟨z,rfl⟩ := pr_inj.mp j
  have u := v.symm.trans t
  cases A; cases B
  simp only at o z u
  subst_vars
  rfl
end Book

/-- On codes for finite sets of indices the prefix test is first order. -/
def ApartD (p e : M) :=
  ∀ i j : M, i.1 ∈ e.1 → j.1 ∈ e.1 → i ≠ j →
    ∃ n : M, n.1 ∈ (om : M).1 ∧ (pr (pr i n) (num 0)).1 ∈ p.1 ∧ (pr (pr j n) (num 1)).1 ∈ p.1

omit [GroundAC M] in
lemma dfApart {x y : (α → M) → M} (h : DfbF Set.univ x) (t : DfbF Set.univ y) :
    Dfb Set.univ fun v => ApartD (x v) (y v) := by
  refine Dfb.comp₂ (p := ApartD) ?_ h t
  unfold ApartD; dfb [DfbF.const (Set.mem_univ _)]

lemma apart_iff (h : IndexSet (sys M r) a) :
    ApartD p a ↔ Separated p (pts (sys M r) a) := by
  constructor
  · intro l i m j v n
    obtain ⟨k,s,t⟩ := l (ix i) (ix j) m v (ix_inj.ne n)
    obtain ⟨b,rfl⟩ := mem_om.mp s
    exact ⟨b,t⟩
  · intro l i j m v n
    obtain ⟨u,rfl⟩ := h.2 _ m
    obtain ⟨w,rfl⟩ := h.2 _ v
    obtain ⟨k,t⟩ := l u m w v (fun e => n (congrArg _ e))
    exact ⟨_,mem_om.mpr ⟨k,rfl⟩,t⟩

end Catalog

namespace Marks
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places Catalog

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

/-- The finite set of binary sequences used at a place. -/
def mark (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (G : ZFSet.{u}) (E : Set (Ball r)) : ZFSet.{u} :=
  ZFSet.range fun i : E => X M G i.1

lemma mem_mark {z : ZFSet.{u}} : z ∈ mark M G E ↔ ∃ i ∈ E, X M G i = z := by
  rw [mark,mem_range]
  exact ⟨by rintro ⟨⟨i,u⟩,rfl⟩; exact ⟨i,u,rfl⟩,by rintro ⟨i,u,rfl⟩; exact ⟨⟨i,u⟩,rfl⟩⟩

lemma mark_set : (mark M G E : Set ZFSet.{u}) = X M G '' E := Set.ext fun _ => mem_mark

lemma mark_inj (hG : InG M r G) : Function.Injective (mark M G (r := r)) := by
  intro E F e
  exact Set.image_injective.mpr (X_inj hG) (mark_set.symm.trans ((congrArg
    (fun t : ZFSet.{u} => (t : Set ZFSet.{u})) e).trans mark_set))

lemma mark_card (hG : InG M r G) (f : E.Finite) :
    (mark M G E : Set ZFSet.{u}).Finite ∧ (mark M G E : Set ZFSet.{u}).ncard = E.ncard := by
  rw [mark_set]
  exact ⟨f.image _,Set.ncard_image_of_injective _ (X_inj hG)⟩

def rowSet (r : ℕ) [NeZero r] (e : M) := {y : M | ∃ x : M, x.1 ∈ e.1 ∧ Built (rowQ r x) y}

def Marked (r : ℕ) [NeZero r] (e y : M) := Built (Full (sys M r) (rowSet r e)) y

lemma dfMarked (r : ℕ) [NeZero r] {x y : (α → M) → M} (h : DfbF Set.univ x)
    (t : DfbF Set.univ y) : Dfb Set.univ fun v => Marked r (x v) (y v) := by
  refine dfFull (sys M r) (rowSet r) ?_ h t
  simp only [rowSet,Set.mem_ofPred_eq]
  dfb [row_defined r ?_ ?_]

lemma row_set (v : IndexSet (sys M r) b) :
    rowSet r b = rowName M '' pts (sys M r) b := by
  ext a
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨i,rfl⟩ := v.2 _ m
    exact ⟨i,m,(row_spec i).unique e⟩
  · rintro ⟨i,h,rfl⟩; exact ⟨ix i,h,row_spec i⟩

lemma mark_exists (v : IndexSet (sys M r) b) :
    ∃ a : M, HS (sys M r) a ∧ Marked r b a := by
  unfold Marked
  rw [row_set v]
  have f := fin_pts v
  refine full_exists (of_finite (f.image _)) ?_ f ?_
  · rintro _ ⟨i,_,rfl⟩; exact row_hs i
  · rintro g k _ ⟨i,m,rfl⟩
    exact ⟨i,m,by rw [row_ren,show act g i = i from k _ m]⟩

lemma mark_small (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] [GroundAC M]
    (r : ℕ) [NeZero r] : SmallIn {a | ∃ b ∈ masks M r, Marked r b a} :=
  Collection.image (R := Marked r) (small_masks M r) (dfMarked r (.proj _) (.proj _))
    (fun _ _ _ _ t u => Built.unique t u)

lemma mark_hs (v : IndexSet (sys M r) b) (t : Marked r b a) : HS (sys M r) a := by
  obtain ⟨x,h,w⟩ := mark_exists v
  rwa [Built.unique t w]

lemma mark_value (hG : InG M r G) (v : IndexSet (sys M r) b) (t : Marked r b a)
    (g : Gr M r) : val G (ren (sys M r) g a).1 = mark M G (act g '' pts (sys M r) b) := by
  rw [← val_pull g (mark_hs v t).name]
  unfold Marked at t
  rw [row_set v] at t
  apply ZFSet.ext; intro z
  rw [t.full (pulled (B := sys M r) hG g),mem_mark]
  constructor
  · rintro ⟨_,⟨i,m,rfl⟩,rfl⟩
    exact ⟨_,⟨i,m,rfl⟩,by rw [val_pull g (row_hs i).name,row_ren]; rfl⟩
  · rintro ⟨_,⟨i,m,rfl⟩,rfl⟩
    exact ⟨_,⟨i,m,rfl⟩,by rw [val_pull g (row_hs i).name,row_ren]; rfl⟩

end Marks

namespace Tickets
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places Catalog Marks
open Shared.Sweep

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

variable {l w t u : M}

def SameTurn (x y : M) := ∀ i j k n m b c : M, (pr i (pr n (pr b j))).1 ∈ x.1 →
  (pr i (pr m (pr c k))).1 ∈ y.1 → b = c

omit [GroundAC M] in
lemma dSame {x y : (α → M) → M} (i : DfbF Set.univ x) (j : DfbF Set.univ y) :
    Dfb Set.univ fun v => SameTurn (x v) (y v) := by
  refine Dfb.comp₂ (p := SameTurn) ?_ i j
  unfold SameTurn; dfb

omit [GroundAC M] in
lemma same_iff : SameTurn (tag g) (tag h) ↔ turn g = turn h := by
  constructor
  · intro l
    funext n
    let i : Ball r := (n,0,0)
    exact color_inj (M := M) (l (ix i) (num (act g i).2.2) (num (act h i).2.2)
      (num (act g i).1) (num (act h i).1) (color (act g i).2.1) (color (act h i).2.1)
      ((step_iff (g := g) (i := i) (j := act g i)).mpr rfl)
      ((step_iff (g := h) (i := i) (j := act h i)).mpr rfl))
  · intro v x j k n m b c l r'
    obtain ⟨i,rfl,y⟩ := (tag_move g _ _).mp l
    obtain ⟨i',q,z⟩ := (tag_move h _ _).mp r'
    obtain rfl := ix_inj q
    have e : color (act g i').2.1 = b := (pr_inj.mp (pr_inj.mp y).2).1
    have t : color (act h i').2.1 = c := (pr_inj.mp (pr_inj.mp z).2).1
    rw [← e,← t,bag,bag,v]

def payload (P l s a w b : M) :=
  opn P (chk P l) (opn P s (opn P a (opn P (chk P w) b)))

def line (l s a w b : ZFSet.{u}) := pair l (pair s (pair a (pair w b)))

lemma line_inj {a b c d e f g h i j : ZFSet.{u}} :
    line a b c d e = line f g h i j ↔ a=f ∧ b=g ∧ c=h ∧ d=i ∧ e=j := by
  simp only [line,pair_inj]

lemma payload_hs (r : ℕ) [NeZero r] (l w : M)
    (s : HS (sys M r) t) (v : HS (sys M r) a) (k : HS (sys M r) b) :
    HS (sys M r) (payload (P M r) l t a w b) :=
  (checked _ l).ordered (s.ordered (v.ordered ((checked _ w).ordered k)))

omit [GroundAC M] in
lemma payload_value (hG : InG M r G) (l t a w b : M) :
    val G (payload (P M r) l t a w b).1 =
      line l.1 (val G t.1) (val G a.1) w.1 (val G b.1) := by
  simp only [payload,val_opn hG,line]
  have e (x : M) : val G (chk (P M r) x).1 = x.1 := val_check (generic_meet hG) _
  rw [e,e]

variable (L₀ : Book M r)

def Ticket (x z : M) :=
  ∃ l a p e t h w g b y : M,
    L₀.ids.atN l (pr a (pr p e)) ∧ IndexSet (sys M r) e ∧ ApartD p e ∧ CoherenceD r a p e ∧
    Marked r e t ∧ h ∈ Set.range (tag (M := M) (r := r)) ∧ FixD (sys M r) h e ∧
    L₀.tags.atN w g ∧ SameTurn h g ∧ Graphs.Rel (sys M r) h a b ∧ Carries r h p y ∧
    Below r z p ∧ Below r z y ∧ x = payload (P M r) l t a w b

set_option maxHeartbeats 600000 in
lemma dTicket : Dfb Set.univ fun v : Fin 2 → M => Ticket L₀ (v 0) (v 1) := by
  unfold Ticket Numbering.atN Below payload
  dfb [dfIndex (sys M r) ?_,dfApart ?_ ?_,dCoh r ?_ ?_ ?_,dfMarked r ?_ ?_,dfb_mem (small_group M r) ?_,dfFix (sys M r) ?_ ?_,dSame ?_ ?_,dfRel (sys M r) ?_ ?_ ?_,dfCarries r ?_ ?_ ?_,dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_,dfOp (P M r) ?_ ?_,DfbF.chk (P M r) ?_,DfbF.const (Set.mem_univ _)]

lemma components (d : L₀.ids.atN l (pr a (pr p t))) : a ∈ L₀.names ∧ Good r p := by
  obtain ⟨_,u,_,⟨_,j,_,_,rfl⟩,e⟩ := (L₀.ids.info d).2
  obtain ⟨rfl,v⟩ := pr_inj.mp e
  obtain ⟨rfl,rfl⟩ := pr_inj.mp v
  exact ⟨u,j⟩

lemma ticket_iff {x z : M} : Ticket L₀ x z ↔
    ∃ (l : M) (A : Recipe M r) (e t : M) (h : Gr M r) (w : M) (g : Gr M r),
      L₀.entry l A ∧ IndexSet (sys M r) e ∧ pts (sys M r) e = A.E ∧ Marked r e t ∧
      Fix (sys M r) h A.E ∧ L₀.tags.atN w (tag g) ∧ turn h = turn g ∧
      Below r z A.p ∧ Below r z (push h A.p) ∧
      x = payload (P M r) l t A.a w (ren (sys M r) h A.a) := by
  constructor
  · rintro ⟨l,a,p,e,t,_,w,g,b,y,c,i,o,j,m,⟨h,rfl⟩,f,n,d,u,k,v,s,rfl⟩
    obtain ⟨a',p'⟩ := components L₀ c
    have hs := L₀.hs _ a'
    obtain ⟨g',rfl⟩ := (L₀.tags.info n).2
    obtain rfl := (lookup (g := h) hs.name).mp u
    obtain ⟨_,rfl⟩ := (carried h).mp k
    let A : Recipe M r := ⟨a,p,pts (sys M r) e,hs,p',fin_pts i,(apart_iff i).mp o,
      (coh_iff hs p').mp j⟩
    exact ⟨l,A,e,t,h,w,g',⟨a',e,i,rfl,c⟩,i,rfl,m,(fixing (g := h)).mp f,n,same_iff.mp d,v,s,rfl⟩
  · rintro ⟨l,A,e,t,h,w,g,⟨_,e',i',t',c⟩,i,rc,m,f,n,d,v,s,rfl⟩
    have u : e = e' := by
      have q := rc.trans t'.symm
      apply ext_iff'.mpr; intro b
      constructor
      · intro w; obtain ⟨k,rfl⟩ := i.2 _ w
        exact (show k ∈ pts (sys M r) e' by rw [← q]; exact w)
      · intro w; obtain ⟨k,rfl⟩ := i'.2 _ w
        exact (show k ∈ pts (sys M r) e by rw [q]; exact w)
    subst e'
    exact ⟨l,A.a,A.p,e,t,tag h,w,tag g,_,_,c,i,(apart_iff i).mpr (by rw [rc]; exact A.sep),
      (coh_iff A.hs A.cond).mpr (by rw [rc]; exact A.coh),m,⟨h,rfl⟩,
      (fixing (B := sys M r) (g := h)).mpr (by rw [rc]; exact f),n,same_iff.mpr d,
      spec h A.hs.name,(carried h).mpr ⟨A.cond,rfl⟩,v,s,rfl⟩

lemma ticket_bound : ∃ S : Set M, SmallIn S ∧ ∀ x z, Ticket L₀ x z →
    x ∈ S ∧ HS (sys M r) x ∧ Good r z := by
  have t := small_ops (P M r) (small_checks (P M r) L₀.ids.domain)
    (small_ops (P M r) (mark_small M r) (small_ops (P M r) L₀.small
      (small_ops (P M r) (small_checks (P M r) L₀.tags.domain) L₀.small)))
  refine ⟨_,t,?_⟩
  intro x z y
  obtain ⟨l,A,e,t,h,w,g,⟨m,_,_,_,s⟩,i,_,o,_,n,_,k,_,rfl⟩ := (ticket_iff L₀).mp y
  exact ⟨op_mem _ (checked_mem _ ⟨_,s⟩) (op_mem _ ⟨e,i,o⟩
    (op_mem _ m (op_mem _ (checked_mem _ ⟨_,n⟩) (L₀.closed _ m h)))),
    payload_hs r _ _ (mark_hs i o) A.hs (A.hs.rename h),k.1⟩

end Tickets

namespace Table
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places Catalog Marks
open Shared.Sweep Tickets

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

variable {l w t u : M}

lemma payload_move (hG : InG M r G) (l w : M) (i : HS (sys M r) t)
    (j : HS (sys M r) a) (k : HS (sys M r) b) (g : Gr M r) :
    val G (ren (sys M r) g (payload (P M r) l t a w b)).1 =
      line l.1 (val G (ren (sys M r) g t).1) (val G (ren (sys M r) g a).1)
        w.1 (val G (ren (sys M r) g b).1) := by
  have v : InG M r (pull (sys M r) g G) := pulled (B := sys M r) hG g
  rw [← val_pull g (payload_hs r l w i j k).name,payload_value v,val_pull g i.name,
    val_pull g j.name,val_pull g k.name]

variable (L₀ : Book M r)

/-- A row of the graph records a description with ordinal label l,
its marked balls, its output, a label of a turn and the translated output.
The diagonal rows include the entire family of descriptions. -/
def Trace (G z : ZFSet.{u}) :=
  ∃ (l w : M) (A : Recipe M r) (F : Set (Ball r)) (g h k : Gr M r),
    L₀.entry l A ∧ L₀.tags.atN w (tag k) ∧ A.live G F g ∧ A.live G F h ∧
    turn h - turn g = turn k ∧ line l.1 (mark M G F) (A.out G g) w.1 (A.out G h) = z

lemma table (hG : InG M r G) :
    ∃ T ∈ N (sys M r) G, ∀ z, z ∈ T ↔ Trace L₀ G z := by
  obtain ⟨_,u,f⟩ := ticket_bound L₀
  obtain ⟨a,n,_,s⟩ := sweep (sys M r) (Q := Ticket L₀) (dTicket L₀) u f
  refine ⟨_,n.atG G,fun x => (s G x).trans ?_⟩
  constructor
  · rintro ⟨b,z,v,g,m,rfl⟩
    obtain ⟨l,A,e,t,h,w,k,c,i,y,o,d,j,l',q,b',rfl⟩ := (ticket_iff L₀).mp v
    have hg : (push g A.p).1 ∈ G := hG.up _ _ m (push_le g q)
    have hh : (push (g*h) A.p).1 ∈ G := by
      rw [push_mul _ _ A.cond]; exact hG.up _ _ m (push_le g b')
    refine ⟨l,w,A,act g '' A.E,g,g*h,k,c,j,⟨hg,rfl⟩,⟨hh,?_⟩,?_,?_⟩
    · exact Set.image_congr fun a u => by rw [act_mul,show act h a = a from d _ u]
    · rw [turn_mul,add_comm,add_sub_cancel_right,l']
    · rw [payload_move hG _ _ (mark_hs i o) A.hs (A.hs.rename h) g,mark_value hG i o,y,
        ← ren_mul _ _ A.hs.name]
      rfl
  · rintro ⟨l,w,A,F,g,h,k,c,j,v,y,d,rfl⟩
    obtain ⟨e,i,o⟩ := code (sys M r) A.fin
    obtain ⟨t,th,tm⟩ := mark_exists i
    have fixed := A.base_fix hG v y
    have e' : turn (g⁻¹*h) = turn k := by rw [turn_mul,turn_inv,add_comm,← sub_eq_add_neg,d]
    obtain ⟨s,m,b,b'⟩ := hG.directed _ _ v.1 y.1
    let z := push g⁻¹ s
    have q : Below r z A.p := by
      have l := push_le g⁻¹ b
      rwa [← push_mul _ _ A.cond,inv_mul_cancel,push_one A.cond] at l
    have u : Below r z (push (g⁻¹*h) A.p) := by
      rw [push_mul _ _ A.cond]; exact push_le _ b'
    refine ⟨_,z,(ticket_iff L₀).mpr ⟨l,A,e,t,g⁻¹*h,w,k,c,i,o,tm,fixed,j,e',q,u,rfl⟩,g,?_,?_⟩
    · change (push g (push g⁻¹ s)).1 ∈ G
      have hs : Good r s := hG.subset m
      rwa [← push_mul _ _ hs,mul_inv_cancel,push_one hs]
    · rw [payload_move hG _ _ th A.hs (A.hs.rename (g⁻¹*h)) g,mark_value hG i tm,o,v.2,
        ← ren_mul _ _ A.hs.name,mul_inv_cancel_left]
      rfl

end Table

/-! ## Step 4. Translations at a fixed description -/

namespace Displacements
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places Catalog Marks
open Shared.Sweep Tickets Table Shared.Coordinates

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

variable (L₀ : Book M r) (A : Recipe M r)

def vectors (A : Recipe M r) : AddSubgroup (ℕ → ZMod r) where
  carrier := {t | ∃ g : Gr M r, Fix (sys M r) g A.E ∧ turn g = t}
  zero_mem' := ⟨1,one_fix _ _,turn_one⟩
  add_mem' := by
    rintro _ _ ⟨g,i,rfl⟩ ⟨h,j,rfl⟩; exact ⟨g*h,i.mul j,turn_mul g h⟩
  neg_mem' := by
    rintro _ ⟨g,i,rfl⟩; exact ⟨g⁻¹,i.inv,turn_inv g⟩

def label (v : vectors A) (z : ZFSet.{u}) :=
  ∃ (w : M) (g : Gr M r), L₀.tags.atN w (tag g) ∧ turn g = v.1 ∧ w.1 = z

def transition (G : ZFSet.{u}) (F : Set (Ball r)) (x y z : ZFSet.{u}) :=
  ∃ (g h k : Gr M r) (w : M), A.live G F g ∧ A.live G F h ∧ turn h - turn g = turn k ∧
    L₀.tags.atN w (tag k) ∧ A.out G g = x ∧ A.out G h = y ∧ w.1 = z

lemma order_label {x y w : ZFSet.{u}} (v : transition L₀ A G F x y w) :
    w.IsOrdinal ∧ w ∈ M := by
  obtain ⟨_,_,_,a,_,_,_,k,_,_,rfl⟩ := v
  exact ⟨(L₀.tags.info k).1,a.2⟩

lemma exp (v : vectors A) : r • v = 0 := by
  apply Subtype.ext
  change r • v.val = (0 : ℕ → ZMod r)
  funext n
  simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]

lemma shift_space (hG : InG M r G) (v : A.live G F g) :
    Affine r (fun x => x ∈ A.orbit G F) (transition L₀ A G F) := by
  have avail (t : vectors A) : ∃ h, A.live G F h ∧ turn h = turn g + t.val := by
    obtain ⟨k,w,e⟩ := t.property
    rw [← e]
    exact A.move_live hG v w
  choose π l s using avail
  let f (t : vectors A) := A.out G (π t)
  have diff (h : Gr M r) (k : A.live G F h) : turn h - turn g ∈ vectors A := by
    exact ⟨g⁻¹*h,A.base_fix hG v k,by rw [turn_mul,turn_inv,add_comm,sub_eq_add_neg]⟩
  have atV (h : Gr M r) (k : A.live G F h) :
      f ⟨_,diff h k⟩ = A.out G h := by
    refine A.same hG (l _) k ?_
    rw [s]; exact add_sub_cancel _ _
  have sub (t u : vectors A) : turn (π (t+u)) - turn (π t) = u.val := by
    rw [s,s]
    change turn g + (t.val + u.val) - (turn g + t.val) = u.val
    abel
  refine quotient_space f (label L₀ A) (exp A) (A.orbit_fin hG F) ?_ ?_ ?_ ?_ ?_
  · intro y
    exact ⟨by rintro ⟨h,m,rfl⟩; exact ⟨_,atV h m⟩,by rintro ⟨t,rfl⟩; exact ⟨_,l t,rfl⟩⟩
  · intro t u w e
    exact A.parallel hG (l t) (l u) (l (t+w)) (l (u+w)) e ((sub t w).trans (sub u w).symm)
  · intro t
    obtain ⟨h,_,w⟩ := t.property
    obtain ⟨x,a⟩ := L₀.tags.total _ ⟨h,rfl⟩
    exact ⟨_,x,h,a,w,rfl⟩
  · rintro t u _ ⟨a,h,x,i,rfl⟩ ⟨b,k,y,j,e⟩
    obtain rfl : b = a := Subtype.ext e
    obtain rfl := tag_inj (L₀.tags.single _ _ _ x y)
    exact Subtype.ext (i.symm.trans j)
  · intro t u w
    constructor
    · rintro ⟨h,k,b,a,x,y,d,c,m,n,rfl⟩
      have v' : turn k - turn h ∈ vectors A := by
        exact ⟨h⁻¹*k,A.base_fix hG x y,by rw [turn_mul,turn_inv,add_comm,sub_eq_add_neg]⟩
      let z : vectors A := ⟨_,v'⟩
      refine ⟨z,⟨a,b,c,d.symm,rfl⟩,?_⟩
      exact (A.parallel hG (l t) x (l (t+z)) y m.symm (sub t z)).trans n
    · rintro ⟨z,⟨a,k,m,n,rfl⟩,e⟩
      exact ⟨_,_,k,a,l t,l (t+z),(sub t z).trans n.symm,m,rfl,e,rfl⟩

end Displacements

namespace Descriptions
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places Catalog Marks
open Shared.Sweep Tickets Table Shared.Coordinates Displacements

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

variable {T Y l R x y w : ZFSet.{u}} {L₀ : Book M r}

def Edge (T l R x y w : ZFSet.{u}) := line l R x w y ∈ T

def Shows (T l R x : ZFSet.{u}) := ∃ y w, Edge T l R x y w

def Binary (x : ZFSet.{u}) := ∃ f : ℕ → Bit, ∀ z, z ∈ x ↔
  ∃ n : ℕ, pair (n : Ordinal.{u}).toZFSet ((f n).val : Ordinal.{u}).toZFSet = z

/-- All the data available inside N, with the properties needed by
the comparison and centre-of-gravity rule. -/
structure Story (r : ℕ) (T Y : ZFSet.{u}) : Prop where
  cover : ∀ x ∈ Y, ∃ l R, Shows T l R x
  ord : ∀ {l R x}, Shows T l R x → l.IsOrdinal
  finite : ∀ {l R x}, Shows T l R x → (R : Set ZFSet.{u}).Finite
  rows : ∀ {l R x}, Shows T l R x → ∀ z ∈ R, Binary z
  common : ∀ {l R x l' R'}, Shows T l R x → Shows T l' R' x → ∃ k, Shows T k (R ∩ R') x
  label : ∀ {l R x y w}, Edge T l R x y w → w.IsOrdinal
  space : ∀ {l R x}, Shows T l R x → Affine r (Shows T l R) (Edge T l R)

def Describes (L₀ : Book M r) (G l R x : ZFSet.{u}) :=
  ∃ (a : M) (A : Recipe M r) (F : Set (Ball r)), L₀.entry a A ∧ a.1 = l ∧
    mark M G F = R ∧ x ∈ A.orbit G F

lemma realizes {A : Recipe M r} {a : M} (i : L₀.entry a A) (v : A.live G F g) :
    Describes L₀ G a.1 (mark M G F) (A.out G g) := ⟨_,A,F,i,rfl,rfl,g,v,rfl⟩

lemma describes_iff (d : ∀ z, z ∈ T ↔ Trace L₀ G z) :
    Shows T l R x ↔ Describes L₀ G l R x := by
  constructor
  · rintro ⟨y,w,e⟩
    obtain ⟨a,b,A,F,g,h,k,c,_,v,_,_,o⟩ := (d _).mp e
    obtain ⟨rfl,rfl,rfl,_,_⟩ := line_inj.mp o
    exact realizes c v
  · rintro ⟨a,A,F,i,rfl,rfl,g,v,rfl⟩
    obtain ⟨b,t⟩ := L₀.tags.total _ ⟨(1 : Gr M r),rfl⟩
    exact ⟨_,_,(d _).mpr ⟨a,b,A,F,g,g,1,i,t,v,v,by rw [sub_self,turn_one],rfl⟩⟩

lemma line_data (d : ∀ z, z ∈ T ↔ Trace L₀ G z) (m : Edge T l R x y w) :
    ∃ (a : M) (A : Recipe M r) (F : Set (Ball r)), L₀.entry a A ∧ a.1 = l ∧
      mark M G F = R ∧ transition L₀ A G F x y w := by
  obtain ⟨a,b,A,F,g,h,k,c,j,v,u,y,e⟩ := (d _).mp m
  obtain ⟨s,t,r',w',o⟩ := line_inj.mp e
  exact ⟨_,A,F,c,s,t,g,h,k,b,v,u,y,j,r',o,w'⟩

lemma book_space (hG : InG M r G) (d : ∀ z, z ∈ T ↔ Trace L₀ G z)
    (m : Shows T l R x) : Affine r (Shows T l R) (Edge T l R) := by
  obtain ⟨a,A,F,i,rfl,rfl,g,v,_⟩ := (describes_iff d).mp m
  have E : Shows T a.1 (mark M G F) = fun z => z ∈ A.orbit G F := by
    funext z; apply propext; rw [describes_iff d]
    constructor
    · rintro ⟨b,B,H,j,u,t,l⟩
      obtain rfl : b = a := Subtype.ext u
      obtain rfl := L₀.entry_unique j i
      obtain rfl := mark_inj hG t
      exact l
    · exact fun h => ⟨a,A,F,i,rfl,rfl,h⟩
  have K : Edge T a.1 (mark M G F) = transition L₀ A G F := by
    funext x y w; apply propext
    constructor
    · intro l
      obtain ⟨b,B,H,j,u,t,transit⟩ := line_data d l
      obtain rfl : b = a := Subtype.ext u
      obtain rfl := L₀.entry_unique j i
      obtain rfl := mark_inj hG t
      exact transit
    · rintro ⟨k,h,z,w,t,u,v,j,rfl,rfl,rfl⟩
      exact (d _).mpr ⟨a,w,A,F,k,h,z,i,j,t,u,v,rfl⟩
  rw [E,K]; exact shift_space L₀ A hG v

lemma describe_id (v : HS (sys M r) a) (n : a ∈ L₀.names) (t : p.1 ∈ G)
    (u : Good r p) (f : E.Finite) (s : Separated p E) (j : Coherent a p E) :
    ∃ l, Describes L₀ G l (mark M G E) (val G a.1) := by
  let A : Recipe M r := ⟨a,p,E,v,u,f,s,j⟩
  obtain ⟨l,w⟩ := L₀.exists_entry A n
  exact ⟨_,l,A,E,w,rfl,rfl,1,⟨by change (push (1 : Gr M r) p).1 ∈ G; rwa [push_one u],
    Set.image_id E⟩,by change val G (ren _ 1 a).1 = _; rw [ren_one v.name]⟩

lemma mark_inter (hG : InG M r G) (E F : Set (Ball r)) :
    mark M G (E ∩ F) = mark M G E ∩ mark M G F := by
  apply ZFSet.ext; intro z
  rw [ZFSet.mem_inter,mem_mark,mem_mark,mem_mark]
  constructor
  · rintro ⟨i,⟨a,b⟩,rfl⟩; exact ⟨⟨i,a,rfl⟩,⟨i,b,rfl⟩⟩
  · rintro ⟨⟨i,a,rfl⟩,⟨j,b,v⟩⟩
    obtain rfl := X_inj hG v
    exact ⟨_,⟨a,b⟩,rfl⟩

lemma describe_common (hG : InG M r G) {l' R' : ZFSet.{u}}
    (m : Describes L₀ G l R x) (t : Describes L₀ G l' R' x) :
    ∃ k, Describes L₀ G k (R ∩ R') x := by
  obtain ⟨a,A,_,i,rfl,rfl,g,⟨s,rfl⟩,rfl⟩ := m
  obtain ⟨b,B,_,j,rfl,rfl,h,⟨q,rfl⟩,e⟩ := t
  have f := A.fin.image (act g)
  have f' := B.fin.image (act h)
  obtain ⟨p,o,k,y⟩ := common hG s q (A.hs.rename g) (B.hs.rename h) e.symm f f'
    (A.translated g) (B.translated h)
  rw [← mark_inter hG]
  exact describe_id (A.hs.rename g) (L₀.closed _ i.1 g) o (hG.subset o) (f.inter_of_left _) k y

lemma get_table (hG : InG M r G) (y : Y ∈ N (sys M r) G) :
    ∃ T ∈ N (sys M r) G, Story r T Y := by
  obtain ⟨a,j,rfl⟩ := inN.mp y
  obtain ⟨L₀,c⟩ := book j
  obtain ⟨T,w,d⟩ := table L₀ hG
  refine ⟨T,w,⟨?_,?_,?_,?_,?_,?_,fun m => book_space hG d m⟩⟩
  · intro x m
    obtain ⟨b,l,u,rfl⟩ := occurs j m
    obtain ⟨E,v,f⟩ := u.sym
    obtain ⟨p,n⟩ := hG.nonempty
    obtain ⟨q,t,_,s⟩ := separate_balls hG v (p := p) n
    obtain ⟨k,e⟩ := describe_id u (c b l) t (hG.subset t) v s (coherent_of_support f q)
    exact ⟨k,_,(describes_iff d).mpr e⟩
  · intro l R x t
    obtain ⟨a,A,F,i,rfl,_⟩ := (describes_iff d).mp t
    exact L₀.index_ord i
  · intro l R x t
    obtain ⟨a,A,_,_,_,rfl,g,⟨_,rfl⟩,_⟩ := (describes_iff d).mp t
    exact (mark_card hG (A.fin.image (act g))).1
  · intro l R x t z n
    obtain ⟨_,_,_,_,_,rfl,_⟩ := (describes_iff d).mp t
    obtain ⟨i,_,rfl⟩ := mem_mark.mp n
    refine ⟨digits M G i,fun z => ?_⟩
    simpa only [num_val] using (X_mem (i := i) (z := z) hG)
  · intro l R x l' R' t v
    obtain ⟨k,m⟩ := describe_common hG ((describes_iff d).mp t) ((describes_iff d).mp v)
    exact ⟨k,(describes_iff d).mpr m⟩
  · intro l R x y w t
    obtain ⟨_,A,_,_,_,_,i⟩ := line_data d t
    exact (order_label L₀ A i).1

end Descriptions

/-! ## Step 3. Shortest descriptions and comparison inside the symmetric model -/

namespace Inside
open Shared.Collection Shared.Coordinates Tickets Descriptions

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}

/-! Definability from now on is inside the symmetric model. For
this part M denotes any transitive ZF model containing the table. -/

abbrev Valid (r : ℕ) (T Y : M) := Story r T.1 Y.1
def Link (T l R x y w : M) := Edge T.1 l.1 R.1 x.1 y.1 w.1
def Has (T l R x : M) := Shows T.1 l.1 R.1 x.1

omit [M ⊨ Theory.zf] in
lemma components {l R x y w : ZFSet.{u}} (h : Edge T.1 l R x y w) :
    l ∈ M ∧ R ∈ M ∧ x ∈ M ∧ y ∈ M ∧ w ∈ M := by
  obtain ⟨i,j⟩ := comp_mem (z := T) h
  have pair_parts {a b : ZFSet.{u}} (m : pair a b ∈ M) : a ∈ M ∧ b ∈ M := by
    have t : ({a,b} : ZFSet.{u}) ∈ M :=
      tr.mem_trans (show ({a,b} : ZFSet.{u}) ∈ pair a b by simp [pair]) m
    exact ⟨tr.mem_trans (by simp) t,tr.mem_trans (by simp) t⟩
  obtain ⟨k,t⟩ := pair_parts j
  obtain ⟨d,f⟩ := pair_parts t
  obtain ⟨v,u⟩ := pair_parts f
  exact ⟨i,k,d,u,v⟩

omit [M ⊨ Theory.zf] in
lemma has_iff : Has T l R x ↔ ∃ y w, Link T l R x y w := by
  constructor
  · rintro ⟨y,w,h⟩
    obtain ⟨_,_,_,i,j⟩ := components (T := T) h
    exact ⟨⟨y,i⟩,⟨w,j⟩,h⟩
  · rintro ⟨y,w,h⟩; exact ⟨_,_,h⟩

omit [M ⊨ Theory.zf] in
lemma internalize {l R x : ZFSet.{u}} (h : Shows T.1 l R x) : l ∈ M ∧ R ∈ M ∧ x ∈ M := by
  obtain ⟨y,w,k⟩ := h
  obtain ⟨i,j,a,_⟩ := components (T := T) k
  exact ⟨i,j,a⟩

lemma dfLink (T : M) {a b c d e : (α → M) → M} (i : DfbF Set.univ a)
    (j : DfbF Set.univ b) (k : DfbF Set.univ c) (u : DfbF Set.univ d) (v : DfbF Set.univ e) :
    Dfb Set.univ fun w => Link T (a w) (b w) (c w) (d w) (e w) := by
  change Dfb Set.univ fun w =>
    (pr (a w) (pr (b w) (pr (c w) (pr (e w) (d w))))).1 ∈ T.1
  exact .mem (.pr i (.pr j (.pr k (.pr v u)))) (.const (Set.mem_univ _))

lemma dfHas (T : M) {a b c : (α → M) → M} (i : DfbF Set.univ a)
    (j : DfbF Set.univ b) (k : DfbF Set.univ c) :
    Dfb Set.univ fun w => Has T (a w) (b w) (c w) := by
  refine Dfb.comp₃ (p := Has T) ?_ i j k
  refine Dfb.congr (p := fun v => ∃ y w, Link T (v 0) (v 1) (v 2) y w) ?_ (fun _ => has_iff)
  dfb [dfLink T ?_ ?_ ?_ ?_ ?_]

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma link_ord (v : Valid r T Y) (h : Link T l R x y w) : w.1.IsOrdinal := v.label h
omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma has_ord (v : Valid r T Y) (h : Has T l R x) : l.1.IsOrdinal := v.ord h
omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma has_fin (v : Valid r T Y) (h : Has T l R x) : (R.1 : Set ZFSet.{u}).Finite := v.finite h

omit [M ⊨ Theory.zf] in
lemma exists_has (v : Valid r T Y) (h : x.1 ∈ Y.1) : ∃ l R, Has T l R x := by
  obtain ⟨l,R,e⟩ := v.cover _ h
  obtain ⟨i,j,_⟩ := internalize (T := T) e
  exact ⟨⟨l,i⟩,⟨R,j⟩,e⟩

omit [M ⊨ Theory.zf] in
lemma has_common (v : Valid r T Y) (h : Has T l R x) (t : Has T a S x) :
    ∃ b c : M, Has T b c x ∧ c.1 = R.1 ∩ S.1 := by
  obtain ⟨k,e⟩ := v.common h t
  obtain ⟨i,j,_⟩ := internalize (T := T) e
  exact ⟨⟨k,i⟩,⟨_,j⟩,e,rfl⟩

omit [M ⊨ Theory.zf] in
lemma frame (v : Valid r T Y) (h : Has T l R x) :
    Affine r (Has T l R) (Link T l R) := by
  obtain ⟨W,inst,⟨f⟩⟩ := v.space h
  let F (a : W) : M := ⟨f.atPoint a,(internalize (T := T) ((f.covers _).mpr ⟨a,rfl⟩)).2.2⟩
  refine ⟨W,inst,⟨⟨f.finite,f.exponent,F,?_,?_,(fun d w => f.code d w.1),?_,?_,?_⟩⟩⟩
  · exact fun _ _ e => f.inj (congrArg Subtype.val e)
  · intro a
    exact (f.covers _).trans (exists_congr fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  · intro d
    obtain ⟨l',u⟩ := f.allCodes d
    have t := (f.step 0 d l').mpr (by rwa [sub_zero])
    exact ⟨⟨l',(components (T := T) t).2.2.2.2⟩,u⟩
  · exact fun _ _ _ a b => f.single _ _ _ a b
  · exact fun _ _ _ => f.step _ _ _

end Inside

namespace Shortest
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}

def count (x : M) := (x.1 : Set ZFSet.{u}).ncard

def Fewer (a b : M) :=
  ∃ k l : M, k.1 ∈ (om : M).1 ∧ l.1 ∈ (om : M).1 ∧ SizeIn a k ∧ SizeIn b l ∧ k.1 ∈ l.1

lemma dfFewer {x y : (α → M) → M} (h : DfbF Set.univ x) (t : DfbF Set.univ y) :
    Dfb Set.univ fun v => Fewer (x v) (y v) := by
  refine Dfb.comp₂ (p := Fewer) ?_ h t
  unfold Fewer; dfb [dfb_SizeIn ?_ ?_,DfbF.const (Set.mem_univ _)]

lemma fewer_iff (i : (a.1 : Set ZFSet.{u}).Finite) (j : (b.1 : Set ZFSet.{u}).Finite) :
    Fewer a b ↔ count a < count b := by
  constructor
  · rintro ⟨k,l,m,n,h,t,e⟩
    obtain ⟨u,rfl⟩ := mem_om.mp m
    obtain ⟨v,rfl⟩ := mem_om.mp n
    obtain ⟨w,z,eq⟩ := mem_num.mp e
    unfold count; rw [(sizeIn_iff.mp h).2,(sizeIn_iff.mp t).2,num_inj eq]; exact z
  · intro l
    exact ⟨num (count a),num (count b),mem_om.mpr ⟨_,rfl⟩,mem_om.mpr ⟨_,rfl⟩,
      sizeIn_iff.mpr ⟨i,rfl⟩,sizeIn_iff.mpr ⟨j,rfl⟩,mem_num.mpr ⟨_,l,rfl⟩⟩

def Key (T x l R : M) := Has T l R x ∧ ∀ b S, Has T b S x →
  ¬ Fewer S R ∧ (S = R → b.1 ∉ l.1)

lemma dfKey (T : M) {a b c : (α → M) → M} (i : DfbF Set.univ a)
    (j : DfbF Set.univ b) (k : DfbF Set.univ c) :
    Dfb Set.univ fun w => Key T (a w) (b w) (c w) := by
  refine Dfb.comp₃ (p := Key T) ?_ i j k
  unfold Key
  dfb [dfHas T ?_ ?_ ?_,dfFewer ?_ ?_]

lemma least {β : Type*} [LT β] [WellFoundedLT β] {P : α → Prop} (f : α → β)
    (w : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → ¬ f b < f a := by
  let s := {x | ∃ a, P a ∧ f a = x}
  have t : s.Nonempty := by obtain ⟨a,u⟩ := w; exact ⟨_,a,u,rfl⟩
  obtain ⟨a,u,e⟩ := WellFounded.min_mem wellFounded_lt s t
  exact ⟨a,u,fun b k => by rw [e]; exact WellFounded.not_lt_min wellFounded_lt s ⟨b,k,rfl⟩⟩

lemma key_exists (v : Valid r T Y) (m : x.1 ∈ Y.1) : ∃ l R, Key T x l R := by
  obtain ⟨R,t,u⟩ := least (P := fun R => ∃ a, Has T a R x) count
    (by obtain ⟨l,R,h⟩ := exists_has v m; exact ⟨R,l,h⟩)
  obtain ⟨l,i,j⟩ := least (fun l : M => rank l.1) t
  refine ⟨l,R,i,fun b S s => ⟨?_,?_⟩⟩
  · rw [fewer_iff (has_fin v s) (has_fin v i)]; exact u S ⟨b,s⟩
  · rintro rfl e; exact j b s (rank_lt_of_mem e)

lemma key_unique (v : Valid r T Y) (h : Key T x l R) (k : Key T x a S) :
    l = a ∧ R = S := by
  obtain ⟨b,c,t,u⟩ := has_common v h.1 k.1
  have E {j D : M} (w : Key T x j D) (s : c.1 ⊆ D.1) : c = D := by
    have d := (w.2 b c t).1
    rw [fewer_iff (has_fin v t) (has_fin v w.1)] at d
    have e : (c.1 : Set ZFSet.{u}) = D.1 :=
      Set.eq_of_subset_of_ncard_le s (not_lt.mp d) (has_fin v w.1)
    exact Subtype.ext (SetLike.coe_injective e)
  have w : R = S := (E h (by rw [u]; exact fun _ m => (ZFSet.mem_inter.mp m).1)).symm.trans
    (E k (by rw [u]; exact fun _ m => (ZFSet.mem_inter.mp m).2))
  refine ⟨Subtype.ext ?_,w⟩
  exact ((has_ord v h.1).mem_trichotomous (has_ord v k.1) |>.resolve_left
    ((k.2 l R h.1).2 w)).resolve_right ((h.2 a S k.1).2 w.symm)

end Shortest

namespace RowOrder
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside Shortest Shared.Earlier
open Cells

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}

def Ord (x : M) := x.1.IsOrdinal
def In (x y : M) := x.1 ∈ y.1
def NatPos (x : M) := x.1 ∈ (om : M).1
def Row (x : M) := Binary x.1
def ZeroBit (x i : M) := NatPos i ∧ (pr i zero).1 ∈ x.1
def RowLT (x y : M) := Before In (ZeroBit x) (ZeroBit y)
def SortedLT (x y : M) := Before (RowLT (M := M)) (fun i => i.1 ∈ x.1) (fun i => i.1 ∈ y.1)
def Mark (R : M) := (R.1 : Set ZFSet.{u}).Finite ∧ ∀ z : M, z.1 ∈ R.1 → Row z

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma mark_of (v : Valid r T Y) (h : Has T l R x) : Mark R :=
  ⟨v.finite h,fun _ m => v.rows h _ m⟩

lemma dfRowLT {x y : (α → M) → M} (h : DfbF Set.univ x) (t : DfbF Set.univ y) :
    Dfb Set.univ fun v => RowLT (x v) (y v) := by
  refine Dfb.comp₂ (p := RowLT) ?_ h t
  unfold RowLT Before ZeroBit NatPos In; dfb [DfbF.const (Set.mem_univ _)]

lemma dfSort {x y : (α → M) → M} (h : DfbF Set.univ x) (t : DfbF Set.univ y) :
    Dfb Set.univ fun v => SortedLT (x v) (y v) := by
  refine Dfb.comp₂ (p := SortedLT) ?_ h t
  unfold SortedLT Before; dfb [dfRowLT ?_ ?_]

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma ord_strict : Strict (Ord (M := M)) In where
  irrefl _ _ := fun e => lt_irrefl _ (rank_lt_of_mem e)
  trans := fun _ _ i h t => IsOrdinal.mem_trans i h t
  total := fun i j h t => Subtype.ext (((IsOrdinal.mem_trichotomous i j).resolve_left h).resolve_right t)

lemma pos_ord (h : NatPos x) : Ord x := by
  obtain ⟨n,rfl⟩ := mem_om.mp h
  unfold Ord; rw [num_val]; exact ZFSet.isOrdinal_toZFSet _

lemma pos_strict : Strict (NatPos (M := M)) In where
  irrefl a i := ord_strict.irrefl a (pos_ord i)
  trans i j k := ord_strict.trans (pos_ord i) (pos_ord j) (pos_ord k)
  total i j := ord_strict.total (pos_ord i) (pos_ord j)

lemma data_of_row (w : Row x) : ∃ f : ℕ → Bit, ∀ z, z ∈ x.1 ↔
    ∃ n : ℕ, pair (num n : M).1 (num (f n).val : M).1 = z := by
  obtain ⟨f,u⟩ := w
  exact ⟨f,by simpa only [num_val] using u⟩

lemma at_zero {f : ℕ → Bit} (h : ∀ z, z ∈ x.1 ↔
    ∃ n : ℕ, pair (num n : M).1 (num (f n).val : M).1 = z) :
    ZeroBit x (num n) ↔ f n = 0 := by
  constructor
  · intro l
    obtain ⟨k,w⟩ := (h _).mp l.2
    obtain ⟨i,j⟩ := pair_inj.mp w
    obtain rfl : k = n := num_inj (M := M) (Subtype.ext i)
    exact Fin.ext (num_inj (M := M) (Subtype.ext j))
  · intro w
    exact ⟨mem_om.mpr ⟨_,rfl⟩,(h _).mpr ⟨n,by rw [w]; rfl⟩⟩

lemma row_ext (i : Row x) (j : Row y) (t : ∀ a, ZeroBit x a ↔ ZeroBit y a) : x = y := by
  obtain ⟨f,u⟩ := data_of_row i
  obtain ⟨g,v⟩ := data_of_row j
  have E : f = g := by
    funext n
    have e := (at_zero (n := n) u).symm.trans ((t _).trans (at_zero v))
    exact (show ∀ a b : Bit, (a = 0 ↔ b = 0) → a = b by decide) _ _ e
  subst g; exact Subtype.ext (ZFSet.ext fun z => (u z).trans (v z).symm)

lemma row_strict : Strict (Row (M := M)) RowLT where
  irrefl _ _ := before_irrefl _ _
  trans _ _ _ := before_trans pos_strict (fun _ m => m.1) (fun _ m => m.1) (fun _ m => m.1)
  total := by
    intro x y i j h t
    refine row_ext i j (before_total h t ?_)
    intro w
    obtain ⟨a,u,v⟩ := least (P := fun z => z ∈ Disagrees (ZeroBit x) (ZeroBit y))
      (fun z : M => rank z.1) w
    exact ⟨a,u,fun b k l => v b k (rank_lt_of_mem l)⟩

lemma mark_strict : Strict (Mark (M := M)) SortedLT where
  irrefl _ _ := before_irrefl _ _
  trans i j k := before_trans row_strict i.2 j.2 k.2
  total := by
    intro x y i j h t
    refine ext_iff'.mpr (before_total h t ?_)
    let S := Disagrees (fun z : M => z.1 ∈ x.1) (fun z => z.1 ∈ y.1)
    have u (a : M) (m : a ∈ S) : a.1 ∈ x.1 ∨ a.1 ∈ y.1 := by
      by_contra v
      exact m ⟨fun e => (v (.inl e)).elim,fun e => (v (.inr e)).elim⟩
    have f : S.Finite := ((i.1.union j.1).preimage
      (f := fun z : M => z.1) Subtype.val_injective.injOn).subset (fun _ m => u _ m)
    exact fun w => row_strict.minimal f w (fun z m => (u z m).elim (i.2 z) (j.2 z))

end RowOrder

namespace Compare
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside Shortest Shared.Earlier
open RowOrder

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}

def Lower (l R a S : M) := Fewer R S ∨
  (¬ Fewer S R ∧ (SortedLT R S ∨ (R = S ∧ l.1 ∈ a.1)))

lemma dfLower {x y z w : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) (u : DfbF Set.univ w) :
    Dfb Set.univ fun v => Lower (x v) (y v) (z v) (w v) := by
  refine rel4 (Q := Lower) ?_ i j k u
  unfold Lower; dfb [dfFewer ?_ ?_,dfSort ?_ ?_]

def Suitable (a : M × M) := Ord a.1 ∧ Mark a.2

lemma suitable (v : Valid r T Y) (k : Key T x l R) : Suitable (l,R) :=
  ⟨has_ord v k.1,mark_of v k.1⟩

lemma lower_iff (i : Mark R) (j : Mark S) :
    Lower l R a S ↔ count R < count S ∨
      (count R = count S ∧ (SortedLT R S ∨ (R = S ∧ l.1 ∈ a.1))) := by
  rw [Lower,fewer_iff i.1 j.1,fewer_iff j.1 i.1]
  rcases lt_trichotomy (count R) (count S) with h|h|h
  · exact iff_of_true (.inl h) (.inl h)
  · simp [h]
  · simp [h,ne_of_gt h,not_lt.mpr h.le]

lemma lower_strict : Strict (Suitable (M := M)) (fun a b => Lower a.1 a.2 b.1 b.2) := by
  have n : Strict (fun _ : ℕ => True) (· < ·) :=
    ⟨fun _ _ => lt_irrefl _,fun _ _ _ a b => lt_trans a b,
     fun _ _ i j => le_antisymm (not_lt.mp j) (not_lt.mp i)⟩
  have u := combine n (combine (mark_strict (M := M)) (ord_strict (M := M)))
  let f (z : M × M) := (count z.2,z.2,z.1)
  have ok (a : M × M) (i : Suitable a) : True ∧ Mark (f a).2.1 ∧ Ord (f a).2.2 := ⟨trivial,i.2,i.1⟩
  constructor
  · intro a i t
    exact u.irrefl (f a) (ok a i) ((lower_iff i.2 i.2).mp t)
  · intro a b c i j k h t
    exact (lower_iff i.2 k.2).mpr (u.trans (ok a i) (ok b j) (ok c k)
      ((lower_iff i.2 j.2).mp h) ((lower_iff j.2 k.2).mp t))
  · intro a b i j h t
    have e : f a = f b := u.total (ok a i) (ok b j)
      (fun p => h ((lower_iff i.2 j.2).mpr p)) (fun p => t ((lower_iff j.2 i.2).mpr p))
    exact Prod.ext (congrArg (fun z => z.2.2) e) (congrArg (fun z => z.2.1) e)

end Compare

/-! ## Taking the first class of admissible size -/

namespace Partition
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside Shortest Shared.Earlier
open RowOrder Compare Shared.Quantifiers

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}
variable {Q U : M}

def Block (T S l R Q : M) := ∀ y : M, y.1 ∈ Q.1 ↔ y.1 ∈ S.1 ∧ Key T y l R

def Accept (r m : ℕ) (T S l R : M) := ∃ Q : M, Block T S l R Q ∧ Eligible r m Q

def First (r m : ℕ) (T S l R : M) := Accept r m T S l R ∧
  ∀ a b, Accept r m T S a b → ¬Lower a b l R

lemma dfBlock (T : M) {x y z w : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) (u : DfbF Set.univ w) :
    Dfb Set.univ fun v => Block T (x v) (y v) (z v) (w v) := by
  refine rel4 (Q := Block T) ?_ i j k u
  unfold Block; dfb [dfKey T ?_ ?_ ?_]

lemma dfAccept (r m : ℕ) (T : M) {x y z : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) :
    Dfb Set.univ fun v => Accept r m T (x v) (y v) (z v) := by
  refine Dfb.comp₃ (p := Accept r m T) ?_ i j k
  unfold Accept; dfb [dfBlock T ?_ ?_ ?_ ?_,dfElig r m ?_]

lemma dfFirst (r m : ℕ) (T : M) {x y z : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) (k : DfbF Set.univ z) :
    Dfb Set.univ fun v => First r m T (x v) (y v) (z v) := by
  refine Dfb.comp₃ (p := First r m T) ?_ i j k
  unfold First; dfb [dfAccept r m T ?_ ?_ ?_,dfLower ?_ ?_ ?_ ?_]

lemma block_exists (T S l R : M) : ∃ Q, Block T S l R Q :=
  separate (p := fun y => Key T y l R) (by dfb [dfKey T ?_ ?_ ?_,DfbF.const (Set.mem_univ _)]) S

lemma block_unique (h : Block T S l R Q) (t : Block T S l R U) : Q = U :=
  ext_iff'.mpr fun x => (h x).trans (t x).symm

lemma nonempty (t : Eligible r m Q) : ∃ y : M, y.1 ∈ Q.1 := by
  obtain ⟨i,_,h⟩ := eligible.mp t
  obtain ⟨y,u⟩ := (Set.ncard_pos i).mp (Nat.pos_of_ne_zero (fun e => h (e.symm ▸ dvd_zero _)))
  exact ⟨el u,u⟩

lemma accepted (h : Accept r m T S l R) : ∃ y : M, y.1 ∈ S.1 ∧ Key T y l R := by
  obtain ⟨Q,t,v⟩ := h
  obtain ⟨x,u⟩ := nonempty v
  exact ⟨x,(t _).mp u⟩

lemma first_unique (v : Valid r T Y) (i : First r m T S l R) (j : First r m T S a b) :
    l = a ∧ R = b := by
  obtain ⟨_,_,u⟩ := accepted i.1
  obtain ⟨_,_,w⟩ := accepted j.1
  exact Prod.mk.inj (lower_strict.total (suitable v u) (suitable v w)
    (j.2 _ _ i.1) (i.2 _ _ j.1))

lemma first_exists (v : Valid r T Y) (d : ¬r ∣ m) (t : SizeIn S (num m)) (s : S.1 ⊆ Y.1) :
    ∃ l R, First r m T S l R := by
  classical
  obtain ⟨i,e⟩ := sizeIn_iff.mp t
  obtain ⟨f,w⟩ := finite_inside i
  let A := f.toFinset
  have E : A.card = m := (Set.ncard_eq_toFinset_card _ f).symm.trans (w.trans e)
  have EA (x : M) : x ∈ A ↔ x.1 ∈ S.1 := f.mem_toFinset
  have K (x : M) : ∃ b : M × M, x.1 ∈ S.1 → Key T x b.1 b.2 := by
    by_cases h : x.1 ∈ S.1
    · obtain ⟨l,R,k⟩ := key_exists v (s h); exact ⟨(l,R),fun _ => k⟩
    · exact ⟨(zero,zero),fun m => (h m).elim⟩
  choose L hv using K
  let P (b : M × M) := Accept r m T S b.1 b.2
  have fm : {b | P b}.Finite := by
    apply (A.image L).finite_toSet.subset
    intro b h
    obtain ⟨x,m,k⟩ := accepted h
    have q := key_unique v (hv x m) k
    exact Finset.mem_image.mpr ⟨x,(EA _).mpr m,Prod.ext q.1 q.2⟩
  have ex : {b | P b}.Nonempty := by
    by_contra v'
    apply d
    rw [← E,Finset.card_eq_sum_card_image L A]
    refine Finset.dvd_sum fun b _ => ?_
    obtain ⟨Q,c⟩ := block_exists T S b.1 b.2
    have eq : setOfM Q = (↑(A.filter fun x => L x = b) : Set M) := by
      ext x
      simp only [setOfM,Set.mem_ofPred_eq,c x,Finset.mem_coe,Finset.mem_filter,EA]
      refine and_congr_right fun h => ?_
      constructor
      · intro l
        have j := key_unique v (hv x h) l; exact Prod.ext j.1 j.2
      · rintro rfl; exact hv x h
    have sub : (Q.1 : Set ZFSet.{u}) ⊆ (S.1 : Set ZFSet.{u}) := fun _ h => ((c (el h)).mp h).1
    have qf := i.subset sub
    have eq' := (finite_inside qf).2
    rw [eq,Set.ncard_coe_finset] at eq'
    rw [eq']
    by_contra t'
    exact v' ⟨b,Q,c,eligible.mpr ⟨qf,(Set.ncard_le_ncard sub i).trans_eq e,t'⟩⟩
  obtain ⟨b,u,k⟩ := lower_strict.minimal fm ex (by
    intro b m; obtain ⟨_,_,i'⟩ := accepted m; exact suitable v i')
  exact ⟨_,_,u,fun x y h => k (x,y) h⟩

end Partition

/-! ## Step 5. The centre of gravity without a distinguished origin -/

namespace Centres
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside Shortest Shared.Earlier
open RowOrder Compare Shared.Quantifiers

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}
variable {Q U : M}

/-- The sum of the vectors from c to the candidates is zero. Read
the vectors by their labels and add them by following a closed path.
For each fixed n this uses only finitely many variables and uses no
coordinates in its definition. -/
def Loop (n : ℕ) (T l R Q c : M) :=
  Has T l R c ∧ ∃ f : Fin n → M, ∃ z : Fin (n+1) → M,
    (∀ y : M, y.1 ∈ Q.1 ↔ ∃ i, f i = y) ∧ (∀ i j, f i = f j → i = j) ∧
    (∀ i, Has T l R (z i)) ∧ z 0 = c ∧ z (Fin.last n) = c ∧
    ∀ i : Fin n, ∃ w : M, Link T l R c (f i) w ∧ Link T l R (z i.castSucc) (z i.succ) w

def Centre (m : ℕ) (T l R Q c : M) :=
  ∃ n : Fin (m+1), SizeIn Q (num n.val) ∧ Loop n.val T l R Q c

lemma dfLoop (n : ℕ) (T : M) {a b d e : (α → M) → M} (i : DfbF Set.univ a)
    (j : DfbF Set.univ b) (k : DfbF Set.univ d) (u : DfbF Set.univ e) :
    Dfb Set.univ fun v => Loop n T (a v) (b v) (d v) (e v) := by
  refine rel4 (Q := Loop n T) ?_ i j k u
  unfold Loop
  refine .and (dfHas T (.proj _) (.proj _) (.proj _)) ?_
  apply tupleEx
  apply tupleEx
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
  · refine .all (.iff (.mem (.proj _) (.proj _)) ?_)
    apply finiteEx; intro t; exact .eq (.proj _) (.proj _)
  · apply finiteAll; intro t; apply finiteAll; intro v
    exact .imp (.eq (.proj _) (.proj _)) (.const _)
  · apply finiteAll; intro t
    exact dfHas T (.proj _) (.proj _) (.proj _)
  · exact .eq (.proj _) (.proj _)
  · exact .eq (.proj _) (.proj _)
  · apply finiteAll; intro t
    exact .ex (.and (dfLink T (.proj _) (.proj _) (.proj _) (.proj _) (.proj _))
      (dfLink T (.proj _) (.proj _) (.proj _) (.proj _) (.proj _)))

lemma dfCentre (m : ℕ) (T : M) {a b d e : (α → M) → M} (i : DfbF Set.univ a)
    (j : DfbF Set.univ b) (k : DfbF Set.univ d) (u : DfbF Set.univ e) :
    Dfb Set.univ fun v => Centre m T (a v) (b v) (d v) (e v) := by
  unfold Centre
  apply finiteEx; intro n
  exact .and (dfSize k n.val) (dfLoop n.val T i j k u)

lemma centre_iff (v : Eligible r m Q) :
    Centre m T l R Q c ↔ Loop (count Q) T l R Q c := by
  obtain ⟨i,u,_⟩ := eligible.mp v
  constructor
  · rintro ⟨n,k,t⟩
    rwa [show count Q = n.val from (sizeIn_iff.mp k).2]
  · exact fun h => ⟨⟨count Q,Nat.lt_succ_of_le u⟩,sizeIn_iff.mpr ⟨i,rfl⟩,h⟩

end Centres

namespace Mean
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside Shortest Shared.Earlier
open RowOrder Compare Shared.Quantifiers Centres

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}
variable {Q U : M}
variable {W : Type} [AddCommGroup W]

/-- Division by the number of points when the characteristic does
not divide that number. -/
lemma unique_mean (pr : r.Prime) (ex : ∀ a : W, r • a = 0) (h : ¬ r ∣ n) (s : W) :
    ∃! a : W, n • a = s := by
  let _ : Fact r.Prime := ⟨pr⟩
  let _ : Module (ZMod r) W := AddCommGroup.zmodModule ex
  have t : (n : ZMod r) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr h
  refine ⟨(n : ZMod r)⁻¹ • s,?_,?_⟩
  · dsimp only; rw [← Nat.cast_smul_eq_nsmul (ZMod r),smul_inv_smul₀ t]
  · intro b e
    rw [← e,← Nat.cast_smul_eq_nsmul (ZMod r),inv_smul_smul₀ t]

lemma telescopes (z : Fin (n+1) → W) (h : z 0 = z (Fin.last n)) :
    ∑ i : Fin n, (z i.succ - z i.castSucc) = 0 := by
  have q := (Fin.sum_univ_succ z).symm.trans (Fin.sum_univ_castSucc z)
  rw [h,add_comm] at q
  exact (Finset.sum_sub_distrib _ _).trans (sub_eq_zero.mpr (add_right_cancel q))

lemma walk (f : Fin n → W) (a : W) (h : ∑ i, f i = 0) :
    ∃ z : Fin (n+1) → W, z 0 = a ∧ z (Fin.last n) = a ∧
      ∀ i : Fin n, z i.succ - z i.castSucc = f i := by
  let t (j : ℕ) := if h : j < n then f ⟨j,h⟩ else 0
  let z (i : Fin (n+1)) := a + ∑ j ∈ Finset.range i.val, t j
  have s : ∑ j ∈ Finset.range n, t j = 0 := (Finset.sum_fin_eq_sum_range f).symm.trans h
  refine ⟨z,by simp [z],by simp [z,s],?_⟩
  intro i
  simp only [z,Fin.val_succ,Fin.val_castSucc,Finset.sum_range_succ]
  rw [← add_assoc,add_sub_cancel_left]
  simp [t]

lemma enum {A : Finset α} (e : A.card = n) :
    ∃ f : Fin n → α, (∀ a, a ∈ A ↔ ∃ i, f i = a) ∧ Function.Injective f := by
  let w := (Finset.equivFinOfCardEq e).symm
  exact ⟨fun i => (w i).val,fun a => ⟨fun v => by
    obtain ⟨i,o⟩ := w.surjective ⟨a,v⟩; exact ⟨i,congrArg Subtype.val o⟩,
    by rintro ⟨i,rfl⟩; exact (w i).property⟩,Subtype.val_injective.comp w.injective⟩

lemma sum_enum {A : Finset α} {f : Fin n → α}
    (h : ∀ a, a ∈ A ↔ ∃ i, f i = a) (k : Function.Injective f) (g : α → W) :
    ∑ i, g (f i) = ∑ a ∈ A, g a :=
  Finset.sum_bij (fun i _ => f i) (fun i _ => (h _).mpr ⟨i,rfl⟩)
    (fun _ _ _ _ e => k e) (by intro a v; obtain ⟨i,rfl⟩ := (h a).mp v; exact ⟨i,by simp,rfl⟩)
    (fun _ _ => rfl)

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma chart (F : Frame r (Has T l R) (Link T l R) W) :
    ∃ k : M → W, (∀ x, Has T l R x → F.atPoint (k x) = x) ∧ ∀ v, k (F.atPoint v) = v := by
  classical
  let k (x : M) := if h : Has T l R x then ((F.covers x).mp h).choose else 0
  have e (x : M) (h : Has T l R x) : F.atPoint (k x) = x := by
    rw [show k x = _ from dite_eq_left h]; exact ((F.covers x).mp h).choose_spec
  exact ⟨k,e,fun v => F.inj (e _ ((F.covers _).mpr ⟨v,rfl⟩))⟩

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma loop_eq (F : Frame r (Has T l R) (Link T l R) W) (k : M → W)
    (e : ∀ x, Has T l R x → F.atPoint (k x) = x)
    (A : Finset M) (hA : ∀ x : M, x ∈ A ↔ x.1 ∈ Q.1)
    (s : ∀ x : M, x.1 ∈ Q.1 → Has T l R x) (t : A.card = n) (v : W) :
    Loop n T l R Q (F.atPoint v) ↔ n • v = ∑ x ∈ A, k x := by
  constructor
  · rintro ⟨_,f,z,hf,inj,hz,b,d,o⟩
    have step (i : Fin n) : k (z i.succ) - k (z i.castSucc) = k (f i) - v := by
      obtain ⟨w,j,l'⟩ := o i
      have j' := (F.step v (k (f i)) w).mp (by rw [e _ (s _ ((hf _).mpr ⟨i,rfl⟩))]; exact j)
      have t' := (F.step (k (z i.castSucc)) (k (z i.succ)) w).mp
        (by rw [e _ (hz _),e _ (hz _)]; exact l')
      exact F.single _ _ _ t' j'
    have h := telescopes (fun i => k (z i)) (by rw [b,d])
    simp only [step,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h
    rw [← sum_enum (fun x => (hA x).trans (hf x)) (show Function.Injective f from fun _ _ => inj _ _) k]
    exact (sub_eq_zero.mp h).symm
  · intro o
    obtain ⟨f,hf,inj⟩ := enum t
    have b : ∑ i, (k (f i) - v) = 0 := by
      rw [Finset.sum_sub_distrib,sum_enum hf inj k,Finset.sum_const,Finset.card_univ,Fintype.card_fin,o,
        sub_self]
    obtain ⟨z,j,d,a⟩ := walk _ v b
    refine ⟨(F.covers _).mpr ⟨v,rfl⟩,f,fun i => F.atPoint (z i),
      fun x => (hA x).symm.trans (hf x),fun _ _ l => inj l,
      fun i => (F.covers _).mpr ⟨_,rfl⟩,congrArg _ j,congrArg _ d,?_⟩
    intro i
    obtain ⟨w,m⟩ := F.allCodes (k (f i)-v)
    have h := (F.step _ _ _).mpr m
    rw [e _ (s _ ((hA _).mp ((hf _).mpr ⟨i,rfl⟩)))] at h
    exact ⟨w,h,(F.step _ _ _).mpr (by rw [a i]; exact m)⟩

/-- The intrinsic equation determines exactly one centre, hence does
not depend on the choice of origin or on the listing of Q. -/
lemma unique_centre (hr : r.Prime) (F : Frame r (Has T l R) (Link T l R) W)
    (v : Eligible r m Q) (s : ∀ x : M, x.1 ∈ Q.1 → Has T l R x) :
    ∃! c, Centre m T l R Q c := by
  obtain ⟨i,_,h⟩ := eligible.mp v
  obtain ⟨f,e⟩ := finite_inside i
  obtain ⟨k,w,_⟩ := chart F
  have E : f.toFinset.card = count Q := (Set.ncard_eq_toFinset_card _ f).symm.trans e
  have B (a : W) := (centre_iff (T := T) (l := l) (R := R) (c := F.atPoint a) v).trans
    (loop_eq F k w f.toFinset (fun _ => f.mem_toFinset) s E a)
  obtain ⟨a,u,t⟩ := unique_mean hr F.exponent h (∑ x ∈ f.toFinset, k x)
  refine ⟨F.atPoint a,(B a).mpr u,fun c o => ?_⟩
  obtain ⟨b,rfl⟩ := (F.covers c).mp ((centre_iff v).mp o).1
  exact congrArg F.atPoint (t b ((B b).mp o))

end Mean

/-! ## Step 6. The choice graph -/

namespace Selection
open Shared.Collection Shared.Coordinates Tickets Descriptions Inside Shortest Shared.Earlier
open RowOrder Compare Shared.Quantifiers Centres Mean Partition

variable {T Y l R x y z w a b c S : M} {r m n : ℕ}
variable {Q U : M}
variable {W : Type} [AddCommGroup W]

/-- Take the first label taking the centre to a point of the block. -/
def Pick (m : ℕ) (T l R Q x : M) := x.1 ∈ Q.1 ∧ ∃ c w : M, Centre m T l R Q c ∧
  Link T l R c x w ∧ ∀ y b : M, y.1 ∈ Q.1 → Link T l R c y b → b.1 ∉ w.1

def Select (r m : ℕ) (T S x : M) := ∃ l R Q : M,
  First r m T S l R ∧ Block T S l R Q ∧ Pick m T l R Q x

lemma dfPick (m : ℕ) (T : M) {a b d e : (α → M) → M} (i : DfbF Set.univ a)
    (j : DfbF Set.univ b) (k : DfbF Set.univ d) (u : DfbF Set.univ e) :
    Dfb Set.univ fun v => Pick m T (a v) (b v) (d v) (e v) := by
  refine rel4 (Q := Pick m T) ?_ i j k u
  unfold Pick
  dfb [dfCentre m T ?_ ?_ ?_ ?_,dfLink T ?_ ?_ ?_ ?_ ?_]

lemma dfSelect (r m : ℕ) (T : M) {x y : (α → M) → M} (i : DfbF Set.univ x)
    (j : DfbF Set.univ y) : Dfb Set.univ fun v => Select r m T (x v) (y v) := by
  refine Dfb.comp₂ (p := Select r m T) ?_ i j
  unfold Select
  dfb [dfFirst r m T ?_ ?_ ?_,dfBlock T ?_ ?_ ?_ ?_,dfPick m T ?_ ?_ ?_ ?_]

lemma unique_pick (v : Valid r T Y) (hr : r.Prime) (u : Eligible r m Q)
    (i : ∀ x : M, x.1 ∈ Q.1 → Has T l R x) : ∃! x, Pick m T l R Q x := by
  obtain ⟨q,h⟩ := Partition.nonempty u
  obtain ⟨W,inst,⟨F⟩⟩ := frame v (i _ h)
  obtain ⟨c,b,k⟩ := unique_centre hr F u i
  have t := ((centre_iff u).mp b).1
  obtain ⟨o,rfl⟩ := (F.covers _).mp t
  let L (w : M) := ∃ x : M, x.1 ∈ Q.1 ∧ Link T l R (F.atPoint o) x w
  have a : ∃ w, L w := by
    obtain ⟨a,y⟩ := (F.covers _).mp (i _ h)
    obtain ⟨w,p⟩ := F.allCodes (a-o)
    exact ⟨w,q,h,by rw [← y]; exact (F.step _ _ _).mpr p⟩
  obtain ⟨w,⟨x,m,e⟩,s⟩ := least (P := L) (fun w : M => rank w.1) a
  refine ⟨x,⟨m,_,w,b,e,fun y z j n f => s z ⟨y,j,n⟩ (rank_lt_of_mem f)⟩,?_⟩
  rintro y ⟨j,c',w',b',e',s'⟩
  obtain rfl := k _ b'
  have eq : w' = w := Subtype.ext (((link_ord v e').mem_trichotomous (link_ord v e)
    |>.resolve_left (fun f => s w' ⟨y,j,e'⟩ (rank_lt_of_mem f))).resolve_right (s' x w m e))
  subst w'
  obtain ⟨a,rfl⟩ := (F.covers _).mp (i _ m)
  obtain ⟨a',rfl⟩ := (F.covers _).mp (i _ j)
  exact congrArg F.atPoint (sub_left_inj.mp (F.single _ _ w ((F.step _ _ _).mp e') ((F.step _ _ _).mp e)))

lemma select_unique (v : Valid r T Y) (hr : r.Prime) (d : ¬r ∣ m) (t : SizeIn S (num m))
    (s : S.1 ⊆ Y.1) : ∃! x, Select r m T S x := by
  obtain ⟨l,R,h⟩ := first_exists v d t s
  obtain ⟨Q,b,u⟩ := h.1
  obtain ⟨x,e,k⟩ := unique_pick v hr u (fun a w => ((b a).mp w).2.1)
  refine ⟨x,⟨l,R,Q,h,b,e⟩,?_⟩
  rintro y ⟨l',R',Q',h',b',e'⟩
  obtain ⟨rfl,rfl⟩ := first_unique v h' h
  obtain rfl := block_unique b' b
  exact k y e'

lemma selected (h : Select r m T S x) : x.1 ∈ S.1 := by
  obtain ⟨_,_,_,_,i,w,_⟩ := h
  exact ((i _).mp w).1

end Selection

namespace Positive
open Indices Shared.Collection Turns Bijections GroupCodes Cells Condition Extend Shared.Graphs
open Shared.Action Shared.Support Shared.Hereditary Shared.Filters Shared.Semantic Shared.Build
open Movement Rows Shared.Packages Balls Bags Rings Coherence Intersection Places Catalog Marks
open Shared.Sweep Tickets Table Shared.Coordinates Displacements Shared.Choice Descriptions
open Inside Selection

variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}
variable {g h : Gr M r} {i j : Ball r} {n : ℕ} {d e : Bit}
variable {E F : Set (Ball r)}
variable [GroundAC M]

/- In a model with a table for every Y, the finite formula for
m candidates gives a choice graph on any index set. -/
omit [GroundAC M] [NeZero r] in
lemma from_tables {m : ℕ} (hr : r.Prime) (d : ¬r ∣ m)
    (t : ∀ Y : M, ∃ T : M, Story r T.1 Y.1) : ChoiceIn M m := by
  intro I f h u
  let k := Shared.union h.values
  let Y := obj k
  obtain ⟨T,v⟩ := t Y
  let R (x y : M) := ∃ S : M, (pr x S).1 ∈ (obj h).1 ∧ Select r m T S y
  have b : Dfb Set.univ fun w : Fin 2 → M => R (w 0) (w 1) := by
    unfold R; dfb [dfSelect r m T ?_ ?_,DfbF.const (Set.mem_univ _)]
  have e (x : M) (p : x.1 ∈ I.1) (y : M) : R x y ↔ Select r m T (f x) y := by
    constructor
    · rintro ⟨S,j,o⟩; rwa [(h.application.mp j).2]
    · exact fun a => ⟨f x,h.application.mpr ⟨p,rfl⟩,a⟩
  have z (x : M) (p : x.1 ∈ I.1) : (f x).1 ⊆ Y.1 := by
    intro w m
    exact (mem_obj (h := k) (x := el m)).mpr ⟨_,⟨x,p,rfl⟩,m⟩
  obtain ⟨g,i,j⟩ := choose_defined (I := I) b (by
    intro x p
    have q := select_unique (T := T) (Y := Y) v hr d (u x p) (z x p)
    simpa only [e x p] using q)
  exact ⟨g,i,fun x p => selected ((e x p _).mp (j x p))⟩

theorem positive (hG : InG M r G) (hr : r.Prime) {m : ℕ} (d : ¬r ∣ m) :
    letI : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
    letI := ZF.models_zf (B := sys M r) hG
    ChoiceIn (N (sys M r) G) m := by
  let tr' : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
  let zf := ZF.models_zf (B := sys M r) hG
  apply from_tables hr d
  intro Y
  obtain ⟨T,w,i⟩ := get_table hG Y.2
  exact ⟨⟨T,w⟩,i⟩

end Positive

/-! ## The theorem and its two smallest prime instances -/

open Condition Movement Shared.Hereditary Rings Shared.Families Negative

variable [GroundAC M] {G : ZFSet.{u}}

/-- The model is the set of values of hereditarily symmetric names for
the Cohen order and the full ground-model group on triples. The witness
G ranges over all generics. GroundAC packages countability and the
well-ordering formulation of choice for the transitive ZF ground set. -/
theorem certificate (r : ℕ) (hr : r.Prime) :
    letI : NeZero r := ⟨hr.ne_zero⟩
    (∃ G, InG M r G) ∧ ∀ G, InG M r G →
      let D := N (sys M r) G
      D.IsTransitive ∧ D ⊨ Theory.zf ∧
      (∀ m : ℕ, 1 ≤ m → ((¬ r ∣ m) ↔ Choices D m)) ∧
      SequenceObstruction D r (T M r G) := by
  let : NeZero r := ⟨hr.ne_zero⟩
  have B := (sys M r).ground
  obtain ⟨p,h⟩ := B.nonempty
  obtain ⟨K,u,_⟩ := exists_generic B GroundAC.countable h
  refine ⟨⟨K,u⟩,fun G hG => ?_⟩
  have zf := ZF.models_zf (B := sys M r) hG
  let t : Fact (N (sys M r) G).IsTransitive := ⟨transitive _ _⟩
  refine ⟨t.out,zf,fun m _ => ?_,obstruction hG hr.one_lt⟩
  rw [choices_iff]
  exact ⟨Positive.positive hG hr,fun w d => multiples hG hr.one_lt d w⟩

/-- Two and three give the two asymmetric instances in the statement. -/
theorem pairs (v : InG M 2 G) :
    Choices (N (sys M 2) G) 3 ∧ ¬ Choices (N (sys M 2) G) 2 := by
  have t := ((certificate (M := M) 2 (by decide)).2 G v).2.2.1
  exact ⟨(t 3 (by decide)).mp (by decide),fun k => (t 2 (by decide)).mpr k (dvd_refl _)⟩

theorem triples (v : InG M 3 G) :
    Choices (N (sys M 3) G) 2 ∧ ¬ Choices (N (sys M 3) G) 3 := by
  have t := ((certificate (M := M) 3 (by decide)).2 G v).2.2.1
  exact ⟨(t 2 (by decide)).mp (by decide),fun k => (t 3 (by decide)).mpr k (dvd_refl _)⟩

end Arche.Lessons.Astra.LogicSymmetricChoice1.OnePrime
