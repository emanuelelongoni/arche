import Arche.Lessons.Astra.GrpCrystalPatterns1.Affine
import Arche.Lessons.Astra.GrpCrystalPatterns1.Marks

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Transfer
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Arche.Lessons.Astra.GrpCrystalPatterns1.Affine Marks

variable {Γ Δ : Group2} {x y : ℂ} {n : ℕ} {k : Prop}

lemma same_paper (T : Transport Γ Δ) (e : fold Γ x = fold Γ y) :
    fold Δ (T.f x) = fold Δ (T.f y) := by
  obtain ⟨g,m,rfl⟩ := fold_eq.mp e
  exact fold_eq.mpr ⟨_,(T.φ ⟨g,m⟩).2,(T.equivariant ⟨g,m⟩ x).symm⟩

def push (T : Transport Γ Δ) : Paper Γ → Paper Δ :=
  Quotient.lift (fun x => fold Δ (T.f x)) (fun _ _ h => same_paper T (Quotient.sound h))

lemma push_fold (T : Transport Γ Δ) (x : ℂ) : push T (fold Γ x) = fold Δ (T.f x) := rfl

lemma push_cont (T : Transport Γ Δ) : Continuous (push T) := by
  rw [(fold_quot Γ).continuous_iff]
  exact (fold_quot Δ).continuous.comp T.f.continuous

def homeo (T : Transport Γ Δ) : Paper Γ ≃ₜ Paper Δ where
  toFun := push T
  invFun := push T.symm
  left_inv := by
    intro q; obtain ⟨z,rfl⟩ := fold_surj _ q
    change fold Γ (T.f.symm (T.f z)) = _
    rw [Homeomorph.symm_apply_apply]
  right_inv := by
    intro q; obtain ⟨z,rfl⟩ := fold_surj _ q
    change fold Δ (T.f (T.f.symm z)) = _
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := push_cont T
  continuous_invFun := push_cont T.symm

lemma fixed (T : Transport Γ Δ) (g : Γ) (h : (g:Motion) x = x) :
    (T.φ g:Motion) (T.f x) = T.f x := by rw [← T.equivariant,h]

lemma fixes_back (T : Transport Γ Δ) (g : Δ) (h : (g:Motion) (T.f x) = T.f x) :
    (T.φ.symm g:Motion) x = x := by
  apply T.f.injective
  rw [T.equivariant,MulEquiv.apply_symm_apply,h]

lemma centre_map (T : Transport Γ Δ) (m : Centre Γ x) : Centre Δ (T.f x) := by
  obtain ⟨g,⟨mg,s⟩,ne,p⟩ := m
  let a : Γ := ⟨g,mg⟩
  refine ⟨_,mem_half.mpr ⟨(T.φ a).2,(T.sign a).trans s⟩,?_,fixed T a p⟩
  intro e
  have d : T.φ a = 1 := Subtype.ext e
  exact ne (congrArg Subtype.val (show a = 1 from T.φ.injective (d.trans (map_one _).symm)))

lemma on_map (T : Transport Γ Δ) (m : On Γ x) : On Δ (T.f x) := by
  obtain ⟨g,h,s,p⟩ := m
  exact ⟨_,(T.φ ⟨g,h⟩).2,(T.sign ⟨g,h⟩).trans s,fixed T ⟨g,h⟩ p⟩

lemma on_iff (T : Transport Γ Δ) : On Δ (T.f x) ↔ On Γ x := by
  refine ⟨fun h => ?_,on_map T⟩
  have w : On Γ (T.f.symm (T.f x)) := on_map T.symm h
  rwa [Homeomorph.symm_apply_apply] at w

lemma order_map (T : Transport Γ Δ) (x : ℂ) :
    Count.order (half Γ) x = Count.order (half Δ) (T.f x) := by
  apply Nat.card_congr
  refine
    { toFun := fun g => ⟨_,mem_half.mpr ⟨(T.φ ⟨g.1,g.2.1.1⟩).2,
        (T.sign ⟨g.1,g.2.1.1⟩).trans g.2.1.2⟩,fixed T ⟨g.1,g.2.1.1⟩ g.2.2⟩
      invFun := fun g => ⟨_,mem_half.mpr ⟨(T.φ.symm ⟨g.1,g.2.1.1⟩).2,
        (T.symm.sign ⟨g.1,g.2.1.1⟩).trans g.2.1.2⟩,fixes_back T ⟨g.1,g.2.1.1⟩ g.2.2⟩
      left_inv := fun g => Subtype.ext (congrArg (fun v : Γ => (v:Motion)) (T.φ.symm_apply_apply ⟨g.1,g.2.1.1⟩))
      right_inv := fun g => Subtype.ext (congrArg (fun v : Δ => (v:Motion)) (T.φ.apply_symm_apply ⟨g.1,g.2.1.1⟩)) }

lemma class_map (T : Transport Γ Δ) {u : Paper Γ} (m : u ∈ Classes Γ n k) :
    homeo T u ∈ Classes Δ n k := by
  obtain ⟨x,c,t,w,rfl⟩ := m
  exact ⟨T.f x,centre_map T c,(order_map T x).symm.trans t,(on_iff T).trans w,rfl⟩

lemma class_card (T : Transport Γ Δ) (n : ℕ) (k : Prop) :
    (Classes Γ n k).ncard = (Classes Δ n k).ncard := by
  refine Set.ncard_congr (fun u _ => homeo T u) (fun _ m => class_map T m)
    (fun _ _ _ _ h => (homeo T).injective h) (fun u m => ?_)
  exact ⟨(homeo T).symm u,class_map T.symm m,(homeo T).apply_symm_apply u⟩

def mirror (T : Transport Γ Δ) (a : Mirror Γ) : Mirror Δ :=
  ⟨_,(T.φ ⟨a.1,a.2.1⟩).2,(T.sign ⟨a.1,a.2.1⟩).trans a.2.2.1,
    by obtain ⟨z,h⟩ := a.2.2.2; exact ⟨_,fixed T ⟨a.1,a.2.1⟩ h⟩⟩

lemma step (T : Transport Γ Δ) {a b : Mirror Γ} (e : Step a b) :
    Step (mirror T a) (mirror T b) := by
  rcases e with ⟨z,p,q⟩|⟨g,m,h⟩
  · exact Or.inl ⟨T.f z,fixed T ⟨a.1,a.2.1⟩ p,fixed T ⟨b.1,b.2.1⟩ q⟩
  · let t : Γ := ⟨g,m⟩
    have d : t * ⟨a.1,a.2.1⟩ * t⁻¹ = (⟨b.1,b.2.1⟩ : Γ) := Subtype.ext h
    have w := congrArg T.φ d
    rw [map_mul,map_mul,map_inv] at w
    exact Or.inr ⟨_,(T.φ t).2,congrArg (fun v : Δ => (v:Motion)) w⟩

lemma linked (T : Transport Γ Δ) {a b : Mirror Γ} (e : Relation.EqvGen Step a b) :
    border (mirror T a) = border (mirror T b) := by
  induction e with
  | rel a b h => exact step_eq (step T h)
  | refl => rfl
  | symm _ _ _ p => exact p.symm
  | trans _ _ _ _ _ p q => exact p.trans q

def pushBorder (T : Transport Γ Δ) : Border Γ → Border Δ :=
  Quotient.lift (fun a => border (mirror T a)) (fun _ _ h => linked T h)

def borders (T : Transport Γ Δ) : Border Γ ≃ Border Δ where
  toFun := pushBorder T
  invFun := pushBorder T.symm
  left_inv := by
    intro b
    induction b using Quotient.inductionOn with
    | _ a => exact congrArg border (show mirror T.symm (mirror T a) = a from
        Subtype.ext (congrArg (fun v : Γ => (v:Motion)) (T.φ.symm_apply_apply ⟨a.1,a.2.1⟩)))
  right_inv := by
    intro b
    induction b using Quotient.inductionOn with
    | _ a => exact congrArg border (show mirror T (mirror T.symm a) = a from
        Subtype.ext (congrArg (fun v : Δ => (v:Motion)) (T.φ.apply_symm_apply ⟨a.1,a.2.1⟩)))

theorem invariant (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (i : Iso Γ Δ) :
    marks Γ = marks Δ ∧ Nonempty (Paper Γ ≃ₜ Paper Δ) := by
  obtain ⟨T⟩ := transport h k i
  refine ⟨?_,⟨homeo T⟩⟩
  unfold marks
  rw [funext fun n => class_card T n False,funext fun n => class_card T n True,
    Nat.card_congr (borders T)]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Transfer
