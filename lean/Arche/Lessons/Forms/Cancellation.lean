import Mathlib
import Arche.Lessons.Forms.Reflections

namespace Arche.Lessons.Forms.Cancellation
open Reflections LinearMap Module
noncomputable section
variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A : LinearMap.BilinForm K U} {B : LinearMap.BilinForm K V} {C : LinearMap.BilinForm K W}

def orthSum (A : LinearMap.BilinForm K U) (B : LinearMap.BilinForm K V) :
    LinearMap.BilinForm K (U × V) :=
  LinearMap.mk₂ K (fun x y => A x.1 y.1 + B x.2 y.2)
    (by intros; simp; ring) (by intros; simp [mul_add])
    (by intros; simp; ring) (by intros; simp [mul_add])

lemma symSum (a : A.IsSymm) (b : B.IsSymm) : (orthSum A B).IsSymm :=
  ⟨fun x y => congrArg₂ (· + ·) (a.eq x.1 y.1) (b.eq x.2 y.2)⟩

lemma symRes (a : A.IsSymm) (S : Submodule K U) : (A.restrict S).IsSymm :=
  ⟨fun x y => a.eq x.val y.val⟩

def emptySum [Subsingleton U] : V ≃ₗ[K] U × V where
  toFun v := (0,v)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := Prod.ext (Subsingleton.elim _ _) rfl
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma orth (e : U) (v : U × V) :
    v ∈ perp (orthSum A B) (e,0) ↔ v.1 ∈ perp A e := by
  rw [Reflections.mem,Reflections.mem]
  change A e v.1 + B 0 v.2 = 0 ↔ _
  simp

def split (A : LinearMap.BilinForm K U) (B : LinearMap.BilinForm K V) (e : U) :
    (perp A e × V) ≃ₗ[K] perp (orthSum A B) (e,0) where
  toFun x := ⟨(x.1.val,x.2),(orth _ _).mpr x.1.property⟩
  invFun x := (⟨x.val.1,(orth _ _).mp x.property⟩,x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Invertible (2 : K)] [FiniteDimensional K U]

/-- lin.forms.cancellation.proof -/
theorem cancel (a : A.IsSymm) (b : B.IsSymm) (c : C.IsSymm) (nd : A.Nondegenerate)
    (T : (U × V) ≃ₗ[K] (U × W))
    (h : ∀ x, A (T x).1 (T x).1 + C (T x).2 (T x).2 = A x.1 x.1 + B x.2 x.2) :
    ∃ S : V ≃ₗ[K] W, ∀ v, C (S v) (S v) = B v v := by
  induction n : finrank K U generalizing U with
  | zero =>
    have := finrank_zero_iff.mp n
    refine ⟨emptySum.trans (T.trans emptySum.symm),fun v => ?_⟩
    change C (T (0,v)).2 (T (0,v)).2 = _
    have z := h (0,v)
    rw [show (T (0,v)).1 = 0 from Subsingleton.elim _ _] at z
    simpa using z
  | succ k ih =>
    obtain ⟨e,he⟩ := pick a nd (by omega)
    have ne : orthSum A C (e,0) (e,0) ≠ 0 := by
      change A e e + C 0 0 ≠ 0
      simpa using he
    have val : orthSum A C (T (e,0)) (T (e,0)) = orthSum A C (e,0) (e,0) := by
      change A _ _ + C _ _ = A e e + C 0 0
      simpa using h (e,0)
    obtain ⟨l,_,hl⟩ := move (symSum a c) _ _ val ne
    let F := T.trans (word l)
    have iso (x) : orthSum A C (F x) (F x) = orthSum A B x x :=
      (preserves (symSum a c) l (T x)).trans (h x)
    have fix : F (e,0) = (e,0) := hl
    let G := F.ofSubmodules _ _ (restrictIso (symSum a b) (symSum a c) F iso fix)
    let R := (split A B e).trans (G.trans (split A C e).symm)
    exact ih (symRes a _) (A.restrict_nondegenerate_orthogonal_spanSingleton nd a.isRefl he)
      R (fun x => iso (x.1.val,x.2)) (Nat.succ.inj ((dim he).trans n))


variable [FiniteDimensional K V] {P Q : Submodule K V}

omit [Invertible (2 : K)] [FiniteDimensional K V] in
lemma addValue (b : B.IsSymm) (u : P) (w : B.orthogonal P) :
    B (u.val+w.val) (u.val+w.val) = B u u + B w w := by
  have z : B u w = 0 := w.property _ u.property
  have z' : B w u = 0 := (b.eq _ _).trans z
  simp [z,z']

/-- lin.forms.extension.proof -/
theorem extend (b : B.IsSymm) (p : (B.restrict P).Nondegenerate)
    (q : (B.restrict Q).Nondegenerate) (T : P ≃ₗ[K] Q)
    (h : ∀ u, B (T u) (T u) = B u u) :
    ∃ F : V ≃ₗ[K] V, (∀ v, B (F v) (F v) = B v v) ∧ ∀ u : P, F u = T u := by
  let L := P.prodEquivOfIsCompl _ (BilinForm.isCompl_orthogonal_of_restrict_nondegenerate b.isRefl p)
  let R := Q.prodEquivOfIsCompl _ (BilinForm.isCompl_orthogonal_of_restrict_nondegenerate b.isRefl q)
  let D := (T.prodCongr (LinearEquiv.refl K (B.orthogonal Q))).trans R
  let G := L.trans D.symm
  have val (x : P × B.orthogonal Q) :
      B x.1 x.1 + B x.2 x.2 = B (D x) (D x) := by
    exact (congrArg (· + B x.2 x.2) (h x.1).symm).trans (addValue b (T x.1) x.2).symm
  have iso (x : P × B.orthogonal P) :
      B (G x).1 (G x).1 + B (G x).2 (G x).2 = B x.1 x.1 + B x.2 x.2 := by
    rw [val,show D (G x) = L x from D.apply_symm_apply _]
    exact addValue b _ _
  obtain ⟨S,hs⟩ := cancel (symRes b P) (symRes b _) (symRes b _) p G iso
  let F := L.symm.trans ((T.prodCongr S).trans R)
  have formula (u : P) (w : B.orthogonal P) :
      F (L (u,w)) = (T u).val + (S w).val := by
    unfold F
    rw [LinearEquiv.trans_apply, L.symm_apply_apply]
    rfl
  refine ⟨F,?_,?_⟩
  · intro v
    obtain ⟨⟨u,w⟩,rfl⟩ := L.surjective v
    have sw : B (S w) (S w) = B w w := hs w
    rw [formula,addValue b,h,sw]
    exact (addValue b u w).symm
  · intro u
    have eq : L (u,0) = u.val := add_zero _
    simpa [eq] using formula u 0

end
end Arche.Lessons.Forms.Cancellation
