import Mathlib

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Triangle

open PresentedGroup
noncomputable section

def rels (l m n : ℕ) : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ l, FreeGroup.of true ^ m, (FreeGroup.of false * FreeGroup.of true)^n}

abbrev T (l m n : ℕ) := PresentedGroup (rels l m n)
def a (l m n : ℕ) : T l m n := PresentedGroup.of false
def b (l m n : ℕ) : T l m n := PresentedGroup.of true

lemma rules (l m n : ℕ) :
    a l m n ^ l = 1 ∧ b l m n ^ m = 1 ∧ (a l m n * b l m n)^n = 1 := by
  have h := fun x => one_of_mem (rels := rels l m n) (x := x)
  have e := h (FreeGroup.of false ^ l) (by simp [rels])
  have f := h (FreeGroup.of true ^ m) (by simp [rels])
  have g := h ((FreeGroup.of false * FreeGroup.of true)^n) (by simp [rels])
  simp only [map_pow,map_mul] at e f g
  exact ⟨e,f,g⟩

lemma send {G : Type*} [Group G] {l m n : ℕ} (x y : G)
    (u : x ^ l = 1) (v : y ^ m = 1) (w : (x*y)^n = 1) :
    ∃ f : T l m n →* G, f (a l m n) = x ∧ f (b l m n) = y := by
  have h : ∀ r ∈ rels l m n, FreeGroup.lift (fun t => cond t y x) r = 1 := by
    simp [rels,u,v,w]
  exact ⟨toGroup h,toGroup.of h,toGroup.of h⟩

lemma fixes {l m n : ℕ} (f : T l m n →* T l m n)
    (u : f (a l m n) = a l m n) (v : f (b l m n) = b l m n) : ∀ x, f x = x := by
  have e : f = MonoidHom.id _ := PresentedGroup.ext (by rintro (_|_); exact u; exact v)
  exact DFunLike.congr_fun e

theorem cycle (l m n : ℕ) :
    ∃ e : T l m n ≃* T m n l, e (a l m n) = (a m n l * b m n l)⁻¹ ∧
      e (b l m n) = a m n l := by
  obtain ⟨p,q,r⟩ := rules m n l
  obtain ⟨u,v,w⟩ := rules l m n
  obtain ⟨f,fa,fb⟩ := send (l:=l) (m:=m) (n:=n) (a m n l * b m n l)⁻¹ (a m n l)
    (by rw [inv_pow,r,inv_one]) p (by rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,inv_pow,q,inv_one])
  obtain ⟨g,ga,gb⟩ := send (l:=m) (m:=n) (n:=l) (b l m n) (a l m n * b l m n)⁻¹
    v (by rw [inv_pow,w,inv_one]) (by rw [mul_inv_rev,mul_inv_cancel_left,inv_pow,u,inv_one])
  have i : Function.LeftInverse g f := fixes (g.comp f)
    (by simp only [MonoidHom.comp_apply,fa,map_inv,map_mul,ga,gb]; group)
    (by rw [MonoidHom.comp_apply,fb,ga])
  have j : Function.RightInverse g f := fixes (f.comp g)
    (by rw [MonoidHom.comp_apply,ga,fb])
    (by simp only [MonoidHom.comp_apply,gb,map_inv,map_mul,fa,fb]; group)
  exact ⟨MulEquiv.ofBijective f ⟨i.injective,j.surjective⟩,fa,fb⟩

theorem swap (l m n : ℕ) :
    ∃ e : T l m n ≃* T m l n, e (a l m n) = (b m l n)⁻¹ ∧ e (b l m n) = (a m l n)⁻¹ := by
  have inv (i j : ℕ) : ∃ f : T i j n →* T j i n, f (a i j n) = (b j i n)⁻¹ ∧
      f (b i j n) = (a j i n)⁻¹ := by
    obtain ⟨p,q,r⟩ := rules j i n
    exact send _ _ (by rw [inv_pow,q,inv_one]) (by rw [inv_pow,p,inv_one])
      (by rw [← mul_inv_rev,inv_pow,r,inv_one])
  obtain ⟨f,fa,fb⟩ := inv l m
  obtain ⟨g,ga,gb⟩ := inv m l
  have i : Function.LeftInverse g f := fixes (g.comp f)
    (by rw [MonoidHom.comp_apply,fa,map_inv,gb,inv_inv])
    (by rw [MonoidHom.comp_apply,fb,map_inv,ga,inv_inv])
  have j : Function.RightInverse g f := fixes (f.comp g)
    (by rw [MonoidHom.comp_apply,ga,map_inv,fb,inv_inv])
    (by rw [MonoidHom.comp_apply,gb,map_inv,fa,inv_inv])
  exact ⟨MulEquiv.ofBijective f ⟨i.injective,j.surjective⟩,fa,fb⟩

lemma tail {a b x y : ℕ} (h : List.Perm [a,b] [x,y]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have mem := h.symm.subset (show x ∈ [x,y] from by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact .inl ⟨rfl,by simpa using h.symm.cons_inv⟩
  · exact .inr ⟨rfl,by simpa using ((List.Perm.swap _ _ []).trans h).symm.cons_inv⟩

theorem rearrange (l m n i j k : ℕ) (h : List.Perm [l,m,n] [i,j,k]) :
    Nonempty (T l m n ≃* T i j k) := by
  have mem : i ∈ [l,m,n] := h.symm.subset (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  obtain ⟨c,_⟩ := cycle l m n
  obtain ⟨d,_⟩ := cycle m n l
  obtain ⟨s,_⟩ := swap l m n
  obtain ⟨t,_⟩ := swap m n l
  obtain ⟨u,_⟩ := swap n l m
  rcases mem with hi|hi|hi <;> subst i
  · rcases tail h.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨MulEquiv.refl _⟩
    · exact ⟨(c.trans d).trans u⟩
  · have e : List.Perm [m,l,n] [m,j,k] := (List.Perm.swap _ _ _).trans h
    rcases tail e.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨s⟩
    · exact ⟨c⟩
  · have e : List.Perm [n,l,m] [n,j,k] :=
      (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans h)
    rcases tail e.cons_inv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨c.trans d⟩
    · exact ⟨c.trans t⟩

theorem certificate : (type_of% cycle) ∧ (type_of% swap) ∧ (type_of% rearrange) :=
  ⟨cycle,swap,rearrange⟩

end
end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Triangle
