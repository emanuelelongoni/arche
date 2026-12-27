import Arche.Lessons.Astra.FreeTietze1.Shared

namespace Arche.Lessons.Astra.FreeTietze1.ElimWords
open Shared Set
noncomputable section
open Classical

variable {A G : Type*} [Group G] {X : Set A} {R : Set (W A)} {x : A} {w u v : W A}

lemma ev_append (f : A → G) (u v : W A) : ev f (u ++ v) = ev f u * ev f v := by
  simp [ev]

lemma ev_inv (f : A → G) (w : W A) : ev f (FreeGroup.invRev w) = (ev f w)⁻¹ := by
  have e (s : W A) : ev f s = FreeGroup.lift f (FreeGroup.mk s) := FreeGroup.lift_mk.symm
  rw [e,e,← FreeGroup.inv_mk,map_inv]

lemma inv_uses (h : Uses X w) : Uses X (FreeGroup.invRev w) := by
  intro p hp
  simp only [FreeGroup.invRev,List.mem_reverse,List.mem_map] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  exact h q hq

def sub (x : A) (w : W A) (r : W A) : W A :=
  r.flatMap fun p => if p.1 = x then cond p.2 w (FreeGroup.invRev w) else [p]

lemma ev_sub (f : A → G) (x : A) (w r : W A) :
    ev f (sub x w r) = ev (fun a => if a = x then ev f w else f a) r := by
  induction r with
  | nil => simp [sub]
  | cons p r ih =>
    obtain ⟨y,b⟩ := p
    unfold sub at *
    rw [List.flatMap_cons,ev_append,ih]
    by_cases e : y = x <;> cases b <;> simp [e,ev_inv]

lemma sub_uses (hw : Uses X w) (hr : Uses (insert x X) u) : Uses X (sub x w u) := by
  intro p hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  by_cases e : q.1 = x
  · rw [ite_eq_left e] at hp
    cases b : q.2
    · rw [b] at hp; exact inv_uses hw _ hp
    · rw [b] at hp; exact hw _ hp
  · rw [ite_eq_right e,List.mem_singleton] at hp
    exact hp.symm ▸ (mem_insert_iff.mp (hr q hq)).resolve_left e

lemma same {f : A → G} (e : f x = ev f w) (r : W A) : ev f (sub x w r) = ev f r := by
  rw [ev_sub]
  congr 1
  funext a
  by_cases h : a = x <;> simp [h,← e]

lemma defeqn (h : eqn x w ∈ R) : gen X R x = val X R w := by
  have t := kill (X := X) h
  rw [val,ev_eqn,inv_mul_eq_one] at t
  exact t

lemma subst_ok (hx : x ∈ X) (hw : Uses (X \ {x}) w) (ok : Ok X R) :
    Ok (X \ {x}) (sub x w '' R) := by
  rintro _ ⟨r,hr,rfl⟩
  apply sub_uses hw
  rw [insert_sdiff_singleton,insert_eq_of_mem hx]
  exact ok _ hr

def rest (x : A) (w : W A) (R : Set (W A)) := sub x w '' (R \ {eqn x w})

def Specifies (X : Set A) (R : Set (W A)) (x : A) (w : W A)
    (σ : P X R ≃* P (X \ {x}) (rest x w R)) :=
  σ (gen X R x) = val (X \ {x}) (rest x w R) w ∧
  (∀ y ∈ X \ {x}, σ (gen X R y) = gen (X \ {x}) (rest x w R) y) ∧
  ∀ y ∈ X \ {x}, σ.symm (gen (X \ {x}) (rest x w R) y) = gen X R y

lemma general (ok : Ok X R) (hx : x ∈ X) (hw : Uses (X \ {x}) w) (h : eqn x w ∈ R) :
    ∃ σ, Specifies X R x w σ := by
  let Y := X \ {x}
  let S := rest x w R
  let f (a : A) := if a = x then val Y S w else gen Y S a
  have fix (a) (ha : a ∈ Y) : f a = gen Y S a := ite_eq_right (show a ≠ x from ha.2)
  have okS : Ok Y S := subst_ok hx hw (fun r hr => ok _ hr.1)
  have forward : ∀ r ∈ R, ev f r = 1 := by
    intro r hr
    by_cases e : r = eqn x w
    · rw [e,ev_eqn,ev_congr hw fix,inv_mul_eq_one]
      exact ite_eq_left rfl
    · rw [show ev f r = ev (gen Y S) (sub x w r) from (ev_sub _ _ _ _).symm]
      exact kill (X := Y) (R := S) ⟨r,⟨hr,e⟩,rfl⟩
  have back : ∀ r ∈ S, ev (gen X R) r = 1 := by
    rintro _ ⟨r,hr,rfl⟩
    rw [same (defeqn h : gen X R x = val X R w)]
    exact kill hr.1
  obtain ⟨σ,e⟩ := Shared.lift ok f forward
  obtain ⟨τ,d⟩ := Shared.lift okS _ back
  have fx : σ (gen X R x) = val Y S w := by rw [e _ hx]; exact ite_eq_left rfl
  have fy (a) (ha : a ∈ Y) : σ (gen X R a) = gen Y S a := (e _ ha.1).trans (fix _ ha)
  have left : τ.comp σ = MonoidHom.id _ := by
    apply agree
    intro a ha
    rw [MonoidHom.comp_apply,MonoidHom.id_apply]
    by_cases ax : a = x
    · rw [ax,fx,val,ev_map,ev_congr hw d]
      exact (defeqn h).symm
    · rw [fy a ⟨ha,ax⟩,d a ⟨ha,ax⟩]
  have right : σ.comp τ = MonoidHom.id _ := by
    apply agree
    intro a ha
    rw [MonoidHom.comp_apply,d a ha,fy a ha,MonoidHom.id_apply]
  let iso : P X R ≃* P Y S :=
    { σ with
      invFun := τ
      left_inv := fun z => DFunLike.congr_fun left z
      right_inv := fun z => DFunLike.congr_fun right z }
  exact ⟨iso,fx,fy,d⟩

def single (x : A) (b : Bool) (u v : W A) := u ++ (x,b) :: v
def solve (b : Bool) (u v : W A) :=
  cond b (FreeGroup.invRev u ++ FreeGroup.invRev v) (v ++ u)

lemma solve_uses (b : Bool) (hu : Uses X u) (hv : Uses X v) :
    Uses X (solve b u v) := by
  intro p hp
  cases b
  · exact (List.mem_append.mp hp).elim (hv p) (hu p)
  · exact (List.mem_append.mp hp).elim (inv_uses hu p) (inv_uses hv p)

lemma swap (f : A → G) (x : A) (b : Bool) (u v : W A) :
    ev f (single x b u v) = 1 ↔ ev f (eqn x (solve b u v)) = 1 := by
  cases b
  · have e : ev f (eqn x (solve false u v)) =
        (ev f u)⁻¹ * ev f (single x false u v) * ev f u := by
      simp [solve,single,ev_append,mul_assoc]
    rw [e]
    simp
  · have e : ev f (eqn x (solve true u v)) =
        ev f v * (ev f (single x true u v))⁻¹ * (ev f v)⁻¹ := by
      simp [solve,single,ev_append,ev_inv,mul_assoc]
    rw [e]
    simp

open Subgroup in
lemma closure {s t : W A}
    (hs : s ∈ R) (e : ∀ (S : Set (W A)), val X S s = 1 ↔ val X S t = 1) :
    normalClosure (rels X R) = normalClosure (rels X (insert t (R \ {s}))) := by
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨r,hr,rfl⟩
    by_cases rs : r = s
    · subst r
      rw [← PresentedGroup.mk_eq_one_iff,← val_mk,e]
      exact kill (mem_insert _ _)
    · exact subset_normalClosure ⟨r,Or.inr ⟨hr,rs⟩,rfl⟩
  · apply normalClosure_le_normal
    rintro _ ⟨r,hr,rfl⟩
    rcases hr with rfl|hr
    · rw [← PresentedGroup.mk_eq_one_iff,← val_mk,← e]
      exact kill hs
    · exact subset_normalClosure ⟨r,hr.1,rfl⟩
