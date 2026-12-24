import Mathlib

namespace Arche.Lessons.ExactSequences.Nine

open Function
variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {D : Type*} [AddCommGroup D] [Module R D]
variable {E : Type*} [AddCommGroup E] [Module R E]
variable {F : Type*} [AddCommGroup F] [Module R F]
variable {K : Type*} [AddCommGroup K] [Module R K]
variable {L : Type*} [AddCommGroup L] [Module R L]
variable {H : Type*} [AddCommGroup H] [Module R H]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {S : Type*} [AddCommGroup S] [Module R S]

-- Local form of the cited snake lemma, allowing arbitrary presentations.
private theorem snake
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (u : D →ₗ[R] E) (v : E →ₗ[R] F)
    (a : A →ₗ[R] D) (b : B →ₗ[R] E) (c : C →ₗ[R] F)
    (top : Exact f g) (sur : Surjective g) (inj : Injective u) (bot : Exact u v)
    (left : ∀ x, b (f x) = u (a x)) (right : ∀ y, c (g y) = v (b y))
    (i : K →ₗ[R] A) (j : L →ₗ[R] B) (k : H →ₗ[R] C)
    (ii : Injective i) (ij : Injective j) (ik : Injective k)
    (ia : Exact i a) (jb : Exact j b) (kc : Exact k c)
    (p : D →ₗ[R] P) (q : E →ₗ[R] Q) (r : F →ₗ[R] S)
    (sp : Surjective p) (sq : Surjective q) (sr : Surjective r)
    (ap : Exact a p) (bq : Exact b q) (cr : Exact c r)
    (s : K →ₗ[R] L) (t : L →ₗ[R] H) (w : P →ₗ[R] Q) (z : Q →ₗ[R] S)
    (hs : ∀ x, j (s x) = f (i x)) (ht : ∀ y, k (t y) = g (j y))
    (hw : ∀ x, w (p x) = q (u x)) (hz : ∀ y, z (q y) = r (v y)) :
    ∃ δ : H →ₗ[R] P,
      (∀ h y x, g y = k h → u x = b y → δ h = p x) ∧
      Exact s t ∧ Exact t δ ∧ Exact δ w ∧ Exact w z ∧
      (Injective f → Injective s) ∧ (Surjective v → Surjective z) := by
  -- 1. Lift, compare arbitrary lifts, then use sums and scalar multiples.
  have lift (h : H) : ∃ y x, g y = k h ∧ u x = b y := by
    obtain ⟨y,hy⟩ := sur (k h)
    obtain ⟨x,hx⟩ := (bot (b y)).mp (by rw [← right, hy, kc.apply_apply_eq_zero])
    exact ⟨y,x,hy,hx⟩
  choose Y X hY hX using lift
  have rule (h : H) (y : B) (x : D) (hy : g y = k h) (hx : u x = b y) :
      p (X h) = p x := by
    obtain ⟨d,hd⟩ := (top (Y h - y)).mp (by rw [map_sub,hY,hy,sub_self])
    have changeLift : a d = X h - x := inj (by rw [← left,hd,map_sub,map_sub,hX,hx])
    exact sub_eq_zero.mp (by rw [← map_sub,← changeLift,ap.apply_apply_eq_zero])
  let δ : H →ₗ[R] P := {
    toFun h := p (X h)
    map_add' := by
      intro h l
      rw [← map_add]
      exact rule _ (Y h + Y l) _ (by simp [hY]) (by simp [hX])
    map_smul' := by
      intro d h
      change p _ = d • p _
      rw [← map_smul]
      exact rule _ (d • Y h) _ (by simp [hY]) (by simp [hX]) }
  -- 2. At the middle kernel.
  have st : Exact s t := by
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (top (j y)).mp (by rw [← ht,hy,map_zero])
      obtain ⟨d,hd⟩ := (ia x).mp (inj (by rw [← left,hx,jb.apply_apply_eq_zero,map_zero]))
      exact ⟨d,ij (by rw [hs,hd,hx])⟩
    · rintro ⟨x,rfl⟩
      apply ik
      rw [ht,hs,top.apply_apply_eq_zero,map_zero]
  -- 3. Correct the lift by an element of the top image.
  have td : Exact t δ := by
    intro h
    constructor
    · intro hh
      obtain ⟨d,hd⟩ := (ap (X h)).mp hh
      obtain ⟨y,hy⟩ := (jb (Y h - f d)).mp (by rw [map_sub,left,hd,hX,sub_self])
      exact ⟨y,ik (by rw [ht,hy,map_sub,top.apply_apply_eq_zero,sub_zero,hY])⟩
    · rintro ⟨y,rfl⟩
      exact (rule _ (j y) 0 (ht y).symm (by rw [map_zero,jb.apply_apply_eq_zero])).trans
        (map_zero p)
  -- 4. At the first cokernel.
  have dw : Exact δ w := by
    intro d
    constructor
    · obtain ⟨x,rfl⟩ := sp d
      rw [hw]
      intro hx
      obtain ⟨y,hy⟩ := (bq _).mp hx
      obtain ⟨h,hh⟩ := (kc (g y)).mp (by rw [right,hy,bot.apply_apply_eq_zero])
      exact ⟨h,rule h y x hh.symm hy.symm⟩
    · rintro ⟨h,rfl⟩
      change w (p (X h)) = 0
      rw [hw,hX,bq.apply_apply_eq_zero]
  -- 5. At the middle cokernel.
  have wz : Exact w z := by
    intro d
    constructor
    · obtain ⟨y,rfl⟩ := sq d
      rw [hz]
      intro hy
      obtain ⟨l,hl⟩ := (cr _).mp hy
      obtain ⟨m,rfl⟩ := sur l
      obtain ⟨x,hx⟩ := (bot (y - b m)).mp (by rw [map_sub,← right,hl,sub_self])
      exact ⟨p x,by rw [hw,hx,map_sub,bq.apply_apply_eq_zero,sub_zero]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨d,rfl⟩ := sp x
      rw [hw,hz,bot.apply_apply_eq_zero,map_zero]
  -- 6. The two optional endpoints.
  refine ⟨δ,rule,st,td,dw,wz,?_,?_⟩
  · intro hf x y h
    exact ii (hf (by rw [← hs,← hs,h]))
  · intro hv d
    obtain ⟨l,rfl⟩ := sr d
    obtain ⟨y,rfl⟩ := hv l
    exact ⟨q y,hz y⟩

private def Short (f : A →ₗ[R] B) (g : B →ₗ[R] C) :=
  Injective f ∧ Exact f g ∧ Surjective g

private lemma zeroKer {f : A →ₗ[R] B} (h : Injective f)
    (T : Type*) [AddCommGroup T] [Module R T] [Subsingleton T] :
    Exact (0 : T →ₗ[R] A) f := by
  intro x
  constructor
  · intro hx
    exact ⟨0,h ((map_zero f).trans hx.symm)⟩
  · rintro ⟨y,rfl⟩
    exact map_zero f

private lemma zeroCoker {f : A →ₗ[R] B} (h : Surjective f)
    (T : Type*) [AddCommGroup T] [Module R T] [Subsingleton T] :
    Exact f (0 : B →ₗ[R] T) := fun x => ⟨fun _ => h x, fun _ => rfl⟩

/-- mod.exact.nine.proof. Both outer rows via the snake sequence. -/
theorem nine
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (u : D →ₗ[R] E) (v : E →ₗ[R] F)
    (w : P →ₗ[R] Q) (z : Q →ₗ[R] S)
    (a : A →ₗ[R] D) (b : B →ₗ[R] E) (c : C →ₗ[R] F)
    (p : D →ₗ[R] P) (q : E →ₗ[R] Q) (r : F →ₗ[R] S)
    (ca : Short a p) (cb : Short b q) (cc : Short c r)
    (l : ∀ x, b (f x) = u (a x)) (m : ∀ y, c (g y) = v (b y))
    (n : ∀ x, w (p x) = q (u x)) (o : ∀ y, z (q y) = r (v y))
    (mid : Short u v) : (Short f g → Short w z) ∧ (Short w z → Short f g) := by
  let T := ↥(⊥ : Submodule R A)
  have : Subsingleton T := inferInstanceAs (Subsingleton ↥(⊥ : Submodule R A))
  constructor
  · intro top
    obtain ⟨δ,_,_,_,dw,wz,_,sz⟩ := snake f g u v a b c top.2.1 top.2.2 mid.1 mid.2.1 l m
      (0 : T →ₗ[R] A) (0 : T →ₗ[R] B) (0 : T →ₗ[R] C)
      (injective_of_subsingleton _) (injective_of_subsingleton _) (injective_of_subsingleton _)
      (zeroKer ca.1 T) (zeroKer cb.1 T) (zeroKer cc.1 T)
      p q r ca.2.2 cb.2.2 cc.2.2 ca.2.1 cb.2.1 cc.2.1 0 0 w z
      (by simp) (by simp) n o
    refine ⟨(injective_iff_map_eq_zero w).mpr ?_,wz,sz mid.2.2⟩
    intro x hx
    obtain ⟨t,rfl⟩ := (dw x).mp hx
    rw [Subsingleton.elim t 0,map_zero]
  · intro bot
    obtain ⟨δ,_,fg,gd,_,_,fi,_⟩ := snake u v w z p q r mid.2.1 mid.2.2 bot.1 bot.2.1
      (fun x => (n x).symm) (fun y => (o y).symm)
      a b c ca.1 cb.1 cc.1 ca.2.1 cb.2.1 cc.2.1
      (0 : P →ₗ[R] T) (0 : Q →ₗ[R] T) (0 : S →ₗ[R] T)
      (fun _ => ⟨0,Subsingleton.elim _ _⟩) (fun _ => ⟨0,Subsingleton.elim _ _⟩)
      (fun _ => ⟨0,Subsingleton.elim _ _⟩)
      (zeroCoker ca.2.2 T) (zeroCoker cb.2.2 T) (zeroCoker cc.2.2 T)
      f g 0 0 l m (by simp) (by simp)
    exact ⟨fi mid.1,fg,fun x => (gd x).mp (Subsingleton.elim _ _)⟩
end Arche.Lessons.ExactSequences.Nine
