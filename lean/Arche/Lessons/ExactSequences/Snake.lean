import Mathlib

namespace Arche.Lessons.ExactSequences.Snake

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

/-- mod.exact.snake.proof. Kernels and cokernels are given by arbitrary
injective and surjective presentations, with their induced arrows. -/
theorem snake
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
private lemma inducedKernel (a : A →ₗ[R] D) (b : B →ₗ[R] E)
    (f : A →ₗ[R] B) (u : D →ₗ[R] E) (l : ∀ x, b (f x) = u (a x)) :
    ∃ s : a.ker →ₗ[R] b.ker, ∀ x, (s x).val = f x.val := by
  refine ⟨(f.comp a.ker.subtype).codRestrict b.ker ?_,fun _ => rfl⟩
  intro x
  change b (f x.val) = 0
  rw [l,show a x.val = 0 from x.property,map_zero]

private lemma inducedCoker (a : A →ₗ[R] D) (b : B →ₗ[R] E)
    (f : A →ₗ[R] B) (u : D →ₗ[R] E) (l : ∀ x, b (f x) = u (a x)) :
    ∃ w : (D ⧸ a.range) →ₗ[R] (E ⧸ b.range),
      ∀ x, w (a.range.mkQ x) = b.range.mkQ (u x) := by
  refine ⟨a.range.mapQ b.range u ?_,fun _ => rfl⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨f x,l x⟩

/-- mod.exact.snake.proof with the canonical submodules and quotients. -/
theorem canonical
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (u : D →ₗ[R] E) (v : E →ₗ[R] F)
    (a : A →ₗ[R] D) (b : B →ₗ[R] E) (c : C →ₗ[R] F)
    (top : Exact f g) (sur : Surjective g) (inj : Injective u) (bot : Exact u v)
    (left : ∀ x, b (f x) = u (a x)) (right : ∀ y, c (g y) = v (b y)) :
    ∃ (s : a.ker →ₗ[R] b.ker) (t : b.ker →ₗ[R] c.ker)
      (w : (D ⧸ a.range) →ₗ[R] (E ⧸ b.range))
      (z : (E ⧸ b.range) →ₗ[R] (F ⧸ c.range)) (δ : c.ker →ₗ[R] (D ⧸ a.range)),
      (∀ x, (s x).val = f x.val) ∧ (∀ y, (t y).val = g y.val) ∧
      (∀ x, w (a.range.mkQ x) = b.range.mkQ (u x)) ∧
      (∀ y, z (b.range.mkQ y) = c.range.mkQ (v y)) ∧
      (∀ h y x, g y = h.val → u x = b y → δ h = a.range.mkQ x) ∧
      Exact s t ∧ Exact t δ ∧ Exact δ w ∧ Exact w z ∧
      (Injective f → Injective s) ∧ (Surjective v → Surjective z) := by
  obtain ⟨s,hs⟩ := inducedKernel a b f u left
  obtain ⟨t,ht⟩ := inducedKernel b c g v right
  obtain ⟨w,hw⟩ := inducedCoker a b f u left
  obtain ⟨z,hz⟩ := inducedCoker b c g v right
  obtain ⟨δ,hδ⟩ := snake f g u v a b c top sur inj bot left right
    a.ker.subtype b.ker.subtype c.ker.subtype
    Subtype.val_injective Subtype.val_injective Subtype.val_injective
    (LinearMap.exact_subtype_ker_map a) (LinearMap.exact_subtype_ker_map b)
    (LinearMap.exact_subtype_ker_map c)
    a.range.mkQ b.range.mkQ c.range.mkQ
    a.range.mkQ_surjective b.range.mkQ_surjective c.range.mkQ_surjective
    (LinearMap.exact_map_mkQ_range a) (LinearMap.exact_map_mkQ_range b)
    (LinearMap.exact_map_mkQ_range c) s t w z hs ht hw hz
  exact ⟨s,t,w,z,δ,hs,ht,hw,hz,hδ⟩

end Arche.Lessons.ExactSequences.Snake
