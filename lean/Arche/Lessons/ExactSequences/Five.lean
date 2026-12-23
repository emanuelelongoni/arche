import Mathlib

namespace Arche.Lessons.ExactSequences.Five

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
variable {G : Type*} [AddCommGroup G] [Module R G]
variable {I : Type*} [AddCommGroup I] [Module R I]
variable {J : Type*} [AddCommGroup J] [Module R J]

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

/-- mod.exact.five.proof-by-a-chase. Lift on the left, then correct on the right. -/
theorem chase
    (d : A →ₗ[R] B) (e : B →ₗ[R] C) (f : C →ₗ[R] D) (g : D →ₗ[R] E)
    (u : F →ₗ[R] G) (v : G →ₗ[R] H) (w : H →ₗ[R] I) (z : I →ₗ[R] J)
    (a : A →ₗ[R] F) (b : B →ₗ[R] G) (c : C →ₗ[R] H) (m : D →ₗ[R] I) (n : E →ₗ[R] J)
    (de : Exact d e) (ef : Exact e f) (fg : Exact f g)
    (uv : Exact u v) (vw : Exact v w) (wz : Exact w z)
    (l₁ : ∀ x, b (d x) = u (a x)) (l₂ : ∀ x, c (e x) = v (b x))
    (l₃ : ∀ x, m (f x) = w (c x)) (l₄ : ∀ x, n (g x) = z (m x))
    (ha : Surjective a) (hb : Bijective b) (hm : Bijective m) (hn : Injective n) :
    Bijective c := by
  constructor
  · apply (injective_iff_map_eq_zero c).mpr
    intro x hx
    have fx : f x = 0 := hm.1 (by rw [l₃,hx,map_zero,map_zero])
    obtain ⟨y,rfl⟩ := (ef _).mp fx
    obtain ⟨t,ht⟩ := (uv (b y)).mp (by rw [← l₂,hx])
    obtain ⟨s,rfl⟩ := ha t
    have h : d s = y := hb.1 ((l₁ s).trans ht)
    rw [← h,de.apply_apply_eq_zero]
  · intro t
    obtain ⟨r,hr⟩ := hm.2 (w t)
    have gr : g r = 0 := hn (by rw [l₄,hr,wz.apply_apply_eq_zero,map_zero])
    obtain ⟨x,rfl⟩ := (fg _).mp gr
    obtain ⟨s,hs⟩ := (vw (t - c x)).mp (by rw [map_sub,← l₃,hr,sub_self])
    obtain ⟨y,rfl⟩ := hb.2 s
    exact ⟨x + e y,by rw [map_add,l₂,hs,add_sub_cancel]⟩

private lemma middle
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (u : D →ₗ[R] E) (v : E →ₗ[R] F)
    (a : A →ₗ[R] D) (b : B →ₗ[R] E) (c : C →ₗ[R] F)
    (top : Exact f g) (sur : Surjective g) (inj : Injective u) (bot : Exact u v)
    (left : ∀ x, b (f x) = u (a x)) (right : ∀ y, c (g y) = v (b y))
    (ha : Bijective a) (hc : Bijective c) : Bijective b := by
  let T := ↥(⊥ : Submodule R A)
  have : Subsingleton T := inferInstanceAs (Subsingleton ↥(⊥ : Submodule R A))
  obtain ⟨_,_,st,_,_,wz,_,_⟩ := snake f g u v a b c top sur inj bot left right
    (0 : T →ₗ[R] A) b.ker.subtype (0 : T →ₗ[R] C)
    (injective_of_subsingleton _) Subtype.val_injective (injective_of_subsingleton _)
    (zeroKer ha.1 T) (LinearMap.exact_subtype_ker_map b) (zeroKer hc.1 T)
    (0 : D →ₗ[R] T) b.range.mkQ (0 : F →ₗ[R] T)
    (fun _ => ⟨0,Subsingleton.elim _ _⟩) b.range.mkQ_surjective
    (fun _ => ⟨0,Subsingleton.elim _ _⟩)
    (zeroCoker ha.2 T) (LinearMap.exact_map_mkQ_range b) (zeroCoker hc.2 T)
    0 0 0 0 (by simp) (fun y => by
      change 0 = g y.val
      apply hc.1
      rw [right,show b y.val = 0 from y.property,map_zero,map_zero])
    (fun x => by
      obtain ⟨d,rfl⟩ := ha.2 x
      rw [← left]
      exact ((LinearMap.exact_map_mkQ_range b).apply_apply_eq_zero _).symm) (by simp)
  constructor
  · apply (injective_iff_map_eq_zero b).mpr
    intro x hx
    obtain ⟨t,ht⟩ := (st ⟨x,hx⟩).mp rfl
    exact congrArg Subtype.val ht.symm
  · intro x
    obtain ⟨t,ht⟩ := (wz (b.range.mkQ x)).mp rfl
    exact (LinearMap.exact_map_mkQ_range b x).mp ht.symm

/-- mod.exact.five.proof-by-the-snake. Cut at the two images. -/
theorem bySnake
    (d : A →ₗ[R] B) (e : B →ₗ[R] C) (f : C →ₗ[R] D) (g : D →ₗ[R] E)
    (u : F →ₗ[R] G) (v : G →ₗ[R] H) (w : H →ₗ[R] I) (z : I →ₗ[R] J)
    (a : A →ₗ[R] F) (b : B →ₗ[R] G) (c : C →ₗ[R] H) (m : D →ₗ[R] I) (n : E →ₗ[R] J)
    (de : Exact d e) (ef : Exact e f) (fg : Exact f g)
    (uv : Exact u v) (vw : Exact v w) (wz : Exact w z)
    (l₁ : ∀ x, b (d x) = u (a x)) (l₂ : ∀ x, c (e x) = v (b x))
    (l₃ : ∀ x, m (f x) = w (c x)) (l₄ : ∀ x, n (g x) = z (m x))
    (ha : Surjective a) (hb : Bijective b) (hm : Bijective m) (hn : Injective n) :
    Bijective c := by
  -- 1. Transport the quotient isomorphism to the first image.
  have kernels (y : B) : b y ∈ v.ker ↔ y ∈ e.ker := by
    change v (b y) = 0 ↔ e y = 0
    rw [uv,de]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨s,rfl⟩ := ha t
      exact ⟨s,hb.1 ((l₁ s).trans ht)⟩
    · rintro ⟨s,rfl⟩
      exact ⟨a s,(l₁ s).symm⟩
  let q := e.ker.mapQ v.ker b (fun y hy => (kernels y).mpr hy)
  have bij : Bijective q := by
    constructor
    · apply (injective_iff_map_eq_zero q).mpr
      intro t ht
      obtain ⟨y,rfl⟩ := e.ker.mkQ_surjective t
      exact (Submodule.Quotient.mk_eq_zero e.ker).mpr ((kernels y).mp
        ((Submodule.Quotient.mk_eq_zero v.ker).mp ht))
    · intro t
      obtain ⟨y,rfl⟩ := v.ker.mkQ_surjective t
      obtain ⟨x,rfl⟩ := hb.2 y
      exact ⟨e.ker.mkQ x,rfl⟩
  let first := (e.quotKerEquivRange.symm.trans (LinearEquiv.ofBijective q bij)).trans
    v.quotKerEquivRange
  have comm (x : e.range) : c x.val = (first x).val := by
    obtain ⟨y,hy⟩ := e.surjective_rangeRestrict x
    subst x
    change c (e y) = (v.quotKerEquivRange (q (e.quotKerEquivRange.symm
      ⟨e y,_⟩))).val
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact l₂ y
  -- 2. Restrict the fourth arrow to the second image.
  have images (y : D) : m y ∈ w.range ↔ y ∈ f.range := by
    change m y ∈ Set.range w ↔ y ∈ Set.range f
    rw [← wz,← fg,← l₄,map_eq_zero_iff _ hn]
  let second := (m.comp f.range.subtype).codRestrict w.range
    (fun x => (images x.val).mpr x.property)
  have iso : Bijective second := by
    refine ⟨fun _ _ h => Subtype.ext (hm.1 (congrArg Subtype.val h)),?_⟩
    intro x
    obtain ⟨y,hy⟩ := hm.2 x.val
    exact ⟨⟨y,(images y).mp (hy.symm ▸ x.property)⟩,Subtype.ext hy⟩
  -- 3. Apply the kernel and cokernel terms of the snake sequence.
  exact middle e.range.subtype f.rangeRestrict v.range.subtype w.rangeRestrict
    first.toLinearMap c second (Exact.iff_linearMap_rangeRestrict.mp ef)
    f.surjective_rangeRestrict Subtype.val_injective (Exact.iff_linearMap_rangeRestrict.mp vw)
    comm (fun x => Subtype.ext (l₃ x)) first.bijective iso
end Arche.Lessons.ExactSequences.Five
