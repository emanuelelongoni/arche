import Mathlib

namespace Arche.Lessons.ExactSequences.LongExact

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

private theorem canonical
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

variable {G : Type*} [AddCommGroup G] [Module R G]

variable {I : Type*} [AddCommGroup I] [Module R I]
variable {J : Type*} [AddCommGroup J] [Module R J]
-- The local snake lemma above is the standalone proof from Snake.lean.
noncomputable section
abbrev boundaries (a : A →ₗ[R] B) (b : B →ₗ[R] C) :=
  a.range.comap b.ker.subtype

abbrev homology (a : A →ₗ[R] B) (b : B →ₗ[R] C) :=
  ↥b.ker ⧸ boundaries a b

def embed (a : A →ₗ[R] B) (b : B →ₗ[R] C) :
    homology a b →ₗ[R] B ⧸ a.range :=
  (boundaries a b).mapQ a.range b.ker.subtype le_rfl

private theorem bridge (a : A →ₗ[R] B) (b : B →ₗ[R] C) (c : C →ₗ[R] D)
    (ab : ∀ x, b (a x) = 0) (bc : ∀ y, c (b y) = 0) :
    ∃ d : (B ⧸ a.range) →ₗ[R] c.ker,
      (∀ y, (d (a.range.mkQ y)).val = b y) ∧ Injective (embed a b) ∧
      Exact (embed a b) d ∧ Exact d (boundaries b c).mkQ := by
  let t := b.codRestrict c.ker bc
  have h : a.range ≤ t.ker := by
    rintro _ ⟨x,rfl⟩
    exact Subtype.ext (ab x)
  let d := a.range.liftQ t h
  refine ⟨d,fun _ => rfl,?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨y,rfl⟩ := (boundaries a b).mkQ_surjective x
    exact fun hy => (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.Quotient.mk_eq_zero a.range).mp hy)
  · intro x
    constructor
    · obtain ⟨y,rfl⟩ := a.range.mkQ_surjective x
      intro hy
      exact ⟨(boundaries a b).mkQ ⟨y,congrArg Subtype.val hy⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := (boundaries a b).mkQ_surjective z
      exact Subtype.ext y.property
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (show x.val ∈ b.range from
        (Submodule.Quotient.mk_eq_zero (boundaries b c)).mp hx)
      exact ⟨a.range.mkQ y,Subtype.ext hy⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := a.range.mkQ_surjective z
      exact (Submodule.Quotient.mk_eq_zero (boundaries b c)).mpr ⟨y,rfl⟩

private theorem onHomology (a : A →ₗ[R] B) (b : B →ₗ[R] C)
    (d : D →ₗ[R] E) (e : E →ₗ[R] F)
    (u : A →ₗ[R] D) (v : B →ₗ[R] E) (w : C →ₗ[R] F)
    (l : ∀ x, d (u x) = v (a x)) (r : ∀ y, e (v y) = w (b y)) :
    ∃ h : homology a b →ₗ[R] homology d e,
      ∀ x : b.ker, ∀ y : e.ker, y.val = v x.val →
        h ((boundaries a b).mkQ x) = (boundaries d e).mkQ y := by
  obtain ⟨s,hs⟩ := inducedKernel b e v w r
  have le : boundaries a b ≤ (boundaries d e).comap s := by
    intro x hx
    obtain ⟨z,hz⟩ := (show x.val ∈ a.range from hx)
    exact ⟨u z,by rw [l,hz]; exact (hs x).symm⟩
  refine ⟨(boundaries a b).mapQ _ s le,fun x y hy => ?_⟩
  exact congrArg (boundaries d e).mkQ (Subtype.ext ((hs x).trans hy.symm))

/-- mod.exact.long.proof. At any degree the four consecutive rows give
the overlapping six-term piece, with all induced maps and the lift rule. -/
theorem certificate
    (f₀ : A →ₗ[R] B) (g₀ : B →ₗ[R] C) (f : D →ₗ[R] E) (g : E →ₗ[R] F)
    (u : G →ₗ[R] I) (v : I →ₗ[R] J)
    {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z] (r : X →ₗ[R] Y) (s : Y →ₗ[R] Z)
    (a : A →ₗ[R] D) (b : B →ₗ[R] E) (c : C →ₗ[R] F)
    (d : D →ₗ[R] G) (e : E →ₗ[R] I) (j : F →ₗ[R] J)
    (l : G →ₗ[R] X) (m : I →ₗ[R] Y) (n : J →ₗ[R] Z)
    (t₀ : Exact f₀ g₀) (s₀ : Surjective g₀)
    (i₁ : Injective f) (t₁ : Exact f g) (s₁ : Surjective g)
    (i₂ : Injective u) (t₂ : Exact u v) (s₂ : Surjective v)
    (i₃ : Injective r) (t₃ : Exact r s)
    (ab : ∀ x, b (f₀ x) = f (a x)) (bc : ∀ x, c (g₀ x) = g (b x))
    (de : ∀ x, e (f x) = u (d x)) (ej : ∀ x, j (g x) = v (e x))
    (lm : ∀ x, m (u x) = r (l x)) (mn : ∀ x, n (v x) = s (m x))
    (ad : ∀ x, d (a x) = 0) (be : ∀ x, e (b x) = 0) (cj : ∀ x, j (c x) = 0)
    (dl : ∀ x, l (d x) = 0) (em : ∀ x, m (e x) = 0) (jn : ∀ x, n (j x) = 0) :
    ∃ (F₁ : homology a d →ₗ[R] homology b e) (G₁ : homology b e →ₗ[R] homology c j)
      (δ : homology c j →ₗ[R] homology d l)
      (F₂ : homology d l →ₗ[R] homology e m) (G₂ : homology e m →ₗ[R] homology j n),
      (∀ x : d.ker, ∀ y : e.ker, y.val = f x.val →
        F₁ ((boundaries a d).mkQ x) = (boundaries b e).mkQ y) ∧
      (∀ x : e.ker, ∀ y : j.ker, y.val = g x.val →
        G₁ ((boundaries b e).mkQ x) = (boundaries c j).mkQ y) ∧
      (∀ z : j.ker, ∀ y : E, ∀ x : l.ker, g y = z.val → u x.val = e y →
        δ ((boundaries c j).mkQ z) = (boundaries d l).mkQ x) ∧
      (∀ x : l.ker, ∀ y : m.ker, y.val = u x.val →
        F₂ ((boundaries d l).mkQ x) = (boundaries e m).mkQ y) ∧
      (∀ x : m.ker, ∀ y : n.ker, y.val = v x.val →
        G₂ ((boundaries e m).mkQ x) = (boundaries j n).mkQ y) ∧
      Exact F₁ G₁ ∧ Exact G₁ δ ∧ Exact δ F₂ ∧ Exact F₂ G₂ := by
  obtain ⟨_,_,p,q,_,_,_,hp,hq,_,_,_,_,pq,_,sq⟩ :=
    canonical f₀ g₀ f g a b c t₀ s₀ i₁ t₁ ab bc
  obtain ⟨U,V,_,_,_,hU,hV,_,_,_,UV,_,_,_,iu,_⟩ :=
    canonical u v r s l m n t₂ s₂ i₃ t₃ lm mn
  obtain ⟨α,hα,ia,ka,ca⟩ := bridge a d l ad dl
  obtain ⟨β,hβ,ib,kb,cb⟩ := bridge b e m be em
  obtain ⟨γ,hγ,ic,kc,cc⟩ := bridge c j n cj jn
  obtain ⟨F₁,hf⟩ := onHomology a d b e f₀ f u ab de
  obtain ⟨G₁,hg⟩ := onHomology b e c j g₀ g v bc ej
  obtain ⟨F₂,hu⟩ := onHomology d l e m f u r de lm
  obtain ⟨G₂,hv⟩ := onHomology e m j n g v s ej mn
  have left (x) : β (p x) = U (α x) := by
    obtain ⟨y,rfl⟩ := a.range.mkQ_surjective x
    apply Subtype.ext
    rw [hp,hβ,hU,hα,de]
  have right (x) : γ (q x) = V (β x) := by
    obtain ⟨y,rfl⟩ := b.range.mkQ_surjective x
    apply Subtype.ext
    rw [hq,hγ,hV,hβ,ej]
  have topL (x) : embed b e (F₁ x) = p (embed a d x) := by
    obtain ⟨y,rfl⟩ := (boundaries a d).mkQ_surjective x
    let z : e.ker := ⟨f y.val,by rw [LinearMap.mem_ker,de,show d y.val = 0 from y.property,map_zero]⟩
    rw [hf y z rfl]
    exact (hp y.val).symm
  have topR (x) : embed c j (G₁ x) = q (embed b e x) := by
    obtain ⟨y,rfl⟩ := (boundaries b e).mkQ_surjective x
    let z : j.ker := ⟨g y.val,by rw [LinearMap.mem_ker,ej,show e y.val = 0 from y.property,map_zero]⟩
    rw [hg y z rfl]
    exact (hq y.val).symm
  obtain ⟨δ,rule,h₁,h₂,h₃,h₄,_⟩ := snake p q U V α β γ pq (sq s₁) (iu i₂) UV left right
    (embed a d) (embed b e) (embed c j) ia ib ic ka kb kc
    (boundaries d l).mkQ (boundaries e m).mkQ (boundaries j n).mkQ
    (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)
    ca cb cc F₁ G₁ F₂ G₂ topL topR (fun x => hu x _ (hU x)) (fun x => hv x _ (hV x))
  refine ⟨F₁,G₁,δ,F₂,G₂,hf,hg,?_,hu,hv,h₁,h₂,h₃,h₄⟩
  intro z y x hy hx
  apply rule _ (b.range.mkQ y)
  · rw [hq,hy]; rfl
  · exact Subtype.ext ((hU x).trans (hx.trans (hβ y).symm))
end
end Arche.Lessons.ExactSequences.LongExact
