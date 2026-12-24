import Arche.Lessons.Rings.CommonFactors
import Mathlib

namespace Arche.Rings.DivisorDuality
variable {R : Type*} [CommRing R] [IsDomain R]
def CD (a b d : R) := d ∣ a ∧ d ∣ b
def CM (a b m : R) := a ∣ m ∧ b ∣ m
def Bound (a b m : R) := CM a b m ∧ m ∣ a*b
def G (a b d : R) := CD a b d ∧ ∀ x, CD a b x → x ∣ d
def L (a b m : R) := CM a b m ∧ ∀ x, CM a b x → m ∣ x
def Least (a b m : R) := Bound a b m ∧ ∀ x, Bound a b x → m ∣ x
def Relative (a b : R) := ∀ d, CD a b d → IsUnit d

variable {a b d m r s : R}
omit [IsDomain R] in
theorem family (A : List R) (hex : ∃ t, (∀ a ∈ A, a ∣ t) ∧
    ∀ x, (∀ a ∈ A, a ∣ x) → t ∣ x) (m : R) :
    ((∀ a ∈ A, a ∣ m) ∧ m ∣ A.prod ∧
      ∀ x, (∀ a ∈ A, a ∣ x) → x ∣ A.prod → m ∣ x) ↔
    ((∀ a ∈ A, a ∣ m) ∧ ∀ x, (∀ a ∈ A, a ∣ x) → m ∣ x) := by
  have hp : ∀ a ∈ A, a ∣ A.prod := fun _ h => List.dvd_prod h
  obtain ⟨t,ht,ht'⟩ := hex
  exact ⟨fun ⟨h,_,l⟩ => ⟨h, fun x hx => (l t ht (ht' _ hp)).trans (ht' x hx)⟩,
    fun ⟨h,l⟩ => ⟨h,l _ hp,fun x hx _ => l x hx⟩⟩

omit [IsDomain R] in
theorem leastIff (hex : ∃ t, L a b t) (m : R) : Least a b m ↔ L a b m := by
  obtain ⟨t,ht,ht'⟩ := hex
  have hp : CM a b (a*b) := ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩
  exact ⟨fun ⟨h,l⟩ => ⟨h.1,fun x hx => (l t ⟨ht, ht' _ hp⟩).trans (ht' x hx)⟩,
    fun ⟨h,l⟩ => ⟨⟨h,l _ hp⟩,fun x hx => l x hx.1⟩⟩

theorem comp (ha : a ≠ 0) (hb : b ≠ 0) (h : d*m = a*b) :
    CD a b d ↔ Bound a b m := by
  have hd := left_ne_zero_of_mul (h.symm ▸ mul_ne_zero ha hb : d*m ≠ 0)
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    exact ⟨⟨⟨v,mul_left_cancel₀ hd (by rw [h,hv]; ring)⟩,
      ⟨u,mul_left_cancel₀ hd (by rw [h,hu]; ring)⟩⟩,⟨d,by rw [mul_comm m d,h]⟩⟩
  · rintro ⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,_⟩
    exact ⟨⟨v,mul_left_cancel₀ hb (by rw [mul_comm b a,← h, hv]; ring)⟩,
      ⟨u,mul_left_cancel₀ ha (by rw [← h, hu]; ring)⟩⟩

theorem reverse (ha : a ≠ 0) (hb : b ≠ 0) (h : d*m = a*b) (k : r*s = a*b) :
    d ∣ r ↔ s ∣ m := by
  have hd := left_ne_zero_of_mul (h.symm ▸ mul_ne_zero ha hb : d*m ≠ 0)
  have hs := right_ne_zero_of_mul (k.symm ▸ mul_ne_zero ha hb : r*s ≠ 0)
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,mul_left_cancel₀ hd (by rw [h,← k,hu]; ring)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,mul_right_cancel₀ hs (by rw [k,← h,hu]; ring)⟩

theorem duality (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : {d // CD a b d} ≃ {m // Bound a b m},
    (∀ d, d.val * (f d).val = a*b) ∧ (∀ m, (f.symm m).val * m.val = a*b) ∧
    ∀ d e, d.val ∣ e.val ↔ (f e).val ∣ (f d).val := by
  have A (d : {d // CD a b d}) : ∃ m : {m // Bound a b m}, d.val*m.val=a*b := by
    obtain ⟨m,hm⟩ := d.property.1.trans (dvd_mul_right a b)
    exact ⟨⟨m,(comp ha hb hm.symm).mp d.property⟩,hm.symm⟩
  have B (m : {m // Bound a b m}) : ∃ d : {d // CD a b d}, d.val*m.val=a*b := by
    obtain ⟨d,hd⟩ := m.property.2
    have h := (mul_comm d m.val).trans hd.symm
    exact ⟨⟨d,(comp ha hb h).mpr m.property⟩,h⟩
  choose f hf using A
  choose g hg using B
  have l (d) : g (f d) = d := Subtype.ext (mul_right_cancel₀
    (right_ne_zero_of_mul (show d.val*(f d).val ≠ 0 by rw [hf]; exact mul_ne_zero ha hb))
    ((hg _).trans (hf d).symm))
  have r (m) : f (g m) = m := Subtype.ext (mul_left_cancel₀
    (left_ne_zero_of_mul (show (g m).val*m.val ≠ 0 by rw [hg]; exact mul_ne_zero ha hb))
    ((hf _).trans (hg m).symm))
  exact ⟨⟨f,g,l,r⟩,hf,hg,fun d e => reverse ha hb (hf d) (hf e)⟩

theorem extrema (ha : a ≠ 0) (hb : b ≠ 0) (h : d*m=a*b) :
    (G a b d ↔ Least a b m) ∧ ((∃ t, L a b t) → (G a b d ↔ L a b m)) := by
  have C : G a b d ↔ Least a b m := by
    constructor
    · rintro ⟨hd,hg⟩
      refine ⟨(comp ha hb h).mp hd, fun s hs => ?_⟩
      obtain ⟨r,k⟩ := hs.2
      have kr := (mul_comm r s).trans k.symm
      exact (reverse ha hb kr h).mp (hg _ ((comp ha hb kr).mpr hs))
    · rintro ⟨hm,hl⟩
      refine ⟨(comp ha hb h).mpr hm,fun r hr => ?_⟩
      obtain ⟨s,k⟩ := hr.1.trans (dvd_mul_right a b)
      exact (reverse ha hb k.symm h).mpr (hl _ ((comp ha hb k.symm).mp hr))
  exact ⟨C, fun hex => C.trans (leastIff hex m)⟩

theorem existsG (hl : L a b m) : ∃ d, G a b d ∧ d*m=a*b := by
  by_cases ha : a = 0
  · subst a
    exact ⟨b,⟨⟨dvd_zero _,dvd_refl _⟩, fun _ h => h.2⟩, by rw [zero_dvd_iff.mp hl.1.1,mul_zero,zero_mul]⟩
  by_cases hb : b = 0
  · subst b
    exact ⟨a,⟨⟨dvd_refl _,dvd_zero _⟩,fun _ h => h.1⟩, by rw [zero_dvd_iff.mp hl.1.2]⟩
  obtain ⟨d,hd⟩ := hl.2 _ ⟨dvd_mul_right a b,dvd_mul_left b a⟩
  have e := (mul_comm d m).trans hd.symm
  exact ⟨d, ((extrema ha hb e).2 ⟨m,hl⟩).mpr hl,e⟩

theorem coprimeProduct (hr : Relative a b) (hl : L a b m) : Associated m (a*b) := by
  obtain ⟨d,hg,h⟩ := existsG hl
  obtain ⟨u,hu⟩ := hr d hg.1
  exact ⟨u,by rw [hu,mul_comm,h]⟩

theorem product (hg : G a b d) (hl : L a b m) : Associated (m*d) (a*b) := by
  have zero (h : a*b = 0) : m = 0 := by
    rcases mul_eq_zero.mp h with e|e
    · exact zero_dvd_iff.mp (e ▸ hl.1.1)
    · exact zero_dvd_iff.mp (e ▸ hl.1.2)
  by_cases hz : a*b = 0
  · rw [zero hz,zero_mul,hz]
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨r,hr⟩ := hl.2 _ ⟨dvd_mul_right a b,dvd_mul_left b a⟩
  obtain ⟨u,hu⟩ := hl.1.1
  obtain ⟨v,hv⟩ := hl.1.2
  have cr : CD a b r := ⟨⟨v,mul_left_cancel₀ hb (by rw [mul_comm b a,hr,hv]; ring)⟩,
    ⟨u,mul_left_cancel₀ ha (by rw [hr,hu]; ring)⟩⟩
  have greatest (x : R) (hx : CD a b x) : x ∣ r := by
    obtain ⟨p,hp⟩ := hx.1
    obtain ⟨q,hq⟩ := hx.2
    obtain ⟨y,hy⟩ := hl.2 (x*p*q) ⟨⟨q,by rw [hp]⟩,⟨p,by rw [hq];ring⟩⟩
    have hm := left_ne_zero_of_mul (show m*r ≠ 0 by rw [← hr];exact hz)
    exact ⟨y,mul_left_cancel₀ hm (by rw [← hr,mul_comm x y,← mul_assoc,← hy,hp,hq]; ring)⟩
  rw [hr]
  exact (associated_of_dvd_dvd (greatest _ hg.1) (hg.2 _ cr)).mul_left m

omit [IsDomain R] in
theorem pairG (x y t : R) : G x y t ↔ Arche.CommonFactors.G [x,y] t := by
  simp [G, CD, Arche.CommonFactors.G, Arche.CommonFactors.CD, and_imp]

omit [IsDomain R] in
theorem pairL (x y t : R) : L x y t ↔ Arche.CommonFactors.L [x,y] t := by
  simp [L, CM, Arche.CommonFactors.L, Arche.CommonFactors.CM, and_imp]

theorem descend (hr : r ≠ 0) (hg : G (r*a) (r*b) d) : ∃ t, d=r*t ∧ G a b t := by
  obtain ⟨t,gt,ht⟩ := Arche.CommonFactors.descend (A := [a,b]) hr ((pairG ..).mp hg)
  exact ⟨t,ht,(pairG ..).mpr gt⟩

theorem scale (hr : r ≠ 0) (hg : G a b d) (he : ∃ t, G (r*a) (r*b) t) :
    G (r*a) (r*b) (r*d) := by
  obtain ⟨t,h⟩ := he
  exact (pairG ..).mpr ((Arche.CommonFactors.scaleG (A := [a,b]) hr
    ⟨t,(pairG ..).mp h⟩ (r*d)).mpr ⟨d,(pairG ..).mp hg,rfl⟩)

theorem descendL (hr : r ≠ 0) (hl : L (r*a) (r*b) d) : ∃ t, L a b t ∧ d=r*t := by
  obtain ⟨t,lt,ht⟩ := (Arche.CommonFactors.scaleL (A := [a,b]) (by simp) hr d).mp
    ((pairL ..).mp hl)
  exact ⟨t,(pairL ..).mpr lt,ht⟩

theorem allPairs : (∀ a b : R, ∃ d, G a b d) ↔ (∀ a b : R, ∃ m, L a b m) := by
  constructor
  · intro H a b
    by_cases hz : a*b = 0
    · refine ⟨0,⟨dvd_zero _,dvd_zero _⟩,fun x hx => ?_⟩
      rcases mul_eq_zero.mp hz with h|h
      · exact h ▸ hx.1
      · exact h ▸ hx.2
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨d,hd⟩ := H a b
    obtain ⟨m,hm⟩ := hd.1.1.trans (dvd_mul_right a b)
    refine ⟨m,((comp ha hb hm.symm).mp hd.1).1,fun x hx => ?_⟩
    obtain ⟨u,hu⟩ := hx.2
    rw [mul_comm] at hu
    by_cases h : u=0
    · rw [hu,h,zero_mul]; exact dvd_zero _
    have g := scale h hd (H _ _)
    have hdv := g.2 a ⟨dvd_mul_left _ _,hu ▸ hx.1⟩
    obtain ⟨v,hv⟩ := hdv
    have dn := left_ne_zero_of_mul (show d*m ≠ 0 by rw [← hm]; exact hz)
    exact ⟨v,mul_left_cancel₀ dn (by rw [← mul_assoc,← hm,hu]; linear_combination b*hv)⟩
  · intro H a b
    obtain ⟨m,hl⟩ := H a b
    obtain ⟨d,hd,_⟩ := existsG hl
    exact ⟨d,hd⟩

theorem euler (h : r ∣ a*b) (p : Relative r a) (e : ∃ d, G (a*b) (r*b) d) : r ∣ b := by
  by_cases hb : b=0
  · rw [hb]; exact dvd_zero _
  rw [mul_comm a b, mul_comm r b] at e
  obtain ⟨g,hg⟩ := e
  obtain ⟨t,ht,u⟩ := descend hb hg
  have v := p t ⟨u.1.2,u.1.1⟩
  have d := hg.2 r ⟨by rwa [mul_comm],dvd_mul_left _ _⟩
  rw [ht] at d
  exact v.dvd_mul_right.mp d

omit [IsDomain R] in
theorem relOfNotDvd (hr : Irreducible r) (hn : ¬r ∣ a) : Relative r a := by
  rintro d ⟨⟨t,ht⟩,⟨u,hu⟩⟩
  rcases hr.isUnit_or_isUnit ht with v|v
  · exact v
  obtain ⟨s,hs⟩ := v
  refine False.elim (hn ⟨↑(s⁻¹)*u,?_⟩)
  rw [ht,←hs,hu, mul_assoc,←mul_assoc (s : R),Units.mul_inv,one_mul]

theorem irreducible (hr : Irreducible r) (h : r ∣ a*b) (hn : ¬r ∣ a)
    (e : ∃ d, G (a*b) (r*b) d) : r ∣ b :=
  euler h (relOfNotDvd hr hn) e

theorem primality (H : ∀ a b : R, ∃ d, G a b d) :
    (∀ x : R, Irreducible x ↔ Prime x) ∧
    ∀ a b c : R, c ∣ a*b → Relative c a → c ∣ b := by
  refine ⟨fun x => ⟨fun h => ⟨h.ne_zero,h.not_isUnit,?_⟩,Prime.irreducible⟩,
    fun _ _ _ h p => euler h p (H _ _)⟩
  intro a b hab
  exact or_iff_not_imp_left.mpr fun hn => irreducible h hab hn (H _ _)

theorem zeroPair :
    (2:ℤ) ≠ 0 ∧ (∀ d, CD (2:ℤ) 0 d ↔ d=1 ∨ d= -1 ∨ d=2 ∨ d= -2) ∧
    (∀ m, Bound (2:ℤ) 0 m ↔ m=0) ∧ G (2:ℤ) 0 2 ∧ G (2:ℤ) 0 (-2) ∧
    (¬Function.Injective (fun d : {d // CD (2:ℤ) 0 d} => (2*0:ℤ) / d.val)) ∧
    ¬Function.Injective (fun d : {d // G (2:ℤ) 0 d} => (2*0:ℤ) / d.val) := by
  refine ⟨by decide,?_,?_,⟨⟨dvd_refl _,dvd_zero _⟩,fun _ h => h.1⟩,
    ⟨⟨by decide,dvd_zero _⟩,fun _ h => dvd_neg.mpr h.1⟩,?_,?_⟩
  · intro d
    constructor
    · intro h
      have u := Int.natAbs_le_of_dvd_ne_zero h.1 (by decide : (2:ℤ) ≠ 0)
      have n : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (2:ℤ) ≠ 0) h.1
      omega
    · rintro (rfl|rfl|rfl|rfl) <;> unfold CD <;> decide
  · intro m
    simp [Bound,CM,and_comm]; rintro rfl; exact dvd_zero _
  · intro f
    have h := f (a₁ := ⟨2,by unfold CD; decide⟩) (a₂ := ⟨-2,by unfold CD; decide⟩) (by simp)
    exact absurd (congrArg Subtype.val h) (by decide)

  · intro f
    have h := f (a₁ := ⟨2,⟨⟨dvd_refl _,dvd_zero _⟩,fun _ e => e.1⟩⟩)
      (a₂ := ⟨-2,⟨⟨by decide,dvd_zero _⟩,fun _ e => dvd_neg.mpr e.1⟩⟩) (by simp)
    exact absurd (congrArg Subtype.val h) (by decide)

theorem restrictions (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ f : {d // G a b d} ≃ {m // Least a b m},
      (∀ d, d.val * (f d).val = a*b) ∧ (∀ m, (f.symm m).val * m.val = a*b)) ∧
    ∀ d m, d*m=a*b → (G a b d ↔ Least a b m) ∧
      ((∃ t, L a b t) → (G a b d ↔ L a b m)) := by
  refine ⟨?_,fun d m h => extrema ha hb h⟩
  obtain ⟨f,hf,hg,_⟩ := duality ha hb
  let F (d : {d // G a b d}) : {m // Least a b m} :=
    ⟨(f ⟨d.val,d.property.1⟩).val,((extrema ha hb (hf _)).1).mp d.property⟩
  let H (m : {m // Least a b m}) : {d // G a b d} :=
    ⟨(f.symm ⟨m.val,m.property.1⟩).val,((extrema ha hb (hg _)).1).mpr m.property⟩
  have l (d) : H (F d)=d := by apply Subtype.ext; simp [H,F]
  have r (m) : F (H m)=m := by apply Subtype.ext; simp [H,F]
  exact ⟨⟨F,H,l,r⟩,fun d => hf ⟨_,d.property.1⟩,fun m => hg ⟨_,m.property.1⟩⟩

theorem ufd [UniqueFactorizationMonoid R] (p : R) : Irreducible p ↔ Prime p := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid R
  apply (primality (R:=R) _).1 p
  intro a b
  exact ⟨gcd a b,⟨gcd_dvd_left _ _,gcd_dvd_right _ _⟩,fun x h => dvd_gcd h.1 h.2⟩

end Arche.Rings.DivisorDuality
