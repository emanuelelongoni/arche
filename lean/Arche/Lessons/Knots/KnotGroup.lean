import Mathlib
import Arche.Lessons.Knots.Trefoil

namespace Arche.Lessons.Knots.KnotGroup
open Diagram

open Colouring PresentedGroup
noncomputable section
variable {A B G H : Type} [Group G] [Group H]

def act (s : Bool) (x y : G) :=
  let u := if s then x else x⁻¹
  u*y*u⁻¹

theorem conjugation : Laws (act (G := G)) where
  one := by intro s x; cases s <;> simp [act]
  two := by intro s x y; cases s <;> simp [act] <;> group
  three := by
    intro s t x y z
    have braid : x*y = act true x y*x := by simp [act]
    cases s <;> cases t <;> simp [act] <;> group

def words (f : A → G) : Patch A → List G
  | .straight x y => [f x.label * (f y.label)⁻¹]
  | .cross s x y z => [act s (f x.label) (f y.label) * (f z.label)⁻¹]
  | .curl s x z => [act s (f x.label) (f x.label) * (f z.label)⁻¹]
  | .pair s x y z => [act (!s) (f x.label) (act s (f x.label) (f y.label)) * (f z.label)⁻¹]
  | .slide b s t x y z v w =>
    let i := act s (f x.label) (f y.label)
    let j := if b then act t i (act s (f x.label) (f z.label))
      else act s (f x.label) (act t (f y.label) (f z.label))
    [i * (f v.label)⁻¹, j * (f w.label)⁻¹]

def rels (D : Code A) : Set (FreeGroup A) :=
  {r | ∃ p ∈ D, r ∈ words FreeGroup.of p}
abbrev PiD (D : Code A) := PresentedGroup (rels D)
abbrev gen (D : Code A) : A → PiD D := PresentedGroup.of

theorem rel_iff (D : Code A) (F : FreeGroup A →* G) :
    (∀ r ∈ rels D, F r = 1) ↔ Valid act D (F ∘ FreeGroup.of) := by
  have lemmaP (p : Patch A) : (∀ r ∈ words FreeGroup.of p, F r = 1) ↔
      holds act (F ∘ FreeGroup.of) p := by
    have mapAct (s : Bool) (x y : FreeGroup A) : F (act s x y) = act s (F x) (F y) := by
      cases s <;> simp [act]
    cases p <;> simp [words, holds, mapAct, mul_inv_eq_one]; split_ifs <;> simp [mapAct, mul_inv_eq_one]
  rw [Valid]
  simp only [← lemmaP]
  unfold rels
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h p hp r hr => h r ⟨p,hp,hr⟩, fun h r ⟨p,hp,hr⟩ => h p hp r hr⟩

theorem sound {D : Code A} (f : PiD D →* G) : Valid act D (f ∘ gen D) := by
  apply (rel_iff D (f.comp (PresentedGroup.mk _))).mp
  intro r hr
  rw [MonoidHom.comp_apply, one_of_mem hr, map_one]

def lift {D : Code A} (f : A → G) (h : Valid act D f) : PiD D →* G :=
  PresentedGroup.toGroup (f := f) ((rel_iff D (FreeGroup.lift f)).mpr
    (by simpa [Function.comp_def] using h))

@[simp] theorem lift_gen {D : Code A} (f : A → G) (h : Valid act D f) (a : A) :
    lift f h (gen D a) = f a := PresentedGroup.toGroup.of _

theorem generators (D : Code A) : Valid act D (gen D) :=
  sound (MonoidHom.id _)

theorem eliminate {D : Code A} {E : Code B} (i : A → B)
    (e : ∀ (T : Type) [Group T], Sol (act (G := T)) E ≃ Sol act D)
    (proj : ∀ (T : Type) [Group T] (f : Sol (act (G := T)) E), (e T f).val = f.val ∘ i) :
    Nonempty (PiD D ≃* PiD E) := by
  let a := e (PiD E) ⟨gen E,generators E⟩
  let b := (e (PiD D)).symm ⟨gen D,generators D⟩
  let u := lift a.val a.property
  let v := lift b.val b.property
  have hu (x) : u (gen D x) = gen E (i x) := by
    rw [show u (gen D x) = a.val x from lift_gen .., show a.val = _ from proj _ _]
    rfl
  have hv (x) : v (gen E (i x)) = gen D x := by
    rw [show v (gen E (i x)) = b.val (i x) from lift_gen ..]
    change (b.val ∘ i) x = _
    rw [← proj _ b]
    simp [b]
  have vu : v.comp u = MonoidHom.id _ := PresentedGroup.ext fun x => (congrArg v (hu x)).trans (hv x)
  have uv : u.comp v = MonoidHom.id _ := by
    let c : Sol act E := ⟨(u.comp v) ∘ gen E, sound _⟩
    have eq : c = ⟨gen E,generators E⟩ := by
      apply (e _).injective
      apply Subtype.ext
      rw [proj, proj]
      funext x
      exact (congrArg u (hv x)).trans (hu x)
    exact PresentedGroup.ext fun x => congrFun (congrArg Subtype.val eq) x
  exact ⟨MulEquiv.ofBijective u ⟨Function.LeftInverse.injective
    (show Function.LeftInverse v u from fun x => DFunLike.congr_fun vu x),
    fun y => ⟨v y, DFunLike.congr_fun uv y⟩⟩⟩

/-- top.knots.group.proof (a). Eliminate the interior generators of each disc. -/
theorem invariant {D : Code A} {E : Code B} (h : Chain D E) :
    Nonempty (PiD D ≃* PiD E) := by
  induction h with
  | localMoves h =>
    exact eliminate id (fun _ _ => Equiv.subtypeEquivRight
      (fun f => (transport conjugation h f).symm)) (by intros; rfl)
  | otherCurl s x z _ D =>
    exact eliminate id (fun _ _ => (Equiv.subtypeEquivRight
      (other_one conjugation s x z D)).symm) (by intros; rfl)
  | otherSlide s t x y z v w D =>
    have e (side : Bool) : Nonempty (PiD (.slide side s t x y z v w :: D) ≃*
        PiD (backward side s t x y z v w D)) :=
      eliminate some (fun _ _ => backEquiv conjugation side s t x y z v w D) (by intros; rfl)
    have mid : Nonempty (PiD (.slide true s t x y z v w :: D) ≃*
        PiD (.slide false s t x y z v w :: D)) :=
      eliminate id (fun _ _ => Equiv.subtypeEquivRight (fun f =>
        (transport conjugation (.rel _ _ (.disc (.three ..) D)) f).symm)) (by intros; rfl)
    exact ⟨(e true).some.symm.trans (mid.some.trans (e false).some)⟩
  | join => exact eliminate id (fun _ _ => Equiv.subtypeEquivRight
      (fun _ => by simp [cons_valid,holds])) (by intros; rfl)
  | curl => exact eliminate id (fun _ _ => Equiv.subtypeEquivRight
      (fun _ => by rw [cons_valid,cons_valid]; rfl)) (by intros; rfl)
  | expose d D => exact eliminate some (fun _ _ => (expose act d D).symm) (by intros; rfl)
  | split D x => exact (eliminate some (fun _ _ => (subdivision act D x).symm)
      (by intros; rfl)).map MulEquiv.symm
  | rename D e =>
    refine eliminate e (fun T _ => Equiv.subtypeEquiv
      (Equiv.arrowCongr e.symm (Equiv.refl T)) ?_) (by intros; rfl)
    intro f
    exact rename_valid .. 
  | symm _ i => exact ⟨i.some.symm⟩
  | trans _ _ i j => exact ⟨i.some.trans j.some⟩

open DihedralGroup
variable {n : ℕ}

-- With r acting by translation by one and s by negation, sr (-2a) reflects in a.
def sigma (x : ZMod n) : DihedralGroup n := sr (-(2*x))

theorem reflection (s : Bool) (x y : ZMod n) :
    act s (sigma x) (sigma y) = sigma (fox s x y) := by
  cases s <;> simp [act,sigma,fox,inv_sr,sr_mul_sr,r_mul_sr] <;> ring

theorem sigma_inj (h : Odd n) : Function.Injective (sigma (n := n)) := by
  have u : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr h.coprime_two_left
  intro x y he
  exact u.mul_right_inj.mp (neg_injective (sr.inj he))

theorem respects (h : Odd n) (D : Code A) (f : A → ZMod n) :
    Valid act D (sigma ∘ f) ↔ Valid fox D f := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  cases p <;> simp [holds,reflection,(sigma_inj h).eq_iff];
    split_ifs <;> simp [(sigma_inj h).eq_iff]

abbrev Reps (n : ℕ) (D : Code A) :=
  {φ : PiD D →* DihedralGroup n // ∀ a, ∃ j, φ (gen D a) = sr j}

def represent (h : Odd n) (D : Code A) (f : Colors n D) : Reps n D :=
  ⟨lift _ ((respects h D f.val).mpr f.property), fun a => ⟨-(2*f.val a),by
    rw [lift_gen]; rfl⟩⟩

/-- top.knots.group.proof (b). Reflection assignments and only those factor through the presentation. -/
theorem dihedral (h : Odd n) (D : Code A) : Function.Bijective (represent h D) := by
  constructor
  · intro f g e
    apply Subtype.ext
    funext a
    apply sigma_inj h
    have r := congrArg (fun φ : Reps n D => φ.val (gen D a)) e
    simpa [represent] using r
  · intro φ
    have pre (a : A) : ∃ x, sigma x = φ.val (gen D a) := by
      obtain ⟨j,hj⟩ := φ.property a
      let u := ZMod.unitOfCoprime 2 h.coprime_two_left
      refine ⟨↑u⁻¹ * (-j), ?_⟩
      rw [hj,sigma,← Nat.cast_two,← ZMod.coe_unitOfCoprime 2 h.coprime_two_left]
      change sr (-((u : ZMod n) * ((↑(u⁻¹) : ZMod n) * (-j)))) = sr j
      rw [← mul_assoc,Units.mul_inv,one_mul,neg_neg]
    choose f hf using pre
    have eq : sigma ∘ f = φ.val ∘ gen D := funext hf
    have ok := (respects h D f).mp (eq.symm ▸ sound φ.val)
    refine ⟨⟨f,ok⟩,Subtype.ext (PresentedGroup.ext fun a => ?_)⟩
    simpa [represent,gen] using hf a

theorem reduce_three (f : Fin 3 → G) :
    Valid act (twist true) f ↔ f 2 = f 0*f 1*(f 0)⁻¹ ∧
      f 0*f 1*f 0 = f 1*f 0*f 1 := by
  simp [Valid,twist,holds,wire,act]
  constructor
  · rintro ⟨a,b,_⟩
    refine ⟨a.symm, ?_⟩
    rw [← a] at b
    calc
      _ = (f 1*(f 0*f 1*(f 0)⁻¹)*(f 1)⁻¹)*f 1*f 0 := by rw [b]
      _ = _ := by group
  · rintro ⟨a,b⟩
    rw [a]
    refine ⟨rfl,?_,?_⟩
    · calc
        _ = f 1*f 0*f 1*(f 0)⁻¹*(f 1)⁻¹ := by group
        _ = _ := by rw [← b]; group
    · calc
        _ = f 0*f 1*f 0*(f 1)⁻¹*(f 0)⁻¹ := by group
        _ = _ := by rw [b]; group

abbrev X := gen (twist true) 0
abbrev Y := gen (twist true) 1

/-- top.knots.group.proof (c). The universal property of the two-generator braid presentation. -/
theorem braid_presentation :
    X*Y*X = Y*X*Y ∧ ∀ x y : G, x*y*x = y*x*y →
      ∃! φ : PiD (twist true) →* G, φ X = x ∧ φ Y = y := by
  refine ⟨((reduce_three _).mp (generators _)).2, ?_⟩
  intro x y h
  let f : Fin 3 → G := ![x,y,x*y*x⁻¹]
  have ok : Valid act (twist true) f := (reduce_three _).mpr ⟨rfl,h⟩
  refine ⟨lift f ok,⟨lift_gen .., lift_gen ..⟩,?_⟩
  rintro φ ⟨hx,hy⟩
  have hz := ((reduce_three _).mp (sound φ)).1
  change φ (gen _ 2) = φ X * φ Y * (φ X)⁻¹ at hz
  rw [hx,hy] at hz
  apply PresentedGroup.ext
  intro i
  rw [show PresentedGroup.of i = gen (twist true) i from rfl, lift_gen]
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- top.knots.group.proof (c). Distinct reflection images fail to commute. -/
theorem noncommuting : X*Y ≠ Y*X := by
  let f := (Trefoil.choices true).symm (0,1)
  let φ := (represent (by decide : Odd 3) _ f).val
  have hx : φ X = sigma 0 := by simp [φ,represent,X,f,Trefoil.choices]
  have hy : φ Y = sigma 1 := by simp [φ,represent,Y,f,Trefoil.choices]
  intro h
  have e := congrArg φ h
  rw [map_mul,map_mul,hx,hy] at e
  exact (by decide : sigma (0 : ZMod 3)*sigma 1 ≠ sigma 1*sigma 0) e

/-- top.knots.group.proof (c). The single free generator gives the integers. -/
theorem infinite_cyclic : Nonempty (PiD circle ≃* Multiplicative ℤ) := by
  let f : Unit → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  let u := lift f (show Valid act circle f by simp [circle,Valid])
  let v := zpowersHom _ (gen circle ())
  have left : v.comp u = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro a
    change v (u (gen circle a)) = gen circle a
    simp [v,u,f]
  have right : u.comp v = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simp [v,u,f]
  exact ⟨MulEquiv.ofBijective u ⟨Function.LeftInverse.injective
    (show Function.LeftInverse v u from fun x => DFunLike.congr_fun left x),
    fun y => ⟨v y, DFunLike.congr_fun right y⟩⟩⟩
end

/-- top.knots.group.proof. Invariance, reflection representations, the braid
presentation with noncommuting generators, and the infinite cyclic circle group. -/
theorem certificate (D : Code A) :
    (∀ {T : Type} (E : Code T), Chain D E → Nonempty (PiD D ≃* PiD E)) ∧
    (∀ {m : ℕ} (h : Odd m), Function.Bijective (represent h D)) ∧
    X*Y*X = Y*X*Y ∧
    (∀ (T : Type) [Group T] (x y : T), x*y*x = y*x*y →
      ∃! φ : PiD (twist true) →* T, φ X = x ∧ φ Y = y) ∧
    X*Y ≠ Y*X ∧ Nonempty (PiD circle ≃* Multiplicative ℤ) :=
  ⟨fun _ h => invariant h,fun h => dihedral h D,(braid_presentation (G := ℤˣ)).1,
    fun T _ => (braid_presentation (G := T)).2,noncommuting,infinite_cyclic⟩

end Arche.Lessons.Knots.KnotGroup
