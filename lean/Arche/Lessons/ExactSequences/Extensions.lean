import Mathlib

namespace Arche.Lessons.ExactSequences.Extensions

open Function
variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {K : Type*} [AddCommGroup K] [Module R K]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {E : Type*} [AddCommGroup E] [Module R E]
variable {F : Type*} [AddCommGroup F] [Module R F]
variable (k : K →ₗ[R] P) (π : P →ₗ[R] C)

def restrictions (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule ℤ (K →ₗ[R] A) :=
  LinearMap.range ({
    toFun := fun v => v.comp k
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } : (P →ₗ[R] A) →ₗ[ℤ] (K →ₗ[R] A))

def represents (i : A →ₗ[R] E) (q : E →ₗ[R] C) (u : K →ₗ[R] A) :=
  ∃ w : P →ₗ[R] E, (∀ x, q (w x) = π x) ∧ ∀ z, w (k z) = i (u z)

private theorem factor (i : A →ₗ[R] E) (q : E →ₗ[R] C)
    (hi : Injective i) (ex : Exact i q) (w : P →ₗ[R] E) (h : ∀ x, q (w x) = 0) :
    ∃ v : P →ₗ[R] A, ∀ x, i (v x) = w x := by
  choose v hv using fun x => (ex (w x)).mp (h x)
  exact ⟨{ toFun := v
           map_add' := by intros; apply hi; simp [hv]
           map_smul' := by intros; apply hi; simp [hv] },hv⟩

/-- mod.exact.extensions.proof, step 1. Lift the presentation and restrict. -/
theorem lift [Module.Projective R P] (ep : Exact k π)
    (i : A →ₗ[R] E) (q : E →ₗ[R] C) (hi : Injective i) (ex : Exact i q)
    (sq : Surjective q) : ∃ u, represents k π i q u := by
  obtain ⟨w,hw⟩ := Module.projective_lifting_property q π sq
  have eq (x) : q (w x) = π x := DFunLike.congr_fun hw x
  obtain ⟨u,hu⟩ := factor i q hi ex (w.comp k) (fun z => (eq _).trans (ep.apply_apply_eq_zero z))
  exact ⟨u,w,eq,fun z => (hu z).symm⟩

private theorem uniqueClass (i : A →ₗ[R] E) (q : E →ₗ[R] C) (hi : Injective i)
    (ex : Exact i q) {u v : K →ₗ[R] A} (hu : represents k π i q u)
    (hv : represents k π i q v) :
    (restrictions k A).mkQ u = (restrictions k A).mkQ v := by
  obtain ⟨w,hw,rw'⟩ := hu
  obtain ⟨t,ht,rt⟩ := hv
  obtain ⟨d,hd⟩ := factor i q hi ex (w-t) (by intro x; simp [hw,ht])
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨d,LinearMap.ext fun z => hi ?_⟩
  change i (d (k z)) = i (u z - v z)
  rw [hd,LinearMap.sub_apply,rw',rt,map_sub]

private theorem adjust (i : A →ₗ[R] E) (q : E →ₗ[R] C) (ex : Exact i q)
    {u v : K →ₗ[R] A} (hu : represents k π i q u)
    (h : (restrictions k A).mkQ u = (restrictions k A).mkQ v) :
    represents k π i q v := by
  obtain ⟨w,hw,rw'⟩ := hu
  obtain ⟨d,hd⟩ := (Submodule.Quotient.eq (restrictions k A)).mp h
  refine ⟨w - i.comp d,fun x => ?_,fun z => ?_⟩
  · simp [hw,ex.apply_apply_eq_zero]
  · have eq : d (k z) = u z - v z := DFunLike.congr_fun hd z
    simp [rw',eq]

abbrev rel (u : K →ₗ[R] A) := (u.prod (-k)).range
abbrev model (u : K →ₗ[R] A) := (A × P) ⧸ rel k u

/-- mod.exact.extensions.proof, step 2 and the first inverse. Every
representative gives an extension with the tautological lift. -/
theorem realize (ik : Injective k) (ep : Exact k π) (sp : Surjective π) (u : K →ₗ[R] A) :
    ∃ (i : A →ₗ[R] model k u) (q : model k u →ₗ[R] C),
      Injective i ∧ Exact i q ∧ Surjective q ∧ represents k π i q u ∧
      (∀ a, i a = (rel k u).mkQ (a,0)) ∧ ∀ x, q ((rel k u).mkQ x) = π x.2 := by
  let L := rel k u
  let i := L.mkQ.comp (LinearMap.inl R A P)
  have hi : Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero L).mp
      (show L.mkQ (a,0) = 0 from ha)
    have h : -k z = 0 := congrArg Prod.snd hz
    have zero := ik ((neg_eq_zero.mp h).trans (map_zero k).symm)
    have eq : u z = a := congrArg Prod.fst hz
    simpa [zero] using eq.symm
  let t := π.comp (LinearMap.snd R A P)
  have le : L ≤ t.ker := by
    rintro _ ⟨z,rfl⟩
    change π (-k z) = 0
    rw [map_neg,ep.apply_apply_eq_zero,neg_zero]
  let q := L.liftQ t le
  have sq : Surjective q := by
    intro c
    obtain ⟨x,hx⟩ := sp c
    exact ⟨L.mkQ (0,x),hx⟩
  have reduce (a : A) (z : K) : i (a + u z) = L.mkQ (a,k z) := by
    apply (Submodule.Quotient.eq L).mpr
    exact ⟨z,Prod.ext (by change u z = a + u z - a; abel)
      (by change -k z = 0 - k z; simp)⟩
  have ex : Exact i q := by
    intro y
    constructor
    · obtain ⟨⟨a,x⟩,rfl⟩ := L.mkQ_surjective y
      intro h
      obtain ⟨z,rfl⟩ := (ep x).mp h
      exact ⟨_,reduce a z⟩
    · rintro ⟨a,rfl⟩
      exact map_zero π
  refine ⟨i,q,hi,ex,sq,⟨L.mkQ.comp (LinearMap.inr R A P),fun _ => rfl,?_⟩,
    fun _ => rfl,fun _ => rfl⟩
  intro z
  exact (show i (u z) = L.mkQ (0,k z) by simpa using reduce 0 z).symm

-- The short five lemma with identities on the ends.
private theorem five (i : A →ₗ[R] E) (q : E →ₗ[R] C) (j : A →ₗ[R] F) (r : F →ₗ[R] C)
    (ex : Exact i q) (sq : Surjective q) (hj : Injective j) (ey : Exact j r)
    (h : E →ₗ[R] F) (l : ∀ a, h (i a) = j a) (t : ∀ x, r (h x) = q x) :
    Bijective h := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := (ex x).mp (by rw [← t,hx,map_zero])
    have zero := hj ((l a).symm.trans (hx.trans (map_zero j).symm))
    rw [zero,map_zero]
  · intro y
    obtain ⟨x,hx⟩ := sq (r y)
    obtain ⟨a,ha⟩ := (ey (y - h x)).mp (by rw [map_sub,t,hx,sub_self])
    exact ⟨i a + x,by rw [map_add,l,ha,sub_add_cancel]⟩

private theorem compareModel (u : K →ₗ[R] A) (i : A →ₗ[R] model k u)
    (q : model k u →ₗ[R] C) (ex : Exact i q) (sq : Surjective q)
    (li : ∀ a, i a = (rel k u).mkQ (a,0)) (rq : ∀ x, q ((rel k u).mkQ x) = π x.2)
    (j : A →ₗ[R] F) (r : F →ₗ[R] C) (hj : Injective j) (ey : Exact j r)
    (hu : represents k π j r u) :
    ∃ h : model k u ≃ₗ[R] F, (∀ a, h (i a) = j a) ∧ ∀ x, r (h x) = q x := by
  obtain ⟨w,hw,eq⟩ := hu
  let t := j.coprod w
  have le : rel k u ≤ t.ker := by
    rintro _ ⟨z,rfl⟩
    change j (u z) + w (-k z) = 0
    rw [map_neg,eq,add_neg_cancel]
  let h := (rel k u).liftQ t le
  have l (a) : h (i a) = j a := by
    rw [li]
    change j a + w 0 = _
    simp
  have right (x) : r (h x) = q x := by
    obtain ⟨y,rfl⟩ := (rel k u).mkQ_surjective x
    rw [rq]
    change r (j y.1 + w y.2) = _
    rw [map_add,ey.apply_apply_eq_zero,hw,zero_add]
  exact ⟨LinearEquiv.ofBijective h (five i q j r ex sq hj ey h l right),l,right⟩

/-- mod.exact.extensions.proof, steps 1 and 3. Equivalence is precisely
equality of classes. Together with lift and realize this is bijectivity. -/
theorem classify (ik : Injective k) (ep : Exact k π) (sp : Surjective π)
    (i : A →ₗ[R] E) (q : E →ₗ[R] C) (j : A →ₗ[R] F) (r : F →ₗ[R] C)
    (hi : Injective i) (ex : Exact i q) (hj : Injective j) (ey : Exact j r)
    {u v : K →ₗ[R] A} (hu : represents k π i q u) (hv : represents k π j r v) :
    (∃ h : E ≃ₗ[R] F, (∀ a, h (i a) = j a) ∧ ∀ x, r (h x) = q x) ↔
      (restrictions k A).mkQ u = (restrictions k A).mkQ v := by
  constructor
  · rintro ⟨h,l,t⟩
    obtain ⟨w,hw,eq⟩ := hu
    exact uniqueClass k π j r hj ey
      ⟨h.toLinearMap.comp w,fun x => (t _).trans (hw x),
        fun z => (congrArg h (eq z)).trans (l _)⟩ hv
  intro eq
  have same := adjust k π j r ey hv eq.symm
  obtain ⟨a,b,_,ab,sb,_,la,rb⟩ := realize k π ik ep sp u
  obtain ⟨f,lf,rf⟩ := compareModel k π u a b ab sb la rb i q hi ex hu
  obtain ⟨g,lg,rg⟩ := compareModel k π u a b ab sb la rb j r hj ey same
  refine ⟨f.symm.trans g,fun x => ?_,fun y => ?_⟩
  · change g (f.symm (i x)) = _
    rw [← lf,f.symm_apply_apply,lg]
  · change r (g (f.symm y)) = _
    rw [rg,← rf,f.apply_symm_apply]

/-- mod.exact.extensions.proof, step 4. A zero restriction descends to C. -/
theorem split (ep : Exact k π) (sp : Surjective π) (i : A →ₗ[R] E) (q : E →ₗ[R] C)
    (hi : Injective i) (ex : Exact i q) {u : K →ₗ[R] A} (hu : represents k π i q u) :
    (∃ s : C →ₗ[R] E, ∀ c, q (s c) = c) ↔ (restrictions k A).mkQ u = 0 := by
  rw [← map_zero (restrictions k A).mkQ]
  constructor
  · rintro ⟨s,hs⟩
    apply uniqueClass k π i q hi ex hu
    exact ⟨s.comp π,fun x => hs _,fun z => by simp [ep.apply_apply_eq_zero]⟩
  intro h
  obtain ⟨w,hw,hk⟩ := adjust k π i q ex hu h
  have le : π.ker ≤ w.ker := by
    intro x hx
    obtain ⟨z,rfl⟩ := (ep x).mp hx
    exact (hk z).trans (map_zero i)
  refine ⟨LinearMap.liftOfSurjective sp ⟨w,le⟩,fun c => ?_⟩
  obtain ⟨x,rfl⟩ := sp c
  rw [LinearMap.equivOfSurjective_apply sp le,hw]
end Arche.Lessons.ExactSequences.Extensions
