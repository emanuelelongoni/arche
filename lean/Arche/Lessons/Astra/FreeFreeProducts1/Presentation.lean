import Arche.Lessons.Astra.FreeFreeProducts1.Shared
namespace Arche.Lessons.Astra.FreeFreeProducts1.Presentation
open Shared
universe u
variable {I : Type u} {X : I → Type u} {G : I → Type u} [∀ i, Group (G i)]
  {A B K : Type u} [Group B] [Group K]

def Presents (x : A → B) (R : Set (FreeGroup A)) : Prop :=
  (∀ r ∈ R, FreeGroup.lift x r = 1) ∧
  ∀ (T : Type u) [Group T] (f : A → T), (∀ r ∈ R, FreeGroup.lift f r = 1) →
    ∃! h : B →* T, ∀ a, h (x a) = f a

lemma word (x : A → B) (h : B →* K) (w : FreeGroup A) :
    FreeGroup.lift (fun a => h (x a)) w = h (FreeGroup.lift x w) := by
  exact DFunLike.congr_fun (show FreeGroup.lift (fun a => h (x a)) = h.comp (FreeGroup.lift x)
    from FreeGroup.ext_hom _ _ (by simp)) w

lemma canonical (R : Set (FreeGroup A)) : Presents (PresentedGroup.of (rels := R)) R := by
  constructor
  · have e : FreeGroup.lift PresentedGroup.of = PresentedGroup.mk R :=
      FreeGroup.ext_hom _ _ fun a => by rw [FreeGroup.lift_apply_of]; rfl
    exact fun r hr => by rw [e]; exact PresentedGroup.one_of_mem hr
  · intro T _ f hf
    exact ⟨PresentedGroup.toGroup hf,fun _ => PresentedGroup.toGroup.of hf,
      fun g hg => PresentedGroup.ext fun a => (hg a).trans (PresentedGroup.toGroup.of hf).symm⟩

def unionR (R : ∀ i, Set (FreeGroup (X i))) : Set (FreeGroup (Σ i, X i)) :=
  ⋃ i, FreeGroup.map (Sigma.mk i) '' R i

lemma onPart (f : (Σ i, X i) → K) (i : I) (r : FreeGroup (X i)) :
    FreeGroup.lift f (FreeGroup.map (Sigma.mk i) r) = FreeGroup.lift (fun a => f ⟨i,a⟩) r :=
  DFunLike.congr_fun (show (FreeGroup.lift f).comp (FreeGroup.map (Sigma.mk i)) =
    FreeGroup.lift (fun a => f ⟨i,a⟩) from FreeGroup.ext_hom _ _ (by simp)) r

lemma combine (R : ∀ i, Set (FreeGroup (X i))) (x : ∀ i, X i → G i)
    (hx : ∀ i, Presents (x i) (R i)) (y : (Σ i, X i) → B) (hy : Presents y (unionR R)) :
    ∃ j : ∀ i, G i →* B, UP j ∧
      (∀ i, (∀ a, j i (x i a) = y ⟨i,a⟩) ∧
        (∀ l : G i →* B, (∀ a, l (x i a) = y ⟨i,a⟩) → l = j i) ∧
        ∀ w, j i (FreeGroup.lift (x i) w) = FreeGroup.lift y (FreeGroup.map (Sigma.mk i) w)) := by
  have good (i : I) (r) (hr : r ∈ R i) : FreeGroup.lift (fun a => y ⟨i,a⟩) r = 1 := by
    rw [← onPart]
    exact hy.1 _ (Set.mem_iUnion.mpr ⟨i,r,hr,rfl⟩)
  choose j hj uj using fun i => (show ∃ l : G i →* B, (∀ a, l (x i a) = y ⟨i,a⟩) ∧ ∀ g : G i →* B, (∀ a, g (x i a) = y ⟨i,a⟩) → g = l from (hx i).2 B _ (good i))
  refine ⟨j,?_,fun i => ⟨hj i,uj i,fun w => ?_⟩⟩
  · intro T _ f
    let φ : (Σ i, X i) → T := fun a => f a.1 (x a.1 a.2)
    have ok : ∀ r ∈ unionR R, FreeGroup.lift φ r = 1 := by
      intro r hr
      obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hr
      rw [onPart]
      change FreeGroup.lift (fun a => f i (x i a)) w = 1
      rw [word,(hx i).1 w hw,map_one]
    obtain ⟨h,hh,uh⟩ := hy.2 T φ ok
    refine ⟨h,fun i => ?_,fun g hg => uh g ?_⟩
    · have eq := (hx i).2 T (fun a => f i (x i a)) (fun w hw => by rw [word,(hx i).1 w hw,map_one])
      exact eq.unique (fun a => by rw [MonoidHom.comp_apply,hj]; exact hh ⟨i,a⟩) (fun _ => rfl)
    · rintro ⟨i,a⟩
      rw [← hj]
      exact DFunLike.congr_fun (hg i) (x i a)
  · rw [← word,onPart,show (fun a => j i (x i a)) = (fun a => y ⟨i,a⟩) from funext (hj i)]


lemma allGroups (B : Type u) [Group B] : Presents (id : B → B) ((FreeGroup.lift (id : B → B)).ker : Set (FreeGroup B)) := by
  refine ⟨fun _ h => h, ?_⟩
  intro T _ f hf
  let h : B →* T := {
    toFun := f
    map_one' := by simpa using hf (FreeGroup.of 1) (by simp [MonoidHom.mem_ker])
    map_mul' := by
      intro a b
      have e := hf (FreeGroup.of (a*b) * (FreeGroup.of a * FreeGroup.of b)⁻¹)
        (by simp [MonoidHom.mem_ker])
      simpa only [map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one] using e }
  exact ⟨h,fun _ => rfl,fun _ e => MonoidHom.ext e⟩

lemma free (A : Type u) : Presents (@FreeGroup.of A) ∅ := by
  refine ⟨by simp,fun T _ f _ => ⟨FreeGroup.lift f,fun _ => FreeGroup.lift_apply_of,?_⟩⟩
  exact fun g e => FreeGroup.ext_hom _ _ (fun a => by rw [e,FreeGroup.lift_apply_of])

lemma freeUnion {Y : Type u} (e : (Σ i, X i) ≃ Y) :
    ∃ j : ∀ i, FreeGroup (X i) →* FreeGroup Y, UP j ∧
      ∀ i a, j i (FreeGroup.of a) = FreeGroup.of (e ⟨i,a⟩) := by
  have pres : Presents (fun a => FreeGroup.of (e a)) (unionR (fun _ => ∅)) := by
    refine ⟨by simp [unionR],?_⟩
    intro T _ f _
    refine ⟨FreeGroup.lift (fun y => f (e.symm y)),by simp,fun g h => FreeGroup.ext_hom _ _ ?_⟩
    intro y
    simpa using h (e.symm y)
  obtain ⟨j,h,hj⟩ := combine _ _ (fun i => free (X i)) _ pres
  exact ⟨j,h,fun i => (hj i).1⟩

abbrev C (n : ℕ) := Multiplicative (ZMod n)
def gen (n : ℕ) (_ : Unit) : C n := Multiplicative.ofAdd 1

lemma cyc (n : ℕ) : Presents (gen n) {FreeGroup.of () ^ n} := by
  constructor
  · simp [gen,← ofAdd_nsmul]
  intro T _ f hf
  have power : f () ^ n = 1 := by simpa using hf _ (Set.mem_singleton _)
  let a : {g : ℤ →+ Additive T // g n = 0} :=
    ⟨zmultiplesHom _ (Additive.ofMul (f ())),by
      change (n : ℤ) • Additive.ofMul (f ()) = 0
      rw [natCast_zsmul]
      exact congrArg Additive.ofMul power⟩
  let h : C n →* T := AddMonoidHom.toMultiplicativeLeft (ZMod.lift n a)
  have he (z : ℤ) : h (Multiplicative.ofAdd (z : ZMod n)) = f () ^ z := by
    change (ZMod.lift n a (z : ZMod n)).toMul = _
    rw [ZMod.lift_coe]
    rfl
  refine ⟨h,fun x => by cases x; simpa [gen] using he 1,?_⟩
  intro g hg
  apply MonoidHom.ext
  intro x
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x.toAdd
  have eq : x = gen n () ^ z := by
    rw [gen,← ofAdd_zsmul,zsmul_one,hz]
    rfl
  rw [eq,map_zpow,hg]
  rw [gen,← ofAdd_zsmul,zsmul_one]; exact (he z).symm

lemma inf : Presents (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ)) ∅ := by
  refine ⟨by simp,?_⟩
  intro T _ f _
  refine ⟨zpowersHom T (f ()),fun a => by cases a; change f () ^ (1 : ℤ) = _; simp,?_⟩
  intro g hg
  apply MonoidHom.ext
  intro z
  have eq : Multiplicative.ofAdd (1 : ℤ) ^ z.toAdd = z := by
    rw [← ofAdd_zsmul,zsmul_one]; simp
  exact (congrArg g eq.symm).trans ((map_zpow g _ _).trans (congrArg (· ^ z.toAdd) (hg ())))


lemma existsProduct (G : I → Type u) [∀ i, Group (G i)] :
    ∃ (P : Type u) (_ : Group P) (j : ∀ i, G i →* P), UP j := by
  let R := fun i => ((FreeGroup.lift (id : G i → G i)).ker : Set (FreeGroup (G i)))
  obtain ⟨j,h,_⟩ := combine R _ (fun i => allGroups (G i)) _ (canonical (unionR R))
  exact ⟨_,inferInstance,j,h⟩

lemma unionPresentation (R : ∀ i, Set (FreeGroup (X i))) :
    ∃ j : ∀ i, PresentedGroup (R i) →* PresentedGroup (unionR R), UP j ∧
      (∀ i, ∃! l : PresentedGroup (R i) →* PresentedGroup (unionR R),
        ∀ a, l (PresentedGroup.of a) = PresentedGroup.of ⟨i,a⟩) ∧
      (∀ i a, j i (PresentedGroup.of a) = PresentedGroup.of ⟨i,a⟩) ∧
      ∀ (P : Type u) [Group P] (k : ∀ i, PresentedGroup (R i) →* P), UP k →
        ∃ e : P ≃* PresentedGroup (unionR R), ∀ i a, e (k i (PresentedGroup.of a)) =
          PresentedGroup.of ⟨i,a⟩ := by
  obtain ⟨j,h,hj⟩ := combine R _ (fun i => canonical (R i)) _ (canonical (unionR R))
  refine ⟨j,h,fun i => ⟨j i,(hj i).1,(hj i).2.1⟩,fun i => (hj i).1,?_⟩
  intro P _ k hk
  obtain ⟨e,he⟩ := (Shared.certificate hk h).2.1
  exact ⟨e,fun i a => (DFunLike.congr_fun (he i) (PresentedGroup.of a)).trans ((hj i).1 a)⟩

lemma copies (Y : Type) :
    ∃ j : Y → Multiplicative ℤ →* FreeGroup Y, UP (G := fun _ => Multiplicative ℤ) j ∧
      ∀ i, j i (Multiplicative.ofAdd 1) = FreeGroup.of i := by
  let e : (Σ _ : Y, Unit) ≃ Y := ⟨Sigma.fst,fun i => ⟨i,()⟩,fun ⟨_,()⟩ => rfl,fun _ => rfl⟩
  have pres : Presents (fun a => FreeGroup.of (e a)) (unionR (fun _ => ∅)) := by
    refine ⟨by simp [unionR],?_⟩
    intro T _ f _
    refine ⟨FreeGroup.lift (fun y => f (e.symm y)),by simp,fun g h => FreeGroup.ext_hom _ _ ?_⟩
    intro y
    simpa using h (e.symm y)
  obtain ⟨j,h,hj⟩ := combine (G := fun _ => Multiplicative ℤ) _ _ (fun _ => inf) _ pres
  exact ⟨j,h,fun i => (hj i).1 ()⟩

def factors (m : ℕ) (n : Option ℕ) : Bool → Type
  | false => C m
  | true => match n with
    | none => Multiplicative ℤ
    | some k => C k
def rels (m : ℕ) (n : Option ℕ) : Bool → Set (FreeGroup Unit)
  | false => {FreeGroup.of () ^ m}
  | true => match n with
    | none => ∅
    | some k => {FreeGroup.of () ^ k}
instance fg (m : ℕ) (n : Option ℕ) (b : Bool) : Group (factors m n b) := by
  cases b
  · exact inferInstanceAs (Group (C m))
  cases n with
  | none => exact inferInstanceAs (Group (Multiplicative ℤ))
  | some k => exact inferInstanceAs (Group (C k))

lemma cyclicPair (m : ℕ) (n : Option ℕ) :
    ∃ j : ∀ b, factors m n b →* PresentedGroup (unionR (X := fun _ => Unit) (rels m n)), UP j := by
  have p (b) : ∃ x : Unit → factors m n b, Presents x (rels m n b) := by
    cases b
    · exact ⟨gen m,cyc m⟩
    cases n with
    | none => exact ⟨_,inf⟩
    | some k => exact ⟨_,cyc k⟩
  choose x h using p
  obtain ⟨j,hj,_⟩ := combine (X := fun _ => Unit) (rels m n) x h _ (canonical _)
  exact ⟨j,hj⟩

lemma ranks (m n : ℕ) :
    ∃ j : ∀ b : Bool, FreeGroup (Fin (if b then n else m)) →* FreeGroup (Fin (m+n)),
      UP (G := fun b : Bool => FreeGroup (Fin (if b then n else m))) j := by
  let X := fun b : Bool => Fin (if b then n else m)
  have size : Fintype.card (Σ b, X b) = Fintype.card (Fin (m+n)) := by
    simp [Fintype.card_sigma,X,add_comm]
  obtain ⟨j,h,_⟩ := freeUnion (X := X) (Fintype.equivOfCardEq size)
  exact ⟨j,h⟩

theorem certificate :
    (type_of% (@unionPresentation.{u})) ∧ (type_of% (@freeUnion.{u})) ∧
    (type_of% ranks) ∧ (type_of% copies) ∧ (type_of% cyclicPair) ∧ (type_of% (@existsProduct.{u})) :=
  ⟨@unionPresentation,@freeUnion,ranks,copies,cyclicPair,@existsProduct⟩

end Arche.Lessons.Astra.FreeFreeProducts1.Presentation
