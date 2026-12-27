import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.SmallSimple.OneSixtyEight

noncomputable section
namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Five
open Arche.Lessons.CertFour.LinIwasawa Line SmallFields
open Arche.Lessons.Astra.LinearPslSimple1
open scoped MatrixGroups
open Matrix Equiv OnePoint Subgroup

abbrev F := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev L := OnePoint F
local instance : DecidableEq L := inferInstanceAs (DecidableEq (Option F))
local instance : Fintype L := inferInstanceAs (Fintype (Option F))
abbrev G := PGL(2,F)
abbrev J := H F

def two : Fˣ := Units.mk0 (2 : F) (by decide)
def X : G := aff (1 : Fˣ) 1
def D : G := aff two 0
def T : G := Line.flip F

def x : Perm L where
  toFun z := Option.elim z (none : L) fun a => ((a + 1 : F) : L)
  invFun z := Option.elim z (none : L) fun a => ((a - 1 : F) : L)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def d : Perm L where
  toFun z := Option.elim z (none : L) fun a => ((2 * a : F) : L)
  invFun z := Option.elim z (none : L) fun a => ((3 * a : F) : L)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def t : Perm L where
  toFun z := Option.elim z (Option.some 0) fun a => if a = 0 then none else Option.some (-a⁻¹)
  invFun z := Option.elim z (Option.some 0) fun a => if a = 0 then none else Option.some (-a⁻¹)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

lemma xAct : moeb F X = x := by
  ext1 z
  induction z using OnePoint.rec with
  | infty => exact aff_infty (1 : Fˣ) 1
  | coe a => rw [moeb_apply,X,aff_coe,Units.val_one,one_mul]; rfl

lemma dAct : moeb F D = d := by
  ext1 z
  induction z using OnePoint.rec with
  | infty => exact aff_infty two 0
  | coe a => rw [moeb_apply,D,aff_coe,add_zero]; rfl

lemma tAct : moeb F T = t := by
  ext1 z
  induction z using OnePoint.rec with
  | infty => exact flip_infty
  | coe a =>
    rw [moeb_apply,T,Line.flip,Line.mk_smul,smul_some_eq_ite]
    change (if (1 : F)*a + 0 = 0 then ∞ else (((0*a + -1)/(1*a + 0) : F) : L)) = _
    simp only [one_mul,add_zero,zero_mul,zero_add,neg_div,one_div]
    rfl

def r (k : F) : Perm L where
  toFun z := Option.elim z (none : L) fun a => ((2*k-a : F) : L)
  invFun z := Option.elim z (none : L) fun a => ((2*k-a : F) : L)
  left_inv := by revert k; decide +kernel
  right_inv := by revert k; decide +kernel

def u (k : F) (c : F) (z : L) : L :=
  Option.elim z (Option.some k) fun a => if a = k then none else Option.some (k+c/(a-k))

def s (k : F) : Perm L where
  toFun := u k 1
  invFun := u k 1
  left_inv := by revert k; decide +kernel
  right_inv := by revert k; decide +kernel

def V (k : F) : Finset (Perm L) := {1,r k,s k,r k * s k}

def X' : Perm F := Equiv.addRight 1
def D' : Perm F := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3
def T' : Perm F := Equiv.swap 1 2 * Equiv.swap 3 4

def move (g : Perm L) (k : F) : Finset (Perm L) :=
  (V k).map (MulAut.conj g).toEquiv.toEmbedding

set_option maxHeartbeats 2000000 in
lemma tables :
    (∀ k, (V k).card = 4 ∧ ∀ z, (r k * s k : Perm L) z = u k (-1) z) ∧
    (∀ k l, V k = V l → k = l) ∧
    (∀ k, move x k = V (X' k)) ∧
    (∀ k, move t k = V (T' k)) ∧
    (∀ k, move d k = V (D' k)) := by
  decide +kernel

def Acts (g : G) (p : Perm F) := ∀ k, move (moeb F g) k = V (p k)

lemma Acts.unique {g : G} {p q : Perm F} (a : Acts g p) (b : Acts g q) : p = q := by
  ext1 k
  exact tables.2.1 _ _ ((a k).symm.trans (b k))

lemma Acts.mul {g h : G} {p q : Perm F} (a : Acts g p) (b : Acts h q) :
    Acts (g*h) (p*q) := by
  intro k
  rw [map_mul,Perm.mul_apply,← a,move,move,← b,move,Finset.map_map]
  congr 1

lemma Acts.one : Acts 1 1 := by
  intro k
  rw [map_one,Perm.one_apply]
  ext f
  simp [move]; rfl

lemma Acts.pow {g : G} {p : Perm F} (a : Acts g p) (n : ℕ) : Acts (g^n) (p^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Acts.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

lemma ax : Acts X X' := fun k => by rw [xAct]; exact tables.2.2.1 k
lemma at' : Acts T T' := fun k => by rw [tAct]; exact tables.2.2.2.1 k
lemma ad : Acts D D' := fun k => by rw [dAct]; exact tables.2.2.2.2 k

lemma affzero : aff (1 : Fˣ) 0 = 1 := by
  apply eq_one_of_fix (aff_infty _ _)
  all_goals rw [aff_coe]; simp

lemma translate (n : ℕ) : X^n = aff (1 : Fˣ) (n : F) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,affzero]
  | succ n ih => rw [pow_succ',ih,X,aff_mul]; simp

lemma scale (n : ℕ) : D^n = aff (two^n) 0 := by
  induction n with
  | zero => rw [pow_zero,pow_zero,affzero]
  | succ n ih => rw [pow_succ,ih,D,aff_mul,pow_succ]; simp

lemma affine (a : Fˣ) (b : F) : ∃ p, Acts (aff a b) p := by
  have au : ∀ y : Fˣ, ∃ i : Fin 4, two^i.val = y := by decide +kernel
  obtain ⟨i,rfl⟩ := au a
  have m := (ax.pow b.val).mul (ad.pow i.val)
  rw [translate,scale,aff_mul,ZMod.natCast_zmod_val,one_mul,mul_zero,zero_add] at m
  exact ⟨_,m⟩

lemma allActs (g : G) : ∃ p, Acts g p := by
  have base (z : L) : ∃ a p, Acts a p ∧ a • (∞ : L) = z := by
    induction z using OnePoint.rec with
    | infty => exact ⟨1,1,Acts.one,one_smul _ _⟩
    | coe b =>
      obtain ⟨p,hp⟩ := affine 1 b
      exact ⟨_,_,hp.mul at',by rw [mul_smul,T,flip_infty,aff_coe]; simp⟩
  obtain ⟨a,p,hp,e⟩ := base (g • (∞ : L))
  have fix : (a⁻¹*g) • (∞ : L) = ∞ := by rw [mul_smul,← e,inv_smul_smul]
  obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective (a⁻¹*g)
  rw [← hA] at fix
  obtain ⟨c,b,_,_,h⟩ := eq_aff ((fix_infty A).mp fix)
  obtain ⟨q,hq⟩ := affine c b
  rw [← h,hA] at hq
  exact ⟨_,by simpa using hp.mul hq⟩

def action : G →* Perm F where
  toFun g := (allActs g).choose
  map_one' := (allActs 1).choose_spec.unique Acts.one
  map_mul' g h := (allActs _).choose_spec.unique ((allActs g).choose_spec.mul (allActs h).choose_spec)

lemma values : action X = X' ∧ action T = T' ∧ action D = D' :=
  ⟨(allActs X).choose_spec.unique ax,(allActs T).choose_spec.unique at',
    (allActs D).choose_spec.unique ad⟩

lemma psl : Nat.card J = 60 ∧ IsSimpleGroup J := by
  obtain ⟨n,simp⟩ := Orders.tabulated (F := F) (n := 2) (m := 60)
    (by rw [Nat.card_zmod]; decide)
  obtain ⟨e⟩ := psl_equiv (F := F)
  exact ⟨(Nat.card_congr e.toEquiv).symm.trans n,e.symm.isSimpleGroup⟩

lemma sym : Nat.card (Perm F) = 120 := by rw [Nat.card_perm,Nat.card_zmod]; decide

lemma even : J.map action = alternatingGroup F := by
  have := psl.2
  let f := action.comp J.subtype
  have ne : f ⟨X,translation_mem _⟩ ≠ 1 := by
    change action X ≠ 1
    rw [values.1]
    decide
  have inj := Arche.Lessons.SmallSimple.OneSixtyEight.injective_of_simple f ne
  have card : Nat.card f.range = 60 :=
    (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm.trans psl.1
  have eq : J.map action = f.range := by
    ext g
    exact ⟨fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩,fun ⟨a,e⟩ => ⟨a.val,a.property,e⟩⟩
  rw [eq]
  apply Perm.eq_alternatingGroup_of_index_eq_two
  have h := f.range.card_mul_index
  rw [card,sym] at h
  omega

lemma bijective : Function.Bijective action := by
  have card : Nat.card G = 120 := by rw [card_pgl,Nat.card_zmod]
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨MonoidHom.range_eq_top.mp ?_,card.trans sym.symm⟩
  have lt : alternatingGroup F < action.range := by
    refine lt_of_le_not_ge ?_ ?_
    · rw [← even]
      rintro _ ⟨g,_,rfl⟩
      exact ⟨_,rfl⟩
    intro le
    have bad := le (show action D ∈ action.range from ⟨_,rfl⟩)
    rw [values.2.2] at bad
    change Perm.sign D' = 1 at bad
    norm_num [D',show (4:F) ≠ 3 by decide,show (2:F) ≠ 4 by decide,
      show (1:F) ≠ 2 by decide] at bad
  have lower := card_lt_of_lt lt
  have h := action.range.card_mul_index
  rw [sym] at h
  rw [nat_card_alternatingGroup,Nat.card_zmod,show Nat.factorial 5 / 2 = 60 by decide] at lower
  apply eq_top_of_card_eq
  rw [sym]
  by_cases k : action.range.index ≤ 1
  · interval_cases l : action.range.index <;> simp_all
  have := Nat.mul_le_mul_left (Nat.card action.range) (show 2 ≤ action.range.index by omega)
  omega

abbrev f : J →* Perm L := (moeb F).comp J.subtype

lemma f_inj : Function.Injective f :=
  moeb_injective.comp Subtype.val_injective

lemma square : d^2 = r 0 := by decide +kernel

lemma atZero : ∀ w ∈ V 0, w ∈ f.range := by
  have dj : D^2 ∈ J := by
    rw [J,← δ_ker,MonoidHom.mem_ker,scale,δ_aff,QuotientGroup.eq_one_iff]
    exact ⟨two,rfl⟩
  have a : r 0 ∈ f.range := ⟨⟨_,dj⟩,by change moeb F (D^2) = _; rw [map_pow,dAct,square]⟩
  have b : t ∈ f.range := ⟨⟨T,flip_mem⟩,tAct⟩
  have c : s 0 ∈ f.range := (show r 0 * t = s 0 by decide +kernel) ▸ mul_mem a b
  intro w hw
  simp only [V,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  exacts [one_mem _,a,c,mul_mem a c]

lemma closed : (∀ a ∈ V 0, ∀ b ∈ V 0, a*b ∈ V 0) ∧
    (∀ a ∈ V 0, a⁻¹ ∈ V 0) := by
  constructor
  · intro a ha b hb
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> decide +kernel
  intro a ha
  simp only [V,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> decide +kernel

def base : Subgroup J where
  carrier := {g | f g ∈ V 0}
  one_mem' := by simp [V]
  mul_mem' := by
    intro a b ha hb
    change f (a*b) ∈ V 0
    rw [map_mul]
    exact closed.1 _ ha _ hb
  inv_mem' := by
    intro a ha
    change f a⁻¹ ∈ V 0
    rw [map_inv]
    exact closed.2 _ ha

lemma size : Nat.card base = 4 := by
  let e : base → ↥(V 0) := fun g => ⟨f g.val,g.property⟩
  have bij : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (f_inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨w,hw⟩
    obtain ⟨g,rfl⟩ := atZero w hw
    exact ⟨⟨g,hw⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective e bij),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (tables.1 0).1

def S : Sylow 2 J := Sylow.ofCard base (by
  rw [size,psl.1]
  have h := Nat.prime_two.pow_dvd_iff_le_factorization (n := 60) (k := 2) (by decide)
  have h' := Nat.prime_two.pow_dvd_iff_le_factorization (n := 60) (k := 3) (by decide)
  rw [show (60:ℕ).factorization 2 = 2 by
    have := h.mp (by decide)
    have := mt h'.mpr (by decide)
    omega]
  rfl)

def Represents (k : F) (P : Sylow 2 J) : Prop :=
  ∀ w, w ∈ V k ↔ ∃ g : J, g ∈ P ∧ f g = w

lemma origin : Represents 0 S := by
  intro w
  constructor
  · intro hw
    obtain ⟨g,rfl⟩ := atZero w hw
    exact ⟨g,hw,rfl⟩
  rintro ⟨g,hg,rfl⟩
  exact hg

lemma transport (a : J) : Represents (action a.val 0) (a • S) := by
  intro w
  have e : move (moeb F a.val) 0 = V (action a.val 0) := (allActs a.val).choose_spec 0
  rw [← e,move,Finset.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨g,hg,rfl⟩ := (origin v).mp hv
    refine ⟨a*g*a⁻¹,⟨g,hg,rfl⟩,?_⟩
    rw [map_mul,map_mul,map_inv]
    rfl
  rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
  refine ⟨f g,(origin _).mpr ⟨g,hg,rfl⟩,?_⟩
  change f a * f g * (f a)⁻¹ = f (a*g*a⁻¹)
  rw [map_mul,map_mul,map_inv]

lemma labels (k : F) : ∃! P : Sylow 2 J, Represents k P := by
  have tr (n : ℕ) : (X'^n) 0 = (n : F) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Perm.mul_apply,ih,Nat.cast_succ]; rfl
  have e : action (X^k.val) 0 = k := by rw [map_pow,values.1,tr,ZMod.natCast_zmod_val]
  let a : J := ⟨X^k.val,pow_mem (translation_mem _) _⟩
  have b := transport a
  change Represents (action (X^k.val) 0) _ at b
  rw [e] at b
  refine ⟨_,b,?_⟩
  intro P h
  apply Sylow.ext
  ext y
  constructor
  · intro hy
    obtain ⟨g,hg,eg⟩ := (b _).mp ((h _).mpr ⟨y,hy,rfl⟩)
    exact f_inj eg ▸ hg
  intro hy
  obtain ⟨g,hg,eg⟩ := (h _).mp ((b _).mpr ⟨y,hy,rfl⟩)
  exact f_inj eg ▸ hg

lemma exhaustive (P : Sylow 2 J) : ∃! k, Represents k P := by
  have : Finite J := Nat.finite_of_card_ne_zero (by rw [psl.1]; decide)
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq J S P
  refine ⟨_,transport g,?_⟩
  intro l h
  exact tables.2.1 _ _ (Finset.ext fun w => (h w).trans ((transport g w).symm))

def numbering : F ≃ Sylow 2 J where
  toFun k := (labels k).choose
  invFun P := (exhaustive P).choose
  left_inv k := (exhaustive _).unique (exhaustive _).choose_spec.1 (labels k).choose_spec.1
  right_inv P := (labels _).unique (labels _).choose_spec.1 (exhaustive P).choose_spec.1

def iso : G ≃* Perm F := MulEquiv.ofBijective action bijective

theorem certificate :
    Nonempty (PSL(2,F) ≃* J) ∧ Nat.card J = 60 ∧ Nat.card G = 120 ∧
    Nat.card (Sylow 2 J) = 5 ∧
    (∀ k, (V k).card = 4 ∧ ∀ z, (r k * s k : Perm L) z = u k (-1) z) ∧
    (∃ e : F ≃ Sylow 2 J, ∀ k, Represents k (e k)) ∧
    moeb F X = x ∧ moeb F T = t ∧ moeb F D = d ∧
    ∃ φ : G ≃* Perm F, (∀ g, Acts g (φ g)) ∧ J.map φ.toMonoidHom = alternatingGroup F ∧
      φ X = X' ∧ φ T = T' ∧ φ D = D' := by
  exact ⟨psl_equiv,psl.1,(Nat.card_congr iso.toEquiv).trans sym,
    (Nat.card_congr numbering.symm).trans (Nat.card_zmod 5),tables.1,
    ⟨numbering,fun k => (labels k).choose_spec.1⟩,xAct,tAct,dAct,iso,
    fun g => (allActs g).choose_spec,even,values⟩

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Five
