import Mathlib

namespace Arche.Lessons.Matroids.FalseLinear
open Finset

open Matrix Submodule
abbrev P := Fin 7
abbrev Vec (K : Type) := Fin 3 → K
-- Ordered as 100, 010, 001, 111, 110, 101, 011.
def pts (F : Type) [Field F] : P → Vec F :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1],![1,1,0],![1,0,1],![0,1,1]]

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
def Matches (F K : Type) [Field F] [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (v : P → V) := ∀ S, LinearIndepOn F (pts F) S ↔ LinearIndepOn K v S

def tri (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (x y z : V) :=
  ∀ a b c : K, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma triLI (x y z : V) : tri K x y z ↔ LinearIndependent K ![x,y,z] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g e i
    simp [Fin.sum_univ_succ] at e
    obtain ⟨a,b,c⟩ := h (g 0) (g 1) (g 2) (by rwa [add_assoc])
    fin_cases i <;> assumption
  intro h a b c l
  have t := h ![a,b,c] (by simpa [Fin.sum_univ_succ,← add_assoc] using l)
  exact ⟨t 0,t 1,t 2⟩

lemma triDet (x y z : Vec K) : tri K x y z ↔ (Matrix.of ![x,y,z]).det ≠ 0 := by
  rw [triLI,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← linearIndependent_row_iff_isUnit]
  rfl

lemma triSet (v : P → V) (i j k : P) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    tri K (v i) (v j) (v k) ↔ LinearIndepOn K v {i,j,k} := by
  have inj : Function.Injective ![i,j,k] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  have e : Set.range ![i,j,k] = {i,j,k} := by
    ext x; simp [eq_comm]; tauto
  rw [← e,linearIndepOn_range_iff inj,triLI]
  have eq : v ∘ ![i,j,k] = ![v i,v j,v k] := by funext l; fin_cases l <;> rfl
  rw [eq]

lemma carry {v : P → V} (h : Matches F K v) {S : Set P} {i : P}
    (hi : i ∉ S) (ind : LinearIndepOn K v S)
    (l : pts F i ∈ span F (pts F '' S)) : v i ∈ span K (v '' S) := by
  by_contra n
  exact hi ((linearIndepOn_insert_iff.mp ((h _).mpr (ind.insert n))).2 l)

lemma scaled {x y z t u : V} (base : tri K x y z) (ne : u ≠ 0)
    {a b c : K} (eq : a • x + b • y + c • z = t)
    (p : ∃ r s : K, r • x + s • y = u) (q : ∃ r s : K, r • z + s • t = u) :
    ∃ r : K, r ≠ 0 ∧ u = r • (a • x + b • y) := by
  obtain ⟨i,j,h⟩ := p
  obtain ⟨l,m,g⟩ := q
  have e : (i-m*a) • x + (j-m*b) • y + (-(l+m*c)) • z = 0 := by
    calc
      _ = (i • x + j • y) - (l • z + m • (a • x + b • y + c • z)) := by module
      _ = 0 := by rw [eq,h,g,sub_self]
  obtain ⟨r,s,_⟩ := base _ _ _ e
  have v : u = m • (a • x + b • y) := by
    rw [← h,sub_eq_zero.mp r,sub_eq_zero.mp s]; module
  exact ⟨m,fun he => ne (by rw [v,he,zero_smul]),v⟩

lemma scaleTri {x y z : V} {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    tri K (a • x) (b • y) (c • z) ↔ tri K x y z := by
  constructor
  · intro h i j k l
    obtain ⟨p,q,r⟩ := h (i/a) (j/b) (k/c) (by
      simp only [← mul_smul,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb,div_mul_cancel₀ _ hc,l])
    exact ⟨(div_eq_zero_iff.mp p).resolve_right ha,(div_eq_zero_iff.mp q).resolve_right hb,
      (div_eq_zero_iff.mp r).resolve_right hc⟩
  intro h i j k l
  simp only [← mul_smul] at l
  obtain ⟨p,q,r⟩ := h _ _ _ l
  exact ⟨(mul_eq_zero.mp p).resolve_right ha,(mul_eq_zero.mp q).resolve_right hb,
    (mul_eq_zero.mp r).resolve_right hc⟩

lemma diagonal {x y z : V} (base : tri K x y z) :
    tri K (x+y) (x+z) (y+z) ↔ (2 : K) ≠ 0 := by
  have det : tri K (![1,1,0] : Vec K) ![1,0,1] ![0,1,1] ↔ (2 : K) ≠ 0 := by
    rw [triDet]
    norm_num [Matrix.det_fin_three]
  rw [← det]
  have coord (a b c : K) : a • (x+y) + b • (x+z) + c • (y+z) =
      (a+b) • x + (a+c) • y + (b+c) • z := by module
  constructor
  · intro h a b c e
    have p := congrFun e 0
    have q := congrFun e 1
    have r := congrFun e 2
    simp at p q r
    apply h
    rw [coord,p,q,r]; simp
  intro h a b c e
  rw [coord] at e
  obtain ⟨p,q,r⟩ := base _ _ _ e
  apply h
  funext i
  fin_cases i <;> simp [p,q,r]

lemma model (F : Type) [Field F] : tri F (pts F 4) (pts F 5) (pts F 6) ↔ (2 : F) ≠ 0 := by
  rw [triDet]
  norm_num [pts,Matrix.det_fin_three]


set_option maxHeartbeats 800000 in
lemma coordinates {v : P → V} (h : Matches F K v) :
    tri K (v 4) (v 5) (v 6) ↔ (2 : K) ≠ 0 := by
  have t012 : tri K (v 0) (v 1) (v 2) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t013 : tri K (v 0) (v 1) (v 3) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t023 : tri K (v 0) (v 2) (v 3) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t123 : tri K (v 1) (v 2) (v 3) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t021 : tri K (v 0) (v 2) (v 1) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t120 : tri K (v 1) (v 2) (v 0) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t230 : tri K (v 2) (v 3) (v 0) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t130 : tri K (v 1) (v 3) (v 0) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t031 : tri K (v 0) (v 3) (v 1) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t024 : tri K (v 0) (v 2) (v 4) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t015 : tri K (v 0) (v 1) (v 5) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have t106 : tri K (v 1) (v 0) (v 6) := by
    rw [triSet v _ _ _ (by decide) (by decide) (by decide),← h,
      ← triSet _ _ _ _ (by decide) (by decide) (by decide),triDet]
    norm_num [pts,Matrix.det_fin_three]
  have ht := carry (i := 3) h (by decide : (3 : P) ∉ ({0,1,2} : Set P))
    ((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t012) (by
      simp only [Set.image_insert_eq,Set.image_singleton,mem_span_triple]
      exact ⟨1,1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_triple] at ht
  obtain ⟨a,b,c,eq⟩ := ht
  have e4 : a • v 0 + b • v 1 + c • v 2 = v 3 := by
    calc
      _ = a • v 0 + b • v 1 + c • v 2 := by ac_rfl
      _ = _ := eq
  have nc : c ≠ 0 := by
    intro hz
    have l := e4
    rw [hz,zero_smul,add_zero] at l
    have := (t013 a b (-1) (by rw [l]; simp)).2.2
    exact neg_ne_zero.mpr one_ne_zero this
  have nz4 := ((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t024).ne_zero
    (by simp : (4 : P) ∈ ({0,2,4} : Set P))
  have p01 := carry (i := 4) h (by decide : (4 : P) ∉ ({0,1} : Set P))
    (((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t012).mono
      (by intro l hl; simp at hl ⊢; tauto)) (by
        simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair]
        exact ⟨1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair] at p01
  have p23 := carry (i := 4) h (by decide : (4 : P) ∉ ({2,3} : Set P))
    (((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t230).mono
      (by intro l hl; simp at hl ⊢; tauto)) (by
        simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair]
        exact ⟨-1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair] at p23
  obtain ⟨r4,nr4,d4⟩ := scaled t012 nz4 e4 p01 p23
  have e5 : a • v 0 + c • v 2 + b • v 1 = v 3 := by
    calc
      _ = a • v 0 + b • v 1 + c • v 2 := by ac_rfl
      _ = _ := eq
  have nb : b ≠ 0 := by
    intro hz
    have l := e5
    rw [hz,zero_smul,add_zero] at l
    have := (t023 a c (-1) (by rw [l]; simp)).2.2
    exact neg_ne_zero.mpr one_ne_zero this
  have nz5 := ((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t015).ne_zero
    (by simp : (5 : P) ∈ ({0,1,5} : Set P))
  have p02 := carry (i := 5) h (by decide : (5 : P) ∉ ({0,2} : Set P))
    (((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t021).mono
      (by intro l hl; simp at hl ⊢; tauto)) (by
        simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair]
        exact ⟨1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair] at p02
  have p13 := carry (i := 5) h (by decide : (5 : P) ∉ ({1,3} : Set P))
    (((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t130).mono
      (by intro l hl; simp at hl ⊢; tauto)) (by
        simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair]
        exact ⟨-1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair] at p13
  obtain ⟨r5,nr5,d5⟩ := scaled t021 nz5 e5 p02 p13
  have e6 : b • v 1 + c • v 2 + a • v 0 = v 3 := by
    calc
      _ = a • v 0 + b • v 1 + c • v 2 := by ac_rfl
      _ = _ := eq
  have na : a ≠ 0 := by
    intro hz
    have l := e6
    rw [hz,zero_smul,add_zero] at l
    have := (t123 b c (-1) (by rw [l]; simp)).2.2
    exact neg_ne_zero.mpr one_ne_zero this
  have nz6 := ((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t106).ne_zero
    (by simp : (6 : P) ∈ ({1,0,6} : Set P))
  have p12 := carry (i := 6) h (by decide : (6 : P) ∉ ({1,2} : Set P))
    (((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t120).mono
      (by intro l hl; simp at hl ⊢; tauto)) (by
        simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair]
        exact ⟨1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair] at p12
  have p03 := carry (i := 6) h (by decide : (6 : P) ∉ ({0,3} : Set P))
    (((triSet v _ _ _ (by decide) (by decide) (by decide)).mp t031).mono
      (by intro l hl; simp at hl ⊢; tauto)) (by
        simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair]
        exact ⟨-1,1,by funext i; fin_cases i <;> simp [pts]⟩)
  simp only [Set.image_insert_eq,Set.image_singleton,mem_span_pair] at p03
  obtain ⟨r6,nr6,d6⟩ := scaled t120 nz6 e6 p12 p03
  rw [d4,d5,d6,scaleTri nr4 nr5 nr6,diagonal ((scaleTri na nb nc).mpr t012)]

lemma obstruction {v : P → V} (h : Matches F K v) : (2 : F) ≠ 0 ↔ (2 : K) ≠ 0 := by
  rw [← model,← coordinates h,triSet _ _ _ _ (by decide) (by decide) (by decide),
      triSet _ _ _ _ (by decide) (by decide) (by decide),h]



lemma binaryLine {v : P → V} (h : Matches (ZMod 2) K v) : (2 : K) = 0 := by
  by_contra n
  have t := (coordinates h).mpr n
  rw [triSet v 4 5 6 (by decide) (by decide) (by decide),← h,
    ← triSet _ 4 5 6 (by decide) (by decide) (by decide)] at t
  have sumZero : pts (ZMod 2) 4 + pts (ZMod 2) 5 + pts (ZMod 2) 6 = 0 := by
    funext j
    fin_cases j <;> decide
  exact one_ne_zero (t 1 1 1 (by simpa only [one_smul] using sumZero)).1

abbrev Ground := Bool × P
def half (b : Bool) (S : Finset Ground) := univ.filter fun i => (b,i) ∈ S

def independent (S : Finset Ground) :=
  LinearIndepOn (ZMod 2) (pts (ZMod 2)) (half false S) ∧
  LinearIndepOn ℚ (pts ℚ) (half true S)

lemma dimension {A : Finset P} (h : LinearIndepOn F (pts F) A) :
    Module.finrank F (span F (pts F '' (↑A : Set P))) = A.card := by
  classical
  have l := h.id_image
  rw [← coe_image] at l ⊢
  rw [finrank_span_finset_eq_card l,card_image_iff.mpr h.injOn]

lemma augment {A B : Finset P} (h : LinearIndepOn F (pts F) A)
    (g : LinearIndepOn F (pts F) B) (lt : A.card < B.card) :
    ∃ i ∈ B \ A, LinearIndepOn F (pts F) (insert i (↑A : Set P)) := by
  by_contra! n
  have l : span F (pts F '' (↑B : Set P)) ≤ span F (pts F '' (↑A : Set P)) := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_contra ne
    have na : i ∉ A := fun ha => ne (subset_span (Set.mem_image_of_mem _ ha))
    exact n i (mem_sdiff.mpr ⟨hi,na⟩) (h.insert ne)
  have := Submodule.finrank_mono l
  rw [dimension h,dimension g] at this
  omega

lemma pieces (S : Finset Ground) : S.card = (half false S).card + (half true S).card := by
  let L := (half false S).image (Prod.mk false)
  let R := (half true S).image (Prod.mk true)
  have e : S = L ∪ R := by
    ext ⟨b,i⟩
    cases b <;> simp [L,R,half]
  have d : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨b,i⟩
    cases b <;> simp [L,R]
  exact (congrArg card e).trans ((card_union_of_disjoint d).trans (congrArg₂ (· + ·)
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))))

lemma exchange {A B : Finset Ground} (a : independent A) (b : independent B)
    (lt : A.card < B.card) : ∃ x ∈ B \ A, independent (insert x A) := by
  rw [pieces A,pieces B] at lt
  by_cases l : (half false A).card < (half false B).card
  · obtain ⟨i,hi,p⟩ := augment a.1 b.1 l
    refine ⟨(false,i),by simpa [half] using hi,?_⟩
    have e : half false (insert (false,i) A) = insert i (half false A) := by ext; simp [half]
    have f : half true (insert (false,i) A) = half true A := by ext; simp [half]
    unfold independent
    rw [e,f,coe_insert]
    exact ⟨p,a.2⟩
  obtain ⟨i,hi,p⟩ := augment a.2 b.2 (by omega)
  refine ⟨(true,i),by simpa [half] using hi,?_⟩
  have e : half true (insert (true,i) A) = insert i (half true A) := by ext; simp [half]
  have f : half false (insert (true,i) A) = half false A := by ext; simp [half]
  unfold independent
  rw [e,f,coe_insert]
  exact ⟨a.1,p⟩

lemma restrictPart (v : Ground → V) (b : Bool) (S : Set P) :
    LinearIndepOn K v (Prod.mk b '' S) ↔ LinearIndepOn K (v ∘ Prod.mk b) S := by
  let f : ↥S → Ground := fun i => (b,i.val)
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have eq : Prod.mk b '' S = Set.range f := by ext; simp [f]
  rw [eq,linearIndepOn_range_iff inj]
  rfl


namespace Incidence
open Module Submodule
variable {Edge Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
  (a b : Edge → Vertex) (Y : Finset Edge)

def edgeRel (x y : Vertex) := ∃ e ∈ Y, a e = x ∧ b e = y
abbrev Comp := Quotient (Relation.EqvGen.setoid (edgeRel a b Y))
def label (x : Vertex) : Comp a b Y := Quotient.mk _ x
noncomputable def cc := Nat.card (Comp a b Y)

omit [Fintype Vertex] [DecidableEq Vertex] in
lemma same (e) (he : e ∈ Y) : label a b Y (a e) = label a b Y (b e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)

omit [Fintype Vertex] [DecidableEq Vertex] in
lemma constant {D : Type} (p : Vertex → D) (h : ∀ e ∈ Y, p (a e) = p (b e))
    {x y} (eq : label a b Y x = label a b Y y) : p x = p y := by
  have r : Relation.EqvGen (edgeRel a b Y) x y := Quotient.exact eq
  clear eq
  induction r with
  | rel x y he => obtain ⟨e,hy,rfl,rfl⟩ := he; exact h e hy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

variable (L : Type) [Field L]
def edgeVec (e : Edge) : Vertex → L := Pi.single (a e) 1 - Pi.single (b e) 1
noncomputable def dim := finrank L (span L (edgeVec a b L '' (↑Y : Set Edge)))

lemma rankCount : dim a b Y L + cc a b Y = Fintype.card Vertex := by
  classical
  let : Fintype (Comp a b Y) := Fintype.ofFinite _
  let A : Matrix ↥Y Vertex L := Matrix.of fun e => edgeVec a b L e.val
  have ker (f : Vertex → L) : f ∈ A.mulVecLin.ker ↔ ∀ e ∈ Y, f (a e) = f (b e) := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
    change (∀ e : ↥Y, edgeVec a b L e.val ⬝ᵥ f = 0) ↔ _
    simp only [edgeVec,sub_dotProduct,single_dotProduct,one_mul,sub_eq_zero,Subtype.forall]
  let iso : (Comp a b Y → L) ≃ₗ[L] A.mulVecLin.ker :=
    { toFun := fun f => ⟨f ∘ label a b Y,(ker _).mpr fun e he => congrArg f (same a b Y e he)⟩
      invFun := fun f q => f.val q.out
      left_inv := fun f => funext fun q => congrArg f q.out_eq
      right_inv := fun f => Subtype.ext (funext fun x =>
        constant a b Y f.val ((ker _).mp f.property) (label a b Y x).out_eq)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,
      ← iso.finrank_eq,finrank_pi,finrank_pi] at h
  unfold dim cc
  rw [Set.image_eq_range,Nat.card_eq_fintype_card]
  exact h

lemma forest : LinearIndepOn L (edgeVec a b L) (↑Y : Set Edge) ↔
    Y.card + cc a b Y = Fintype.card Vertex := by
  rw [← rankCount a b Y L,Nat.add_right_cancel_iff]
  unfold LinearIndepOn dim
  rw [linearIndependent_iff_card_eq_finrank_span,Set.image_eq_range]
  simp [Set.finrank]

end Incidence

/-- comb.matroids.false-linear.witness -/
theorem certificate :
    independent ∅ ∧ (∀ A B, A ⊆ B → independent B → independent A) ∧
    (∀ A B, independent A → independent B → A.card < B.card →
      ∃ x ∈ B \ A, independent (insert x A)) ∧
    (∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] (v : Ground → W),
      ¬ (∀ S : Finset Ground, independent S ↔ LinearIndepOn L v S)) ∧
    ∀ (D X : Type) [Fintype D] [Fintype X] [DecidableEq X] (a b : D → X)
      (Y : Finset D) (L : Type) [Field L], LinearIndepOn L (Incidence.edgeVec a b L) (↑Y : Set D) ↔
        Y.card + Incidence.cc a b Y = Fintype.card X := by
  classical
  refine ⟨by simp [independent,half],?_,fun _ _ => exchange,?_,fun _ _ _ _ _ a b Y L _ => Incidence.forest a b Y L⟩
  · intro A B s h
    have m (b) : (half b A : Set P) ⊆ half b B :=
      fun _ hi => mem_filter.mpr ⟨mem_univ _,s (mem_filter.mp hi).2⟩
    exact ⟨h.1.mono (m _),h.2.mono (m _)⟩
  intro L W _ _ _ v h
  have first : Matches (ZMod 2) L (v ∘ Prod.mk false) := by
    intro S
    rw [← restrictPart]
    have e : half false (Prod.mk false '' S).toFinset = S.toFinset := by ext; simp [half]
    have z : half true (Prod.mk false '' S).toFinset = ∅ := by ext; simp [half]
    have l := h (Prod.mk false '' S).toFinset
    unfold independent at l
    rw [e,z] at l
    simpa using l
  have zero := binaryLine first
  have second : Matches ℚ L (v ∘ Prod.mk true) := by
    intro S
    rw [← restrictPart]
    have e : half true (Prod.mk true '' S).toFinset = S.toFinset := by ext; simp [half]
    have z : half false (Prod.mk true '' S).toFinset = ∅ := by ext; simp [half]
    have l := h (Prod.mk true '' S).toFinset
    unfold independent at l
    rw [e,z] at l
    simpa using l
  exact (obstruction second).mp (by norm_num) zero

end Arche.Lessons.Matroids.FalseLinear
