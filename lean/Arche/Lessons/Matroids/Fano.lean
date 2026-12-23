import Mathlib

namespace Arche.Lessons.Matroids.Fano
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

lemma extension {I : Type} [Fintype I] (f : F →+* K) (A : Matrix (Fin 3) I F) :
    LinearIndependent F A.col ↔ LinearIndependent K (A.map f).col := by
  classical
  rw [← mulVec_injective_iff,← mulVec_injective_iff]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    let B := Matrix.toLin'.symm g
    have e : B * A = 1 := by
      apply Matrix.toLin'.injective
      rw [toLin'_mul,toLin'_one,show B.toLin' = g from LinearEquiv.apply_symm_apply _ _]
      exact hg
    have eq : B.map f * A.map f = 1 := by
      rw [← Matrix.map_mul,e,Matrix.map_one _ f.map_zero f.map_one]
    intro x y he
    simpa only [mulVec_mulVec,eq,one_mulVec] using congrArg (B.map f).mulVec he
  intro h x y he
  have eq : f ∘ x = f ∘ y := h (by
    funext i
    rw [← f.map_mulVec,← f.map_mulVec,he])
  exact funext fun i => f.injective (congrFun eq i)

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


lemma binaryLine {v : P → V} (h : Matches (ZMod 2) K v) : (2 : K) = 0 := by
  by_contra n
  have t := (coordinates h).mpr n
  rw [triSet v 4 5 6 (by decide) (by decide) (by decide),← h,
    ← triSet _ 4 5 6 (by decide) (by decide) (by decide)] at t
  have sumZero : pts (ZMod 2) 4 + pts (ZMod 2) 5 + pts (ZMod 2) 6 = 0 := by
    funext j
    fin_cases j <;> decide
  exact one_ne_zero (t 1 1 1 (by simpa only [one_smul] using sumZero)).1

/-- comb.matroids.fano.proof -/
theorem certificate (L : Type) [Field L] :
    (∃ (W : Type) (_ : AddCommGroup W) (_ : Module L W) (v : P → W), Matches (ZMod 2) L v) ↔
      CharP L 2 := by
  constructor
  · rintro ⟨W,add,mod,v,h⟩
    rw [CharP.charP_iff_prime_eq_zero Nat.prime_two,Nat.cast_ofNat]
    exact binaryLine h
  intro h
  let f := ZMod.castHom (dvd_refl 2) L
  refine ⟨Vec L,inferInstance,inferInstance,fun i => f ∘ pts (ZMod 2) i,?_⟩
  classical
  intro S
  let A : Matrix (Fin 3) ↥S (ZMod 2) := Matrix.of fun j i => pts (ZMod 2) i.val j
  exact extension f A

end Arche.Lessons.Matroids.Fano
