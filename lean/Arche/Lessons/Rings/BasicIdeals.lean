import Mathlib

namespace Arche.BasicIdeals

variable {R : Type*} [Ring R]

structure Absorbs {A : Type*} [NonUnitalRing A] (I : Set A) : Prop where
  zero : 0 ∈ I
  sub : ∀ {a b}, a ∈ I → b ∈ I → a - b ∈ I
  left : ∀ (r : A) {a}, a ∈ I → r * a ∈ I
  right : ∀ (r : A) {a}, a ∈ I → a * r ∈ I

theorem unit {I : Set R} (h : Absorbs I) {u v : R} (hu : u ∈ I) (hv : v*u = 1) :
    (1 : R) ∈ I ∧ I = Set.univ := by
  have one : (1 : R) ∈ I := hv ▸ h.left v hu
  exact ⟨one, Set.eq_univ_of_forall fun x => by simpa using h.left x one⟩

theorem kernel {S : Type*} [Ring S] (f : R →+* S) :
    Absorbs {x | f x = 0} ∧ (f 1 = 0 ↔ (1 : S) = 0) ∧
    ((1 : S) = 0 → {x | f x = 0} = Set.univ) := by
  have h : Absorbs {x | f x = 0} := by
    constructor
    · exact map_zero f
    · intro a b (ha : f a = 0) (hb : f b = 0)
      show f (a-b) = 0
      rw [map_sub, ha, hb, sub_zero]
    · intro r a (ha : f a = 0)
      show f (r*a) = 0
      rw [map_mul, ha, mul_zero]
    · intro r a (ha : f a = 0)
      show f (a*r) = 0
      rw [map_mul, ha, zero_mul]
  exact ⟨h, by rw [map_one], fun e => (unit h (u := 1) (v := 1)
    (show f 1 = 0 by rw [map_one, e]) (one_mul _)).2⟩

def Simple (A : Type*) [Ring A] : Prop :=
  ∀ I : Set A, Absorbs I → I = {0} ∨ I = Set.univ

theorem fieldSimple (inv : ∀ a : R, a ≠ 0 → ∃ b, b*a = 1) : Simple R := by
  intro I h
  by_cases e : ∃ a ∈ I, a ≠ (0 : R)
  · obtain ⟨a, ha, ne⟩ := e
    obtain ⟨b, hb⟩ := inv a ne
    exact Or.inr (unit h ha hb).2
  · left
    exact Set.Subset.antisymm (fun a ha => by
      exact show a = 0 from by_contra fun ne => e ⟨a, ha, ne⟩)
      (Set.singleton_subset_iff.mpr h.zero)

theorem criterion {A : Type*} [CommRing A] [Nontrivial A] :
    ((0 : A) ≠ 1 ∧ ∀ a : A, a ≠ 0 → ∃ b, b*a = 1 ∧ a*b = 1) ↔ Simple A := by
  constructor
  · intro h
    exact fieldSimple fun a ha => (h.2 a ha).imp fun _ hb => hb.1
  intro h
  refine ⟨zero_ne_one, ?_⟩
  intro a ha
  let I := {x : A | ∃ r : A, r*a = x}
  have hi : Absorbs I := by
    constructor
    · exact ⟨0, zero_mul a⟩
    · rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
      exact ⟨r-s, sub_mul r s a⟩
    · rintro t _ ⟨r,rfl⟩
      exact ⟨t*r, mul_assoc t r a⟩
    · rintro t _ ⟨r,rfl⟩
      exact ⟨t*r, by rw [mul_assoc, mul_comm t]⟩
  have mem : a ∈ I := ⟨1, one_mul _⟩
  have all := (h I hi).resolve_left (fun e => ha (by rw [e] at mem; exact mem))
  have one : (1 : A) ∈ I := all.symm ▸ Set.mem_univ _
  obtain ⟨b,hb⟩ := one
  exact ⟨b,hb,by rw [mul_comm, hb]⟩

theorem forget {A : Type*} [NonUnitalRing A] {I : Set A} (h : Absorbs I) :
    ∃ S : NonUnitalSubring A, (S : Set A) = I := by
  refine ⟨{carrier := I, zero_mem' := h.zero, neg_mem' := ?_, add_mem' := ?_, mul_mem' := fun {x y} _ hy => h.left x hy}, rfl⟩
  · intro x y hx hy
    simpa using h.sub hx (h.sub h.zero hy)
  · intro x hx
    simpa using h.sub h.zero hx

theorem evaluation (a b : ℝ) :
    Absorbs {f : C(ℝ, ℝ) | f a = b} ↔ b = 0 := by
  constructor
  · intro h
    have eq : ∀ g : C(ℝ, ℝ), g a * b = b :=
      fun g => h.left g (a := ContinuousMap.const ℝ b) rfl
    simpa using (eq 0).symm
  rintro rfl
  constructor
  · rfl
  · intro f g (hf : f a = 0) (hg : g a = 0)
    exact show f a - g a = 0 by rw [hf,hg,sub_zero]
  · intro g f (hf : f a = 0)
    exact show g a * f a = 0 by rw [hf,mul_zero]
  · intro g f (hf : f a = 0)
    exact show f a * g a = 0 by rw [hf,zero_mul]

theorem annihilator {A : Type*} [CommRing A] (X : Set A) (hn : X.Nonempty) :
    Absorbs {a : A | (fun x => a*x) '' X = {0}} := by
  have test (a : A) : (fun x => a*x) '' X = {0} ↔ ∀ x ∈ X, a*x = 0 := by
    constructor
    · intro e x hx
      have m := Set.mem_image_of_mem (fun x => a*x) hx
      rw [e] at m
      exact m
    · intro e
      obtain ⟨y,hy⟩ := hn
      exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx => e x hx)
        (Set.singleton_subset_iff.mpr ⟨y,hy,e y hy⟩)
  simp_rw [test]
  constructor
  · exact fun x _ => zero_mul x
  · intro a b ha hb x hx
    rw [sub_mul, ha x hx, hb x hx, sub_zero]
  · intro r a ha x hx
    rw [mul_assoc, ha x hx, mul_zero]
  · intro r a ha x hx
    rw [mul_comm a r, mul_assoc, ha x hx, mul_zero]

def plus (S : Subring R) (I : Set R) : Set R := {x | ∃ s ∈ S, ∃ i ∈ I, s+i = x}

theorem sum (S : Subring R) (I : Set R) (h : Absorbs I) :
    (∃ T : Subring R, (T : Set R) = plus S I) ∧ (Absorbs (plus S I) ↔ plus S I = Set.univ) := by
  have one : (1 : R) ∈ plus S I := ⟨1,S.one_mem,0,h.zero,add_zero _⟩
  constructor
  · refine ⟨{carrier := plus S I, zero_mem' := ⟨0,S.zero_mem,0,h.zero,add_zero _⟩, one_mem' := one, add_mem' := ?_, neg_mem' := ?_, mul_mem' := ?_}, rfl⟩
    · rintro _ _ ⟨s,hs,i,hi,rfl⟩ ⟨t,ht,j,hj,rfl⟩
      have add {x y : R} (hx : x ∈ I) (hy : y ∈ I) : x+y ∈ I := by
        simpa using h.sub hx (h.sub h.zero hy)
      exact ⟨s*t,S.mul_mem hs ht,i*t+s*j+i*j,
        add (add (h.right t hi) (h.left s hj)) (h.right j hi),by noncomm_ring⟩
    · rintro _ _ ⟨s,hs,i,hi,rfl⟩ ⟨t,ht,j,hj,rfl⟩
      exact ⟨s+t,S.add_mem hs ht,i+j,by simpa using h.sub hi (h.sub h.zero hj),by abel⟩
    · rintro _ ⟨s,hs,i,hi,rfl⟩
      exact ⟨-s,S.neg_mem hs,-i,by simpa using h.sub h.zero hi,by abel⟩
  · refine ⟨fun hp => (unit hp one (one_mul _)).2, fun e => ?_⟩
    rw [e]
    constructor <;> intros <;> trivial

theorem rationals :
    plus (⊥ : Subring ℚ) {0} = Set.range (Int.cast : ℤ → ℚ) ∧
    ¬ Absorbs (plus (⊥ : Subring ℚ) {0}) := by
  constructor
  · ext x
    constructor
    · rintro ⟨s,hs,i,hi,rfl⟩
      rw [show i = 0 from hi,add_zero]
      exact Subring.mem_bot.mp hs
    · rintro ⟨n,rfl⟩
      exact ⟨_,Subring.mem_bot.mpr ⟨n,rfl⟩,0,rfl,add_zero _⟩
  intro h
  have one : (1 : ℚ) ∈ plus (⊥ : Subring ℚ) {0} := ⟨1,one_mem _,0,rfl,add_zero _⟩
  obtain ⟨s,hs,i,hi,e⟩ := h.left (1/2) one
  obtain ⟨n,rfl⟩ := Subring.mem_bot.mp hs
  have ei : i = 0 := hi
  rw [ei,add_zero,mul_one] at e
  have bad : n * 2 = 1 := by exact_mod_cast (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp e
  omega

theorem gaussian :
    ∃ S : Subring GaussianInt, (S : Set GaussianInt) = {z | z.im = 0} ∧
      ¬ Absorbs (S : Set GaussianInt) := by
  let S : Subring GaussianInt :=
    {carrier := {z | z.im = 0}
     zero_mem' := rfl
     one_mem' := rfl
     add_mem' := by
       intro x y (hx : x.im = 0) (hy : y.im = 0)
       change x.im + y.im = 0
       rw [hx,hy,add_zero]
     neg_mem' := by
       intro x (hx : x.im = 0)
       change -x.im = 0
       rw [hx,neg_zero]
     mul_mem' := by
       intro x y (hx : x.im = 0) (hy : y.im = 0)
       change x.re * y.im + x.im * y.re = 0
       rw [hx,hy,mul_zero,zero_mul,add_zero]}
  refine ⟨S,rfl,fun h => ?_⟩
  let i : GaussianInt := ⟨0,1⟩
  have m := h.left i S.one_mem
  rw [mul_one] at m
  exact one_ne_zero (show (1 : ℤ) = 0 from m)

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def row : Set M := {A | ∀ j, A 1 j = 0}

theorem matrixRow :
    (0 : M) ∈ row ∧ (∀ A ∈ row, ∀ B ∈ row, A - B ∈ row) ∧
    (∀ A ∈ row, ∀ B : M, A * B ∈ row) ∧ (∃ A ∈ row, ∃ B : M, B*A ∉ row) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro A h B k j
    simp [Matrix.sub_apply,h j,k j]
  · intro A h B j
    simp [Matrix.mul_apply,show ∀ i, A 1 i = 0 from h]
  · refine ⟨!![1,0;0,0], ?_, !![0,0;1,0], ?_⟩
    · intro j
      fin_cases j <;> rfl
    · intro h
      have e := h 0
      norm_num [Matrix.mul_apply,Fin.sum_univ_two] at e

theorem sumExercise (S : Subring R) (I : Set R) (h : Absorbs I) :
    ((∃ T : Subring R, (T : Set R) = plus S I) ∧ (Absorbs (plus S I) ↔ plus S I = Set.univ)) ∧
    (plus (⊥ : Subring ℚ) {0} = Set.range (Int.cast : ℤ → ℚ) ∧
      ¬ Absorbs (plus (⊥ : Subring ℚ) {0})) :=
  ⟨sum S I h, rationals⟩

end Arche.BasicIdeals

namespace Arche.BasicIdeals
variable {R : Type*} [Ring R]

theorem unitAndSubring {I : Set R} (h : Absorbs I) :
    (∀ u v : R, u ∈ I → v*u = 1 → (1 : R) ∈ I ∧ I = Set.univ) ∧
    (I ≠ Set.univ → ∀ S : Subring R, (S : Set R) ≠ I) := by
  refine ⟨fun _ _ hu hv => unit h hu hv,fun proper S e => ?_⟩
  have one : (1 : R) ∈ I := e ▸ S.one_mem
  exact proper (unit h one (one_mul _)).2

theorem conventions {A : Type*} [NonUnitalRing A] {I : Set A} (h : Absorbs I) :
    (∃ S : NonUnitalSubring A, (S : Set A) = I) ∧
    (∀ J : Set R, Absorbs J → ((∃ S : Subring R, (S : Set R) = J) ↔ J = Set.univ)) ∧
    ¬ Absorbs ((⊥ : Subring ℚ) : Set ℚ) := by
  refine ⟨forget h,?_,?_⟩
  · intro J hj
    constructor
    · rintro ⟨S,hs⟩
      exact by_contra fun proper => (unitAndSubring hj).2 proper S hs
    · rintro rfl
      exact ⟨⊤,rfl⟩
  · have eq : ((⊥ : Subring ℚ) : Set ℚ) = Set.range (Int.cast : ℤ → ℚ) := by
      ext x
      exact Subring.mem_bot
    rw [eq,← rationals.1]
    exact rationals.2
end Arche.BasicIdeals
