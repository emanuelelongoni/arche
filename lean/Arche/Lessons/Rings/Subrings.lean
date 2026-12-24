import Mathlib

namespace Arche.Subrings
variable {R : Type*} [Ring R]

theorem test (S : Set R) :
    (∃ T : Subring R, (T : Set R) = S) ↔
      1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.one_mem, fun _ hx _ hy => T.sub_mem hx hy, fun _ hx _ hy => T.mul_mem hx hy⟩
  · rintro ⟨ho,hs,hm⟩
    have hz : (0 : R) ∈ S := by simpa using hs 1 ho 1 ho
    have hn (x : R) (hx : x ∈ S) : -x ∈ S := by simpa using hs 0 hz x hx
    exact ⟨{carrier := S
            one_mem' := ho
            zero_mem' := hz
            neg_mem' := fun {x} hx => hn x hx
            add_mem' := fun {x y} hx hy => by simpa using hs x hx (-y) (hn y hy)
            mul_mem' := fun {x y} hx hy => hm x hx y hy}, rfl⟩

open Matrix
def corner (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,0;0,0]

theorem cornerRing : Function.Injective corner ∧ corner 0 = 0 ∧
    (∀ a b, corner (a-b) = corner a - corner b) ∧
    (∀ a b, corner (a*b) = corner a * corner b) ∧
    (∀ a, corner 1 * corner a = corner a ∧ corner a * corner 1 = corner a) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ Set.range corner := by
  have prod (a b : ℝ) : corner (a*b) = corner a * corner b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [corner, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_,?_,?_,prod,?_,?_⟩
  · intro a b h
    exact congrArg (fun M => M 0 0) h
  · ext i j; fin_cases i <;> fin_cases j <;> simp [corner]
  · intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp [corner]
  · intro a; rw [← prod, ← prod, one_mul, mul_one]; simp
  · rintro ⟨a,h⟩
    have := congrArg (fun M => M 1 1) h
    simp [corner] at this

theorem cornerStructure :
    (∃ _inst : Ring (Set.range corner),
      (∀ a b : Set.range corner, (↑(a+b) : Matrix (Fin 2) (Fin 2) ℝ) = a.val + b.val) ∧
      (∀ a b : Set.range corner, (↑(a*b) : Matrix (Fin 2) (Fin 2) ℝ) = a.val * b.val) ∧
      ((1 : Set.range corner).val = corner 1) ∧
      ∃ f : ℝ ≃+* Set.range corner, ∀ t, (f t).val = corner t) ∧
    ¬ ∃ S : Subring (Matrix (Fin 2) (Fin 2) ℝ), (S : Set _) = Set.range corner := by
  let e := Equiv.ofInjective corner cornerRing.1
  let _ := e.symm.ring
  have he (a : Set.range corner) : corner (e.symm a) = a.val :=
    congrArg Subtype.val (e.apply_symm_apply a)
  refine ⟨⟨inferInstance,?_,?_,rfl,?_⟩, ?_⟩
  · intro a b
    change corner (e.symm a + e.symm b) = a.val + b.val
    conv_rhs => rw [← he a, ← he b]
    ext i j; fin_cases i <;> fin_cases j <;> simp [corner]
  · intro a b
    change corner (e.symm a * e.symm b) = a.val * b.val
    rw [cornerRing.2.2.2.1, he, he]
  · refine ⟨{ e with map_add' := ?_, map_mul' := ?_ }, fun _ => rfl⟩
    · intro a b
      change e (a*b) = e (e.symm (e a) * e.symm (e b))
      rw [e.symm_apply_apply, e.symm_apply_apply]
    · intro a b
      change e (a+b) = e (e.symm (e a) + e.symm (e b))
      rw [e.symm_apply_apply, e.symm_apply_apply]
  · intro h
    exact cornerRing.2.2.2.2.2 ((test _).mp h).1

theorem lattice (F : Set (Subring R)) :
    (∀ x, x ∈ sInf F ↔ ∀ S ∈ F, x ∈ S) ∧
    sInf (∅ : Set (Subring R)) = ⊤ ∧ IsGLB F (sInf F) ∧
    IsLUB F (sInf (upperBounds F)) := by
  have members (G : Set (Subring R)) (x : R) :
      x ∈ sInf G ↔ ∀ S ∈ G, x ∈ S := by
    let I := {r : R | ∀ S ∈ G, r ∈ S}
    obtain ⟨T, ht⟩ := (test I).mpr ⟨fun S _ => S.one_mem,
      fun _ hx _ hy S h => S.sub_mem (hx S h) (hy S h),
      fun _ hx _ hy S h => S.mul_mem (hx S h) (hy S h)⟩
    have eq : sInf G = T := by
      apply le_antisymm
      · intro r hr
        change r ∈ (T : Set R)
        rw [ht]
        exact fun _ h => sInf_le h hr
      · apply le_sInf
        intro S h r hr
        exact (show r ∈ I by rw [← ht]; exact hr) S h
    rw [eq]
    change x ∈ (T : Set R) ↔ x ∈ I
    rw [ht]
  refine ⟨members F, ?_, ?_, ?_⟩
  · apply top_unique
    exact fun x _ => (members ∅ x).mpr (by simp)
  · exact ⟨fun _ h _ hx => (members F _).mp hx _ h,
      fun _ h x hx => (members F x).mpr fun _ hs => h hs hx⟩
  · exact ⟨fun S h => le_sInf (fun _ ht => ht h), fun _ h => sInf_le h⟩

theorem generated (X : Set R) :
    Subring.closure X = sInf {S : Subring R | X ⊆ S} ∧
    IsLeast {S : Subring R | X ⊆ S} (Subring.closure X) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx
    exact (lattice {S : Subring R | X ⊆ S}).1 x |>.mpr fun _ h => h hx
  · intro S h
    exact sInf_le (s := {S : Subring R | X ⊆ S}) h

theorem orderMatters :
    let x : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
    let y : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;1,0]
    x*y = !![1,0;0,0] ∧ y*x = !![0,0;0,1] ∧ x*y ≠ y*x := by
  decide

inductive Combo (X : Set R) : R → Prop
  | word (w : List R) (h : ∀ a ∈ w, a ∈ X) : Combo X w.prod
  | add {a b} : Combo X a → Combo X b → Combo X (a+b)
  | neg {a} : Combo X a → Combo X (-a)

theorem product {X : Set R} {a b : R} (ha : Combo X a) (hb : Combo X b) :
    Combo X (a*b) := by
  induction ha with
  | word w hw =>
    induction hb with
    | word v hv =>
      rw [← List.prod_append]
      apply Combo.word
      intro a ha
      exact (List.mem_append.mp ha).elim (hw a) (hv a)
    | add _ _ h k => rw [mul_add]; exact .add h k
    | neg _ h => rw [mul_neg]; exact .neg h
  | add _ _ h k => rw [add_mul]; exact .add h k
  | neg _ h => rw [neg_mul]; exact .neg h

theorem words (X : Set R) (x : R) : x ∈ Subring.closure X ↔ Combo X x := by
  have one : Combo X 1 := .word [] (by simp)
  have diff : ∀ a ∈ {r | Combo X r}, ∀ b ∈ {r | Combo X r}, a-b ∈ {r | Combo X r} := by
    intro a ha b hb
    rw [sub_eq_add_neg]
    exact Combo.add ha (Combo.neg hb)
  obtain ⟨S,hS⟩ := (test {r | Combo X r}).mpr ⟨one,diff,fun _ h _ k => product h k⟩
  constructor
  · intro hx
    have inc : X ⊆ S := by
      rw [hS]
      intro a ha
      simpa using Combo.word (X := X) [a] (by simpa using ha)
    have mem : x ∈ (S : Set R) := Subring.closure_le.mpr inc hx
    rwa [hS] at mem
  · intro h
    induction h with
    | word w hw =>
      induction w with
      | nil => exact one_mem _
      | cons a w ih =>
        simp only [List.forall_mem_cons] at hw
        exact mul_mem (Subring.subset_closure hw.1) (ih hw.2)
    | add _ _ h k => exact add_mem h k
    | neg _ h => exact neg_mem h

def Weighted (X : Set R) (x : R) : Prop :=
  ∃ l : List (ℤ × List R), (∀ t ∈ l, ∀ a ∈ t.2, a ∈ X) ∧
    (l.map (fun t => t.1 • t.2.prod)).sum = x

theorem weighted (X : Set R) (x : R) : x ∈ Subring.closure X ↔ Weighted X x := by
  constructor
  · intro hx
    have h := (words X x).mp hx
    clear hx
    induction h with
    | word w hw => exact ⟨[(1,w)], by simpa using hw, by simp⟩
    | add _ _ ih ik =>
      obtain ⟨l,hl,rfl⟩ := ih
      obtain ⟨r,hr,rfl⟩ := ik
      refine ⟨l ++ r,?_,by simp⟩
      intro t ht
      exact (List.mem_append.mp ht).elim (hl t) (hr t)
    | neg _ ih =>
      obtain ⟨l,hl,rfl⟩ := ih
      refine ⟨l.map (fun t => (-t.1,t.2)),?_,?_⟩
      · intro t ht
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact hl s hs
      · clear * - l
        induction l with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, neg_smul, ih, neg_add]
  · rintro ⟨l,hl,rfl⟩
    induction l with
    | nil => exact zero_mem _
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons]
      apply add_mem
      · exact (Subring.closure X).zsmul_mem ((words _ _).mpr
          (.word t.2 (hl t (by simp)))) t.1
      · exact ih fun u hu => hl u (by simp [hu])

theorem empty (x : R) : x ∈ Subring.closure (∅ : Set R) ↔ ∃ z : ℤ, (z : R) = x := by
  constructor
  · intro h
    have hw := (words ∅ x).mp h
    clear h
    induction hw with
    | word w hw =>
      cases w with
      | nil => exact ⟨1,by simp⟩
      | cons a w => exact (hw a (by simp)).elim
    | add _ _ ih ik =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := ik
      exact ⟨a+b, by simp⟩
    | neg _ ih =>
      obtain ⟨a,rfl⟩ := ih
      exact ⟨-a, by simp⟩
  · rintro ⟨z,rfl⟩
    simpa only [zsmul_one] using (Subring.closure (∅ : Set R)).zsmul_mem (one_mem _) z

open Polynomial

theorem adjoinOne {B : Type*} [CommRing B] (S : Subring B) (a : B) :
    Subring.closure (insert a (S : Set B)) = (eval₂RingHom S.subtype a).range := by
  have convolution (p q : S[X]) : eval₂ S.subtype a (p*q) =
      eval₂ S.subtype a p * eval₂ S.subtype a q := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [add_mul, eval₂_add, hp, hr, eval₂_add, add_mul]
    | monomial n b =>
      induction q using Polynomial.induction_on' with
      | add q r hq hr => rw [mul_add, eval₂_add, hq, hr, eval₂_add, mul_add]
      | monomial m c =>
        rw [monomial_mul_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
          map_mul, pow_add]
        ring
  let P := Set.range (eval₂ S.subtype a)
  have closed : ∃ T : Subring B, (T : Set B) = P := by
    apply (test P).mpr
    refine ⟨⟨1, by simp⟩,?_,?_⟩
    · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
      exact ⟨p-q, eval₂_sub _⟩
    · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
      exact ⟨p*q, convolution p q⟩
  apply le_antisymm
  · obtain ⟨T,ht⟩ := closed
    have inc : insert a (S : Set B) ⊆ T := by
      rw [ht]
      rintro x (rfl | hx)
      · exact ⟨Polynomial.X, by simp⟩
      · exact ⟨C (⟨x,hx⟩ : S), by simp⟩
    intro x hx
    have h : x ∈ (T : Set B) := Subring.closure_le.mpr inc hx
    rw [ht] at h
    exact h
  · rintro _ ⟨p,rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n b =>
      rw [coe_eval₂RingHom,eval₂_monomial]
      exact mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ b.property))
        (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) n)

theorem collision :
    Complex.I ∉ Complex.ofRealHom.range ∧
    (X^2 : ℝ[X]) ≠ C (-1) ∧
    eval₂ Complex.ofRealHom Complex.I (X^2 : ℝ[X]) =
      eval₂ Complex.ofRealHom Complex.I (C (-1)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,h⟩
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg (eval (0 : ℝ)) h
    simp at this
  · simp [eval₂_pow, Complex.I_sq]

theorem integers (S : Subring ℤ) : S = ⊤ := by
  apply top_unique
  intro n _
  simpa using S.zsmul_mem (one_mem _) n

end Arche.Subrings
