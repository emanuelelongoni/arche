import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.Torus
open Arche.Lessons.Simplicial.Chains
lemma classify {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (e : ∀ b, g b = 0 ↔ ∃ a, f a = b) (s : Function.Surjective g) :
    Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[R] C) := by
  have eq : LinearMap.range f = LinearMap.ker g := by
    ext b
    exact (e b).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (g.quotKerEquivOfSurjective s)⟩
abbrev V := Fin 7 → ℤ
def S : V →ₗ[ℤ] V where
  toFun x i := x (i-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def total : V →ₗ[ℤ] ℤ := ∑ i : Fin 7, LinearMap.proj i
lemma sum7 (x : V) : total x = x 0+x 1+x 2+x 3+x 4+x 5+x 6 := by
  simp [total,Fin.sum_univ_succ,add_assoc]

lemma constant (x : V) : S x = x ↔ x = fun _ => x 0 := by
  constructor
  · intro h
    have e0 : x 0 = x 1 := congrFun h 1
    have e1 : x 1 = x 2 := congrFun h 2
    have e2 : x 2 = x 3 := congrFun h 3
    have e3 : x 3 = x 4 := congrFun h 4
    have e4 : x 4 = x 5 := congrFun h 5
    have e5 : x 5 = x 6 := congrFun h 6
    funext i
    fin_cases i <;> norm_num <;> omega
  · intro h
    conv => lhs; arg 2; rw [h]
    exact h.symm

lemma integrate (x : V) : total x = 0 ↔ ∃ y, y - S y = x := by
  rw [sum7]
  constructor
  · intro h
    refine ⟨![x 0,x 0+x 1,x 0+x 1+x 2,x 0+x 1+x 2+x 3,
      x 0+x 1+x 2+x 3+x 4,x 0+x 1+x 2+x 3+x 4+x 5,0], ?_⟩
    funext i
    fin_cases i <;> simp [S,Fin.reduceFinMk]; omega
  · rintro ⟨y,rfl⟩
    change (y 0-y 6)+(y 1-y 0)+(y 2-y 1)+(y 3-y 2)+(y 4-y 3)+(y 5-y 4)+(y 6-y 5) = 0
    abel

abbrev Edges := V × V × V
abbrev Triangles := V × V

-- In the cyclic x,y,z orientations the two triangle columns are
-- x_i + y_{i+1} - z_i and y_i + x_{i+2} - z_i.
def faces : Triangles →ₗ[ℤ] Edges where
  toFun t := (t.1 + S (S t.2), S t.1 + t.2, -t.1 - t.2)
  map_add' a b := by
    simp
    exact ⟨by abel,by abel,by abel⟩
  map_smul' r a := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul,smul_add]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul,smul_add,smul_sub,smul_neg]

def X (e : Edges) := e.1 + e.2.1 + S e.2.1 + e.2.2 + S e.2.2 + S (S e.2.2)
def U (e : Edges) := e.2.1 + S e.2.2

def normal : Edges →ₗ[ℤ] V × ℤ where
  toFun e := (X e,total (U e))
  map_add' a b := by simp [X,U]; constructor <;> abel
  map_smul' r a := by apply Prod.ext <;> simp only [X,U,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul,smul_add,map_add]

lemma eliminate (e : Edges) : normal e = 0 ↔ ∃ t, faces t = e := by
  change (X e,total (U e)) = (0,0) ↔ _
  rw [Prod.mk.injEq, integrate]
  constructor
  · rintro ⟨h,b,hb⟩
    refine ⟨(-e.2.2-b,b), ?_⟩
    have y : e.2.1 = b - S b - S e.2.2 := eq_sub_of_add_eq hb.symm
    unfold X at h
    rw [y,map_sub,map_sub] at h
    apply Prod.ext
    · change -e.2.2-b + S (S b) = e.1
      rw [← sub_eq_zero]
      convert congrArg Neg.neg h using 1 <;> abel
    apply Prod.ext
    · change S (-e.2.2-b) + b = e.2.1
      rw [y,map_sub,map_neg]; abel
    change -(-e.2.2-b)-b = e.2.2
    abel

  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨by simp [faces,X]; abel,b,by simp [faces,U]; abel⟩

def spike (r : ℤ) : V := ![r,0,0,0,0,0,0]
def rep (x : V) (r : ℤ) : Edges := (x-spike r-S (spike r),spike r,0)
lemma section_eq (x : V) (r : ℤ) : normal (rep x r) = (x,r) := by
  apply Prod.ext
  · simp [normal,rep,X]; abel
  · simp [normal,rep,U,sum7,spike]

/-- top.simplicial.torus.proof, step 1. Eliminate z and identify all u's. -/
theorem edgeQuotient : Nonempty ((Edges ⧸ LinearMap.range faces) ≃ₗ[ℤ] V × ℤ) :=
  classify faces normal eliminate (fun ⟨x,r⟩ => ⟨rep x r,section_eq x r⟩)

def vertex : V × ℤ →ₗ[ℤ] V := (S - LinearMap.id).comp (LinearMap.fst ℤ V ℤ)

lemma descends (e : Edges) : vertex (normal e) =
    (S e.1-e.1) + (S (S e.2.1)-e.2.1) + (S (S (S e.2.2))-e.2.2) := by
  simp [vertex,normal,X]
  abel

/-- top.simplicial.torus.proof, step 2. Kernel on the edge quotient. -/
theorem first : Nonempty (LinearMap.ker vertex ≃ₗ[ℤ] ℤ × ℤ) := by
  refine ⟨{ toFun := fun e => (e.val.1 0,e.val.2)
            invFun := fun p => ⟨(fun _ => p.1,p.2),sub_eq_zero.mpr rfl⟩
            left_inv := ?_
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩
  intro e
  exact Subtype.ext (Prod.ext ((constant _).mp (sub_eq_zero.mp e.property)).symm rfl)

/-- top.simplicial.torus.proof, step 3. Connectedness via successive differences. -/
theorem zeroth : Nonempty ((V ⧸ LinearMap.range vertex) ≃ₗ[ℤ] ℤ) := by
  apply classify
    vertex total
  · intro x
    rw [integrate]
    exact ⟨fun ⟨y,h⟩ => ⟨(-y,0),by simp [vertex,← h]; abel⟩,
      fun ⟨e,h⟩ => ⟨-e.1,by rw [← h]; simp [vertex]; abel⟩⟩
  · exact fun r => ⟨spike r,by simp [sum7,spike]⟩

open Module
/-- top.simplicial.torus.proof, step 3. Rank-nullity twice over the integers. -/
theorem second : Nonempty (LinearMap.ker faces ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := edgeQuotient
  have a := (LinearMap.range faces).finrank_quotient_add_finrank
  rw [e.finrank_eq] at a
  have b := (LinearMap.ker faces).finrank_quotient_add_finrank
  rw [faces.quotKerEquivRange.finrank_eq] at b
  simp [Triangles,Edges,V,Module.finrank_prod] at a b
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [Module.finrank_self]
  exact (show ∀ x y : ℕ, 8+x = 21 → x+y = 14 → y = 1 by omega) _ _ a b

def edge (i : Fin 7) (j : Fin 3) : Finset (Fin 7) := {i, i+((⟨j.val,by omega⟩ : Fin 7)+1)}
def triangle (i : Fin 7) (j : Fin 2) : Finset (Fin 7) := {i,i+((⟨j.val,by omega⟩ : Fin 7)+1),i+3}

set_option maxHeartbeats 800000 in
/-- top.simplicial.torus.proof. Distinct oriented representatives and incidence. -/
theorem counts :
    (Finset.univ.image (Function.uncurry edge)).card = 21 ∧
    (Finset.univ.image (Function.uncurry triangle)).card = 14 ∧
    (∀ i j, edge i j ⊆ triangle i 0 ∨ edge i j ⊆ triangle i 1) := by
  decide



-- The vertex boundary on raw oriented edges. Its three columns are the
-- translates by 1, 2 and 3 minus the corresponding starting vertex.
def d₁ : Edges →ₗ[ℤ] V := vertex.comp normal
def d₂ : Triangles →ₗ[ℤ] LinearMap.ker d₁ :=
  faces.codRestrict _ fun t => by
    apply LinearMap.mem_ker.mpr
    rw [d₁,LinearMap.comp_apply,(eliminate _).mpr ⟨t,rfl⟩,map_zero]

/-- top.simplicial.torus.proof. The oriented chain groups and their three
homology groups, transporting the middle kernel through the elimination. -/
theorem homology :
    Fintype.card (Fin 7) = 7 ∧
    (Finset.univ.image (Function.uncurry edge)).card = 21 ∧
    (Finset.univ.image (Function.uncurry triangle)).card = 14 ∧
    Nonempty ((V ⧸ LinearMap.range d₁) ≃ₗ[ℤ] ℤ) ∧
    Nonempty ((LinearMap.ker d₁ ⧸ LinearMap.range d₂) ≃ₗ[ℤ] ℤ × ℤ) ∧
    Nonempty (LinearMap.ker faces ≃ₗ[ℤ] ℤ) := by
  refine ⟨Fintype.card_fin _,counts.1,counts.2.1,?_,?_,second⟩
  · have eq : LinearMap.range d₁ = LinearMap.range vertex := by
      ext x
      constructor
      · rintro ⟨e,rfl⟩
        exact ⟨normal e,rfl⟩
      · rintro ⟨⟨a,b⟩,rfl⟩
        exact ⟨rep a b,by rw [d₁,LinearMap.comp_apply,section_eq]⟩
    rw [eq]
    exact zeroth
  · let f : LinearMap.ker d₁ →ₗ[ℤ] LinearMap.ker vertex :=
      (normal.comp (LinearMap.ker d₁).subtype).codRestrict _ fun x => x.property
    obtain ⟨e⟩ := first
    refine (classify d₂ f ?_ ?_).map (fun h => h.trans e)
    · intro x
      constructor
      · intro h
        obtain ⟨t,ht⟩ := (eliminate x.val).mp (congrArg Subtype.val h)
        exact ⟨t,Subtype.ext ht⟩
      · rintro ⟨t,rfl⟩
        exact Subtype.ext ((eliminate _).mpr ⟨t,rfl⟩)
    · rintro ⟨⟨a,b⟩,h⟩
      have g : rep a b ∈ LinearMap.ker d₁ := by
        apply LinearMap.mem_ker.mpr
        rw [d₁,LinearMap.comp_apply,section_eq]
        exact h
      exact ⟨⟨_,g⟩,Subtype.ext (section_eq a b)⟩

end Arche.Lessons.Simplicial.Torus
