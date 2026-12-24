import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.ProjectivePlane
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

variable {R : Type} [CommRing R]
abbrev V (R : Type) := Fin 5 → R
def S (a : V R) : V R := fun i => a (i+4)
def L : V R →ₗ[R] V R where
  toFun a := S a + S (S (S a))
  map_add' a b := by funext i; simp [S]; abel
  map_smul' r a := by funext i; simp [S,mul_add]

def w (r : R) : V R := fun _ => r
def total (b : V R) := b 0+b 1+b 2+b 3+b 4
def spoke (a b : V R) := a-S a + (b-S (S b))

-- Each free rim edge occurs only in its own band face (a,L a).
lemma collapse (a b : V R) : spoke a b = (b-L a) - S (S (b-L a)) := by
  funext i
  fin_cases i <;> simp [spoke,L,S,Fin.reduceFinMk] <;> abel

lemma path (b : V R) : b - S (S b) = 0 ↔ b = w (b 0) := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have e2 : b 2 = b 0 := congrFun h 2
    have e4 : b 4 = b 2 := congrFun h 4
    have e1 : b 1 = b 4 := congrFun h 1
    have e3 : b 3 = b 1 := congrFun h 3
    funext i
    fin_cases i <;> simp [w,e3,e1,e4,e2]
  · intro h
    exact h.trans (congrArg (fun x => S (S x)) h.symm)

/-- top.simplicial.projective-plane.proof, step 1. Unique band cycle normal form and no 2-cycles. -/
theorem band (a b : V R) :
    (spoke a b = 0 ↔ ∃! r, b-L a = w r) ∧ ((a,L a) = (0,0) → a = 0) := by
  rw [collapse,path]
  refine ⟨⟨fun h => ⟨_,h,fun r hr => (congrFun hr 0).symm⟩,?_⟩,fun h => congrArg Prod.fst h⟩
  rintro ⟨r,h,_⟩
  rw [h]
  rfl

/-- top.simplicial.projective-plane.proof, step 2. Sum the five oriented boundaries. -/
theorem rim (r : R) : (0 : V R) - L (w r) = w (-(2*r)) := by
  funext i
  simp [L,S,w,two_mul]

-- Cycle coordinates are the rim and star coefficients. The coefficient on
-- [c,i] is forced by the vertex equation to be spoke a b at i.
def faces : (V R × V R) →ₗ[R] V R × V R where
  toFun t := (t.1+t.2,L t.2)
  map_add' a b := by simp; abel
  map_smul' r a := by apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,map_smul,smul_add]

lemma disc (a b : V R) : spoke a b = (a+b+S b) - S (a+b+S b) := by
  funext i
  simp [spoke,S]; abel

-- Lift the spoke part to disc triangles. Subtract the band faces on the
-- remaining rim. The remaining star is a constant multiple of w.
lemma liftCycle (a b : V R) :
    (a,b) - faces (a+b+S b,-(b+S b)) = (0,w (total b)) := by
  apply Prod.ext
  · simp [faces]
  · funext i
    fin_cases i <;> simp [faces,L,S,w,total,Fin.reduceFinMk] <;> abel

lemma pentagon (x : V R) (h : x-S x = 0) : x = w (x 0) := by
  have g := sub_eq_zero.mp h
  have e1 : x 1 = x 0 := congrFun g 1
  have e2 : x 2 = x 1 := congrFun g 2
  have e3 : x 3 = x 2 := congrFun g 3
  have e4 : x 4 = x 3 := congrFun g 4
  funext i
  fin_cases i <;> simp [w,e4,e3,e2,e1]

lemma relation (r : R) : (∃ t, faces t = (0,w r)) ↔ ∃ q, r = -(2*q) := by
  constructor
  · rintro ⟨⟨d,m⟩,h⟩
    have hm : L m = w r := congrArg Prod.snd h
    have e : m-S m = 0 := by
      have g := collapse m (L m)
      rw [sub_self,hm] at g
      change m-S m + (w r-w r) = 0-(0 : V R) at g
      simpa using g
    refine ⟨-(m 0),?_⟩
    have k := congrFun ((congrArg L (pentagon m e)).symm.trans hm) 0
    simpa [L,S,w,two_mul] using k.symm
  · rintro ⟨q,rfl⟩
    exact ⟨(w q,-w q),Prod.ext (add_neg_cancel _) (by simpa [faces] using rim q)⟩

/-- top.simplicial.projective-plane.proof, step 3. Chain-level exactness at H₁(M) and H₁(P). -/
theorem glue : Nonempty (((V R × V R) ⧸ LinearMap.range (faces (R := R))) ≃ₗ[R]
    (R ⧸ LinearMap.range (LinearMap.mul R R (-(2 : R))))) := by
  let f : R →ₗ[R] V R × V R :=
    { toFun := fun r => (0,w r)
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl }
  let g := (LinearMap.range (faces (R := R))).mkQ.comp f
  suffices Nonempty ((R ⧸ LinearMap.range (LinearMap.mul R R (-(2 : R)))) ≃ₗ[R]
      ((V R × V R) ⧸ LinearMap.range (faces (R := R)))) from this.map LinearEquiv.symm
  apply classify _ g
  · intro r
    change Submodule.Quotient.mk (p := LinearMap.range (faces (R := R))) (0,w r) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero,LinearMap.mem_range,relation]
    simp [eq_comm]
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨a,b⟩ := x
      refine ⟨total b,Eq.symm (Submodule.Quotient.eq _ |>.mpr ?_)⟩
      refine ⟨(a+b+S b,-(b+S b)),?_⟩
      change _ = (a,b) - (0,w (total b))
      rw [← liftCycle a b,sub_sub_cancel]

/-- top.simplicial.projective-plane.proof, step 3. Injectivity over ℤ and ℚ. -/
theorem second [IsDomain R] [CharZero R] : Function.Injective (faces (R := R)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨d,m⟩ h
  have hm : L m = 0 := congrArg Prod.snd h
  have g := collapse m (L m)
  rw [sub_self,hm] at g
  have e := pentagon m (by simpa [spoke,S] using g)
  have z := rim (m 0)
  rw [← e,hm] at z
  have hz : m 0 = 0 := by simpa [w] using congrFun z 0
  rw [hz] at e
  have d0 : d+m = 0 := congrArg Prod.fst h
  rw [show m = 0 from e,add_zero] at d0
  exact Prod.ext d0 e


/-- top.simplicial.projective-plane.proof. Integer and rational cokernels. -/
theorem first :
    Nonempty (((V ℤ × V ℤ) ⧸ LinearMap.range (faces (R := ℤ))) ≃ₗ[ℤ] ZMod 2) ∧
    Subsingleton ((V ℚ × V ℚ) ⧸ LinearMap.range (faces (R := ℚ))) := by
  constructor
  · obtain ⟨e⟩ := glue (R := ℤ)
    let g := (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
    refine (classify (LinearMap.mul ℤ ℤ (-2)) g ?_ ?_).map (fun h => e.trans h)
    · intro r
      change ((r : ZMod 2) = 0) ↔ ∃ q : ℤ, -2*q = r
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      constructor
      · rintro ⟨q,rfl⟩; exact ⟨-q,by ring⟩
      · rintro ⟨q,rfl⟩; exact ⟨-q,by ring⟩
    · exact ZMod.intCast_surjective
  · obtain ⟨e⟩ := glue (R := ℚ)
    have h : ∀ x, e x = 0 := by
      intro x
      generalize e x = y
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨-y/2, by change -2*(-y/2) = y; ring⟩
    exact ⟨fun x y => e.injective ((h x).trans (h y).symm)⟩
-- Use the basis [i]-[c], [c] for vertices. Each spoke maps to a basis
-- difference, and the rim and star boundaries have augmentation zero.
def incidence : (V R × V R × V R) →ₗ[R] V R × R where
  toFun e := (e.2.2-spoke e.1 e.2.1,0)
  map_add' a b := by
    apply Prod.ext
    · funext i; simp [spoke,S]; abel
    · simp
  map_smul' r a := by
    apply Prod.ext
    · funext i; simp [spoke,S]; ring
    · simp

abbrev vertices := incidence (R := ℤ)

/-- top.simplicial.projective-plane.proof. Spokes connect all vertices to c. -/
theorem zeroth : Nonempty (((V ℤ × ℤ) ⧸ LinearMap.range vertices) ≃ₗ[ℤ] ℤ) := by
  apply classify vertices (LinearMap.snd ℤ _ _)
  · rintro ⟨x,y⟩
    constructor
    · intro h
      exact ⟨(0,0,x), Prod.ext (by funext i; simp [vertices,incidence,spoke,S]) h.symm⟩
    · rintro ⟨e,h⟩
      exact (congrArg Prod.snd h).symm
  · exact fun y => ⟨(0,y),rfl⟩


def cycleCoord : LinearMap.ker (incidence (R := R)) ≃ₗ[R] V R × V R where
  toFun x := (x.val.1,x.val.2.1)
  invFun x := ⟨(x.1,x.2,spoke x.1 x.2),LinearMap.mem_ker.mpr (by simp [incidence])⟩
  left_inv x := by
    have e : x.val.2.2 - spoke x.val.1 x.val.2.1 = 0 :=
      congrArg Prod.fst (show incidence x.val = 0 from x.property)
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (sub_eq_zero.mp e).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The two types of faces contribute respectively (d,0,d-Sd) and (m,Lm,0).
lemma rawFaces (d m : V R) : (cycleCoord.symm (faces (d,m))).val = (d+m,L m,d-S d) := by
  have g : spoke m (L m) = 0 := by
    rw [collapse,sub_self]
    funext i; simp [S]
  have h : spoke (d+m) (L m) = d-S d + spoke m (L m) := by
    funext i; simp [spoke,S]; abel
  rw [g,add_zero] at h
  exact Prod.ext rfl (Prod.ext rfl h)

/-- top.simplicial.projective-plane.proof. Integer and rational homology in
the rim and star coordinates of cycleCoord. -/
theorem homology :
    Nonempty (((V ℤ × ℤ) ⧸ LinearMap.range vertices) ≃ₗ[ℤ] ℤ) ∧
    Nonempty (((V ℤ × V ℤ) ⧸ LinearMap.range (faces (R := ℤ))) ≃ₗ[ℤ] ZMod 2) ∧
    Subsingleton (LinearMap.ker (faces (R := ℤ))) ∧
    Subsingleton ((V ℚ × V ℚ) ⧸ LinearMap.range (faces (R := ℚ))) ∧
    Subsingleton (LinearMap.ker (faces (R := ℚ))) := by
  have zero (T : Type) [CommRing T] [IsDomain T] [CharZero T] :
      Subsingleton (LinearMap.ker (faces (R := T))) := by
    refine ⟨fun x y => Subtype.ext (second ?_)⟩
    exact (show faces x.val = 0 from x.property).trans (show faces y.val = 0 from y.property).symm
  exact ⟨zeroth,first.1,zero ℤ,first.2,zero ℚ⟩
end Arche.Lessons.Simplicial.ProjectivePlane
