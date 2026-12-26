import Mathlib

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Realisations

open DihedralGroup Matrix

structure M where
  swap : Bool
  x : Bool
  y : Bool
  deriving DecidableEq, Fintype

instance : Group M where
  one := ⟨false,false,false⟩
  mul a b := ⟨a.swap ^^ b.swap, a.x ^^ (if a.swap then b.y else b.x),
    a.y ^^ (if a.swap then b.x else b.y)⟩
  inv a := if a.swap then ⟨true,a.y,a.x⟩ else a
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_assoc := by decide +kernel

def sign (x : Bool) : ℝ := if x then -1 else 1

def signed (a : M) : Matrix (Fin 2) (Fin 2) ℝ :=
  if a.swap then !![0, sign a.x; sign a.y, 0] else !![sign a.x, 0; 0, sign a.y]

private theorem sign_mul (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

theorem signed_mul (a b : M) : signed (a*b) = signed a * signed b := by
  rcases a with ⟨_ | _,x,y⟩ <;> rcases b with ⟨_ | _,z,w⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [signed, show ∀ a b : M, a * b = M.mk (a.swap ^^ b.swap)
      (a.x ^^ (if a.swap then b.y else b.x)) (a.y ^^ (if a.swap then b.x else b.y))
        from fun _ _ => rfl, sign_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sign_eq {x y : Bool} : sign x = sign y ↔ x = y := by
  cases x <;> cases y <;> norm_num [sign]

private lemma sign_ne (x : Bool) : sign x ≠ 0 := by cases x <;> norm_num [sign]

theorem signed_inj : Function.Injective signed := by
  rintro ⟨_ | _,x,y⟩ ⟨_ | _,z,w⟩ h <;>
    have h₁ := congrArg (fun A => A 0 0) h <;>
    have h₂ := congrArg (fun A => A 1 1) h <;>
    have h₃ := congrArg (fun A => A 0 1) h <;>
    have h₄ := congrArg (fun A => A 1 0) h <;>
    simp [signed, sign_ne, Ne.symm (sign_ne _), sign_eq] at h₁ h₂ h₃ h₄ <;> simp_all

structure T where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  deriving DecidableEq, Fintype

instance : Group T where
  one := ⟨0,0,0⟩
  mul x y := ⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩
  inv x := ⟨x.a,x.b,x.c+x.a*x.b⟩
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_assoc := by decide +kernel

def U (x : T) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1,x.a,x.c;0,1,x.b;0,0,1]

theorem U_mul (x y : T) : U (x*y) = U x * U y := by
  change U ⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem U_inj : Function.Injective U := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have ha : a = d := congrArg (fun A => A 0 1) h
  have hb : b = e := congrArg (fun A => A 1 2) h
  have hc : c = f := congrArg (fun A => A 0 2) h
  rw [ha,hb,hc]

structure Pair where
  k : ZMod 4
  j : ZMod 2
  deriving DecidableEq, Fintype

instance : Group Pair where
  one := ⟨0,0⟩
  mul x y := ⟨x.k + (if x.j = 0 then y.k else -y.k), x.j+y.j⟩
  inv x := ⟨if x.j = 0 then -x.k else x.k,x.j⟩
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_assoc := by decide +kernel

abbrev Sym := Equiv.Perm (ZMod 4)

def corners : DihedralGroup 4 →* Sym where
  toFun
    | r i => Equiv.addLeft i
    | sr i => { toFun := fun x => 1 - (i+x)
                invFun := fun x => 1 - (i+x)
                left_inv := by intro x; abel
                right_inv := by intro x; abel }
  map_one' := by ext x; exact zero_add x
  map_mul' := by
    rintro (i|i) (j|j) <;> ext x <;>
      simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,Equiv.Perm.mul_apply,
        Equiv.coe_fn_mk,Equiv.coe_addLeft] <;> abel

theorem faithful : Function.Injective corners := by
  have h : ∀ x y : DihedralGroup 4,
      corners x 0 = corners y 0 → corners x 1 = corners y 1 → x = y := by decide +kernel
  exact fun x y e => h x y (congrArg (· 0) e) (congrArg (· 1) e)

def P : Subgroup Sym := Subgroup.closure {corners (r 1), corners (sr 0)}

private theorem image_eq : corners.range = P := by
  have h1 : corners (r 1) ∈ P := Subgroup.subset_closure (by simp)
  have hs : corners (sr 0) ∈ P := Subgroup.subset_closure (by simp)
  have hr (i : ZMod 4) : corners (r i) ∈ P := by
    simpa [← map_pow, r_pow] using P.pow_mem h1 i.val
  apply le_antisymm
  · rintro _ ⟨i,rfl⟩
    cases i with
    | r i => exact hr i
    | sr i => simpa [← map_mul] using P.mul_mem hs (hr i)
  · apply Subgroup.closure_le.mpr
    rintro x (rfl|hx)
    · exact ⟨_,rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨_,hx.symm⟩

private def syl (K : Subgroup Sym) (h : Nat.card K = 8) : Sylow 2 Sym :=
  Sylow.ofCard K (by
    rw [h,Nat.card_eq_fintype_card,Fintype.card_perm,ZMod.card]
    decide)

theorem permutations : (∀ x : ZMod 4, corners (r 1) x = 1+x ∧ corners (sr 0) x = 1-x) ∧
    corners.range = P ∧ Function.Injective corners ∧
    Nonempty (DihedralGroup 4 ≃* P) ∧ (∃ L : Sylow 2 Sym, L.toSubgroup = P) ∧
    ∀ K : Subgroup Sym, Nat.card K = 8 → Nonempty (P ≃* K) := by
  have e : Nonempty (DihedralGroup 4 ≃* P) := by
    rw [← image_eq]
    exact ⟨MonoidHom.ofInjective faithful⟩
  obtain ⟨e⟩ := e
  have hp : Nat.card P = 8 := (Nat.card_congr e.toEquiv).symm.trans nat_card
  exact ⟨by decide, image_eq, faithful, ⟨e⟩, ⟨syl P hp, rfl⟩,
    fun K hk => ⟨Sylow.equiv (syl P hp) (syl K hk)⟩⟩
