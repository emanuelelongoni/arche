import Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Recognition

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
                left_inv := by intro x; ring
                right_inv := by intro x; ring }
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
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl|hx)
    · exact ⟨_,rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨_,hx.symm⟩

private def syl (K : Subgroup Sym) (h : Nat.card K = 8) : Sylow 2 Sym :=
  (IsPGroup.of_card (p := 2) (n := 3) h).toSylow (by
    have e := K.card_mul_index
    rw [h,Nat.card_eq_fintype_card,Fintype.card_perm,ZMod.card] at e
    change 8*K.index = 24 at e
    omega)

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

private theorem four {G : Type} [Group G] (a : G) (h : a^2 ≠ 1) (h4 : a^4 = 1) :
    orderOf a = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) h h4

private theorem outside {G : Type} [Group G] {a b : G} (h : a*b ≠ b*a) :
    b ∉ Subgroup.zpowers a := by
  rintro ⟨k,rfl⟩
  exact h ((Commute.refl a).zpow_right k).eq

def R : M := ⟨true,true,false⟩
def S : M := ⟨false,true,false⟩

theorem matrices : Function.Injective signed ∧ (∀ a b, signed (a*b) = signed a * signed b) ∧
    ∃ e : DihedralGroup 4 ≃* M, e (r 1) = R ∧ e (sr 0) = S ∧
      signed R = !![0,-1;1,0] ∧ signed S = !![-1,0;0,1] := by
  let f : M →* ℝ := {
    toFun := fun x => (signed x).det
    map_one' := by
      change (signed ⟨false,false,false⟩).det = 1
      norm_num [signed,sign,det_fin_two]
    map_mul' := fun x y => by rw [signed_mul,det_mul] }
  have hr : f R = 1 := by change (signed R).det = 1; norm_num [R,signed,sign,det_fin_two]
  have hs : f S = -1 := by change (signed S).det = -1; norm_num [S,signed,sign,det_fin_two]
  have ho : S ∉ Subgroup.zpowers R := by
    rintro ⟨k,hk⟩
    have hh := congrArg f hk
    rw [hs] at hh
    have hy : R^k ∈ Subgroup.zpowers R := ⟨k,rfl⟩
    rw [mem_zpowers_iff_mem_range_orderOf,Finset.mem_image] at hy
    obtain ⟨i,_,hi⟩ := hy
    change f (R ^ k) = -1 at hh
    rw [← hi,map_pow,hr,one_pow] at hh
    norm_num at hh
  obtain ⟨e,he,hf⟩ := Recognition.recognise (by rw [Nat.card_eq_fintype_card]; decide)
    (four R (by decide) (by decide)) ho (by decide) (by decide)
  exact ⟨signed_inj,signed_mul,e,he,hf,rfl,rfl⟩

theorem triangles : Function.Injective U ∧ (∀ a b, U (a*b) = U a * U b) ∧
    ∃ e : DihedralGroup 4 ≃* T, e (r 1) = ⟨1,1,0⟩ ∧ e (sr 0) = ⟨1,0,0⟩ :=
  ⟨U_inj,U_mul,Recognition.recognise (by rw [Nat.card_eq_fintype_card]; decide)
    (four _ (by decide) (by decide)) (outside (by decide)) (by decide) (by decide)⟩

theorem semidirect : (∀ x y : Pair, x*y =
    ⟨x.k + (-1 : ZMod 4)^x.j.val * y.k,x.j+y.j⟩) ∧
    ∃ e : DihedralGroup 4 ≃* Pair, e (r 1) = ⟨1,0⟩ ∧ e (sr 0) = ⟨0,1⟩ :=
  ⟨by decide +kernel, Recognition.recognise (by rw [Nat.card_eq_fintype_card]; decide)
    (four _ (by decide) (by decide)) (outside (by decide)) (by decide) (by decide)⟩


def vertex (i : ZMod 4) : Fin 2 → ℝ :=
  if i = 0 then ![1,1] else if i = 1 then ![-1,1] else if i = 2 then ![-1,-1] else ![1,-1]

theorem onVertices (i : ZMod 4) :
    signed R *ᵥ vertex i = vertex (corners (r 1) i) ∧
    signed S *ᵥ vertex i = vertex (corners (sr 0) i) := by
  rw [(permutations.1 i).1,(permutations.1 i).2]
  have h : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h i with rfl|rfl|rfl|rfl <;> constructor <;> funext j <;> fin_cases j <;>
    simp +decide [vertex,R,S,signed,sign,mulVec,dotProduct,Fin.sum_univ_two] <;> norm_num

theorem certificate :
    (Function.Injective signed ∧ (∀ a b, signed (a*b) = signed a * signed b) ∧
      ∃ e : DihedralGroup 4 ≃* M, e (r 1) = R ∧ e (sr 0) = S ∧
        signed R = !![0,-1;1,0] ∧ signed S = !![-1,0;0,1]) ∧
    ((∀ i, signed R *ᵥ vertex i = vertex (corners (r 1) i) ∧
      signed S *ᵥ vertex i = vertex (corners (sr 0) i)) ∧
      (∀ x : ZMod 4, corners (r 1) x = 1+x ∧ corners (sr 0) x = 1-x) ∧
      corners.range = P ∧ Function.Injective corners ∧
      Nonempty (DihedralGroup 4 ≃* P) ∧ (∃ L : Sylow 2 Sym, L.toSubgroup = P) ∧
      ∀ K : Subgroup Sym, Nat.card K = 8 → Nonempty (P ≃* K)) ∧
    (Function.Injective U ∧ (∀ a b, U (a*b) = U a * U b) ∧
      ∃ e : DihedralGroup 4 ≃* T, e (r 1) = ⟨1,1,0⟩ ∧ e (sr 0) = ⟨1,0,0⟩) ∧
    ((∀ x y : Pair, x*y = ⟨x.k + (-1 : ZMod 4)^x.j.val * y.k,x.j+y.j⟩) ∧
      ∃ e : DihedralGroup 4 ≃* Pair, e (r 1) = ⟨1,0⟩ ∧ e (sr 0) = ⟨0,1⟩) :=
  ⟨matrices,⟨onVertices,permutations⟩,triangles,semidirect⟩

end Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Realisations
