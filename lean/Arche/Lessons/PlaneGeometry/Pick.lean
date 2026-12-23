import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Pick
open Matrix
abbrev Z := Fin 2 → ℤ

-- Step 1. Bézout recovers the integer parameter on any open edge.
def edge (p d : Z) := {z : Z | ∃ s : ℝ, 0<s ∧ s<1 ∧
  ∀ i, (z i : ℝ) = p i + s*d i}

lemma edgeCount (p d : Z) (hd : d ≠ 0) :
    (edge p d).ncard = Int.gcd (d 0) (d 1) - 1 := by
  let g := Int.gcd (d 0) (d 1)
  have dv (i : Fin 2) : (g : ℤ) ∣ d i := by
    fin_cases i
    · exact Int.gcd_dvd_left _ _
    · exact Int.gcd_dvd_right _ _
  choose v hv using dv
  by_cases hg : g=0
  · exfalso; apply hd; funext i; rw [hv i,hg]; simp
  have gp : (0:ℝ)<g := by exact_mod_cast Nat.pos_of_ne_zero hg
  have nz : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hg; unfold g; rw [hv 0,hv 1,h 0,h 1]; simp
  have c := Set.ncard_Ioo_nat 0 g
  rw [Nat.sub_zero] at c
  let f := fun k : ℕ => fun i => p i + (k:ℤ)*v i
  refine Eq.trans (Set.ncard_congr (s := Set.Ioo 0 g) (t := edge p d)
    (fun k _ => f k) ?_ ?_ ?_).symm c
  · intro k hk
    refine ⟨k/(g:ℝ),div_pos (by exact_mod_cast hk.1) gp,
      (div_lt_one gp).2 (by exact_mod_cast hk.2),fun i => ?_⟩
    unfold f; rw [hv i]; push_cast; field_simp
  · intro i j _ _ e
    obtain ⟨l,hl⟩ := nz
    have r := congrFun e l
    unfold f at r
    exact_mod_cast mul_right_cancel₀ hl (add_left_cancel r)
  rintro z ⟨s,hs,lt,e⟩
  let k := (z 0-p 0)*Int.gcdA (d 0) (d 1)+(z 1-p 1)*Int.gcdB (d 0) (d 1)
  have ek : (k:ℝ)=s*g := by
    have bez := congrArg (Int.cast : ℤ → ℝ) (Int.gcd_eq_gcd_ab (d 0) (d 1))
    unfold k g; push_cast at bez ⊢
    rw [e 0,e 1,bez]; ring
  have kp : 0<k := by exact_mod_cast (show (0:ℝ)<k by rw [ek]; positivity)
  have kl : k<(g:ℤ) := by
    exact_mod_cast (show (k:ℝ)<(g:ℝ) by rw [ek]; exact mul_lt_of_lt_one_left gp lt)
  refine ⟨k.toNat,⟨by omega,by omega⟩,?_⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  unfold f; rw [Int.toNat_of_nonneg kp.le,Int.cast_add,Int.cast_mul,ek,e i,hv i]
  push_cast; ring

variable (u v : Z)
def A : Matrix (Fin 2) (Fin 2) ℤ := !![u 0,v 0;u 1,v 1]
def F := Matrix.toLin' (A u v)
def X (z : Z) : ℝ := ((z 0:ℝ)*v 1-z 1*v 0)/((A u v).det:ℝ)
def Y (z : Z) : ℝ := ((u 0:ℝ)*z 1-u 1*z 0)/((A u v).det:ℝ)
def box := {z : Z | 0 ≤ X u v z ∧ X u v z < 1 ∧ 0 ≤ Y u v z ∧ Y u v z < 1}
variable (h : (A u v).det ≠ 0)
include h

lemma coords (z : Z) (s t : ℝ) :
    X u v z=s ∧ Y u v z=t ↔ ∀ i, (z i:ℝ)=s*u i+t*v i := by
  have nz : ((A u v).det:ℝ) ≠ 0 := by exact_mod_cast h
  constructor
  · rintro ⟨rfl,rfl⟩ i
    unfold X Y; field_simp
    fin_cases i <;> simp [A,det_fin_two] <;> ring
  intro e
  unfold X Y; rw [div_eq_iff nz,div_eq_iff nz,e 0,e 1]
  simp [A,det_fin_two]; constructor <;> ring

lemma translate (z k : Z) :
    X u v (z-F u v k)=X u v z-k 0 ∧ Y u v (z-F u v k)=Y u v z-k 1 := by
  apply (coords u v h _ _ _).2
  intro i
  have e := (coords u v h z _ _).1 ⟨rfl,rfl⟩ i
  simp [F]
  rw [e]
  fin_cases i <;> simp [A] <;> ring

omit h in
lemma uniqueParam (s t : ℝ) (k : ℤ) (hs : 0 ≤ s ∧ s < 1)
    (ht : 0 ≤ t ∧ t < 1) (e : t=s-k) : k=0 := by
  have a : (-1:ℝ)<k := by linarith
  have b : (k:ℝ)<1 := by linarith
  have a' : -1<k := by exact_mod_cast a
  have b' : k<1 := by exact_mod_cast b
  omega

lemma boxCount : (box u v).ncard = (A u v).det.natAbs := by
  let N := (F u v).range
  let f : box u v → Z ⧸ N := fun z => Submodule.Quotient.mk z.val
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      obtain ⟨k,hk⟩ := (Submodule.Quotient.eq N).mp e
      have l : x.val-F u v k=y.val := by rw [hk]; abel
      have a := translate u v h x.val k
      rw [l] at a
      obtain ⟨x1,x2,x3,x4⟩ := x.property
      obtain ⟨y1,y2,y3,y4⟩ := y.property
      have k0 := uniqueParam _ _ _ ⟨x1,x2⟩ ⟨y1,y2⟩ a.1
      have k1 := uniqueParam _ _ _ ⟨x3,x4⟩ ⟨y3,y4⟩ a.2
      have z : k=0 := by funext i; fin_cases i; exact k0; exact k1
      apply Subtype.ext; simpa [z] using l
    intro q
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective N q
    let k : Z := ![⌊X u v z⌋,⌊Y u v z⌋]
    have m : z-F u v k ∈ box u v := by
      have a := translate u v h z k
      simp only [box,Set.mem_ofPred_eq,a.1,a.2]
      simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_,?_,?_,?_⟩
      all_goals linarith [Int.floor_le (X u v z),Int.lt_floor_add_one (X u v z),
        Int.floor_le (Y u v z),Int.lt_floor_add_one (Y u v z)]
    refine ⟨⟨_,m⟩,(Submodule.Quotient.eq N).2 ⟨-k,?_⟩⟩
    simp
  have inj : Function.Injective (F u v) := by
    intro x y e
    have a := translate u v h 0 x
    rw [e] at a
    have b := translate u v h 0 y
    funext i; fin_cases i
    · exact_mod_cast sub_right_inj.mp (a.1.symm.trans b.1)
    · exact_mod_cast sub_right_inj.mp (a.2.symm.trans b.2)
  have det := Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective (F u v) inj)
  change (LinearMap.det (F u v)).natAbs = Nat.card (Z ⧸ N) at det
  rw [F,LinearMap.det_toLin'] at det
  exact (Nat.card_congr (Equiv.ofBijective f bij)).trans det.symm

def inside := {z : Z | 0<X u v z ∧ 0<Y u v z ∧ X u v z+Y u v z<1}
def upper := {z : Z | X u v z<1 ∧ Y u v z<1 ∧ 1<X u v z+Y u v z}
-- Three vertices and three open edges, counted separately.
def boundary := 3+(edge 0 u).ncard+(edge 0 v).ncard+(edge v (u-v)).ncard
def g (d : Z) := Int.gcd (d 0) (d 1)

lemma sides : boundary u v = g u + g v + g (u-v) := by
  have a : u ≠ 0 := by rintro rfl; simp [A,det_fin_two] at h
  have b : v ≠ 0 := by rintro rfl; simp [A,det_fin_two] at h
  have c : u-v ≠ 0 := by
    intro e; have := sub_eq_zero.mp e; subst v; simp [A,det_fin_two] at h
  have pos (d : Z) (hd : d ≠ 0) : 0 < g d := by
    by_cases e : d 0=0
    · have f : d 1 ≠ 0 := by
        intro f; apply hd; funext i; fin_cases i; exact e; exact f
      exact Int.gcd_pos_of_ne_zero_right _ f
    exact Int.gcd_pos_of_ne_zero_left _ e
  unfold boundary
  rw [edgeCount 0 u a,edgeCount 0 v b,edgeCount v (u-v) c]
  have x := pos u a
  have y := pos v b
  have z := pos (u-v) c
  unfold g at *
  omega

lemma flipCoord (z : Z) :
    X u v (u+v-z)=1-X u v z ∧ Y u v (u+v-z)=1-Y u v z := by
  apply (coords u v h _ _ _).2
  intro i
  have e := (coords u v h z _ _).1 ⟨rfl,rfl⟩ i
  simp only [Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,e]; ring

lemma halves : (inside u v).ncard = (upper u v).ncard := by
  refine Set.ncard_congr (fun z _ => u+v-z) ?_ ?_ ?_
  · intro z hz
    simp only [inside,upper,Set.mem_ofPred_eq,(flipCoord u v h z).1,
      (flipCoord u v h z).2] at *
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro a b _ _ e; exact sub_right_inj.mp e
  intro z hz
  refine ⟨u+v-z,?_,by abel⟩
  simp only [inside,upper,Set.mem_ofPred_eq,(flipCoord u v h z).1,
    (flipCoord u v h z).2] at *
  exact ⟨by linarith, by linarith, by linarith⟩

lemma partition :
    (box u v).ncard=1+(edge 0 u).ncard+(edge 0 v).ncard+
      (edge v (u-v)).ncard+(inside u v).ncard+(upper u v).ncard := by
  have o (z : Z) : z=0 ↔ X u v z=0 ∧ Y u v z=0 := by
    rw [coords u v h]; simp [funext_iff]
  have a (z : Z) : z ∈ edge 0 u ↔ 0<X u v z ∧ X u v z<1 ∧ Y u v z=0 := by
    constructor
    · rintro ⟨s,hs,ls,e⟩
      have k := (coords u v h z s 0).2 (by simpa using e)
      rw [k.1,k.2]; exact ⟨hs,ls,rfl⟩
    rintro ⟨hs,ls,e⟩
    exact ⟨_,hs,ls,by simpa using (coords u v h z _ _).1 ⟨rfl,e⟩⟩
  have b (z : Z) : z ∈ edge 0 v ↔ X u v z=0 ∧ 0<Y u v z ∧ Y u v z<1 := by
    constructor
    · rintro ⟨s,hs,ls,e⟩
      have k := (coords u v h z 0 s).2 (by simpa using e)
      rw [k.1,k.2]; exact ⟨rfl,hs,ls⟩
    rintro ⟨e,hs,ls⟩
    exact ⟨_,hs,ls,by simpa using (coords u v h z _ _).1 ⟨e,rfl⟩⟩
  have c (z : Z) : z ∈ edge v (u-v) ↔
      0<X u v z ∧ X u v z<1 ∧ X u v z+Y u v z=1 := by
    constructor
    · rintro ⟨s,hs,ls,e⟩
      have k := (coords u v h z s (1-s)).2 (by
        intro i; rw [e i,Pi.sub_apply,Int.cast_sub]; ring)
      rw [k.1,k.2]; exact ⟨hs,ls,by ring⟩
    rintro ⟨hs,ls,e⟩
    refine ⟨_,hs,ls,fun i => ?_⟩
    rw [(coords u v h z _ _).1 ⟨rfl,rfl⟩ i,Pi.sub_apply,Int.cast_sub]
    linear_combination (v i : ℝ)*e
  have eq : box u v = {0} ∪ edge 0 u ∪ edge 0 v ∪ edge v (u-v) ∪
      inside u v ∪ upper u v := by
    ext z
    simp only [box,inside,upper,Set.mem_ofPred_eq,Set.mem_union,
      Set.mem_singleton_iff,o,a,b,c]
    grind
  have fin := Set.finite_of_ncard_ne_zero (show (box u v).ncard ≠ 0 by
    rw [boxCount u v h]; simpa using h)
  rw [eq] at fin ⊢
  simp only [Set.finite_union] at fin
  obtain ⟨⟨⟨⟨⟨f0,f1⟩,f2⟩,f3⟩,f4⟩,f5⟩ := fin
  have g1 := f0.union f1
  have g2 := g1.union f2
  have g3 := g2.union f3
  have g4 := g3.union f4
  rw [Set.ncard_union_eq _ g4 f5,Set.ncard_union_eq _ g3 f4,
      Set.ncard_union_eq _ g2 f3,Set.ncard_union_eq _ g1 f2,
      Set.ncard_union_eq _ f0 f1,Set.ncard_singleton]
  all_goals
    rw [Set.disjoint_left]
    intro z
    simp only [Set.mem_union,Set.mem_singleton_iff,o,a,b,c,inside,upper,Set.mem_ofPred_eq]
    grind

/-- geo.plane.pick.proof with the first lattice vertex as origin and
u,v the two edge vectors. Area is half the absolute determinant. -/
theorem pick : ((A u v).det.natAbs : ℝ)/2 =
    (inside u v).ncard + (boundary u v : ℝ)/2 - 1 := by
  have count := partition u v h
  rw [boxCount u v h,← halves u v h] at count
  have border := sides u v h
  have eq : (A u v).det.natAbs + 2 = 2*(inside u v).ncard + boundary u v := by
    rw [border]
    unfold boundary at border
    omega
  have realEq := congrArg (Nat.cast : ℕ → ℝ) eq
  push_cast at realEq
  linarith

end Arche.Lessons.PlaneGeometry.Pick
