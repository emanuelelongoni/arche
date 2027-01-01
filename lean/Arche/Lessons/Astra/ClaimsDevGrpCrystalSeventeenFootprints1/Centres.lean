import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared
import Arche.Lessons.Astra.GrpCrystalPatterns1.Corners

/-! The pin test in both directions, the centre counts and the nine mixed rows. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Centres
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared
open Point Lattices Rows Arche.Lessons.Astra.GrpCrystalPatterns1.Negative Residues Marks Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

section Pins

variable {Γ : Group2} {n : ℕ} {σ A : Orth} {x z : ℂ} {M : AddSubgroup ℂ} {b : Grid}

def PinMoves (M : AddSubgroup ℂ) (n : ℕ) (σ : Orth) (x : ℂ) : Set Motion :=
  {g | ∃ v ∈ M, ∃ k : ℕ, g = tr v * (ρ n)^k ∨ g = tr v * (mirrorLift σ x * (ρ n)^k)}

def Permitted (M : AddSubgroup ℂ) (n : ℕ) (σ : Orth) (x : ℂ) :=
  x - R n x ∈ M ∧ x + σ x ∈ M

lemma tests (r : ρ n ∈ Γ) (y : mirrorLift σ x ∈ Γ) (s : dt σ = -1) :
    Permitted (lattice Γ) n σ x := by
  constructor
  · have l := Negative.conjugate s (R_sign n)
    rw [mul_inv_eq_iff_eq_mul] at l
    have e : lin (ρ n * mirrorLift σ x * ρ n) = lin (mirrorLift σ x) := by
      rw [map_mul,map_mul,lin_ρ,lin_mirror,mul_assoc,l,mul_inv_cancel_left]
    have w := Count.mk_eq.mp (Count.same_lin (mul_mem (mul_mem r y) r) y e 0)
    rw [Count.mul_app',ρ_zero,Count.mul_app',mirror_zero] at w
    exact w
  · have w := square_shift (g := mirrorLift σ x) (by rwa [lin_mirror])
    rw [mirror_zero,lin_mirror] at w
    rw [mem_lattice,← w]; exact pow_mem y _

theorem form (a : 0 < n) (p : pointGroup (half Γ) = C n)
    (r : ρ n ∈ Γ) (y : mirrorLift σ x ∈ Γ) (s : dt σ = -1) :
    (Γ : Set Motion) = PinMoves (lattice Γ) n σ x := by
  ext g
  constructor
  · intro mg
    have m : lin g ∈ pointGroup Γ := ⟨_,mg,rfl⟩
    rcases rot_or_refl (lin g) with h|h
    · obtain ⟨k,hk⟩ := as_pow a (show lin g ∈ C n by
        rw [← p,rotation_half]; exact ⟨m,h.1⟩)
      have e : lin g = lin (ρ n ^ k) := by rw [map_pow,lin_ρ,hk]
      obtain ⟨v,mv,w⟩ := (fibre (pow_mem r k) e).mp mg
      exact ⟨v,mv,k,Or.inl w⟩
    · have l : σ * lin g ∈ C n := by
        rw [← p,rotation_half]
        exact ⟨mul_mem (show σ ∈ pointGroup Γ from ⟨_,y,lin_mirror _ _⟩) m,
          by rw [dt_mul,s,h.1]; norm_num⟩
      obtain ⟨k,hk⟩ := as_pow a l
      have e : lin g = lin (mirrorLift σ x * ρ n ^ k) := by
        rw [map_mul,map_pow,lin_ρ,lin_mirror,hk,← mul_assoc,refl_sq s,one_mul]
      obtain ⟨v,mv,w⟩ := (fibre (mul_mem y (pow_mem r k)) e).mp mg
      exact ⟨v,mv,k,Or.inr w⟩
  · rintro ⟨v,mv,k,rfl|rfl⟩
    · exact mul_mem mv (pow_mem r _)
    · exact mul_mem mv (mul_mem y (pow_mem r _))

/-- The positive half for an arbitrary rotation-invariant additive subgroup. -/
lemma preserves (a : 0 < n) (r : ∀ z ∈ M, R n z ∈ M) (u : A ∈ C n)
    (h : z ∈ M) : A z ∈ M := by
  obtain ⟨k,rfl⟩ := as_pow a u
  clear u
  induction k with
  | zero => rw [pow_zero]; exact h
  | succ k ih => rw [pow_succ',mul_app]; exact r _ ih

lemma all_powers (a : 0 < n) (r : ∀ z ∈ M, R n z ∈ M) (u : A ∈ C n)
    (h : x - R n x ∈ M) : x - A x ∈ M := by
  obtain ⟨k,rfl⟩ := as_pow a u
  clear u
  induction k with
  | zero => rw [pow_zero]; change x-x ∈ M; simp
  | succ k ih =>
    rw [pow_succ',mul_app,← sub_add_sub_cancel x (R n x),← map_sub]
    exact add_mem h (r _ ih)

def proper (a : 0 < n) (r : ∀ z ∈ M, R n z ∈ M) : Group2 where
  carrier := {g | lin g ∈ C n ∧ g 0 ∈ M}
  one_mem' := ⟨by rw [map_one]; exact one_mem _,M.zero_mem⟩
  mul_mem' {g h} ug uh := by
    refine ⟨by rw [map_mul]; exact mul_mem ug.1 uh.1,?_⟩
    rw [mul_zero']
    exact add_mem ug.2 (preserves a r ug.1 uh.2)
  inv_mem' {g} ug := by
    refine ⟨by rw [map_inv]; exact inv_mem ug.1,?_⟩
    rw [inv_zero']
    exact neg_mem (preserves a r (inv_mem ug.1) ug.2)

/-- The two tests suffice. Even for a general additive subgroup there
are no hidden translations produced by products with the reversing coset. -/
theorem build (a : 0 < n) (s : dt σ = -1)
    (r : ∀ z ∈ M, R n z ∈ M) (w : ∀ z ∈ M, σ z ∈ M) (e : Permitted M n σ x) :
    ∃ H : Group2, (H : Set Motion) = PinMoves M n σ x ∧ lattice H = M ∧ PointData H n := by
  let y := mirrorLift σ x
  have ly : lin y = σ := lin_mirror _ _
  have vy : y 0 = x := mirror_zero _ _
  have norms {g : Motion} (m : g ∈ proper a r) : y*g*y⁻¹ ∈ proper a r := by
    have act : lin (y*g*y⁻¹) = (lin g)⁻¹ := by
      rw [map_mul,map_mul,map_inv,ly]
      exact Negative.conjugate s (pos_sign a m.1)
    have id : (y*g*y⁻¹) (y 0) = (y*g) 0 := by
      rw [← Count.mul_app',inv_mul_cancel_right]
    rw [apply_eq (y*g*y⁻¹),act,mul_zero' y,ly,vy] at id
    have eq : (y*g*y⁻¹) 0 = (x - (lin g)⁻¹ x) + σ (g 0) := by
      rw [show (y*g*y⁻¹) 0 = x+σ (g 0)-(lin g)⁻¹ x from eq_sub_of_add_eq' id]
      abel
    exact ⟨by rw [act]; exact inv_mem m.1,by
      rw [eq]; exact add_mem (all_powers a r (inv_mem m.1) e.1) (w _ m.2)⟩
  have sq : y*y ∈ proper a r := by
    exact ⟨by rw [map_mul,ly,refl_sq s]; exact one_mem _,
      by rw [mul_zero',vy,ly]; exact e.2⟩
  let H := twice (proper a r) y (fun {_} => norms) sq
  have my : y ∈ H := Or.inr ⟨1,one_mem _,(one_mul _).symm⟩
  have pos (g : Motion) (t : dt (lin g) = 1) : g ∈ H ↔ g ∈ proper a r := by
    refine ⟨fun h => ?_,Or.inl⟩
    rcases h with m|⟨j,m,rfl⟩
    · exact m
    · rw [map_mul,dt_mul,pos_sign a m.1,ly,s] at t
      norm_num at t
  have mr : ρ n ∈ H := Or.inl ⟨by rw [lin_ρ]; exact Subgroup.mem_zpowers _,
    by rw [ρ_zero]; exact zero_mem _⟩
  have lt : lattice H = M := by
    ext z
    rw [mem_lattice,pos _ (by rw [lin_tr,dt_one])]
    change lin (tr z) ∈ C n ∧ tr z 0 ∈ M ↔ _
    simp
  have hp : pointGroup (half H) = C n := by
    ext A
    rw [rotation_half]
    constructor
    · rintro ⟨⟨g,m,rfl⟩,t⟩
      exact ((pos g t).mp m).1
    · intro u
      have t := pos_sign a u
      exact ⟨⟨mot A,(pos _ (by rw [lin_mot]; exact t)).mpr
        ⟨by rwa [lin_mot],by rw [mot_zero]; exact zero_mem _⟩,lin_mot _⟩,t⟩
  exact ⟨H,by rw [form a hp mr my s,lt],lt,describe a ⟨_,my,ly⟩ s hp⟩

def CentresMod (Γ : Group2) (n : ℕ) : Set (Count.Cl Γ) :=
  {u | ∃ z : ℂ, z - R n z ∈ lattice Γ ∧ (z : Count.Cl Γ) = u}

def howMany (n : ℕ) : ℕ := if n = 2 then 4 else if n = 3 then 3 else if n = 4 then 2 else 1

lemma count (h : Net Γ) (r : ρ n ∈ Γ) (e : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    Nat.card (CentresMod Γ n) = howMany n := by
  let T : pointGroup Γ := ⟨R n,_,r,lin_ρ n⟩
  have fixed (z : ℂ) : T • (z : Count.Cl Γ) = z ↔ z - R n z ∈ lattice Γ := by
    rw [Count.smul_mk T r (lin_ρ _),Count.mk_eq]
    rfl
  have eq : CentresMod Γ n = MulAction.fixedBy (Count.Cl Γ) T := by
    ext z
    constructor
    · rintro ⟨y,m,rfl⟩
      exact (fixed y).mpr m
    · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
      exact fun m => ⟨y,(fixed y).mp m,rfl⟩
  have ne : T ≠ 1 := fun w => Coordinates.R_ne (n := n) (by omega) (congrArg Subtype.val w)
  have bytrace := Count.step2 h.crystal T (R_sign n) ne
  have trace : Count.trace (T:Orth) = 2 * (ζ n : ℂ).re := by
    change Count.trace (rotation (ζ n)) = _
    rw [Count.trace,LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI,Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply]; ring
  rw [trace] at bytrace
  rw [eq]
  suffices (Nat.card (MulAction.fixedBy (Count.Cl Γ) T) : ℝ) = howMany n by exact_mod_cast this
  rw [bytrace]
  rcases e with rfl|rfl|rfl|rfl
  · norm_num [ζ_two,howMany]
  · change 2-2*ω.re = _
    norm_num [real_ω,howMany]
  · norm_num [fourth,howMany]
  · norm_num [sixth,real_ω,howMany]

lemma move (r : ρ n ∈ Γ) (h : z - R n z ∈ lattice Γ) :
    (∃ g ∈ Γ, ∀ w : ℂ, g (z+w) - z = R n w) ∧
    ∀ w : ℂ, mirrorLift σ x (z+w) - z = (x + σ z - z) + σ w := by
  refine ⟨⟨_,mul_mem (mem_lattice.mp h) r,fun w => ?_⟩,fun w => ?_⟩
  · rw [Count.mul_app',tr_apply,show ρ n (z+w) = R n (z+w) from rfl,map_add]; abel
  · rw [mirror_apply,map_add]; abel

structure General : Prop where
  forward : ∀ (Γ : Group2) (n : ℕ) (σ : Orth) (x : ℂ), Net Γ → 2 ≤ n →
    Nat.card (pointGroup (half Γ)) = n → ρ n ∈ Γ → mirrorLift σ x ∈ Γ → dt σ = -1 →
    (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) ∧ Nat.card (pointGroup Γ) = 2*n ∧
    Permitted (lattice Γ) n σ x ∧ (Γ : Set Motion) = PinMoves (lattice Γ) n σ x ∧
    Nat.card (CentresMod Γ n) = howMany n ∧
    (∀ z : ℂ, z - R n z ∈ lattice Γ →
      (∃ g ∈ Γ, ∀ w : ℂ, g (z+w) - z = R n w) ∧
      ∀ w : ℂ, mirrorLift σ x (z+w) - z = (x + σ z - z) + σ w) ∧
    ∃! t : Row, t.n = n ∧ Iso Γ t.group
  converse : ∀ (M : AddSubgroup ℂ) (n : ℕ) (σ : Orth) (x : ℂ), 0 < n → dt σ = -1 →
    (∀ z ∈ M, R n z ∈ M) → (∀ z ∈ M, σ z ∈ M) → Permitted M n σ x →
    ∃ H : Group2, (H : Set Motion) = PinMoves M n σ x ∧ lattice H = M ∧ PointData H n

theorem general : General := by
  refine ⟨fun Γ n σ x h a num r y s => ?_,fun _ _ _ _ => build⟩
  have mix : Mixed Γ := ⟨⟨_,⟨_,y,lin_mirror _ _⟩,s⟩,_,⟨_,r,lin_ρ n⟩,R_sign n,Coordinates.R_ne a⟩
  obtain ⟨k,ok,p⟩ := mixed h.crystal mix
  rw [p.1,size (by omega)] at num
  subst k
  obtain ⟨t,pt,i⟩ := Higher.classify h.crystal mix
  have et : t.n = n := by have w := pt.2.2; rw [p.2.2] at w; omega
  exact ⟨ok,p.2.2,tests r y s,form (by omega) p.1 r y s,count h r ok,fun _ => move (σ := σ) (x := x) r,
    t,⟨et,i⟩,fun _ ht => Mirrors.distinct (iso_trans (iso_symm ht.2) i)⟩

/-- The standard coordinates place the two given generators at the origin
and at x. Subsequent changes of pin are translations of these coordinates. -/
def here (e : Admissible b n σ x) : Chart.Frame (Full b n σ x) b n σ x where
  F := LinearEquiv.refl ℝ ℂ
  s := 0
  lat v := by rw [full_lattice e]; rfl
  r := ρ n
  rmem := base_le _ _ _ _ (rot_base b n)
  rlin := lin_ρ n
  rot w := by simp; rfl
  y := mirrorLift σ x
  ymem := rev_mem _ _ _ _
  ysign := by rw [lin_mirror,e.neg]
  rev w := by simp [mirror_apply]

end Pins

section High
open Peaks
variable {Γ : Group2} {n : ℕ} {σ : Orth} {x z : ℂ} {b : Grid}

/-- Rotating the linear part back to a standard axis leaves the offset
unchanged: multiply the reversing lift on the right by a power of ρ. -/
lemma standard_axis (t : (b = .hex ∧ n = 3) ∨ (b = .square ∧ n = 4) ∨ (b = .hex ∧ n = 6))
    (l : lattice Γ = L b) (r : ρ n ∈ Γ) (y : mirrorLift σ x ∈ Γ) (s : dt σ = -1) :
    ∃ B : Orth, (B = κ ∨ n = 3 ∧ B = τ) ∧ (∃ A ∈ C n, σ = A * B) ∧
      mirrorLift B x ∈ Γ := by
  have v : (1:ℂ) ∈ lattice Γ := by
    rw [l]; rcases t with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> exact mem_P _
  have mem := pointGroup_maps (show σ ∈ pointGroup Γ from ⟨_,y,lin_mirror _ _⟩) v
  rw [l] at mem
  have a : 0 < n := by omega
  obtain ⟨A,u,B,alt,h⟩ := Higher.adjust t mem (by simp)
  have f : σ = A * B := by
    obtain ⟨w,hw⟩ := refl_form s
    ext1 z
    rw [mul_app,h,hw,hw,map_one,mul_one]
  have neg : dt B = -1 := by rw [f,dt_mul,pos_sign a u,one_mul] at s; exact s
  have act : σ*A = B := by
    have e := Negative.conjugate neg (pos_sign a u)
    rw [mul_inv_eq_iff_eq_mul] at e
    rw [f,mul_assoc,e,mul_inv_cancel_left]
  obtain ⟨k,hk⟩ := as_pow a u
  have ma : mot A ∈ Γ := by
    rw [← hk,← mot_pow]; exact pow_mem r _
  refine ⟨B,alt,⟨A,u,f⟩,?_⟩
  have g : mirrorLift B x = mirrorLift σ x * mot A :=
    motion_ext (by rw [map_mul,lin_mirror,lin_mirror,lin_mot,act])
      (by rw [Count.mul_app',mot_zero,mirror_zero,mirror_zero])
  rw [g]
  exact mul_mem y ma

lemma at_origin (l : lattice Γ = L b) (r : ρ n ∈ Γ) (y : mirrorLift σ x ∈ Γ)
    (s : dt σ = -1) : Nonempty (Chart.Frame Γ b n σ x) :=
  ⟨⟨LinearEquiv.refl ℝ ℂ,0,fun _ => by rw [l]; rfl,_,r,lin_ρ n,fun w => by simp; rfl,
    _,y,by rw [lin_mirror,s],fun w => by simp [mirror_apply]⟩⟩

lemma criterion (e : Admissible b n σ x) : lattice (Full b n σ x) = L b ∧
    pointGroup (half (Full b n σ x)) = C n ∧
    (Full b n σ x : Set Motion) = PinMoves (L b) n σ x := by
  have lat := full_lattice e
  have p := (full_point e).1
  refine ⟨lat,p,?_⟩
  rw [form e.fits.pos p (base_le _ _ _ _ (rot_base b n)) (rev_mem b n σ x) e.neg,lat]

theorem quarters (p : pointGroup (half Γ) = C 4) (l : lattice Γ = L .square)
    (r : ρ 4 ∈ Γ) (y : mirrorLift σ x ∈ Γ) (s : dt σ = -1) :
    (Cong .square x 0 ∧ Iso Γ Row.p4m.group) ∨
    (Cong .square x c ∧ Iso Γ Row.p4g.group) := by
  obtain ⟨B,h,_,w⟩ := standard_axis (.inr (.inl ⟨rfl,rfl⟩)) l r y s
  rcases h with rfl|⟨bad,_⟩
  · obtain ⟨a⟩ := at_origin l r w κ_sign
    rcases four a.necessary.1 with h|h
    · exact .inl ⟨h,(a.adjust h).iso p⟩
    · exact .inr ⟨h,(a.adjust h).iso p⟩
  · cases bad

lemma p4g_off (z : ℂ) (h : Count.order (half Row.p4g.group) z = 4) :
    ¬ On Row.p4g.group z := by
  have w := (at_top p4g_data).mp h
  intro t
  have m : c + κ z - z ∈ L .square := (on_peak p4g_data w).mp t
  apply c_not_sq
  simpa only [add_sub_assoc,sub_self,add_zero] using
    sub_mem m (show κ z - z ∈ L .square from Corners.fourth_fixed w)

lemma p4m_on (z : ℂ) (h : Count.order (half Row.p4m.group) z = 4) :
    On Row.p4m.group z := by
  have e := kappa_zero .four
  have w := (at_top e).mp h
  exact (on_peak e w).mpr (by rw [zero_add]; exact Corners.fourth_fixed w)

lemma center3 : h₃ = 1/2 + Complex.I * (Real.sqrt 3:ℂ)/6 := by
  have E : (ω.re)^2 + (ω.im)^2 = 1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply]; exact Circle.normSq_coe _
  rw [real_ω] at E
  have im : 2*ω.im = Real.sqrt 3 :=
    by
    nlinarith [imag_ω,Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply Complex.ext
  · norm_num [third_real]
  · norm_num [h₃]; linarith

lemma hex_min {z : ℂ} (m : z ∈ L .hex) (nz : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨⟨a,b⟩,rfl⟩ := m
  have E : (ω.re)^2 + (ω.im)^2 = 1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply]; exact Circle.normSq_coe _
  rw [real_ω] at E
  have v : ‖lc (P .hex) (Q .hex) (a,b)‖^2 = ((a^2-a*b+b^2:ℤ):ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply,lc_re,lc_im]
    simp only [P,Q,Complex.one_re,Complex.one_im,real_ω]
    push_cast
    linear_combination (b:ℝ)^2 * E
  have nn := norm_pos_iff.mpr nz
  have pos : 0 < (a^2-a*b+b^2:ℤ) := by
    have d := sq_pos_of_pos nn
    rw [v] at d
    exact_mod_cast d
  have one : (1:ℝ) ≤ ((a^2-a*b+b^2:ℤ):ℝ) := by
    exact_mod_cast (show 1 ≤ a^2-a*b+b^2 by omega)
  nlinarith

/-- At order three the square map permutes the rotations, so each
reflection is a rotate of one of the two axes, along a shortest shift
or perpendicular to it. -/
lemma third_axis {A B : Orth} (u : A ∈ C 3) (alt : B = κ ∨ B = τ) :
    ∃ v ∈ L .hex, ‖v‖ = 1 ∧ (∀ w ∈ L .hex, w ≠ 0 → ‖v‖ ≤ ‖w‖) ∧
      (B = κ → (A*B) v = v) ∧ (B = τ → (A*B) v = -v) := by
  have u3 : A^3 = 1 := by
    obtain ⟨k,rfl⟩ := as_pow (by decide : 0 < 3) u
    rw [← pow_mul,mul_comm,pow_mul,show R 3 ^ 3 = 1 by
      simpa only [show orderOf (R 3) = 3 from ζ_order (by decide)] using pow_orderOf_eq_one (R 3),one_pow]
  let T := A^2
  have prod : T*T = A := by unfold T; rw [← pow_add,show 2+2 = 3+1 from rfl,pow_succ,u3,one_mul]
  have mt : T ∈ C 3 := pow_mem u 2
  have nT : ‖T 1‖ = 1 := by simp
  have d : dt B = -1 := by rcases alt with rfl|rfl <;> simp
  have f := Negative.conjugate d (pos_sign (by decide : 0 < 3) mt)
  rw [mul_inv_eq_iff_eq_mul] at f
  have e : (A*B) (T 1) = T (B 1) := by
    rw [← mul_app, mul_assoc,f,← prod,← mul_assoc, mul_inv_cancel_right,mul_app]
  refine ⟨_,stable .three mt he1,nT,fun w m nw => nT.le.trans (hex_min m nw),?_,?_⟩
  · rintro rfl; simpa using e
  · rintro rfl; simpa using e

def ThirdResult (Γ : Group2) (σ : Orth) (x : ℂ) : Prop :=
  (Cong .hex x 0 ∨ Cong .hex x h₃ ∨ Cong .hex x (-h₃)) ∧
  ∃ A ∈ C 3, ∃ v ∈ L .hex, ‖v‖ = 1 ∧ (∀ w ∈ L .hex, w ≠ 0 → ‖v‖ ≤ ‖w‖) ∧
    ((σ = A*κ ∧ σ v = v ∧ mirrorLift κ x ∈ Γ ∧
      Peak .hex 3 (-x) ∧ Cong .hex (x+κ (-x)- -x) 0 ∧ Iso Γ Row.p31m.group) ∨
     (σ = A*τ ∧ σ v = -v ∧ mirrorLift τ x ∈ Γ ∧
      x ∈ L .hex ∧ Iso Γ Row.p3m1.group))

theorem thirds_case (p : pointGroup (half Γ) = C 3) (l : lattice Γ = L .hex)
    (r : ρ 3 ∈ Γ) (y : mirrorLift σ x ∈ Γ) (s : dt σ = -1) :
    ThirdResult Γ σ x := by
  obtain ⟨B,h,⟨A,u,e⟩,w⟩ := standard_axis (.inl ⟨rfl,rfl⟩) l r y s
  obtain ⟨v,mv,nv,le,fx,neg⟩ := third_axis u (B := B) (by tauto)
  have f := tests r y s
  rw [l] at f
  refine ⟨three f.1,A,u,v,mv,nv,le,?_⟩
  rcases h with rfl|⟨_,rfl⟩
  · obtain ⟨a⟩ := at_origin l r w κ_sign
    obtain ⟨pk,sq⟩ := a.necessary
    have peak : Peak .hex 3 (-x) := by
      rw [Peak,map_neg,show -x - -R 3 x = -(x - R 3 x) by abel]
      exact neg_mem pk
    have pin : Cong .hex (x+κ (-x)- -x) 0 := by
      rw [Cong,sub_zero,map_neg,show x + -κ x - -x = 3*x-(x+κ x) by ring]
      exact sub_mem (Reduce.triple pk) sq
    exact .inl ⟨e,by rw [e]; exact fx rfl,w,peak,pin,((a.move peak).adjust pin).iso p⟩
  · obtain ⟨a⟩ := at_origin l r w τ_sign
    obtain ⟨pk,sq⟩ := a.necessary
    have m : x ∈ L .hex := by
      have q : τ x - x ∈ L .hex := Corners.third_fixed pk
      rw [show x = 3*x-((x+τ x)-(τ x-x)) by ring]
      exact sub_mem (Reduce.triple pk) (sub_mem sq q)
    exact .inr ⟨e,by rw [e]; exact neg rfl,w,m,(a.adjust
      (show Cong .hex x 0 by rwa [Cong,sub_zero])).iso p⟩

lemma along_h (z : ℂ) (h : Cong .hex z h₃) :
    Count.order (half Row.p31m.group) z = 3 ∧ ¬ On Row.p31m.group z := by
  have p : Peak .hex 3 z := by
    have m : z - h₃ ∈ L .hex := h
    have t := R_mem .three _ m
    rw [map_sub] at t
    rw [Peak,show z-R 3 z = (z-h₃) - (R 3 z-R 3 h₃) + (h₃-R 3 h₃) by abel]
    exact add_mem (sub_mem m t) third_peak
  have e := kappa_zero .three
  refine ⟨(at_top e).mpr p,fun w => ?_⟩
  have u := (on_peak e p).mp w
  rw [zero_add] at u
  have k := h.symm.trans (Corners.hex_fixed p u)
  rw [Cong,sub_zero] at k
  exact third_not k

lemma across_h (z : ℂ) (h : Count.order (half Row.p3m1.group) z = 3) :
    On Row.p3m1.group z := by
  have e : Admissible .hex 3 τ 0 := data .p3m1
  have w := (at_top e).mp h
  exact (on_peak e w).mpr (by rw [zero_add]; exact Corners.third_fixed w)

structure HigherCases : Prop where
  sixth : ∀ Γ, Net Γ → pointGroup (half Γ) = C 6 → (∃ σ ∈ pointGroup Γ, dt σ = -1) →
    Iso Γ Row.p6m.group
  fourth : ∀ Γ, pointGroup (half Γ) = C 4 → lattice Γ = L .square → ρ 4 ∈ Γ →
    ∀ σ x, mirrorLift σ x ∈ Γ → dt σ = -1 →
      (Cong .square x 0 ∧ Iso Γ Row.p4m.group) ∨ (Cong .square x c ∧ Iso Γ Row.p4g.group)
  realized : Admissible .square 4 κ 0 ∧ Admissible .square 4 κ c ∧
    lattice Row.p4m.group = L .square ∧ lattice Row.p4g.group = L .square ∧ c ∉ L .square
  quarterMirror : (∀ z, Count.order (half Row.p4m.group) z = 4 → On Row.p4m.group z) ∧
    ∀ z, Count.order (half Row.p4g.group) z = 4 → ¬ On Row.p4g.group z
  third : ∀ Γ, pointGroup (half Γ) = C 3 → lattice Γ = L .hex → ρ 3 ∈ Γ →
    ∀ σ x, mirrorLift σ x ∈ Γ → dt σ = -1 → ThirdResult Γ σ x
  offset : h₃ = 1/2 + Complex.I * (Real.sqrt 3:ℂ)/6 ∧
    Cong .hex (κ h₃) (-h₃) ∧ Cong .hex (τ h₃) h₃ ∧
    ∀ s, Peak .hex 3 s → Cong .hex (τ s) s
  thirdMirror : (∀ z, Count.order (half Row.p3m1.group) z = 3 → On Row.p3m1.group z) ∧
    ∀ z, Cong .hex z h₃ → Count.order (half Row.p31m.group) z = 3 ∧ ¬ On Row.p31m.group z

theorem upper : HigherCases := by
  refine ⟨fun Γ h p m => ?_,fun _ p l r _ _ => quarters p l r,
    ⟨kappa_zero .four,p4g_data,full_lattice (kappa_zero .four),full_lattice p4g_data,c_not_sq⟩,
    ⟨p4m_on,p4g_off⟩,fun _ p l r _ _ => thirds_case p l r,
    ⟨center3,?_,Corners.third_fixed third_peak,fun _ => Corners.third_fixed⟩,
    ⟨across_h,along_h⟩⟩
  · obtain ⟨σ,u,s⟩ := m
    obtain ⟨t,nt,i⟩ := Higher.higher h.crystal p (.inr (.inr ⟨rfl,rfl⟩)) u s
    have e : t = .p6m := by cases t <;> first | rfl | cases nt
    exact e ▸ i
  · rw [Cong,κ_apply,third_conj,show 1-h₃- -h₃ = 1 by abel]
    exact he1

end High

section Panels
open Peaks Chart Twos
variable {Γ : Group2} {n : ℕ} {σ : Orth} {x z : ℂ} {b : Grid}

/-- The two columns of the table record whether each reversing linear
part has a lift fixing a point. The directions are F(1) and F(i). -/
def Columns (Γ : Group2) (S T : Orth) (along across : Prop) :=
  (Lift Γ S ↔ along) ∧ (Lift Γ T ↔ across)

lemma fixes {A : Orth} (s : dt A = -1) :
    Lift Γ A ↔ ∃ g ∈ Γ, lin g = A ∧ ∃ z, g z = z := by
  constructor
  · rintro ⟨g,m,l,e⟩
    refine ⟨g,m,l,(1/2:ℝ) • g 0,?_⟩
    have d := (square_iff (g := g) (by rwa [l])).mp e
    rw [apply_eq g _,map_smul,eq_neg_of_add_eq_zero_right d,Complex.real_smul,
      Complex.real_smul]
    push_cast; ring
  · rintro ⟨g,m,l,z,f⟩
    exact ⟨g,m,l,Count.stab_inj (γ := g*g) (δ := 1)
      (by rw [Count.mul_app',f,f]) rfl (by rw [map_mul,l,refl_sq s,map_one])⟩

lemma columns {x : ℂ} (a : Frame Γ b 2 κ x) (p : pointGroup (half Γ) = C 2) :
    lin a.y ≠ lin (a.y*a.r) ∧
    lin a.y (a.F 1) = a.F 1 ∧ lin (a.y*a.r) (a.F Complex.I) = a.F Complex.I ∧
    ∀ A : Orth, (A ∈ pointGroup Γ ∧ dt A = -1) ↔ A = lin a.y ∨ A = lin (a.y*a.r) := by
  have t (z : ℂ) : lin a.y (a.F z) = a.F (κ z) := by
    have d := Count.sub_map a.y (a.s + a.F z) a.s
    rw [a.rev,a.rev_s,add_sub_cancel_left,add_sub_add_left_eq_sub,map_add,add_sub_cancel_left] at d
    exact d.symm
  have u : lin a.y ∈ pointGroup Γ := ⟨_,a.ymem,rfl⟩
  refine ⟨fun eq => ?_,by rw [t]; simp,?_,fun A => ⟨?_,?_⟩⟩
  · rw [map_mul,a.rlin] at eq
    have e : lin a.y * 1 = lin a.y * R 2 := (mul_one _).trans eq
    exact Coordinates.R_ne (n := 2) (by decide)
      (mul_left_cancel e.symm)
  · rw [map_mul,mul_app,a.rlin,R_two,← map_neg,t]
    simp
  · rintro ⟨m,s⟩
    have m' : lin a.y * A ∈ C 2 := by
      rw [← p,rotation_half]
      exact ⟨mul_mem u m,by rw [dt_mul,a.ysign,s]; norm_num⟩
    have eq : A = lin a.y * (lin a.y * A) := by rw [← mul_assoc,refl_sq a.ysign,one_mul]
    rcases two_case m' with d|d
    · left; rw [eq,d,mul_one]
    · right; rw [eq,d,map_mul,a.rlin]
  · rintro (rfl|rfl)
    · exact ⟨u,a.ysign⟩
    · exact ⟨⟨_,mul_mem a.ymem a.rmem,rfl⟩,by rw [map_mul,a.rlin,dt_mul,a.ysign,R_sign,mul_one]⟩

lemma test_lift (a : Frame Γ b 2 κ x) {g : Motion} (m : g ∈ Γ) (s : dt (lin g) = -1)
    (act : ∀ z, g (a.s+a.F z) = a.s + a.F (x + σ z)) :
    Lift Γ (lin g) ↔ ∃ v ∈ L b, (v+x) + σ (v+x) = 0 := by
  have test (v : ℂ) :
      (tr (a.F v) * g)*(tr (a.F v) * g) = 1 ↔ (v+x) + σ (v+x) = 0 := by
    let j := tr (a.F v)*g
    have lj : lin (j*j) = lin 1 := by rw [map_mul,show lin j = lin g by simp [j],refl_sq s,map_one]
    have rule (z : ℂ) : j (a.s+a.F z) = a.s + a.F ((v+x) + σ z) := by
      rw [show j = tr (a.F v)*g from rfl,Count.mul_app',tr_apply,act]
      simp only [map_add]; abel
    have first : j a.s = a.s + a.F (v+x) := by simpa using rule 0
    have eq : (j*j) a.s = a.s ↔ (v+x) + σ (v+x) = 0 := by
      rw [Count.mul_app',first,rule,add_eq_left]
      exact map_eq_zero_iff _ a.F.injective
    exact ⟨fun h => eq.mp (by change ((tr (a.F v)*g)*(tr (a.F v)*g)) a.s = a.s; rw [h]; rfl),
      fun h => Count.stab_inj (eq.mpr h) rfl lj⟩
  constructor
  · rintro ⟨y,my,ly,d⟩
    obtain ⟨w,mw,rfl⟩ := (fibre m ly).mp my
    obtain ⟨v,rfl⟩ := a.F.surjective w
    exact ⟨v,(a.lat _).mp mw,(test _).mp d⟩
  · rintro ⟨v,mv,d⟩
    exact ⟨_,mul_mem (mem_lattice.mp ((a.lat v).mpr mv)) m,by simp,(test v).mpr d⟩

lemma tests_both (a : Frame Γ b 2 κ x) :
    (Lift Γ (lin a.y) ↔ ∃ v ∈ L b, (v+x) + κ (v+x) = 0) ∧
    (Lift Γ (lin (a.y*a.r)) ↔ ∃ v ∈ L b, (v+x) + τ (v+x) = 0) := by
  refine ⟨test_lift a a.ymem a.ysign a.rev,
    test_lift a (mul_mem a.ymem a.rmem) ?_ (fun z => ?_)⟩
  · rw [map_mul,dt_mul,a.ysign,a.rlin,R_sign,mul_one]
  · rw [Count.mul_app',a.rot,a.rev,R_two,map_neg,τ_apply,κ_apply]

lemma shift_columns (a : Frame Γ b 2 κ x) (h : Cong b x z) {P Q : Prop}
    (c : Columns Γ (lin (a.adjust h).y) (lin ((a.adjust h).y*(a.adjust h).r)) P Q) :
    Columns Γ (lin a.y) (lin (a.y*a.r)) P Q := by
  simpa only [Frame.adjust,map_mul,lin_tr,one_mul] using c

lemma origin_columns (a : Frame Γ b 2 κ 0) :
    Columns Γ (lin a.y) (lin (a.y*a.r)) True True := by
  obtain ⟨u,v⟩ := tests_both a
  exact ⟨iff_true_intro (u.mpr ⟨0,zero_mem _,by simp⟩),
    iff_true_intro (v.mpr ⟨0,zero_mem _,by simp⟩)⟩

lemma missesAlong (a : Frame Γ .square 2 κ x) (r : x.re = 1/2) : ¬Lift Γ (lin a.y) := by
  intro t
  obtain ⟨v,m,e⟩ := (tests_both a).1.mp t
  obtain ⟨i,_,hi,_⟩ := sq_coord m
  have d := congrArg Complex.re e
  simp [hi,r] at d
  apply half_nonint (-i)
  rw [Int.cast_neg]; linarith

lemma missesAcross (a : Frame Γ .square 2 κ x) (r : x.im = 1/2) :
    ¬ Lift Γ (lin (a.y*a.r)) := by
  intro t
  obtain ⟨v,m,e⟩ := (tests_both a).2.mp t
  obtain ⟨_,i,_,hi⟩ := sq_coord m
  have d := congrArg Complex.im e
  simp [hi,r] at d
  apply half_nonint (-i)
  rw [Int.cast_neg]; linarith

/-- Four rectangular rows including the interchange of the axes. -/
def Rectangles (Γ : Group2) (S T : Orth) (x : ℂ) : Prop :=
  (Cong .square x 0 ∧ Iso Γ Row.pmm.group ∧ Columns Γ S T True True) ∨
  (Cong .square x (1/2) ∧ Iso Γ Row.pmg.group ∧ Columns Γ S T False True) ∨
  (Cong .square x (Complex.I/2) ∧ Iso Γ Row.pmg.group ∧ Columns Γ S T True False) ∨
  (Cong .square x c ∧ Iso Γ Row.pgg.group ∧ Columns Γ S T False False)

theorem rectangle (a : Frame Γ .square 2 κ x) (p : pointGroup (half Γ) = C 2) :
    Rectangles Γ (lin a.y) (lin (a.y*a.r)) x := by
  rcases two_square a.necessary.1 with h|h|h|h
  · exact .inl ⟨h,(a.adjust h).iso p,shift_columns a h (origin_columns _)⟩
  · let f := a.adjust h
    exact .inr (.inl ⟨h,f.iso p,shift_columns a h
      ⟨iff_false_intro (missesAlong f (by norm_num)),
        iff_true_intro ((tests_both f).2.mpr ⟨0,zero_mem _,by norm_num⟩)⟩⟩)
  · let f := a.adjust h
    exact .inr (.inr (.inl ⟨h,(Reduce.turn f).iso p,shift_columns a h
      ⟨iff_true_intro ((tests_both f).1.mpr ⟨0,zero_mem _,by norm_num; ring⟩),
        iff_false_intro (missesAcross f (by norm_num))⟩⟩))
  · let f := a.adjust h
    exact .inr (.inr (.inr ⟨h,f.iso p,shift_columns a h
      ⟨iff_false_intro (missesAlong f (by norm_num [c])),
        iff_false_intro (missesAcross f (by norm_num [c]))⟩⟩))

lemma no_c : c/2 + κ (c/2) ∉ L .centred := by
  rw [show κ (c/2) = d/2 by rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_c,
    ← add_div,plus]
  exact half_not_ce

lemma no_d : d/2 + κ (d/2) ∉ L .centred := by
  rw [show κ (d/2) = c/2 by rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_d,
    ← add_div,add_comm d,plus]
  exact half_not_ce

lemma at_c : Peak .centred 2 (c/2) := by
  rw [Peak,R_two,show c/2 - -(c/2) = c by ring]
  exact ce_c

lemma move_c : 1/2 + κ (c/2) - c/2 = d := by
  rw [show κ (c/2) = d/2 by rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_c]
  linear_combination -(1/2:ℂ)*plus

theorem rhombus (a : Frame Γ .centred 2 κ x) (p : pointGroup (half Γ) = C 2) :
    (Cong .centred x 0 ∨ Cong .centred x ((c+d)/2)) ∧ Iso Γ Row.cmm.group ∧
    Columns Γ (lin a.y) (lin (a.y*a.r)) True True := by
  rcases two_centred a.necessary.1 with h|h|h|h
  · exact ⟨Or.inl h,(a.adjust h).iso p,shift_columns a h (origin_columns _)⟩
  · exact (no_c (a.adjust h).necessary.2).elim
  · exact (no_d (a.adjust h).necessary.2).elim
  · let f := a.adjust h
    have e : Cong .centred (1/2 + κ (c/2)-c/2) 0 := by
      rw [Cong,sub_zero,move_c]; exact ce_d
    refine ⟨Or.inr (by rwa [plus]),((f.move at_c).adjust e).iso p,shift_columns a h ?_⟩
    exact ⟨iff_true_intro ((tests_both f).1.mpr ⟨-c,neg_mem ce_c,by norm_num [c]⟩),
      iff_true_intro ((tests_both f).2.mpr ⟨0,zero_mem _,by norm_num⟩)⟩

lemma all_charts (h : Net Γ) (r : ρ 2 ∈ Γ) (y : mirrorLift σ x ∈ Γ) (s : dt σ = -1) :
    ∃ b, (b = Grid.square ∨ b = Grid.centred) ∧ ∃ w, ∃ a : Frame Γ b 2 κ w,
      a.s = 0 ∧ a.y = mirrorLift σ x ∧ a.r = ρ 2 ∧ a.F w = x := by
  obtain ⟨v,u,inj,l,act⟩ := FewSymmetries.step4 h.crystal s ⟨_,y,lin_mirror _ _⟩
  have li := basis_independent h.crystal inj l
  have make (b : Grid) (o : b = .square ∨ b = .centred)
      (F : ℂ ≃ₗ[ℝ] ℂ) (l : ∀ z, F z ∈ lattice Γ ↔ z ∈ L b)
      (rev : ∀ z, σ (F z) = F (κ z)) :
      ∃ b, (b = Grid.square ∨ b = Grid.centred) ∧ ∃ w, ∃ a : Frame Γ b 2 κ w,
        a.s = 0 ∧ a.y = mirrorLift σ x ∧ a.r = ρ 2 ∧ a.F w = x := by
    obtain ⟨w,hw⟩ := F.surjective x
    have rr (z : ℂ) : ρ 2 (0+F z) = 0+F (R 2 z) := by
      rw [zero_add,zero_add,show ρ 2 (F z) = R 2 (F z) from rfl,R_two,R_two,map_neg]
    have yy (z : ℂ) : mirrorLift σ x (0+F z) = 0+F (w+κ z) := by
      rw [zero_add,zero_add,mirror_apply,map_add,hw,rev]
    exact ⟨b,o,w,⟨F,0,l,_,r,lin_ρ _,rr,_,y,by rw [lin_mirror,s],yy⟩,rfl,rfl,rfl,hw⟩
  rcases act with e|e
  · obtain ⟨F,a,d⟩ := Coordinates.equiv_pair li .square
    exact make .square (.inl rfl) F (Coordinates.lattice_eq F a d l)
      (Coordinates.respects F a d diag act_diag e)
  · obtain ⟨F,a,d⟩ := Coordinates.equiv_pair li .centred
    exact make .centred (.inr rfl) F (Coordinates.lattice_eq F a d l)
      (Coordinates.respects F a d swap act_swap e)

lemma turned : Admissible .square 2 κ (Complex.I/2) := by
  refine ⟨.twoSq,κ_sign,kappa_mem _,?_,?_⟩
  · rw [Peak,R_two,show Complex.I/2 - -(Complex.I/2) = Complex.I by ring]
    exact sqI
  · rw [κ_apply,map_div₀,star_two,Complex.conj_I,neg_div,add_neg_cancel]
    exact zero_mem _

lemma rhombus_last : Admissible .centred 2 κ ((c+d)/2) := by
  rw [plus]
  refine ⟨.twoCe,κ_sign,kappa_mem _,?_,?_⟩
  · rw [Peak,R_two,show (1:ℂ)/2 - -(1/2) = 1 by ring]; exact ce1
  · convert ce1 using 1; norm_num

structure HalfCases : Prop where
  charts : ∀ Γ, Net Γ → ρ 2 ∈ Γ → ∀ σ x, mirrorLift σ x ∈ Γ → dt σ = -1 →
    ∃ b, (b = Grid.square ∨ b = Grid.centred) ∧ ∃ w, ∃ a : Frame Γ b 2 κ w,
      a.s = 0 ∧ a.y = mirrorLift σ x ∧ a.r = ρ 2 ∧ a.F w = x
  directions : ∀ Γ b x (a : Frame Γ b 2 κ x), pointGroup (half Γ) = C 2 →
    lin a.y ≠ lin (a.y*a.r) ∧
    lin a.y (a.F 1) = a.F 1 ∧ lin (a.y*a.r) (a.F Complex.I) = a.F Complex.I ∧
    ∀ A : Orth, (A ∈ pointGroup Γ ∧ dt A = -1) ↔ A = lin a.y ∨ A = lin (a.y*a.r)
  mirror : ∀ Γ A, dt A = -1 → (Lift Γ A ↔ ∃ g ∈ Γ, lin g = A ∧ ∃ z, g z = z)
  rectangles : ∀ Γ x (a : Frame Γ .square 2 κ x), pointGroup (half Γ) = C 2 →
    Rectangles Γ (lin a.y) (lin (a.y*a.r)) x
  rhombi : ∀ Γ x (a : Frame Γ .centred 2 κ x), pointGroup (half Γ) = C 2 →
    (Cong .centred x 0 ∨ Cong .centred x ((c+d)/2)) ∧ Iso Γ Row.cmm.group ∧
      Columns Γ (lin a.y) (lin (a.y*a.r)) True True
  impossible : c/2 + κ (c/2) ∉ L .centred ∧ d/2 + κ (d/2) ∉ L .centred
  movePin : Peak .centred 2 (c/2) ∧ (c+d)/2 + κ (c/2) - c/2 = d ∧ d ∈ L .centred
  examples : Admissible .square 2 κ 0 ∧ Admissible .square 2 κ (1/2) ∧
    Admissible .square 2 κ (Complex.I/2) ∧ Admissible .square 2 κ c ∧
    Admissible .centred 2 κ 0 ∧ Admissible .centred 2 κ ((c+d)/2)
  distinct : ¬Iso Row.pmm.group Row.cmm.group

theorem lower : HalfCases :=
  ⟨fun _ h r _ _ => all_charts h r,fun _ _ _ => columns,fun _ _ => fixes,
   fun _ _ => rectangle,fun _ _ => rhombus,⟨no_c,no_d⟩,⟨at_c,by rw [plus,move_c],ce_d⟩,
   ⟨kappa_zero .twoSq,pmg_data,turned,pgg_data,kappa_zero .twoCe,rhombus_last⟩,
   sep_centred (kappa_zero .twoSq)⟩

end Panels


/-- The two tests and the whole table. In HalfCases, the frame is any
invertible linear coordinate map taking the indicated standard net into
the given one and intertwining the two generators at the pin. -/
theorem certificate :
    General ∧ HigherCases ∧ HalfCases ∧
    (∀ b n σ x, Admissible b n σ x →
      lattice (Full b n σ x) = L b ∧ pointGroup (half (Full b n σ x)) = C n ∧
      (Full b n σ x : Set Motion) = PinMoves (L b) n σ x) ∧
    (∀ r : Row, Net r.group ∧ PointData r.group r.n ∧ lattice r.group = L r.grid) ∧
    (∀ r t : Row, Iso r.group t.group → r = t) :=
  ⟨general,upper,lower,fun _ _ _ _ => criterion,
    fun r => ⟨Net.of_crystal (row_crystal r),row_point r,row_lattice r⟩,
    fun _ _ => Mirrors.distinct⟩

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Centres
