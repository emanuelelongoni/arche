import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Nets

/-! A single reflection direction. The two primitive shifts can be chosen with either sign. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Single
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared

variable {Γ : Group2} {σ : Orth} {a b : ℂ}

/-- Minimum among nonzero shifts in the specified eigenspace. -/
def Axis (Γ : Group2) (σ : Orth) (s : ℝ) (a : ℂ) : Prop :=
  a ∈ lattice Γ ∧ a ≠ 0 ∧ σ a = s • a ∧
  ∀ z ∈ lattice Γ, z ≠ 0 → σ z = s • z → ‖a‖ ≤ ‖z‖

lemma axes (h : Net Γ) (u : dt σ = -1) (m : σ ∈ pointGroup Γ) :
    (∃ a, Axis Γ σ 1 a) ∧ (∃ b, Axis Γ σ (-1) b) := by
  obtain ⟨p,q,i,l,w⟩ := FewSymmetries.step4 h.crystal u m
  have pick (s : ℝ) (v : ℤ × ℤ) (nz : v ≠ 0) (e : σ (lc p q v) = s • lc p q v) :
      ∃ a, Axis Γ σ s a := by
    obtain ⟨a,ma,⟨na,ea⟩,le⟩ := h.least (fun z => z ≠ 0 ∧ σ z = s • z)
      ⟨_,(l _).mpr ⟨v,rfl⟩,fun eq => nz (i (eq.trans (map_zero _).symm)),e⟩
    exact ⟨a,ma,na,ea,fun z mz zh se => le z mz ⟨zh,se⟩⟩
  rcases w with w|w
  · exact ⟨pick _ (1,0) (by decide) (by simp [w,diag_apply]),
      pick _ (0,1) (by decide) (by rw [w]; simp [diag_apply,lc_apply])⟩
  · exact ⟨pick _ (1,1) (by decide) (by simp [w,swap_apply]),
      pick _ (1,-1) (by decide) (by rw [w]; simp [swap_apply,lc_apply])⟩

lemma fix (ha : Axis Γ σ 1 a) : σ a = a := by simpa using ha.2.2.1
lemma flip (hb : Axis Γ σ (-1) b) : σ b = -b := by simpa using hb.2.2.1

lemma independent (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b) : D a b ≠ 0 := by
  apply D_ne_iff.mp
  apply LinearIndependent.pair_iff.mpr
  intro r s e
  have f := congrArg σ e
  rw [map_zero,map_add,map_smul,map_smul,fix ha,flip hb,smul_neg] at f
  have x : r • a = 0 := by linear_combination (e + f)/2
  have y : s • b = 0 := by rwa [x,zero_add] at e
  exact ⟨(smul_eq_zero.mp x).resolve_right ha.2.1,(smul_eq_zero.mp y).resolve_right hb.2.1⟩

/-- Subtract the nearest integer multiple in a single eigenspace. -/
lemma multiple {s : ℝ} (h : Axis Γ σ s a) {z : ℂ} (mz : z ∈ lattice Γ)
    (ez : σ z = s • z) (r : ℝ) (e : z = r • a) : ∃ k : ℤ, z = k * a := by
  have m := sub_mem mz (zsmul_mem h.1 (round r))
  have act : σ (z - round r • a) = s • (z - round r • a) := by
    rw [map_sub,map_zsmul,ez,h.2.2.1,smul_sub,smul_comm (round r)]
  refine ⟨round r,?_⟩
  rw [← zsmul_eq_mul,← sub_eq_zero]
  by_contra ne
  have low := h.2.2.2 _ m ne act
  rw [e,← Int.cast_smul_eq_zsmul ℝ,← sub_smul,norm_smul,Real.norm_eq_abs] at low
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round r) (norm_nonneg a),norm_pos_iff.mpr h.2.1]

lemma doubled (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b) (s : dt σ = -1)
    (m : σ ∈ pointGroup Γ) {z : ℂ} (mz : z ∈ lattice Γ) :
    ∃ k l : ℤ, z + σ z = k * a ∧ z - σ z = l * b := by
  obtain ⟨x,y,h⟩ := write_pair (independent ha hb) z
  have r : σ z = x • a - y • b := by
    rw [← h,map_add,map_smul,map_smul,fix ha,flip hb,smul_neg,sub_eq_add_neg]
  have w := pointGroup_maps m mz
  have p := multiple ha (add_mem mz w) (by rw [map_add,refl_self s,one_smul,add_comm])
    (x+x) (by rw [r,← h,add_smul]; abel)
  have q := multiple hb (sub_mem mz w) (by rw [map_sub,refl_self s,neg_one_smul,neg_sub])
    (y+y) (by rw [r,← h,add_smul]; abel)
  exact ⟨_,_,p.choose_spec,q.choose_spec⟩

lemma no_half {s : ℝ} (h : Axis Γ σ s a) : a/2 ∉ lattice Γ := by
  intro m
  have act : σ (a/2) = s • (a/2) := by
    rw [show a/2 = (1/2:ℝ) • a by simp [Complex.real_smul]; ring,map_smul,h.2.2.1,smul_comm]
  have low := h.2.2.2 _ m (div_ne_zero h.2.1 two_ne_zero) act
  rw [norm_div,Complex.norm_ofNat] at low
  linarith [norm_pos_iff.mpr h.2.1]

def halfSum (a b : ℂ) := (a+b)/2
def halfDiff (a b : ℂ) := (a-b)/2

lemma exchange (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b) (s : dt σ = -1) :
    σ (halfSum a b) = halfDiff a b ∧ σ (halfDiff a b) = halfSum a b := by
  have e : σ (halfSum a b) = halfDiff a b := by
    rw [show halfSum a b = (1/2:ℝ) • (a+b) by simp [halfSum,Complex.real_smul]; ring,
      map_smul,map_add,fix ha,flip hb,Complex.real_smul,halfDiff]
    push_cast
    ring
  exact ⟨e,by rw [← e,refl_self s]⟩

/-- The two parities agree since a lone half shift is too short. -/
lemma cosets (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b) (s : dt σ = -1)
    (m : σ ∈ pointGroup Γ) {z : ℂ} (mz : z ∈ lattice Γ) :
    ∃ k, z = lc a b k ∨ z = lc a b k + halfSum a b := by
  obtain ⟨k,l,ek,el⟩ := doubled ha hb s m mz
  have eq : 2*z = k*a + l*b := by linear_combination ek + el
  rcases Int.even_or_odd' k with ⟨i,rfl|rfl⟩ <;> rcases Int.even_or_odd' l with ⟨j,rfl|rfl⟩
  · refine ⟨(i,j),Or.inl ?_⟩
    rw [lc_apply]
    push_cast at eq ⊢
    linear_combination eq/2
  · exfalso
    apply no_half hb
    convert sub_mem mz (lc_mem ha.1 hb.1 (i,j)) using 1
    rw [lc_apply]
    push_cast at eq ⊢
    linear_combination -eq/2
  · exfalso
    apply no_half ha
    convert sub_mem mz (lc_mem ha.1 hb.1 (i,j)) using 1
    rw [lc_apply]
    push_cast at eq ⊢
    linear_combination -eq/2
  · refine ⟨(i,j),Or.inr ?_⟩
    rw [lc_apply,halfSum]
    push_cast at eq ⊢
    linear_combination eq/2

theorem types (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b) (s : dt σ = -1)
    (m : σ ∈ pointGroup Γ) :
    Generates (lattice Γ) a b ∨
    (Generates (lattice Γ) (halfSum a b) (halfDiff a b) ∧
      σ (halfSum a b) = halfDiff a b ∧ σ (halfDiff a b) = halfSum a b) := by
  by_cases t : halfSum a b ∈ lattice Γ
  · have u : halfDiff a b ∈ lattice Γ := (exchange ha hb s).1 ▸ pointGroup_maps m t
    refine Or.inr ⟨fun z => ⟨fun mz => ?_,?_⟩,exchange ha hb s⟩
    · obtain ⟨⟨i,j⟩,rfl|rfl⟩ := cosets ha hb s m mz
      · refine ⟨(i+j,i-j),?_⟩
        simp only [lc_apply,halfSum,halfDiff]; push_cast; ring
      · refine ⟨(i+j+1,i-j),?_⟩
        simp only [lc_apply,halfSum,halfDiff]; push_cast; ring
    · rintro ⟨v,rfl⟩; exact lc_mem t u v
  · refine Or.inl fun z => ⟨fun mz => ?_,?_⟩
    · obtain ⟨v,rfl|rfl⟩ := cosets ha hb s m mz
      · exact ⟨v,rfl⟩
      · exact (t (by simpa using sub_mem mz (lc_mem ha.1 hb.1 v))).elim
    · rintro ⟨v,rfl⟩; exact lc_mem ha.1 hb.1 v

variable {g : Motion}

def OddSquares (Γ : Group2) (a : ℂ) : Prop :=
  (∀ y ∈ Γ, dt (lin y) = -1 → (∃ k : ℤ, y ^ 2 = tr ((2*k+1)*a)) ∧ ∀ z, y z ≠ z) ∧
  ∀ k : ℤ, ∃ y ∈ Γ, dt (lin y) = -1 ∧ y ^ 2 = tr ((2*k+1)*a)

lemma rect_shift (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b)
    (v : ℤ × ℤ) : σ (lc a b v) = lc a b (diag v) := by
  rw [lc_apply,← zsmul_eq_mul,← zsmul_eq_mul,map_add,map_zsmul,map_zsmul,fix ha,flip hb]
  simp [lc_apply,diag_apply]

theorem odd_squares (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b)
    (s : dt σ = -1) (e : pointGroup Γ = Subgroup.zpowers σ)
    (t : Generates (lattice Γ) a b) (mg : g ∈ Γ) (lg : lin g = σ) (sq : g^2 = tr a) :
    OddSquares Γ a := by
  have act (v : ℤ × ℤ) : (tr (lc a b v) * g)^2 = tr ((2*v.1+1)*a) := by
    rw [sq_change sq,lg,rect_shift ha hb,diag_apply,lc_apply,lc_apply]
    push_cast
    congr 1; ring
  constructor
  · intro y my ly
    obtain ⟨z,mz,rfl⟩ := (fibre mg ((rev_part s e my ly).trans lg.symm)).mp my
    obtain ⟨v,rfl⟩ := (t z).mp mz
    refine ⟨⟨_,act v⟩,fun w fixw => ?_⟩
    have r := congrArg (fun y : Motion => y w) (act v)
    rw [pow_two,Count.mul_app',fixw,fixw,tr_apply] at r
    have n : (2*(v.1:ℂ)+1) ≠ 0 := by
      exact_mod_cast (show 2*v.1+1 ≠ 0 by omega)
    exact mul_ne_zero n ha.2.1 (add_right_cancel (r.symm.trans (zero_add w).symm))
  · intro k
    exact ⟨_,mul_mem (lc_mem ha.1 hb.1 (k,0)) mg, by rw [map_mul,lin_tr,one_mul,lg,s],
      act (k,0)⟩

lemma along (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b)
    (s : dt σ = -1)
    (mg : g ∈ Γ) (lg : lin g = σ) : ∃ k : ℤ, g^2 = tr (k*a) := by
  have sq := square_shift (g := g) (by rwa [lg])
  rw [lg] at sq
  let z := g 0 + σ (g 0)
  have mz : z ∈ lattice Γ := by rw [mem_lattice,← sq]; exact pow_mem mg _
  have fz : σ z = z := by unfold z; rw [map_add,refl_self s,add_comm]
  obtain ⟨x,y,h⟩ := write_pair (independent ha hb) z
  have h' := congrArg σ h
  rw [map_add,map_smul,map_smul,fix ha,flip hb,smul_neg,fz] at h'
  have eq : z = x • a := by linear_combination -(h + h')/2
  obtain ⟨k,hk⟩ := multiple ha mz (by rw [one_smul,fz]) x eq
  exact ⟨k,sq.trans (congrArg tr hk)⟩

def Reduces (Γ : Group2) (g : Motion) (e : ℂ) :=
  ∃ v ∈ lattice Γ, (tr v*g)^2 = tr e

lemma rectangles (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b)
    (s : dt σ = -1) (e : pointGroup Γ = Subgroup.zpowers σ)
    (t : Generates (lattice Γ) a b) (mg : g ∈ Γ) (lg : lin g = σ) :
    (Reduces Γ g 0 ∧ Iso Γ pm) ∨ (Reduces Γ g a ∧ Iso Γ pg ∧ OddSquares Γ a) := by
  obtain ⟨k,hk⟩ := along ha hb s mg lg
  let v := -(k/2 : ℤ) • a
  let y := tr v * g
  have mv : v ∈ lattice Γ := zsmul_mem ha.1 _
  have my : y ∈ Γ := mul_mem mv mg
  have ly : lin y = σ := by rw [show y = tr v*g from rfl,map_mul,lin_tr,one_mul,lg]
  have sq : y^2 = tr (((k%2:ℤ):ℂ)*a) := by
    rw [show y = tr v*g from rfl,sq_change hk,lg,show v = -(k/2) • a from rfl,map_zsmul,fix ha]
    rw [show k%2 = k - 2*(k/2) by omega]
    simp only [zsmul_eq_mul]
    push_cast; congr 1; ring
  have model := mkModel Γ (lc a b) (lc_injective (independent ha hb)) t y my
    (by rw [e,ly]) 2 (by rw [ly,sq_of_reflection s]) diag (by rw [ly]; exact rect_shift ha hb)
  rcases Int.emod_two_eq_zero_or_one k with z|z
  · rw [z,Int.cast_zero,zero_mul] at sq
    obtain ⟨M⟩ := facts_pm.2.2.2
    exact Or.inl ⟨⟨v,mv,sq⟩,⟨(model 0 (by rw [map_zero]; exact sq)).iso M⟩⟩
  · rw [z,Int.cast_one,one_mul] at sq
    obtain ⟨M⟩ := facts_pg.2.2.2
    exact Or.inr ⟨⟨v,mv,sq⟩,⟨(model (1,0) (by simpa [lc_apply] using sq)).iso M⟩,
      odd_squares ha hb s e t my ly sq⟩

lemma rhombi (ha : Axis Γ σ 1 a) (hb : Axis Γ σ (-1) b)
    (s : dt σ = -1) (e : pointGroup Γ = Subgroup.zpowers σ)
    (t : Generates (lattice Γ) (halfSum a b) (halfDiff a b)) (mg : g ∈ Γ) (lg : lin g = σ) :
    Reduces Γ g 0 ∧ Iso Γ cm := by
  obtain ⟨k,hk⟩ := along ha hb s mg lg
  let v := (-k) • halfSum a b
  let y := tr v * g
  have mv : v ∈ lattice Γ := zsmul_mem ((t _).mpr ⟨(1,0),by simp [lc_apply]⟩) _
  have my : y ∈ Γ := mul_mem mv mg
  have ly : lin y = σ := by rw [show y = tr v*g from rfl,map_mul,lin_tr,one_mul,lg]
  obtain ⟨u,w⟩ := exchange ha hb s
  have sq : y^2 = tr 0 := by
    unfold y v
    rw [sq_change hk,lg,map_zsmul,u]
    simp only [zsmul_eq_mul,halfSum,halfDiff]
    push_cast; congr 1; ring
  have hd : D (halfSum a b) (halfDiff a b) ≠ 0 := by
    rw [show D (halfSum a b) (halfDiff a b) = -(D a b)/2 by
      simp [D,halfSum,halfDiff]; ring]
    exact div_ne_zero (neg_ne_zero.mpr (independent ha hb)) two_ne_zero
  have act (z : ℤ × ℤ) :
      lin y (lc (halfSum a b) (halfDiff a b) z) = lc (halfSum a b) (halfDiff a b) (swap z) := by
    rw [ly,lc_apply,← zsmul_eq_mul,← zsmul_eq_mul,map_add,map_zsmul,map_zsmul,u,w]
    simp [lc_apply,swap_apply,add_comm]
  obtain ⟨M⟩ := facts_cm.2.2.2
  exact ⟨⟨v,mv,sq⟩,⟨(mkModel Γ _ (lc_injective hd) t y my
    (by rw [e,ly]) 2 (by rw [ly,sq_of_reflection s]) swap act 0
    (by rw [map_zero]; exact sq)).iso M⟩⟩

theorem certificate (h : Net Γ) (s : dt σ = -1) (e : pointGroup Γ = Subgroup.zpowers σ) :
    ((∃ a, Axis Γ σ 1 a) ∧ (∃ b, Axis Γ σ (-1) b)) ∧
    (∀ a b, Axis Γ σ 1 a → Axis Γ σ (-1) b →
      (Generates (lattice Γ) a b ∨
       (Generates (lattice Γ) (halfSum a b) (halfDiff a b) ∧
        σ (halfSum a b) = halfDiff a b ∧ σ (halfDiff a b) = halfSum a b)) ∧
      ∀ g ∈ Γ, lin g = σ →
        (∃ k : ℤ, g^2 = tr (k*a) ∧ ∀ v ∈ lattice Γ, (tr v*g)^2 = tr (k*a + v + σ v)) ∧
        (Generates (lattice Γ) a b →
          (Reduces Γ g 0 ∧ Iso Γ pm) ∨ (Reduces Γ g a ∧ Iso Γ pg ∧ OddSquares Γ a)) ∧
        (Generates (lattice Γ) (halfSum a b) (halfDiff a b) → Reduces Γ g 0 ∧ Iso Γ cm)) ∧
    (IsEmpty (pm ≃* pg) ∧ IsEmpty (pm ≃* cm) ∧ IsEmpty (pg ≃* cm)) ∧
    (∀ H ∈ ({pm,pg,cm} : Set Group2), Net H ∧ ∃ A, dt A = -1 ∧ pointGroup H = Subgroup.zpowers A) ∧
    OddSquares pg 1 ∧
    ∀ g : Motion, dt (lin g) = 1 → lin g ≠ 1 → ∃! z, g z = z := by
  have m : σ ∈ pointGroup Γ := by rw [e]; exact Subgroup.mem_zpowers _
  refine ⟨axes h s m,fun a b ha hb => ⟨types ha hb s m,fun g mg lg => ?_⟩,
    fewSymmetries.2.2.1,fun H u => ?_,?_,fun _ => movement⟩
  · obtain ⟨k,hk⟩ := along ha hb s mg lg
    exact ⟨⟨k,hk,fun v _ => by rw [sq_change hk,lg]⟩,
      fun t => rectangles ha hb s e t mg lg,fun t => rhombi ha hb s e t mg lg⟩
  · obtain ⟨j,u'⟩ := fewSymmetries.2.2.2.1 H u
    exact ⟨Net.of_crystal j,u'⟩
  · have lat : Generates (lattice pg) 1 Complex.I := facts_pg.2.2.1
    have low (z : ℂ) (mz : z ∈ lattice pg) (nz : z ≠ 0) : 1 ≤ ‖z‖ := by
      obtain ⟨v,rfl⟩ := (lat _).mp mz
      exact Nets.square_min (show lc 1 Complex.I v ∈ L .square from ⟨v,rfl⟩) nz
    have a1 : Axis pg σ₀ 1 1 := ⟨(lat _).mpr ⟨(1,0),by simp [lc_apply]⟩,one_ne_zero,
      by simp [σ₀_apply],fun z mz nz _ => by simpa using low z mz nz⟩
    have b1 : Axis pg σ₀ (-1) Complex.I := ⟨(lat _).mpr ⟨(0,1),by simp [lc_apply]⟩,
      Complex.I_ne_zero,by simp [σ₀_apply],fun z mz nz _ => by simpa using low z mz nz⟩
    exact odd_squares a1 b1 dt_σ₀ facts_pg.2.1 lat
      (show mirrorLift σ₀ (1/2) ∈ pg from Subgroup.subset_closure (by simp [mirrorLift]))
      (lin_mirror _ _) (by simpa [lc_apply,mirrorLift] using pg_sq)

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Single
