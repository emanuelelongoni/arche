import Arche.Lessons.Astra.NtRemaindersNumbers1.Average

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Central
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset
open Arche.Lessons.Astra.NtRemaindersNumbers1 Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
open Arche.Lessons.Astra.NtRemaindersNumbers1.Region
open Arche.Lessons.Astra.NtRemaindersNumbers1.Average


variable {p : ℕ} [Fact p.Prime]

def roots (D : ZMod p) :=
  Finset.univ.filter (fun z : Classes p => z.1^2 = D*z.2^2)

def slope (r : ZMod p) := Finset.univ.image (fun y : ZMod p => (r*y,y))

theorem mem_slope (r : ZMod p) (z : Classes p) : z ∈ slope r ↔ z.1 = r*z.2 := by
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨z.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩

theorem slope_card (r : ZMod p) : (slope r).card = p := by
  have inj : Injective (fun y : ZMod p => (r*y,y)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [slope, Finset.card_image_of_injective _ inj,Finset.card_univ,ZMod.card]

theorem root_count {D : ZMod p} (nz : D ≠ 0) (two : (2 : ZMod p) ≠ 0) :
    (roots D).card = 1 ∨ (roots D).card + 1 = 2*p := by
  by_cases sq : ∃ r, D = r^2
  · right
    obtain ⟨r,rfl⟩ := sq
    have union : roots (r^2) = slope r ∪ slope (-r) := by
      ext z
      simp only [roots, Finset.mem_filter, Finset.mem_univ,true_and, Finset.mem_union, mem_slope,
        neg_mul,← mul_pow,sq_eq_sq_iff_eq_or_eq_neg]
    have inter : slope r ∩ slope (-r) = {(0,0)} := by
      ext z
      simp only [Finset.mem_inter,mem_slope,Finset.mem_singleton]
      constructor
      · rintro ⟨e,f⟩
        rw [neg_mul,← e] at f
        have h : (2:ZMod p)*z.1 = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr f
        have h1 := (mul_eq_zero.mp h).resolve_left two
        have h2 := (mul_eq_zero.mp (e.symm.trans h1)).resolve_left
          (show r ≠ 0 from fun z => nz (by rw [z]; norm_num))
        exact Prod.ext h1 h2
      · rintro rfl
        simp
    have h := Finset.card_union_add_card_inter (slope r) (slope (-r))
    rw [inter,Finset.card_singleton,slope_card,slope_card,← two_mul,← union] at h
    exact h
  · left
    have one : roots D = {(0,0)} := by
      ext z
      simp only [roots, Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro h
        have e : z.2 = 0 := by
          by_contra n
          exact sq ⟨z.1/z.2,by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ n)]⟩
        rw [e] at h
        exact Prod.ext (by simpa using h) e
      · rintro rfl
        simp
    rw [one,Finset.card_singleton]

def reduced (a b c d e f : ZMod p) (z : Classes p) :=
  (a*z.1^2 + 2*b*z.1*z.2 + c*z.2^2 + d*z.1 + e*z.2 + 2*f)/2

/-- Translate to the stationary point, then change the first
coordinate to a*x+b*y. The central value counts the homogeneous zeros. -/
theorem central (a b c d e f : ZMod p) (ha : a ≠ 0)
    (hd : b^2-a*c ≠ 0) (two : (2 : ZMod p) ≠ 0) :
    ∃ r, (Average.group (reduced a b c d e f) r).card = (roots (b^2-a*c)).card := by
  let x := (c*d-b*e)/(2*(b^2-a*c))
  let y := (a*e-b*d)/(2*(b^2-a*c))
  have g : 2*a*x + 2*b*y + d = 0 := by
    unfold x y
    have hd' : b^2-c*a ≠ 0 := by rwa [mul_comm c a]
    field_simp [hd,hd']
    ring
  have h : 2*b*x + 2*c*y + e = 0 := by
    unfold x y
    have hd' : b^2-c*a ≠ 0 := by rwa [mul_comm c a]
    field_simp [hd,hd']
    ring
  let F := reduced a b c d e f
  let r := F (x,y)
  let t (z : Classes p) : Classes p := (a*(z.1-x)+b*(z.2-y),z.2-y)
  have cond (z : Classes p) : z ∈ Average.group F r ↔ t z ∈ roots (b^2-a*c) := by
    have eq : 2*a*(F z-r) = (t z).1^2 - (b^2-a*c)*(t z).2^2 := by
      dsimp [t,r,F,reduced]
      field_simp
      linear_combination a*(z.1-x)*g + a*(z.2-y)*h
    simp only [Average.group,roots,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← sub_eq_zero, ← sub_eq_zero (a := (t z).1^2), ← eq]
    exact (mul_eq_zero.trans (or_iff_right (mul_ne_zero two ha))).symm
  have inj : Injective t := by
    intro z w e
    have ey : z.2 = w.2 := sub_left_inj.mp (congrArg Prod.snd e)
    have ex := congrArg Prod.fst e
    dsimp [t] at ex
    rw [ey] at ex
    exact Prod.ext (sub_left_inj.mp (mul_left_cancel₀ ha (add_right_cancel ex))) ey
  refine ⟨r, Finset.card_bij (fun z _ => t z) (fun z hz => (cond z).mp hz)
    (fun _ _ _ _ he => inj he) ?_⟩
  intro w hw
  let z : Classes p := ((w.1-b*w.2)/a+x,w.2+y)
  have eq : t z = w := by
    dsimp [t,z]
    rw [add_sub_cancel_right,add_sub_cancel_right,mul_div_cancel₀ _ ha,sub_add_cancel]
  exact ⟨z,(cond z).mpr (eq.symm ▸ hw),eq⟩
theorem nzMod {n : ℤ} (h : n ≠ 0) (lt : n.natAbs < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr h) lt

variable {P : Form} {g : Numbering}

/-- Equal shares are impossible for a nonsingular quadratic part. -/
theorem disc (h : Fits P g) : P.b^2 = P.a*P.c := by
  let s := h.data
  by_contra hn
  let D := s.B^2-s.A*s.C
  have nz : D ≠ 0 := by
    intro e
    have r := congrArg (Int.cast (R := ℝ)) e
    unfold D at r
    push_cast at r
    rw [s.a,s.b,s.c] at r
    exact hn (sub_eq_zero.mp r)
  have pa : s.A ≠ 0 := by
    intro e
    have := s.a
    rw [e,Int.cast_zero] at this
    exact (Positive.positive h).a.ne this
  obtain ⟨l,hl,hp⟩ := Nat.exists_infinite_primes (3+s.A.natAbs+D.natAbs)
  let : Fact l.Prime := ⟨hp⟩
  have two : (2 : ZMod l) ≠ 0 := by
    have q := nzMod (p := l) (by decide : (2:ℤ) ≠ 0) (by norm_num; omega)
    simpa using q
  have d0 := nzMod (p := l) nz (by omega)
  unfold D at d0
  push_cast at d0
  have a0 := nzMod (p := l) pa (by omega)
  let F : Classes l → ZMod l := reduced s.A s.B s.C s.D s.E s.F
  have compat (z : Grid) : F (residue l z) = (g z : ZMod l) := by
    have e := congrArg (Int.cast (R := ZMod l)) (twice s h z.1 z.2)
    push_cast at e
    dsimp [F,reduced,residue]
    exact (div_eq_iff two).mpr (e.symm.trans (mul_comm _ _))
  obtain ⟨r,he⟩ := central s.A s.B s.C s.D s.E s.F a0 d0 two
  have eq := balanced h F compat r
  change (Average.group F r).card = _ at he
  rw [he] at eq
  rcases root_count d0 two with hl|hl <;> omega

end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Central

