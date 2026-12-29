import Arche.Lessons.Knots.Colouring
noncomputable section
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Borromean
open Arche.Lessons.Knots Diagram Colouring
open Real

def ray (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
lemma ray_sum (s t : ℝ) : ray (s + t) = ray s * ray t := by
  simp [ray,add_mul,Complex.exp_add]
@[simp] lemma ray_length (t : ℝ) : ‖ray t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma ray_zero : ray 0 = 1 := by simp [ray]

def pt (A e : ℂ) (r t : ℝ) := A + e * ((r : ℂ) * ray t)

lemma frame {A B C : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ‖B-A‖ = d) (g : ‖C-A‖ = d) (j : ‖C-B‖ = d) :
    ∃ e : ℂ, ‖e‖ = 1 ∧
      ((B = pt A e d (-(π/6)) ∧ C = pt A e d (π/6)) ∨
       (C = pt A e d (-(π/6)) ∧ B = pt A e d (π/6))) := by
  have hn : B-A ≠ 0 := norm_pos_iff.mp (h.symm ▸ hd : 0 < ‖B-A‖)
  let z := (C-A)/(B-A)
  have z1 : ‖z‖ = 1 := by unfold z; rw [norm_div,g,h,div_self hd.ne']
  have z2 : ‖z-1‖ = 1 := by
    rw [show z-1 = (C-B)/(B-A) by dsimp [z]; field_simp;ring,norm_div,j,h,div_self hd.ne']
  have zr : z.re = 1/2 := by
    have hh := Complex.normSq_sub z 1
    rw [← Complex.sq_norm, ← Complex.sq_norm z, z1,z2] at hh
    simp at hh
    linarith
  have zi : z.im ^ 2 = (√3 / 2)^2 := by
    have hh := Complex.sq_norm z
    rw [Complex.normSq_apply,z1,zr] at hh
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have zc : z = ray (π/3) ∨ z = ray (-(π/3)) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ zi with hi|hi
    · left; apply Complex.ext <;> simp only [ray,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,zr,hi,cos_pi_div_three,sin_pi_div_three]
    · right; apply Complex.ext <;> simp only [ray,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,zr,hi,cos_neg,sin_neg,cos_pi_div_three,sin_pi_div_three]
  have base : (B-A)*z = C-A := mul_div_cancel₀ _ hn
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rcases zc with hp|hp
  · refine ⟨(B-A)/d * ray (π/6), by simp [h,abs_of_pos hd,hd.ne'],.inl ⟨?_,?_⟩⟩
    · rw [pt,mul_mul_mul_comm,←ray_sum,add_neg_cancel,ray_zero,mul_one,div_mul_cancel₀ _ dn]
      ring
    · rw [pt,mul_mul_mul_comm,←ray_sum,show π/6+π/6=π/3 by ring,←hp,div_mul_cancel₀ _ dn,base]
      ring
  · refine ⟨(B-A)/d * ray (-(π/6)), by simp [h,abs_of_pos hd,hd.ne'],.inr ⟨?_,?_⟩⟩
    · rw [pt,mul_mul_mul_comm,←ray_sum,show -(π/6)+ -(π/6)= -(π/3) by ring,←hp,div_mul_cancel₀ _ dn,base]
      ring
    · rw [pt,mul_mul_mul_comm,←ray_sum,neg_add_cancel,ray_zero,mul_one,div_mul_cancel₀ _ dn]
      ring

lemma point {A e : ℂ} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 < r) (x : ℂ) :
    ‖x-A‖ = r ↔ ∃ t ∈ Set.Ioc (-π) π, x = pt A e r t := by
  constructor
  · intro h
    let z := (x-A)/e
    have zz : ‖z‖ = r := by simp [z,h,he]
    have hn := norm_pos_iff.mp (show 0 < ‖e‖ by rw [he];norm_num)
    refine ⟨z.arg,⟨z.neg_pi_lt_arg,z.arg_le_pi⟩,?_⟩
    rw [pt,ray,←zz,Complex.norm_mul_exp_arg_mul_I,show e*z=x-A from mul_div_cancel₀ _ hn]
    ring
  · rintro ⟨t,_,rfl⟩
    simp [pt,he,abs_of_pos hr]

lemma contact {A e : ℂ} {d R α t s : ℝ} (he : ‖e‖ = 1)
    (hd : 0 < d) (hr : 0 < R) (ha : π/6 < α) (hb : α < π/2)
    (hc : cos α = d/(2*R)) (ht : t ∈ Set.Ioc (-π) π) (hs : |s| ≤ π/6) :
    (‖pt A e R t - pt A e d s‖ = R ↔ t = s-α ∨ t = s+α) ∧
    (‖pt A e R t - pt A e d s‖ < R ↔ s-α < t ∧ t < s+α) := by
  have rel : ‖pt A e R t - pt A e d s‖ ^ 2 =
      R^2 + 2*R*d*(cos α - cos |t-s|) := by
    rw [pt,pt,add_sub_add_left_eq_sub,←mul_sub,norm_mul,he,one_mul,Complex.sq_norm,
      Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hd,
      ray_length,mul_one,cos_abs,cos_sub]
    simp [ray,Complex.mul_re,Complex.mul_im]
    have hc' := (eq_div_iff (by positivity : 2*R ≠ 0)).mp hc
    linear_combination -d * hc'
  have hpos : 0 < cos α := by rw [hc];positivity
  have pp := pi_pos
  have nn := norm_nonneg (pt A e R t - pt A e d s)
  have ab := abs_nonneg (t-s)
  have eq : (cos α = cos |t-s| ↔ α = |t-s|) ∧
      (cos α < cos |t-s| ↔ |t-s| < α) := by
    by_cases h : |t-s| ≤ π
    · have am : α ∈ Set.Icc 0 π := ⟨by linarith,by linarith⟩
      exact ⟨strictAntiOn_cos.injOn.eq_iff am ⟨ab,h⟩,strictAntiOn_cos.lt_iff_gt am ⟨ab,h⟩⟩
    · obtain ⟨l,u⟩ := abs_le.mp hs
      have hc0 := cos_nonpos_of_pi_div_two_le_of_le (x:=|t-s|) (by linarith)
        (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      constructor <;> constructor <;> intro <;> linarith
  have nn' (x : ℝ) : 2*R*d*x < 0 ↔ x < 0 := by exact ⟨fun h => lt_of_not_ge fun hx => h.not_ge (mul_nonneg (by positivity) hx),mul_neg_of_pos_of_neg (by positivity)⟩
  rw [← sq_eq_sq₀ nn hr.le, ← sq_lt_sq₀ nn hr.le,rel,add_eq_left,add_lt_iff_neg_left,
    mul_eq_zero, or_iff_right (by positivity : 2*R*d ≠ 0),sub_eq_zero,eq.1,
    nn',sub_neg,eq.2,abs_lt]
  cases le_total t s with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; grind
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; grind

def alternates (A B C : ℂ) (R : ℝ) :=
  ∃ e : ℂ, ‖e‖ = 1 ∧
    (∀ x, ‖x-A‖ = R ↔ ∃ t ∈ Set.Ioc (-π) π, x = pt A e R t) ∧
    Set.InjOn (pt A e R) (Set.Ioc (-π) π) ∧
    ∃ a b c d : ℝ, -π < a ∧ a < b ∧ b < c ∧ c < d ∧ d < π ∧
      ∀ t ∈ Set.Ioc (-π) π,
        (‖pt A e R t - B‖ = R ↔ t = a ∨ t = c) ∧
        (‖pt A e R t - C‖ = R ↔ t = b ∨ t = d) ∧
        (‖pt A e R t - B‖ < R ↔ a < t ∧ t < c) ∧
        (‖pt A e R t - C‖ < R ↔ b < t ∧ t < d)

lemma order {A B C : ℂ} {d R : ℝ} (hd : 0 < d) (hR : d < √3*R)
    (h : ‖B-A‖ = d) (g : ‖C-A‖ = d) (j : ‖C-B‖ = d) :
    alternates A B C R ∨ alternates A C B R := by
  have hr : 0 < R := pos_of_mul_pos_right (hd.trans hR) (sqrt_nonneg _)
  let α := arccos (d/(2*R))
  have low : 0 < d/(2*R) := by positivity
  have up : d/(2*R) < cos (π/6) := by rw [cos_pi_div_six,div_lt_iff₀ (by positivity)];linarith
  have hu := up.trans_le (cos_le_one _)
  have pp := pi_pos
  have ha : π/6 < α := by
    simpa only [α,arccos_cos (show 0 ≤ π/6 by positivity) (by linarith : π/6 ≤ π)]
      using arccos_lt_arccos (by linarith) up (cos_le_one _)
  have hb : α < π/2 := by simpa [α] using arccos_lt_arccos (by norm_num) low hu.le
  have hc : cos α = d/(2*R) := cos_arccos (by linarith) hu.le
  obtain ⟨e,he,ee⟩ := frame hd h g j
  have main : alternates A (pt A e d (-(π/6))) (pt A e d (π/6)) R := by
    refine ⟨e,he,point he hr,?_, -(π/6)-α,π/6-α,-(π/6)+α,π/6+α,
      by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
    · intro s hs t ht eq
      have hn : e ≠ 0 := norm_pos_iff.mp (by rw [he];norm_num)
      have rn : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [pt,add_right_inj,mul_right_inj' hn,mul_right_inj' rn] at eq
      have eq' := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x:=(s:ℂ)*Complex.I)
        (y:=(t:ℂ)*Complex.I) (by simpa using hs.1) (by simpa using hs.2)
        (by simpa using ht.1) (by simpa using ht.2) eq
      simpa using congrArg Complex.im eq'
    · intro t ht
      have a := contact (A:=A) he hd hr ha hb hc ht (s:=-(π/6)) (by rw [abs_neg,abs_of_pos (by positivity)])
      have b := contact (A:=A) he hd hr ha hb hc ht (s:=π/6) (by rw [abs_of_pos (by positivity)])
      exact ⟨a.1,b.1,a.2,b.2⟩
  rcases ee with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl main
  · exact Or.inr main

def meets (A B : ℂ) (R : ℝ) := {x | ‖x-A‖ = R ∧ ‖x-B‖ = R}

/-- The crossing outside the third disc followed by that inside.
The same points serve on either member of the pair. -/
def positions (A B C : ℂ) (R : ℝ) (x y : ℂ) : Prop :=
  meets A B R = {x,y} ∧ R < ‖x-C‖ ∧ ‖y-C‖ < R ∧ x ≠ y

lemma locations {A B C : ℂ} {R : ℝ} (o : alternates A B C R) :
    (∃ x y, positions A B C R x y) ∧ (∃ x y, positions A C B R x y) := by
  obtain ⟨e,_,param,_,a,b,c,d,ha,hab,hbc,hcd,hd,h⟩ := o
  have aa : a ∈ Set.Ioc (-π) π := ⟨ha,by linarith⟩
  have bb : b ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
  have cc : c ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
  have dd : d ∈ Set.Ioc (-π) π := ⟨by linarith,by linarith⟩
  let f := pt A e R
  have ao : R < ‖f a-C‖ := by
    rcases lt_trichotomy ‖f a-C‖ R with l|l|l
    · exact False.elim (hab.not_ge ((h a aa).2.2.2.mp l).1.le)
    · rcases (h a aa).2.1.mp l with m|m <;> linarith
    exact l
  have ci : ‖f c-C‖ < R := (h c cc).2.2.2.mpr ⟨hbc,hcd⟩
  have dout : R < ‖f d-B‖ := by
    rcases lt_trichotomy ‖f d-B‖ R with l|l|l
    · exact False.elim (hcd.not_ge ((h d dd).2.2.1.mp l).2.le)
    · rcases (h d dd).1.mp l with m|m <;> linarith
    exact l
  have bi : ‖f b-B‖ < R := (h b bb).2.2.1.mpr ⟨hab,hbc⟩
  refine ⟨⟨f a,f c,?_,ao,ci,fun he => (by rw [he] at ao;linarith)⟩,
    ⟨f d,f b,?_,dout,bi,fun he => (by rw [he] at dout;linarith)⟩⟩
  · ext x
    simp only [meets,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx,g⟩
      obtain ⟨t,ht,rfl⟩ := (param _).mp hx
      exact ((h t ht).1.mp g).imp (congrArg f) (congrArg f)
    · rintro (rfl|rfl)
      · exact ⟨(param _).mpr ⟨_,aa,rfl⟩,(h a aa).1.mpr (.inl rfl)⟩
      · exact ⟨(param _).mpr ⟨_,cc,rfl⟩,(h c cc).1.mpr (.inr rfl)⟩
  · ext x
    simp only [meets,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx,g⟩
      obtain ⟨t,ht,rfl⟩ := (param _).mp hx
      exact ((h t ht).2.1.mp g).symm.imp (congrArg f) (congrArg f)
    · rintro (rfl|rfl)
      · exact ⟨(param _).mpr ⟨_,dd,rfl⟩,(h d dd).2.1.mpr (.inr rfl)⟩
      · exact ⟨(param _).mpr ⟨_,bb,rfl⟩,(h b bb).2.1.mpr (.inl rfl)⟩

/-- Name the two arcs of a ring by whether they run inside the other
circle that crosses above it. The two crossings with its lower neighbour
lie on opposite arcs by alternation. -/
abbrev Arc := Fin 3 × Bool
def strand (i : Fin 3) (b : Bool) : Wire Arc := ⟨(i,b),i.val⟩
def above (i j : Fin 3) : Code Arc :=
  [.cross true (strand i false) (strand j true) (strand j false),
   .cross false (strand i true) (strand j false) (strand j true)]

def rings := above 0 1 ++ above 1 2 ++ above 2 0

lemma constant {n : ℕ} (hn : Odd n) (f : Colors n rings) :
    ∀ x : Arc, f.val x = f.val (0,false) := by
  have u : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.unitOfCoprime 2 hn.coprime_two_left).isUnit
  have pair (i j : Fin 3) (h : Valid fox (above i j) f.val) :
      f.val (i,false) = f.val (i,true) ∧
      (f.val (j,false) = f.val (j,true) → f.val (i,false) = f.val (j,false)) := by
    simp [Valid,above,holds,strand,fox] at h
    constructor
    · apply u.mul_right_inj.mp
      linear_combination h.1 - h.2
    · intro e
      apply u.mul_right_inj.mp
      rw [←e] at h
      linear_combination h.1
  have a := pair 0 1 (fun p hp => f.property p (by simp [rings,hp]))
  have b := pair 1 2 (fun p hp => f.property p (by simp [rings,hp]))
  have c := pair 2 0 (fun p hp => f.property p (by simp [rings,hp]))
  rintro ⟨i,s⟩
  fin_cases i <;> cases s <;> simp [← a.1,← b.1,← c.1,← a.2 b.1,← b.2 c.1]

lemma number (n : ℕ) (hn : Odd n) : count n rings = n := by
  have : NeZero n := ⟨by obtain ⟨k,hk⟩ := hn;omega⟩
  let e : Colors n rings ≃ ZMod n :=
    { toFun f := f.val (0,false)
      invFun x := ⟨fun _ => x, by simp [Valid,rings,above,holds,fox,two_mul]⟩
      left_inv f := Subtype.ext (funext fun x => (constant hn f x).symm)
      right_inv _ := rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

/-- A separating curve gives this bipartition of the wires. Each patch
can be chosen in its own side of the complement. -/
def oneSide {A : Type} (b : A → Bool) : Patch A → Prop
  | .straight x y | .curl _ x y => b x.label = b y.label
  | .cross _ x y z | .pair _ x y z => b x.label = b y.label ∧ b x.label = b z.label
  | .slide _ _ _ x y z u v => b x.label = b y.label ∧ b x.label = b z.label ∧
      b x.label = b u.label ∧ b x.label = b v.label

def separated {A : Type} (D : Code A) :=
  ∃ b : A → Bool, Function.Surjective b ∧ ∀ p ∈ D, oneSide b p

lemma split_count {A : Type} [Finite A] {D : Code A} (h : separated D) :
    9 ≤ count 3 D := by
  obtain ⟨b,hb,hd⟩ := h
  have valid (g : Bool → ZMod 3) : Valid fox D (g ∘ b) := by
    intro p hp
    have h := hd p hp
    cases p with
    | slide s =>
      cases s <;> simp only [oneSide] at h <;>
        simp [holds,fox,←h.1,←h.2.1,←h.2.2.1,←h.2.2.2,two_mul]
    | _ => simp [oneSide] at h; simp [holds,fox,two_mul]; grind
  let F : (Bool → ZMod 3) → Colors 3 D := fun g => ⟨g ∘ b,valid g⟩
  have inj : Function.Injective F := by
    intro x y h
    funext t
    obtain ⟨a,rfl⟩ := hb t
    exact congrFun (congrArg Subtype.val h) a
  have n := Nat.card_le_card_of_injective F inj
  have e : Nat.card (Bool → ZMod 3) = 9 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]; decide
  exact e ▸ n

lemma no_split {A : Type} [Finite A] {D : Code A} (h : Chain rings D) : ¬separated D := by
  intro g
  have n := split_count g
  rw [←invariant 3 h,number 3 (by decide)] at n
  omega

/-- Closing the two strands of a lens, with the first one uppermost at
both ends. The internal lower arc gets a new label. -/
def lens (i j : ℕ) := Disc.two true (⟨true,i⟩ : Wire Bool) ⟨false,j⟩ ⟨false,j⟩

lemma remove (i j : ℕ) : Chain (lens i j).expand ([] : Code Bool) := by
  have a := Chain.expose (lens i j) []
  rw [List.map_nil,List.append_nil] at a
  exact a.symm.trans ((Chain.localMoves (.rel _ _ (.disc
    (.two true ⟨true,i⟩ ⟨false,j⟩ ⟨false,j⟩) []))).trans (.join _ []))

/-- Read a pair of upper crossings on i from the actual points x and y,
in order outside, inside. The lower ring j changes from inside i to
outside i at x and back at y, or the reverse with the opposite orientation.
Use the orientation with this convention on all three rings. -/
def readPair (i j : Fin 3) (C : ℂ) (R : ℝ) (x y : ℂ) : Code Arc := by
  classical
  exact [.cross true (strand i (decide (‖x-C‖ < R))) (strand j true) (strand j false),
    .cross false (strand i (decide (‖y-C‖ < R))) (strand j false) (strand j true)]

lemma read_eq {A B C x y : ℂ} {R : ℝ} (h : positions A B C R x y) (i j : Fin 3) :
    readPair i j C R x y = above i j := by
  simp [readPair,above,h.2.1.not_gt,h.2.2.1]

/-- Deleting the third circle joins the two portions of the upper
strand. The lower strand still has its inner and outer arcs. -/
def twoRings (i j : ℕ) : Code (Option Bool) :=
  [.cross true ⟨some true,i⟩ ⟨some false,j⟩ ⟨none,j⟩,
   .cross false ⟨some true,i⟩ ⟨none,j⟩ ⟨some false,j⟩]

/-- The open lens is empty after deletion, and has points (e.g., the midpoint).
Its boundary arcs were calculated in alternates. -/
lemma bigon {A B : ℂ} {R d : ℝ} (hd : 0 < d) (hR : d < √3*R) (h : ‖B-A‖ = d) :
    (∃ z : ℂ, ‖z-A‖ < R ∧ ‖z-B‖ < R) ∧
    ∀ z : ℂ, ‖z-A‖ < R → ‖z-B‖ < R → ¬(‖z-A‖ = R ∨ ‖z-B‖ = R) := by
  have hr := pos_of_mul_pos_right (hd.trans hR) (sqrt_nonneg _)
  have u : √3 < 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hh : d/2 < R := by nlinarith
  refine ⟨⟨(A+B)/2,?_,?_⟩,fun _ a b => not_or.mpr ⟨a.ne,b.ne⟩⟩
  · rw [show (A+B)/2-A = (B-A)/2 by ring,norm_div,h]
    simpa using hh
  · rw [show (A+B)/2-B = (A-B)/2 by ring,norm_div,norm_sub_rev,h]
    simpa using hh

def ordered (A B C : ℂ) (R : ℝ) :=
  alternates A B C R ∨ alternates A C B R

lemma choosePoints {A B C : ℂ} {R : ℝ} (o : ordered A B C R) :
    ∃ x y, positions A B C R x y := by
  rcases o with h|h
  · exact (locations h).1
  · exact (locations h).2

/-- The chain relation and labels are those of Knots.Diagram.
Two closed uncut wires without crossings are the empty list on Bool. -/
theorem certificate (A B C : ℂ) (R d : ℝ)
    (hd : 0 < d) (hR : d < √3*R)
    (ab : ‖B-A‖ = d) (ac : ‖C-A‖ = d) (bc : ‖C-B‖ = d) :
    ordered A B C R ∧ ordered B C A R ∧ ordered C A B R ∧
    (∃ x y z w u v : ℂ, positions A B C R x y ∧ positions B C A R z w ∧
      positions C A B R u v ∧
      let D := readPair 0 1 C R x y ++ readPair 1 2 A R z w ++ readPair 2 0 B R u v
      (∀ n : ℕ, 3 ≤ n → Odd n → count n D = n ∧
        ∀ f : Colors n D, ∀ i j, f.val i = f.val j) ∧
      (∀ {L : Type} [Finite L] {E : Code L}, Chain D E → ¬separated E)) ∧
    Chain (twoRings 0 1) ([] : Code Bool) ∧
    Chain (twoRings 1 2) ([] : Code Bool) ∧
    Chain (twoRings 2 0) ([] : Code Bool) := by
  have a := order hd hR ab ac bc
  have b := order (A:=B) (B:=C) (C:=A) hd hR bc ((norm_sub_rev _ _).trans ab)
    ((norm_sub_rev _ _).trans ac)
  have c := order (A:=C) (B:=A) (C:=B) hd hR ((norm_sub_rev _ _).trans ac)
    ((norm_sub_rev _ _).trans bc) ab
  obtain ⟨x,y,hx⟩ := choosePoints a
  obtain ⟨z,w,hz⟩ := choosePoints b
  obtain ⟨u,v,hu⟩ := choosePoints c
  refine ⟨a,b,c,⟨x,y,z,w,u,v,hx,hz,hu,?_⟩,remove 0 1,remove 1 2,remove 2 0⟩
  dsimp only
  rw [read_eq hx,read_eq hz,read_eq hu]
  exact ⟨fun n _ hn => ⟨number n hn,fun f i j =>
    (constant hn f i).trans (constant hn f j).symm⟩,fun h => no_split h⟩

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Borromean
