import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace Arche.CommonFactors
variable {R : Type*} [CommRing R] [IsDomain R]

def CD (A : List R) (d : R) := ∀ a ∈ A, d ∣ a
def CM (A : List R) (d : R) := ∀ a ∈ A, a ∣ d
def G (A : List R) (d : R) := CD A d ∧ ∀ e, CD A e → e ∣ d
def L (A : List R) (d : R) := CM A d ∧ ∀ e, CM A e → d ∣ e
def times (r : R) (A : List R) := A.map (r * ·)

omit [IsDomain R] in
theorem basic (A : List R) : CD A 1 ∧ CM A A.prod ∧
    ∀ x y : R, x ∣ y → y ∣ x → (CD A x → CD A y) ∧ (CM A x → CM A y) :=
  ⟨fun _ _ => one_dvd _, fun _ ha => List.dvd_prod ha,
   fun _ _ h k => ⟨fun q a ha => k.trans (q a ha), fun q a ha => (q a ha).trans h⟩⟩

omit [IsDomain R] in
theorem classes {A : List R} {d : R} (e : R) :
    (G A d → (G A e ↔ d ∣ e ∧ e ∣ d)) ∧ (L A d → (L A e ↔ d ∣ e ∧ e ∣ d)) := by
  constructor
  · intro hd
    exact ⟨fun he => ⟨he.2 d hd.1,hd.2 e he.1⟩, fun h =>
      ⟨((basic A).2.2 d e h.1 h.2).1 hd.1,fun c hc => (hd.2 c hc).trans h.1⟩⟩
  · intro hd
    exact ⟨fun he => ⟨hd.2 e he.1,he.2 d hd.1⟩, fun h =>
      ⟨((basic A).2.2 d e h.1 h.2).2 hd.1,fun c hc => h.2.trans (hd.2 c hc)⟩⟩

omit [IsDomain R] in
theorem scaleCD {A : List R} {r e d : R} (he : e ∣ r) (hd : CD A d) :
    CD (times r A) (e*d) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact mul_dvd_mul he (hd a ha)

theorem scaleCM {A : List R} (ne : A ≠ []) (r m : R) :
    CM (times r A) m ↔ ∃ c, CM A c ∧ m = r*c := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil A ne
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h (r*b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
    by_cases hr : r = 0
    · exact ⟨0,fun _ _ => dvd_zero _,by simp [hv,hr]⟩
    rw [mul_assoc] at hv
    refine ⟨b*v,?_,hv⟩
    intro a ha
    have q := h (r*a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [hv] at q
    exact (mul_dvd_mul_iff_left hr).mp q
  · rintro ⟨c,hc,rfl⟩ b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact mul_dvd_mul_left _ (hc a ha)

theorem descend {A : List R} {r x : R} (hr : r ≠ 0) (hx : G (times r A) x) :
    ∃ d, G A d ∧ x = r*d := by
  have div : CD (times r A) r := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact dvd_mul_right _ _
  obtain ⟨d,rfl⟩ := hx.2 r div
  exact ⟨d,⟨fun a ha => (mul_dvd_mul_iff_left hr).mp
    (hx.1 (r*a) (List.mem_map.mpr ⟨a,ha,rfl⟩)), fun e he =>
      (mul_dvd_mul_iff_left hr).mp (hx.2 _ (scaleCD (dvd_refl r) he))⟩,rfl⟩

theorem scaleG {A : List R} {r : R} (hr : r ≠ 0) (hex : ∃ x, G (times r A) x) (y : R) :
    G (times r A) y ↔ ∃ d, G A d ∧ y = r*d := by
  refine ⟨descend hr,?_⟩
  rintro ⟨d,hd,rfl⟩
  obtain ⟨x,hx⟩ := hex
  obtain ⟨e,he,rfl⟩ := descend hr hx
  exact ((classes _).1 hx).mpr ⟨mul_dvd_mul_left _ (hd.2 _ he.1),mul_dvd_mul_left _ (he.2 _ hd.1)⟩

theorem scaleL {A : List R} (ne : A ≠ []) {r : R} (hr : r ≠ 0) (y : R) :
    L (times r A) y ↔ ∃ d, L A d ∧ y = r*d := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := (scaleCM ne r y).mp h.1
    exact ⟨d,⟨hd,fun c hc => (mul_dvd_mul_iff_left hr).mp
      (h.2 _ ((scaleCM ne r _).mpr ⟨c,hc,rfl⟩))⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    refine ⟨(scaleCM ne r _).mpr ⟨d,hd.1,rfl⟩,?_⟩
    intro z hz
    obtain ⟨c,hc,rfl⟩ := (scaleCM ne r z).mp hz
    exact mul_dvd_mul_left _ (hd.2 c hc)

theorem zeroScale {A : List R} (ne : A ≠ []) (d : R) :
    (G (times 0 A) d ↔ d = 0) ∧ (L (times 0 A) d ↔ d = 0) := by
  have allD (e : R) : CD (times 0 A) e := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    simp
  have allM (e : R) : CM (times 0 A) e ↔ e = 0 := by
    rw [scaleCM ne]
    exact ⟨by rintro ⟨x,_,rfl⟩; simp, fun h => ⟨0,fun _ _ => dvd_zero _,by simp [h]⟩⟩
  exact ⟨⟨fun h => zero_dvd_iff.mp (h.2 0 (allD 0)),by rintro rfl; exact ⟨allD _,fun _ _ => dvd_zero _⟩⟩,
    ⟨fun h => (allM d).mp h.1, by rintro rfl; exact ⟨(allM _).mpr rfl,fun _ h => zero_dvd_iff.mpr ((allM _).mp h)⟩⟩⟩

omit [IsDomain R] in
theorem foldG (a d : R) {A : List R} (hd : G A d) (x : R) :
    G (a::A) x ↔ G [a,d] x := by
  have eq (z : R) : CD (a::A) z ↔ CD [a,d] z := by
    simp only [CD,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact and_congr_right fun _ => ⟨hd.2 z,fun h b hb => h.trans (hd.1 b hb)⟩
  simp only [G,eq]

omit [IsDomain R] in
theorem foldL (a d : R) {A : List R} (hd : L A d) (x : R) :
    L (a::A) x ↔ L [a,d] x := by
  have eq (z : R) : CM (a::A) z ↔ CM [a,d] z := by
    simp only [CM,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact and_congr_right fun _ => ⟨hd.2 z,fun h b hb => (hd.1 b hb).trans h⟩
  simp only [L,eq]

omit [CommRing R] [IsDomain R] in
theorem iterate (F : List R → R → Prop) (single : ∀ a, F [a] a)
    (step : ∀ a d A, F A d → ∀ x, F (a::A) x ↔ F [a,d] x)
    (pair : ∀ a b, ∃ d, F [a,b] d) (A : List R) (ne : A ≠ []) : ∃ d, F A d := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    by_cases h : A = []
    · subst A; exact ⟨a,single a⟩
    obtain ⟨d,hd⟩ := ih h
    obtain ⟨x,hx⟩ := pair a d
    exact ⟨x,(step a d A hd x).mpr hx⟩

omit [IsDomain R] in
theorem finiteG (pair : ∀ a b : R, ∃ d, G [a,b] d) (A : List R) (ne : A ≠ []) : ∃ d, G A d :=
  iterate G (fun a => ⟨by simp [CD],fun _ h => h a (by simp)⟩)
    (fun a d _ => foldG a d) pair A ne

omit [IsDomain R] in
theorem finiteL (pair : ∀ a b : R, ∃ d, L [a,b] d) (A : List R) (ne : A ≠ []) : ∃ d, L A d :=
  iterate L (fun a => ⟨by simp [CM],fun _ h => h a (by simp)⟩)
    (fun a d _ => foldL a d) pair A ne

theorem reducePair {x y d a b : R} (ne : x ≠ 0 ∨ y ≠ 0) (hd : G [x,y] d)
    (ha : x = d*a) (hb : y = d*b) : ∀ e, G [a,b] e ↔ IsUnit e := by
  have dn : d ≠ 0 := by rintro rfl; simp [ha,hb] at ne
  have h : G (times d [a,b]) d := by simpa [times,← ha,← hb] using hd
  obtain ⟨c,hc,eq⟩ := descend dn h
  have hc1 : c = 1 := mul_left_cancel₀ dn (eq.symm.trans (mul_one d).symm)
  subst c
  intro e
  rw [(classes e).1 hc]
  simp only [one_dvd,true_and]
  exact ⟨isUnit_of_dvd_one,fun h => h.dvd⟩

theorem intScale (A : List ℤ) (r x : ℤ) :
    CD (times r A) x ↔ ∃ e d, e ∣ r ∧ CD A d ∧ x = e*d := by
  constructor
  · intro hx
    let g : ℤ := x.gcd r
    obtain ⟨d,hd⟩ : g ∣ x := Int.gcd_dvd_left x r
    obtain ⟨s,hs⟩ : g ∣ r := Int.gcd_dvd_right x r
    by_cases h : g = 0
    · exact ⟨0,1,by simp [hs,h],(basic A).1,by simp [hd,h]⟩
    have cop : IsCoprime d s := by
      refine ⟨x.gcdA r,x.gcdB r,?_⟩
      apply mul_left_cancel₀ h
      rw [mul_comm (x.gcdA r),mul_comm (x.gcdB r),mul_add,← mul_assoc,← mul_assoc,← hd,← hs,mul_one]
      exact (Int.gcd_eq_gcd_ab x r).symm
    refine ⟨g,d,⟨s,hs⟩,?_,hd⟩
    intro a ha
    have u := hx (r*a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [hd,hs,mul_assoc] at u
    exact cop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left h).mp u)
  · rintro ⟨e,d,he,hd,rfl⟩
    exact scaleCD he hd

theorem twelve (x : ℤ) :
    (G [12,21] x ↔ x = 3 ∨ x = -3) ∧ (L [12,21] x ↔ x = 84 ∨ x = -84) := by
  have g : G ([12,21] : List ℤ) 3 := by
    refine ⟨by norm_num [CD],fun e h => ?_⟩
    simp [CD] at h
    exact (show (2:ℤ)*12-21 = 3 by norm_num) ▸ dvd_sub (dvd_mul_of_dvd_right h.1 2) h.2
  have l : L ([12,21] : List ℤ) 84 := by
    refine ⟨by norm_num [CM],fun e h => ?_⟩
    simp [CM] at h
    omega
  rw [(classes x).1 g,(classes x).2 l]
  have aux (n : ℤ) : n ∣ x ∧ x ∣ n ↔ x = n ∨ x = -n := by
    constructor
    · exact fun h => Int.natAbs_eq_natAbs_iff.mp
        (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h.2) (Int.natAbs_dvd_natAbs.mpr h.1))
    · rintro (rfl|rfl) <;> simp
  exact ⟨aux _,aux _⟩

open Polynomial in
theorem twoX : (∀ p : ℤ[X], p ∣ 2 → p ∣ X → IsUnit p) ∧
    ¬ ∃ a b : ℤ[X], a*2+b*X=1 := by
  constructor
  · intro p h t
    have hd := natDegree_le_of_dvd h (by norm_num)
    have eq := eq_C_of_natDegree_eq_zero (by simpa using hd)
    rw [eq] at t ⊢
    have h1 : p.coeff 0 ∣ 1 := by simpa using (C_dvd_iff_dvd_coeff _ _).mp t 1
    exact (isUnit_of_dvd_one h1).map C
  · rintro ⟨a,b,h⟩
    have hx := congrArg (eval (0:ℤ)) h
    simp at hx
    omega

abbrev Q := Zsqrtd (-3)
def α : Q := ⟨1,1⟩
def β : Q := ⟨1,-1⟩

local instance : NoZeroDivisors Q where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide),Zsqrtd.norm_eq_zero_iff (by decide)] at e
    exact e

local instance : IsDomain Q := NoZeroDivisors.to_isDomain _

theorem identities : α*α = -2*β ∧ α*β = 4 ∧ (2:Q)*2=4 := by decide

theorem smallNorm (z : Q) (h : z.norm ≤ 4) (div : z.norm ∣ 16) :
    (z.norm = 1 ∧ (z=1 ∨ z= -1)) ∨
    (z.norm = 4 ∧ (z=2 ∨ z= -2 ∨ z=α ∨ z= -α ∨ z=β ∨ z= -β)) := by
  obtain ⟨a,b⟩ := z
  change a*a - (-3)*b*b ≤ 4 at h
  have ha : -2 ≤ a := by nlinarith [sq_nonneg b]
  have hb : a ≤ 2 := by nlinarith [sq_nonneg b]
  have hc : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hd : b ≤ 1 := by nlinarith [sq_nonneg a]
  change a*a - (-3)*b*b ∣ 16 at div
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at div

theorem unitQ (z : Q) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
  constructor
  · intro h
    exact ((smallNorm z (by omega) (by rw [h]; simp)).resolve_right (by omega)).2
  · rintro (rfl|rfl) <;> decide

theorem normFour {x y : Q} (h : (x*y).norm = 4) : IsUnit x ∨ IsUnit y := by
  rw [Zsqrtd.norm_mul] at h
  have split : x.norm ≤ 2 ∨ y.norm ≤ 2 := by
    by_contra! e
    nlinarith
  rcases split with hx|hy
  · have u : x.norm ∣ 16 := ⟨y.norm*4, by rw [← mul_assoc,h]; decide⟩
    exact Or.inl ((unitQ _).mpr ((smallNorm x (by omega) u).resolve_right (by omega)).2)
  · have u : y.norm ∣ 16 := ⟨x.norm*4, by rw [← mul_assoc,mul_comm y.norm,h]; decide⟩
    exact Or.inr ((unitQ _).mpr ((smallNorm y (by omega) u).resolve_right (by omega)).2)

theorem divisorsOfAtom {z : Q} (h : z.norm = 4) (d : Q) :
    d ∣ z ↔ (d=1 ∨ d= -1) ∨ (d=z ∨ d= -z) := by
  constructor
  · rintro ⟨y,rfl⟩
    rcases normFour h with hd | hy
    · exact Or.inl ((unitQ _).mp hd)
    · rcases (unitQ _).mp hy with rfl|rfl <;> simp
  · rintro ((rfl|rfl)|(rfl|rfl)) <;> simp

theorem divisorsFour (d : Q) :
    d ∣ 4 ↔ d=1 ∨ d= -1 ∨ d=2 ∨ d= -2 ∨ d=α ∨ d= -α ∨ d=β ∨ d= -β ∨ d=4 ∨ d= -4 := by
  constructor
  · rintro ⟨y,h⟩
    have e : d.norm*y.norm = 16 := by rw [← Zsqrtd.norm_mul,← h]; decide
    by_cases w : d.norm ≤ 4
    · rcases smallNorm d w ⟨y.norm,e.symm⟩ with u|u
      · rcases u.2 with rfl|rfl <;> simp
      · rcases u.2 with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · have l : y.norm ≤ 4 := by by_contra! t; nlinarith
      have u := smallNorm y l ⟨d.norm,by rw [mul_comm,e]⟩
      rcases (u.resolve_right (by rintro ⟨v,_⟩; rw [v] at e; omega)).2 with rfl|rfl
      · rw [mul_one] at h; simp [← h]
      · rw [mul_neg_one] at h
        have hd : d = -4 := by rw [h,neg_neg]
        rw [hd]; simp
  · have ha : α ∣ 4 := ⟨β,identities.2.1.symm⟩
    have hb : β ∣ 4 := ⟨α,by rw [mul_comm,identities.2.1]⟩
    have ht : (2:Q) ∣ 4 := ⟨2,identities.2.2.symm⟩
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [ha,hb,ht]

theorem initial (d : Q) : CD [α,β] d ↔ d=1 ∨ d= -1 := by
  simp only [CD,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  rw [divisorsOfAtom (z:=α) (by decide),divisorsOfAtom (z:=β) (by decide)]
  constructor
  · rintro ⟨h,k⟩
    rcases h with u|(rfl|rfl)
    · exact u
    · revert k; decide
    · revert k; decide
  · exact fun h => ⟨Or.inl h,Or.inl h⟩

theorem initialG (d : Q) : G [α,β] d ↔ d=1 ∨ d= -1 :=
  ⟨fun h => (initial _).mp h.1,fun h => ⟨(initial _).mpr h,fun _ he =>
    ((unitQ _).mpr ((initial _).mp he)).dvd⟩⟩

theorem oldProducts (d : Q) :
    (∃ e c, e ∣ α ∧ CD [α,β] c ∧ d=e*c) ↔ d=1 ∨ d= -1 ∨ d=α ∨ d= -α := by
  rw [← or_assoc,← divisorsOfAtom (z:=α) (by decide)]
  constructor
  · rintro ⟨e,c,h,t,rfl⟩
    rcases (initial _).mp t with rfl|rfl <;> simpa
  · exact fun h => ⟨d,1,h,(initial _).mpr (Or.inl rfl),(mul_one d).symm⟩

theorem scaledList (d : Q) : CD [α*α,α*β] d ↔
    d=1 ∨ d= -1 ∨ d=2 ∨ d= -2 ∨ d=α ∨ d= -α ∨ d=β ∨ d= -β := by
  have two : (2:Q) ∣ α*α := ⟨-β,by decide⟩
  have b : β ∣ α*α := ⟨-2,by decide⟩
  have notFour : ¬ (4:Q) ∣ α*α := by
    intro h
    rw [← identities.2.2,identities.1,neg_mul, dvd_neg,
      mul_dvd_mul_iff_left (by decide : (2:Q) ≠ 0),
      divisorsOfAtom (z:=β) (by decide)] at h
    revert h; decide
  simp only [CD,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  rw [identities.2.1,divisorsFour]
  constructor
  · rintro ⟨h,k⟩
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | simp [notFour] at h
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [two,b]

theorem obstruction (d : Q) (h : CD [α*α,α*β] d) (a : α ∣ d) (b : β ∣ d) : False := by
  have one : ¬ α ∣ 1 := fun u => (by decide : ¬ (α=1 ∨ α= -1)) ((unitQ _).mp (isUnit_of_dvd_one u))
  have two : ¬ α ∣ 2 := by rw [divisorsOfAtom (z:=(2:Q)) (by decide)]; decide
  have ha : ¬ α ∣ β := by rw [divisorsOfAtom (z:=β) (by decide)]; decide
  have hb : ¬ β ∣ α := by rw [divisorsOfAtom (z:=α) (by decide)]; decide
  rcases (scaledList _).mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [one,two,ha,hb] at a b

theorem failure : (¬ ∃ d, G [α*α,α*β] d) ∧ (¬ ∃ m, L [α,β] m) := by
  have a : CD [α*α,α*β] α := (scaledList _).mpr (by decide)
  have b : CD [α*α,α*β] β := (scaledList _).mpr (by decide)
  constructor
  · rintro ⟨d,h⟩
    exact obstruction d h.1 (h.2 _ a) (h.2 _ b)
  · rintro ⟨m,h⟩
    have q : CD [α*α,α*β] m := by
      intro z hz
      apply h.2
      simpa [CM] using And.intro (a z hz) (b z hz)
    exact obstruction m q (h.1 _ (by simp)) (h.1 _ (by simp))

theorem irreducibleFour {z : Q} (h : z.norm = 4) : Irreducible z := by
  refine ⟨?_,fun a b e => normFour (e ▸ h)⟩
  rw [← Zsqrtd.norm_eq_one_iff' (by decide),h]
  decide

theorem strictGrowth :
    (∀ d, (∃ e c, e ∣ α ∧ CD [α,β] c ∧ d=e*c) → CD (times α [α,β]) d) ∧
    (CD (times α [α,β]) 2 ∧ ¬ ∃ e c, e ∣ α ∧ CD [α,β] c ∧ 2=e*c) ∧
    (CD (times α [α,β]) β ∧ ¬ ∃ e c, e ∣ α ∧ CD [α,β] c ∧ β=e*c) := by
  refine ⟨?_,⟨(scaledList _).mpr (by decide),?_⟩,⟨(scaledList _).mpr (by decide),?_⟩⟩
  · rintro _ ⟨e,c,he,hc,rfl⟩
    exact scaleCD he hc
  · rw [oldProducts]; decide
  · rw [oldProducts]; decide

theorem zeroFailure :
    G (times 0 [α*α,α*β]) 0 ∧ (¬ ∃ d, G [α*α,α*β] d ∧ (0:Q)=0*d) ∧
    L (times 0 [α,β]) 0 ∧ (¬ ∃ d, L [α,β] d ∧ (0:Q)=0*d) := by
  refine ⟨((zeroScale (by simp) _).1).mpr rfl,?_,((zeroScale (by simp) _).2).mpr rfl,?_⟩
  · rintro ⟨d,h,_⟩; exact failure.1 ⟨d,h⟩
  · rintro ⟨d,h,_⟩; exact failure.2 ⟨d,h⟩

theorem exactQuotients {x y d : R} (ne : x ≠ 0 ∨ y ≠ 0) (hd : G [x,y] d) :
    d ≠ 0 ∧ (∃! a, x = d*a) ∧ (∃! b, y = d*b) ∧
    ∀ a b, x = d*a → y = d*b → ∀ e, CD [a,b] e ↔ IsUnit e := by
  obtain ⟨a,ha⟩ := hd.1 x (by simp)
  obtain ⟨b,hb⟩ := hd.1 y (by simp)
  have dn : d ≠ 0 := by rintro rfl; simp [ha,hb] at ne
  refine ⟨dn,⟨a,ha,fun _ h => mul_left_cancel₀ dn (h.symm.trans ha)⟩,
    ⟨b,hb,fun _ h => mul_left_cancel₀ dn (h.symm.trans hb)⟩,?_⟩
  intro u v hu hv e
  have g : G [u,v] 1 := (reducePair ne hd hu hv 1).mpr isUnit_one
  exact ⟨fun h => isUnit_of_dvd_one (g.2 e h),fun h _ _ => h.dvd⟩

theorem zeroImage {A : List R} (ne : A ≠ []) :
    ((∀ x, G (times 0 A) x ↔ ∃ d, G A d ∧ x=0*d) ↔ ∃ d, G A d) ∧
    ((∀ x, L (times 0 A) x ↔ ∃ d, L A d ∧ x=0*d) ↔ ∃ d, L A d) := by
  have helper (P : R → Prop) :
      ((∀ x, x = 0 ↔ ∃ d, P d ∧ x = 0*d) ↔ ∃ d, P d) := by
    constructor
    · intro h
      obtain ⟨d,hp,_⟩ := (h 0).mp rfl
      exact ⟨d,hp⟩
    · rintro ⟨d,hp⟩ x
      exact ⟨fun h => ⟨d,hp,by simp [h]⟩,by rintro ⟨e,_,rfl⟩; simp⟩
  simp only [fun x => (zeroScale ne x).1,fun x => (zeroScale ne x).2]
  exact ⟨helper _,helper _⟩

omit [IsDomain R] in
theorem finiteGCD (pair : ∀ a b : R, ∃ d, G [a,b] d) (A : List R) (ne : A ≠ []) :
    (∃ d, G A d) ∧ ∀ a d, G A d → ∀ x, G (a::A) x ↔ G [a,d] x :=
  ⟨finiteG pair A ne,fun a d hd => foldG a d hd⟩

omit [IsDomain R] in
theorem finiteLCM (pair : ∀ a b : R, ∃ d, L [a,b] d) (A : List R) (ne : A ≠ []) :
    (∃ d, L A d) ∧ ∀ a d, L A d → ∀ x, L (a::A) x ↔ L [a,d] x :=
  ⟨finiteL pair A ne,fun a d hd => foldL a d hd⟩

theorem distinctClasses : ¬ Associated (2:Q) α ∧ ¬ Associated (2:Q) β ∧ ¬ Associated α β := by
  have separate {x y : Q} (h : ¬ (y=x ∨ y= -x)) : ¬ Associated x y := by
    rintro ⟨u,hu⟩
    rcases (unitQ _).mp u.isUnit with e|e
    · exact h (Or.inl (by simpa [e] using hu.symm))
    · exact h (Or.inr (by simpa [e] using hu.symm))
  exact ⟨separate (by decide),separate (by decide),separate (by decide)⟩

theorem quadratic :
    (∀ z : Q, IsUnit z ↔ z=1 ∨ z= -1) ∧
    (∀ z : Q, z=2 ∨ z=α ∨ z=β → Irreducible z ∧ ∀ d : Q, d ∣ z ↔
      (d=1 ∨ d= -1) ∨ (d=z ∨ d= -z)) ∧
    (¬ Associated (2:Q) α ∧ ¬ Associated (2:Q) β ∧ ¬ Associated α β) ∧
    (α*α = -2*β ∧ α*β = 4 ∧ (2:Q)*2=4) ∧
    ∀ d : Q, d ∣ 4 ↔ d=1 ∨ d= -1 ∨ d=2 ∨ d= -2 ∨ d=α ∨ d= -α ∨ d=β ∨ d= -β ∨ d=4 ∨ d= -4 := by
  refine ⟨unitQ,?_,distinctClasses,identities,divisorsFour⟩
  intro z hz
  have h : z.norm = 4 := by rcases hz with rfl|rfl|rfl <;> decide
  exact ⟨irreducibleFour h,divisorsOfAtom h⟩

theorem scaledExample :
    (∀ d : Q, CD [α,β] d ↔ d=1 ∨ d= -1) ∧
    (∀ d : Q, G [α,β] d ↔ d=1 ∨ d= -1) ∧
    (∀ d : Q, (∃ e c, e ∣ α ∧ CD [α,β] c ∧ d=e*c) ↔ d=1 ∨ d= -1 ∨ d=α ∨ d= -α) ∧
    (∀ d : Q, CD [α*α,α*β] d ↔
      d=1 ∨ d= -1 ∨ d=2 ∨ d= -2 ∨ d=α ∨ d= -α ∨ d=β ∨ d= -β) ∧
    (∀ d : Q, (∃ c, G [α,β] c ∧ d=α*c) ↔ d=α ∨ d= -α) ∧
    ((¬ ∃ d, G [α*α,α*β] d) ∧ (¬ ∃ m, L [α,β] m)) := by
  refine ⟨initial,initialG,oldProducts,scaledList,?_,failure⟩
  intro d
  simp only [initialG]
  constructor
  · rintro ⟨_,rfl|rfl,rfl⟩ <;> simp
  · rintro (rfl|rfl)
    · exact ⟨1,Or.inl rfl,by simp⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩

theorem reduction {x y d : R} (ne : x ≠ 0 ∨ y ≠ 0) (hd : G [x,y] d) :
    d ≠ 0 ∧ (∃! a, x = d*a) ∧ (∃! b, y = d*b) ∧
    ∀ a b, x = d*a → y = d*b →
      (∀ e, CD [a,b] e ↔ IsUnit e) ∧ (∀ e, G [a,b] e ↔ IsUnit e) := by
  obtain ⟨dn,a,b,h⟩ := exactQuotients ne hd
  exact ⟨dn,a,b,fun _ _ ha hb => ⟨h _ _ ha hb,reducePair ne hd ha hb⟩⟩

theorem zeroCriterion {A : List R} (ne : A ≠ []) :
    (∀ d, (G (times 0 A) d ↔ d = 0) ∧ (L (times 0 A) d ↔ d = 0)) ∧
    ((∀ x, G (times 0 A) x ↔ ∃ d, G A d ∧ x=0*d) ↔ ∃ d, G A d) ∧
    ((∀ x, L (times 0 A) x ↔ ∃ d, L A d ∧ x=0*d) ↔ ∃ d, L A d) ∧
    (G (times 0 [α*α,α*β]) 0 ∧ (¬ ∃ d, G [α*α,α*β] d ∧ (0:Q)=0*d) ∧
    L (times 0 [α,β]) 0 ∧ (¬ ∃ d, L [α,β] d ∧ (0:Q)=0*d)) :=
  ⟨zeroScale ne,(zeroImage ne).1,(zeroImage ne).2,zeroFailure⟩
end Arche.CommonFactors
