import Arche.Lessons.Astra.ClaimsWalks1.Drops
import Arche.Lessons.Astra.ClaimsWalks1.Capacity
noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Grid
open Shared Hitting Capacity Finset Filter Topology
open scoped Classical

abbrev V (m : ℕ) := ℤ × ℤ × Fin m
variable {m : ℕ}
def level (p : V m) := p.1.natAbs + p.2.1.natAbs
def adj (p q : V m) : Prop :=
  (p.1-q.1).natAbs + (p.2.1-q.2.1).natAbs + ((p.2.2.val:ℤ)-q.2.2.val).natAbs = 1
def box (m n : ℕ) : Finset (V m) :=
  Icc (-(n:ℤ)) (n:ℤ) ×ˢ (Icc (-(n:ℤ)) (n:ℤ) ×ˢ univ)
lemma mem_box {p : V m} {n : ℕ} (h : level p ≤ n) : p ∈ box m n := by
  simp [box]
  unfold level at h
  omega
lemma close {p q : V m} (h : adj p q) : level q ≤ level p + 1 := by
  unfold adj at h; unfold level; omega

def town (m : ℕ) : Net (V m) where
  nb p := (box m (level p + 1)).filter (adj p)
  w p q := if adj p q then 1 else 0
  sym p q := by
    have : adj p q ↔ adj q p := by unfold adj; omega
    simp [this]
  mem p q := by
    simp only [mem_filter]
    split
    · rename_i h; exact iff_of_true ⟨mem_box (close h),h⟩ (by decide)
    · simp_all

abbrev Code (m n : ℕ) := Bool × Bool × Fin (2*n+1) × Fin m

/-- Axis, sign, transverse coordinate and floor determine an outward edge. -/
def edge {n : ℕ} (c : Code m n) : V m × V m :=
  let y := (c.2.2.1.val:ℤ)-n
  let x := (n:ℤ)-y.natAbs
  let u := if c.2.1 then x else -x
  let v := if c.2.1 then x+1 else -x-1
  let z := c.2.2.2
  if c.1 then ((u,y,z),(v,y,z)) else ((y,u,z),(y,v,z))

lemma coded {n : ℕ} (c : Code m n) :
    adj (edge c).1 (edge c).2 ∧ level (edge c).1 = n ∧ level (edge c).2 = n+1 := by
  obtain ⟨a,b,i,j⟩ := c
  cases a <;> cases b <;> simp only [edge,adj,level,Bool.false_eq_true,↓reduceIte] <;> omega

lemma inj (m n : ℕ) : Function.Injective (@edge m n) := by
  rintro ⟨a,b,i,j⟩ ⟨d,e,k,l⟩ h
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [edge] at h ⊢ <;> grind

lemma onto {p q : V m} {n : ℕ} (h : adj p q) (hp : level p = n)
    (hq : level q = n+1) : ∃ c : Code m n, edge c = (p,q) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  simp only [adj,level] at h hp hq
  have zw : z = w := by omega
  subst w
  by_cases hx : x = u
  · subst u
    refine ⟨(false,decide (y < v),⟨(x+n).toNat,by omega⟩,z),?_⟩
    by_cases hv : y < v <;> simp only [edge,hv,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq, and_true] <;> repeat' first | constructor | omega
  · refine ⟨(true,decide (x < u),⟨(y+n).toNat,by omega⟩,z),?_⟩
    by_cases hu : x < u <;> simp only [edge,hu,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq, and_true] <;> repeat' first | constructor | omega

def outward (m N : ℕ) := (box m N ×ˢ box m N).filter fun e =>
  adj e.1 e.2 ∧ level e.1 < level e.2

lemma layer {N n : ℕ} (l : n < N) :
    ((outward m N).filter fun e => level e.1 = n) = univ.image (@edge m n) := by
  ext ⟨p,q⟩
  simp only [outward,mem_filter,mem_product,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨_,h,t⟩,e⟩
    exact onto h e (by have := close h; omega)
  · rintro ⟨c,hc⟩
    obtain ⟨h,u,v⟩ := coded c
    rw [hc] at h u v
    change level p = n at u
    change level q = n+1 at v
    exact ⟨⟨⟨mem_box (by omega),mem_box (by omega)⟩,h,by omega⟩,u⟩

open Drops
def hill (m N : ℕ) (p : V m) := height N (level p)

lemma cover {N : ℕ} (h : 0 < N) : covers (town m) (box m N) (hill m N) := by
  intro p hp
  have l : level p < N := lt_of_not_ge fun e => hp (outside h e)
  refine ⟨mem_box l.le, ?_⟩
  intro q hq
  exact mem_box ((close (mem_filter.mp hq).2).trans l)

lemma orient {N : ℕ} (h : 0 < N) :
    cost (town m) (hill m N) =
      ∑ e ∈ outward m N, (hill m N e.1 - hill m N e.2)^2 := by
  let f := hill m N
  let t (x y : V m) := if adj x y ∧ level x < level y then (f x-f y)^2 else 0
  have E (x y : V m) : ((town m).w x y:ℝ) * (hill m N x-hill m N y)^2 =
      t x y + t y x := by
    have a : adj y x ↔ adj x y := by unfold adj; omega
    by_cases b : adj x y
    · rcases lt_trichotomy (level x) (level y) with c|c|c
      · simp [town,t,a,b,c,not_lt.mpr c.le,f]
      · simp [town,t,a,b,f,hill,c]
      · simp [town,t,a,b,c,not_lt.mpr c.le,f]; ring
    · simp [town,t,a,b]
  rw [← energy_eq _ _ _ (cover h), energy, outward, sum_filter, sum_product]
  simp only [E,sum_add_distrib]
  rw [sum_comm (f := fun x y => t y x),add_self_div_two]

lemma total {N : ℕ} (h : 0 < N) :
    cost (town m) (hill m N) = (m:ℝ) * (1/S N) := by
  let g (e : V m × V m) := (hill m N e.1 - hill m N e.2)^2
  have t := sum_fiberwise_eq_sum_filter (outward m N) (range N) (fun e => level e.1) g
  rw [sum_filter_of_ne (by
    intro e he hg
    apply mem_range.mpr
    by_contra! l
    have u := (mem_filter.mp he).2.2
    apply hg
    simp [g,hill,outside h l,outside h (l.trans u.le)])] at t
  rw [orient h,← t,← area h,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [layer (mem_range.mp hn),sum_image (inj m n).injOn]
  have e (c : Code m n) : g (edge c) = (height N n-height N (n+1))^2 := by
    obtain ⟨_,a,b⟩ := coded c
    simp only [g,hill,a,b]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,Code,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  push_cast
  ring

theorem floors (z : Fin m) : escape (town m) (0,0,z) = 0 := by
  let G := town m
  let o : V m := (0,0,z)
  have d : 0 < deg G o := deg_pos G (y := (1,0,z)) ((G.mem _ _).mpr (by
    simp [G,town,o,adj]))
  have r : mean G (hit G {o} ∅) o ≤ 1 :=
    (mean_le G (g := fun _ => 1) (fun x => (bound_hit G {o} ∅ x).2) o).trans_eq
      (mean_one G o d)
  have l : deg G o * escape G o ≤ (m:ℝ)*0 := by
    apply ge_of_tendsto (small.const_mul (m:ℝ))
    apply eventually_atTop.mpr
    refine ⟨1, fun N h => ?_⟩
    refine le_trans ?_ (total (m := m) h).le
    apply upper G o
    · exact (box m N).finite_toSet.subset fun x hx => (cover h x hx).1
    · exact base N
  rw [mul_zero] at l
  exact le_antisymm (nonpos_of_mul_nonpos_right l d) (sub_nonneg.mpr r)

theorem slow :
    (∀ N n : ℕ, n < N → height N n - height N (n+1) = 1 / ((8*(n:ℝ)+4)*S N)) ∧
    (∀ N : ℕ, 0 < N → cost (town 1) (hill 1 N) = 1/S N) ∧
    Tendsto (fun N => 1 / S N) atTop (𝓝 0) ∧ escape (town 1) (0,0,0) = 0 :=
  ⟨fun _ _ l => fall l,fun _ l => by simpa using total (m := 1) l,small,floors 0⟩
end Arche.Lessons.Astra.ClaimsWalks1.Grid
