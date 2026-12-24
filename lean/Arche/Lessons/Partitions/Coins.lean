import Mathlib
import Arche.Lessons.Partitions.Basic

namespace Arche.Lessons.Partitions.Coins
noncomputable section

open Finset
variable {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (h : IsCoprime a b)
def buys (a b n : ℤ) := ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ a*x+b*y=n
open scoped Classical
def pairs (a b n : ℤ) := (Icc 0 n ×ˢ Icc 0 n).filter
  (fun p => a*p.1+b*p.2=n)

include ha hb in
lemma mem {x y n : ℤ} : (x,y) ∈ pairs a b n ↔ 0 ≤ x ∧ 0 ≤ y ∧ a*x+b*y=n := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · tauto
  · rintro ⟨hx,hy,e⟩
    have := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hx
    have := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) hy
    refine ⟨⟨⟨hx, ?_⟩,hy,?_⟩,e⟩ <;> nlinarith

include hb h in
lemma normal (n : ℤ) : ∃ x y : ℤ, 0 ≤ x ∧ x < b ∧ a*x+b*y=n := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u*n%b,v*n+a*(u*n/b),Int.emod_nonneg _ hb.ne',Int.emod_lt_of_pos _ hb,?_⟩
  linear_combination a * Int.emod_add_mul_ediv (u*n) b + n * e

include h in
lemma least {x y z w : ℤ} (hx : x < b) (hz : 0 ≤ z)
    (e : a*x+b*y=a*z+b*w) : x ≤ z := by
  have div : b ∣ a*(x-z) := ⟨w-y, by linear_combination e⟩
  by_contra! gt
  have := Int.le_of_dvd (sub_pos.mpr gt) (h.symm.dvd_of_dvd_mul_left div)
  omega

include ha hb h in
lemma criterion {x y n : ℤ} (hx : 0 ≤ x) (lt : x < b) (e : a*x+b*y=n) :
    buys a b n ↔ 0 ≤ y := by
  constructor
  · rintro ⟨z,w,hz,hw,f⟩
    have := least h lt hz (e.trans f.symm)
    by_contra! neg
    nlinarith
  · exact fun hy => ⟨x,y,hx,hy,e⟩

include ha hb h in
lemma shift {n : ℤ} (hn : 0 ≤ n) : #(pairs a b (n+a*b)) = #(pairs a b n)+1 := by
  obtain ⟨x,y,hx,lt,e⟩ := normal hb h (n+a*b)
  have hy : 0 ≤ y := by by_contra! neg; nlinarith
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1+b,p.2)
  have eq : pairs a b (n+a*b) = insert (x,y) ((pairs a b n).image f) := by
    ext ⟨z,w⟩
    rw [mem ha hb, mem_insert, mem_image]
    constructor
    · rintro ⟨hz,hw,g⟩
      by_cases l : z < b
      · have := least h lt hz (e.trans g.symm)
        have := least h l hx (g.trans e.symm)
        have r : x=z := by omega
        subst z
        left
        congr 1
        exact mul_left_cancel₀ hb.ne' (by linarith : b*w=b*y)
      · exact Or.inr ⟨(z-b,w),(mem ha hb).mpr ⟨by omega,hw,by nlinarith⟩,
          by simp [f]⟩
    · rintro (eq | ⟨⟨u,v⟩,hu,eq⟩)
      · cases eq; exact ⟨hx,hy,e⟩
      · obtain ⟨u0,v0,g⟩ := (mem ha hb).mp hu
        simp [f] at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨by omega,v0,by nlinarith⟩
  have out : (x,y) ∉ (pairs a b n).image f := by
    intro g
    obtain ⟨⟨u,v⟩,hu,eq⟩ := mem_image.mp g
    have := (mem ha hb).mp hu
    simp [f] at eq
    omega
  rw [eq,card_insert_of_notMem out,card_image_of_injective]
  rintro ⟨u,v⟩ ⟨z,w⟩
  simp [f]

include ha hb h in
lemma mirror (n : ℤ) : buys a b (a*b-a-b-n) ↔ ¬ buys a b n := by
  obtain ⟨x,y,hx,lt,e⟩ := normal hb h n
  have f : a*(b-1-x)+b*(-1-y)=a*b-a-b-n := by nlinarith
  rw [criterion ha hb h (by omega) (by omega) f,criterion ha hb h hx lt e]
  omega

include ha hb h in
lemma above {n : ℤ} (hn : a*b-a-b < n) : buys a b n := by
  by_contra g
  obtain ⟨x,y,hx,hy,e⟩ := (mirror ha hb h n).mpr g
  nlinarith

include ha hb h in
lemma small {n : ℤ} (hn : n < a*b) : #(pairs a b n) ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hz
  obtain ⟨x0,y0,e⟩ := (mem ha hb).mp hx
  obtain ⟨z0,w0,f⟩ := (mem ha hb).mp hz
  have xl : x < b := by by_contra! g; nlinarith
  have zl : z < b := by by_contra! g; nlinarith
  have r := le_antisymm (least h xl z0 (e.trans f.symm)) (least h zl x0 (f.trans e.symm))
  subst z
  exact Prod.ext rfl (mul_left_cancel₀ hb.ne' (by linarith : b*y=b*w))

def gaps (a b : ℤ) := (Icc 0 (a*b-a-b)).filter (fun n => ¬ buys a b n)

include ha hb h in
/-- comb.partitions.coins.proof -/
theorem coins :
    (∀ n : ℤ, 0 ≤ n → #(pairs a b (n+a*b)) = #(pairs a b n)+1) ∧
    (∀ n : ℤ, 0 ≤ n → n < a*b → #(pairs a b n) ≤ 1) ∧
    (∀ n, buys a b (a*b-a-b-n) ↔ ¬ buys a b n) ∧
    IsGreatest {n | ¬ buys a b n} (a*b-a-b) ∧
    (∀ n, n ∈ gaps a b ↔ 0 ≤ n ∧ ¬ buys a b n) ∧
    2*(#(gaps a b) : ℤ) = (a-1)*(b-1) := by
  refine ⟨fun _ => shift ha hb h,fun _ _ => small ha hb h,mirror ha hb h,?_,?_,?_⟩
  · have zero : buys a b 0 := ⟨0,0,by decide,by decide,by ring⟩
    refine ⟨?_,fun n hn => le_of_not_gt fun gt => hn (above ha hb h gt)⟩
    change ¬ buys a b _
    simpa [zero] using (mirror ha hb h 0)
  · intro n
    simp only [gaps,mem_filter,mem_Icc]
    exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g =>
      ⟨⟨g.1,le_of_not_gt fun gt => g.2 (above ha hb h gt)⟩,g.2⟩⟩
  · let F := a*b-a-b
    have eq : #(gaps a b) = #((Icc 0 F).filter (buys a b)) := by
      apply card_bij' (fun n _ => F-n) (fun n _ => F-n)
      · intro n hn
        simp only [gaps,mem_filter,mem_Icc] at hn
        exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold F; omega),(mirror ha hb h n).mpr hn.2⟩
      · intro n hn
        simp only [mem_filter,mem_Icc] at hn
        exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold F at *; omega),
          fun g => (mirror ha hb h n).mp g hn.2⟩
      · intros; ring
      · intros; ring
    have total : #((Icc 0 F).filter (buys a b)) + #(gaps a b) = #(Icc 0 F) :=
      card_filter_add_card_filter_not _
    rw [← eq, Int.card_Icc] at total
    have pos : 0 ≤ (a-1)*(b-1) := mul_nonneg (by omega) (by omega)
    have val : F+1-0=(a-1)*(b-1) := by unfold F; ring
    omega
