import Mathlib

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsHelly1.Line
set_option autoImplicit false

variable {n : ℕ} (x y : Fin n → ℝ)

def fits (S : Finset (Fin n)) (e : ℝ) :=
  ∃ a b : ℝ, ∀ i ∈ S, |y i - (a*x i+b)| ≤ e

/-- Vertical gap to the chord joining i and k, measured at j. -/
def gap (i j k : Fin n) :=
  let t := (x k - x j) / (x k - x i)
  y j - (t*y i + (1-t)*y k)

theorem alternate (i j k : Fin n) (hij : x i < x j) (hjk : x j < x k) :
    IsLeast {e | fits x y {i,j,k} e} (|gap x y i j k| / 2) ∧
    ∃ a b : ℝ, y i - (a*x i+b) = -gap x y i j k/2 ∧
      y j - (a*x j+b) = gap x y i j k/2 ∧ y k - (a*x k+b) = -gap x y i j k/2 := by
  let t := (x k - x j) / (x k - x i)
  have den : 0 < x k - x i := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) den.le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_iff₀ den).mpr (by linarith))
  let D := gap x y i j k
  have eq (a b : ℝ) : y j - (a*x j+b) - t*(y i-(a*x i+b)) -
      (1-t)*(y k-(a*x k+b)) = D := by
    have mix : t*(x k-x i) = x k-x j := div_mul_cancel₀ _ den.ne'
    change _ = y j - (t*y i + (1-t)*y k)
    linear_combination -a * mix
  let a := (y k - y i) / (x k - x i)
  let b := y i - a*x i + D/2
  have ri : y i - (a*x i+b) = -D/2 := by unfold b; ring
  have rk : y k - (a*x k+b) = -D/2 := by
    have h : a*(x k-x i) = y k-y i := div_mul_cancel₀ _ den.ne'
    unfold b
    linarith
  have rj : y j - (a*x j+b) = D/2 := by
    have h := eq a b
    rw [ri,rk] at h
    linarith
  refine ⟨⟨?_,?_⟩,a,b,ri,rj,rk⟩
  · refine ⟨a,b,?_⟩
    intro m hm
    change |y m - (a*x m+b)| ≤ |D|/2
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl|rfl <;> simp [ri,rj,rk,abs_div]
  · rintro e ⟨c,d,h⟩
    have hi := abs_le.mp (h i (by simp))
    have hj := abs_le.mp (h j (by simp))
    have hk := abs_le.mp (h k (by simp))
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    change |D| ≤ _
    rw [← eq c d]
    exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hi.2 ht, mul_le_mul_of_nonneg_left hk.2 ht'],
      by linarith [mul_le_mul_of_nonneg_left hi.1 ht, mul_le_mul_of_nonneg_left hk.1 ht']⟩

private theorem triple (hx : Function.Injective x) (S : Finset (Fin n)) (h : S.card = 3) :
    ∃ e, IsLeast {r | fits x y S r} e := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp h
  have pick (a b c : Fin n) (ab : x a < x b) (bc : x b < x c)
      (e : ({i,j,k} : Finset _) = {a,b,c}) : ∃ t, IsLeast {r | fits x y {i,j,k} r} t := by
    rw [e]
    exact ⟨_,(alternate x y a b c ab bc).1⟩
  rcases lt_or_gt_of_ne (hx.ne ij) with a|a
  · rcases lt_or_gt_of_ne (hx.ne jk) with b|b
    · exact pick i j k a b rfl
    rcases lt_or_gt_of_ne (hx.ne ik) with c|c
    · exact pick i k j c b (by ext; simp; tauto)
    exact pick k i j c a (by ext; simp; tauto)
  rcases lt_or_gt_of_ne (hx.ne ik) with c|c
  · exact pick j i k a c (by ext; simp; tauto)
  rcases lt_or_gt_of_ne (hx.ne jk) with b|b
  · exact pick j k i b c (by ext; simp; tauto)
  exact pick k j i b a (by ext; simp; tauto)

private theorem strip (u v e : ℝ) :
    Convex ℝ {l : ℝ × ℝ | |v - (l.1*u + l.2)| ≤ e} := by
  intro l hl m hm a b ha hb hab
  change |v - (l.1*u + l.2)| ≤ e at hl
  change |v - (m.1*u + m.2)| ≤ e at hm
  obtain ⟨hl1,hl2⟩ := abs_le.mp hl
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  simp only [Set.mem_ofPred_eq,Prod.fst_add, Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [abs_le]
  constructor
  · linear_combination a * hl1 + b * hm1 + (v+e) * hab
  · linear_combination a * hl2 + b * hm2 + (e-v) * hab

theorem best_line (h : 3 ≤ n) (hx : Function.Injective x) :
    ∃ S : Finset (Fin n), S.card = 3 ∧ ∃ e : ℝ,
      IsLeast {r | fits x y S r} e ∧ IsLeast {r | fits x y univ r} e := by
  classical
  let J := {S : Finset (Fin n) // S.card = 3}
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show 3 ≤ (univ : Finset (Fin n)).card by simpa)
  have : Nonempty J := ⟨⟨A,ha⟩⟩
  choose err opt using fun S : J => triple x y hx S.val S.property
  obtain ⟨S,_,maxi⟩ := exists_max_image univ err univ_nonempty
  refine ⟨S.val,S.property,err S,opt S,?_,?_⟩
  · let F := fun i => {l : ℝ × ℝ | |y i - (l.1*x i+l.2)| ≤ err S}
    have meet : (⋂ i ∈ (univ : Finset (Fin n)), F i).Nonempty := by
      apply Convex.helly_theorem (𝕜 := ℝ) (by simpa using h)
        (fun i _ => strip (x i) (y i) (err S))
      intro I _ hI
      let U : J := ⟨I, by simpa using hI⟩
      obtain ⟨a,b,fit⟩ := (opt U).1
      exact ⟨(a,b),Set.mem_iInter₂.mpr fun i hi => (fit i hi).trans (maxi U (mem_univ _))⟩
    obtain ⟨l,hl⟩ := meet
    exact ⟨l.1,l.2,Set.mem_iInter₂.mp hl⟩
  · rintro e ⟨a,b,fit⟩
    exact (opt S).2 ⟨a,b,fun i _ => fit i (mem_univ _)⟩

theorem certificate (h : 3 ≤ n) (hx : Function.Injective x) :
    (∃ S : Finset (Fin n), S.card = 3 ∧ ∃ e : ℝ,
      IsLeast {r | fits x y S r} e ∧ IsLeast {r | fits x y univ r} e) ∧
    ∀ i j k, x i < x j → x j < x k →
      IsLeast {e | fits x y {i,j,k} e} (|gap x y i j k| / 2) ∧
      ∃ a b : ℝ, y i - (a*x i+b) = -gap x y i j k/2 ∧
        y j - (a*x j+b) = gap x y i j k/2 ∧ y k - (a*x k+b) = -gap x y i j k/2 :=
  ⟨best_line x y h hx, alternate x y⟩

end Arche.Lessons.Astra.ClaimsHelly1.Line
