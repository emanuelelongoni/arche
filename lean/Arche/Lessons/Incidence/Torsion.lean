import Mathlib
import Arche.Lessons.Incidence.Plunnecke
open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.Torsion
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

open AddSubgroup
variable {r : ℕ}

lemma words (hr : 1 ≤ r) (exp : ∀ x : G, r • x = 0) (A : Finset G)
    {g : G} (hg : g ∈ closure (↑A : Set G)) : ∃ m : ℕ, g ∈ m • A := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨1,by rw [one_smul]; exact hx⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨i,u⟩ := ih
    obtain ⟨j,v⟩ := jh
    exact ⟨i+j,by rw [add_smul]; exact add_mem_add u v⟩
  | neg x _ ih =>
    obtain ⟨i,u⟩ := ih
    have e : (r-1) • x = -x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul,Nat.sub_add_cancel hr,exp]
    have rep (n : ℕ) : n • x ∈ (n*i) • A := by
      induction n with
      | zero => simp
      | succ n h => rw [succ_nsmul,Nat.succ_mul,add_smul]; exact add_mem_add h u
    exact ⟨_,e ▸ rep (r-1)⟩

lemma smallGroup (hr : 1 ≤ r) (exp : ∀ x : G, r • x = 0) (X : Finset G) :
    ∃ T : Finset G, (closure (↑X : Set G) : Set G) ⊆ ↑T ∧ T.card ≤ r^X.card := by
  let val (f : X → Fin r) := ∑ x : X, (f x).val • x.val
  refine ⟨univ.image val,?_,card_image_le.trans (by simp)⟩
  intro g hg
  obtain ⟨m,hm⟩ := words hr exp X hg
  have coeff : ∃ f : X → ℕ, (∑ x : X, f x • x.val) = g := by
    clear hg
    induction m generalizing g with
    | zero =>
      have : g = 0 := by simpa using hm
      exact ⟨fun _ => 0,by simp [this]⟩
    | succ m ih =>
      rw [succ_nsmul] at hm
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hm
      obtain ⟨f,eq⟩ := ih ha
      let y : X := ⟨b,hb⟩
      refine ⟨fun x => f x + if x = y then 1 else 0,?_⟩
      simp only [add_smul,sum_add_distrib,eq]
      simp [ite_smul,y]
  obtain ⟨f,rfl⟩ := coeff
  refine mem_image.mpr ⟨fun x => ⟨f x % r,Nat.mod_lt _ hr⟩,mem_univ _,?_⟩
  apply sum_congr rfl
  intro x _
  change (f x % r) • x.val = f x • x.val
  calc
    _ = (f x % r + r * (f x / r)) • x.val := by
      rw [add_smul,mul_comm r,mul_smul,exp,smul_zero,add_zero]
    _ = _ := by rw [Nat.mod_add_div]

lemma absorb (A X : Finset G) (cov : 2 • A-A ⊆ X+A-A)
    (m : ℕ) (hm : 1 ≤ m) {g : G} (hg : g ∈ m • A-A) :
    ∃ h ∈ closure (↑X : Set G), ∃ d ∈ A-A, h+d = g := by
  induction m, hm using Nat.le_induction generalizing g with
  | base => rw [one_smul] at hg; exact ⟨0,zero_mem _,g,hg,zero_add _⟩
  | succ m _ ih =>
    rw [succ_nsmul,add_comm (m • A),sub_eq_add_neg,add_assoc,← sub_eq_add_neg] at hg
    obtain ⟨a,ha,t,ht,rfl⟩ := mem_add.mp hg
    obtain ⟨h,hh,d,hd,rfl⟩ := ih ht
    have l : a+d ∈ 2 • A-A := by
      rw [two_nsmul,sub_eq_add_neg,add_assoc,← sub_eq_add_neg]
      exact add_mem_add ha hd
    have u := cov l
    rw [sub_eq_add_neg,add_assoc,← sub_eq_add_neg] at u
    obtain ⟨x,hx,b,hb,e⟩ := mem_add.mp u
    exact ⟨h+x,add_mem hh (subset_closure hx),b,hb,by rw [add_assoc,e]; abel⟩

/-- comb.incidence.torsion.proof. -/
theorem torsion (hr : 1 ≤ r) (exp : ∀ x : G, r • x = 0) (A : Finset G)
    (ha : A.Nonempty) {K : ℝ} (h : ((A+A).card : ℝ) ≤ K*A.card) :
    (closure (↑A : Set G) : Set G).Finite ∧
    ((closure (↑A : Set G) : Set G).ncard : ℝ) ≤ K^2*(r : ℝ)^(K^4)*A.card := by
  have triple := Plunnecke.bound A A ha ha h 3 1
  have size : ((A+(2 • A-A)).card : ℝ) ≤ K^4*A.card := by
    rw [sub_eq_add_neg,← add_assoc,add_comm A,← succ_nsmul,← sub_eq_add_neg]
    simpa using triple
  obtain ⟨X,_,small,cov⟩ := Ruzsa.cover A (2 • A-A) ha size
  have many := absorb A X cov
  obtain ⟨a,ha'⟩ := ha
  obtain ⟨T,sub,ct⟩ := smallGroup hr exp X
  have inc : (closure (↑A : Set G) : Set G) ⊆ ↑(T+(A-A)) := by
    intro g hg
    obtain ⟨m,hm⟩ := words hr exp A hg
    have w : g ∈ (m+1) • A-A := by
      rw [succ_nsmul]
      exact mem_sub.mpr ⟨g+a,add_mem_add hm ha',a,ha',add_sub_cancel_right _ _⟩
    obtain ⟨x,hx,d,hd,e⟩ := many _ (by omega) w
    exact mem_add.mpr ⟨x,sub hx,d,hd,e⟩
  have diff : ((A-A).card : ℝ) ≤ K^2*A.card := by
    simpa using Plunnecke.bound A A ⟨a,ha'⟩ ⟨a,ha'⟩ h 1 1
  have rt : (T.card : ℝ) ≤ (r : ℝ)^(K^4) := calc
    _ ≤ (r : ℝ)^X.card := by exact_mod_cast ct
    _ = (r : ℝ)^(X.card : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) small
  refine ⟨(finite_toSet _).subset inc,?_⟩
  have cnt := Set.ncard_le_ncard inc (finite_toSet _)
  rw [Set.ncard_coe_finset] at cnt
  calc
    _ ≤ (T.card : ℝ)*(A-A).card := by exact_mod_cast cnt.trans card_add_le
    _ ≤ (r : ℝ)^(K^4)*(K^2*A.card) := mul_le_mul rt diff (by positivity) (by positivity)
    _ = _ := by ring
end Arche.Lessons.Incidence.Torsion
