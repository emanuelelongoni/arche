import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Shared
open Finset Filter Topology
open scoped Classical

/-- The positive multiplicities record parallel streets. -/
structure Net (V : Type*) where
  nb : V → Finset V
  w : V → V → ℕ
  sym : ∀ x y, w x y = w y x
  mem : ∀ x y, y ∈ nb x ↔ 0 < w x y

variable {V : Type*} (G : Net V)
def deg (x : V) : ℝ := ∑ y ∈ G.nb x, (G.w x y : ℝ)
def mean (f : V → ℝ) (x : V) : ℝ := (∑ y ∈ G.nb x, G.w x y * f y) / deg G x
def lap (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ G.nb x, G.w x y * (f x - f y)

lemma nb_sym {x y : V} : x ∈ G.nb y ↔ y ∈ G.nb x := by rw [G.mem,G.mem,G.sym]
lemma deg_nn (x : V) : 0 ≤ deg G x := by unfold deg; positivity
lemma deg_pos {x y : V} (h : y ∈ G.nb x) : 0 < deg G x := by
  apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
  exact ⟨y,h,by exact_mod_cast (G.mem x y).mp h⟩

lemma lap_eq (f : V → ℝ) (x : V) : lap G f x = deg G x * (f x - mean G f x) := by
  by_cases h : (G.nb x).Nonempty
  · obtain ⟨y,hy⟩ := h
    have hp := deg_pos G hy
    rw [mul_sub,mean,mul_div_cancel₀ _ hp.ne']
    simp [lap,deg,sum_mul,mul_sub,sum_sub_distrib]
  · simp [lap,deg,not_nonempty_iff_eq_empty.mp h]

def energy (S : Finset V) (f : V → ℝ) :=
  (∑ x ∈ S, ∑ y ∈ S, (G.w x y : ℝ) * (f x - f y)^2) / 2

def covers (S : Finset V) (f : V → ℝ) :=
  ∀ x, f x ≠ 0 → x ∈ S ∧ G.nb x ⊆ S

def cost (f : V → ℝ) := ∑ᶠ x, f x * lap G f x

lemma cover_exists {f : V → ℝ} (h : (Function.support f).Finite) : ∃ S, covers G S f :=
  ⟨h.toFinset ∪ h.toFinset.biUnion G.nb,fun x hx =>
    have m := h.mem_toFinset.mpr (show x ∈ Function.support f from hx)
    ⟨mem_union_left _ m, fun _ e => mem_union_right _ (mem_biUnion.mpr ⟨x,m,e⟩)⟩⟩

lemma mixed (S : Finset V) (f g : V → ℝ) (h : covers G S f) :
    (∑ x ∈ S, ∑ y ∈ S, (G.w x y : ℝ) * (f x - f y) * (g x - g y)) =
    2 * ∑ x ∈ S, f x * lap G g x := by
  let t (x y : V) := f x * ((G.w x y:ℝ) * (g x - g y))
  have e : (∑ x ∈ S, ∑ y ∈ S, t x y) = ∑ x ∈ S, f x * lap G g x := by
    apply sum_congr rfl
    intro x _
    unfold t lap
    rw [← mul_sum]
    by_cases hx : f x = 0
    · simp [hx]
    congr 1
    symm
    apply sum_subset (h x hx).2
    intro y _ hy
    rw [G.mem,not_lt,Nat.le_zero] at hy
    simp [hy]
  rw [← e,two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold t
  rw [G.sym y x]
  ring

lemma energy_eq (S : Finset V) (f : V → ℝ) (h : covers G S f) :
    energy G S f = cost G f := by
  rw [cost,finsum_eq_sum_of_support_subset _ (s := S) (by
    intro x hx
    exact (h x (left_ne_zero_of_mul (Function.mem_support.mp hx))).1)]
  unfold energy
  simp_rw [sq,← mul_assoc]
  rw [mixed G S f f h,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma energy_mono {S T : Finset V} (h : S ⊆ T) (f : V → ℝ) :
    energy G S f ≤ energy G T f := by
  unfold energy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans (sum_le_sum (s := S) (fun x _ => sum_le_sum_of_subset_of_nonneg h (fun y _ _ => show 0 ≤ (G.w x y:ℝ) * (f x - f y)^2 by positivity)))
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma energy_le (S : Finset V) {f : V → ℝ} (h : (Function.support f).Finite) :
    energy G S f ≤ cost G f := by
  obtain ⟨T,ht⟩ := cover_exists G h
  exact (energy_mono G (subset_union_left (s₂ := T)) f).trans_eq
    (energy_eq G _ _ fun x hx => ⟨mem_union_right _ (ht x hx).1,
      (ht x hx).2.trans subset_union_right⟩)
end Arche.Lessons.Astra.ClaimsWalks1.Shared
