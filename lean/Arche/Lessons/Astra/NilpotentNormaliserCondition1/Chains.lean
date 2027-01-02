import Mathlib
import Arche.Lessons.Nilpotent.DihedralLowerSeries

namespace Arche.Lessons.Astra.NilpotentNormaliserCondition1.Chains
open Subgroup Group
open scoped Pointwise
variable {G : Type*} [Group G]

def Chain (H : Subgroup G) (n : ℕ) (K : ℕ → Subgroup G) : Prop :=
  Monotone K ∧ (∀ i, ((K i).subgroupOf (K (i+1))).Normal) ∧ K 0 = H ∧ K n = ⊤

def Defect (H : Subgroup G) (n : ℕ) : Prop :=
  IsLeast {d : ℕ | ∃ K, Chain H d K} n

def tower (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | i+1 => normalizer (tower H i)

def U (H : Subgroup G) (i : ℕ) := H ⊔ upperCentralSeries G i

noncomputable def L (H : Subgroup G) (i : ℕ) :=
  H ⊔ (⊤ : Subgroup G).lowerCentralSeries (nilpotencyClass G - i)

lemma central {K N : Subgroup G} (h : ⁅K,⊤⁆ ≤ N) : K ≤ normalizer N :=
  le_normalizer_iff_commutator_le_right.mpr ((commutator_mono le_rfl le_top).trans h)

lemma climb (H : Subgroup G) (i : ℕ) : U H i ≤ tower H i := by
  induction i with
  | zero => simp [U,tower]
  | succ i ih =>
    rw [tower]
    exact sup_le ((le_sup_left.trans ih).trans le_normalizer)
      (central ((commutator_upperCentralSeries_top_le G i).trans (le_sup_right.trans ih)))

lemma up [IsNilpotent G] (H : Subgroup G) :
    Chain H (nilpotencyClass G) (U H) := by
  have mono : Monotone (U H) := fun _ _ h => sup_le_sup_left (upperCentralSeries_mono G h) _
  refine ⟨mono, fun i => ?_, by simp [U], by rw [U,upperCentralSeries_nilpotencyClass,sup_top_eq]⟩
  rw [normal_subgroupOf_iff_le_normalizer (mono i.le_succ)]
  exact sup_le (le_sup_left.trans le_normalizer)
    (central ((commutator_upperCentralSeries_top_le G i).trans le_sup_right))

theorem lower [IsNilpotent G] (H : Subgroup G) :
    Chain H (nilpotencyClass G) (L H) ∧
    (∀ i, (L H i : Set G) = H * (↑((⊤ : Subgroup G).lowerCentralSeries
      (nilpotencyClass G - i)) : Set G)) ∧ H.IsSubnormal := by
  have mono : Monotone (L H) := fun _ _ h =>
    sup_le_sup_left (lowerCentralSeries_antitone _ (Nat.sub_le_sub_left h _)) _
  have chain : Chain H (nilpotencyClass G) (L H) := by
    refine ⟨mono, fun i => ?_, by simp [L,lowerCentralSeries_nilpotencyClass], by simp [L]⟩
    rw [normal_subgroupOf_iff_le_normalizer (mono i.le_succ)]
    refine sup_le (le_sup_left.trans le_normalizer) (central ?_)
    rw [← lowerCentralSeries_succ]
    exact (lowerCentralSeries_antitone _ (by omega)).trans le_sup_right
  exact ⟨chain,fun _ => mul_normal _ _,IsSubnormal.isSubnormal_iff.mpr ⟨_,_,chain⟩⟩

def invol (x : G) (h : x * x = 1) : Subgroup G where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl|rfl) (rfl|rfl) <;> simp [h]
  inv_mem' := by rintro a (rfl|rfl) <;> simp [inv_eq_of_mul_eq_one_right h]

open DihedralGroup

-- In any chain from a reflection up to the whole dihedral group, each
-- downward step retains at least the square of each rotation above it.
theorem sharp (k : ℕ) (hk : 1 ≤ k) :
    IsNilpotent (DihedralGroup (2^k)) ∧ nilpotencyClass (DihedralGroup (2^k)) = k ∧
      ∃ H : Subgroup (DihedralGroup (2^k)), Defect H k := by
  obtain ⟨nil,cls⟩ := Arche.Lessons.Nilpotent.DihedralLowerSeries.class_dihedral hk
  let H := invol (sr (0 : ZMod (2^k))) (sr_mul_self _)
  refine ⟨nil,cls,H,⟨U H,by have h := up H; rw [cls] at h; exact h⟩,?_⟩
  rintro n ⟨K,mono,norm,start,last⟩
  have sq (j : ℕ) (i : ZMod (2^k)) (mem : r i ∈ K (j+1)) : r (i+i) ∈ K j := by
    have hs : sr 0 ∈ K j := mono (Nat.zero_le j) (by rw [start]; exact Or.inr rfl)
    have hc := (normal_subgroupOf_iff (mono j.le_succ)).mp (norm j) _ _ hs mem
    have z := (K j).mul_mem hs hc
    simpa [sub_eq_add_neg] using (K j).inv_mem z
  have desc : ∀ i ≤ n, r ((2 : ZMod (2^k))^i) ∈ K (n-i) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.sub_zero,last]; trivial
    | succ i ih =>
      intro hi
      rw [pow_succ,mul_two]
      exact sq _ _ (by rw [show n-(i+1)+1 = n-i by omega]; exact ih (by omega))
  have z := desc n le_rfl
  rw [Nat.sub_self,start] at z
  have zero : (2 : ZMod (2^k))^n = 0 := by
    rcases z with z|z
    · rw [one_def] at z
      exact r.inj z
    · contradiction
  have dvd : 2^k ∣ 2^n := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact zero)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) dvd)

lemma tower_mono (H : Subgroup G) : Monotone (tower H) :=
  monotone_nat_of_le_succ (fun _ => le_normalizer)

lemma gap_of_not_normal (H K : Subgroup G) (le : H ≤ K) (hn : (H.subgroupOf K).Normal)
    (kn : K.Normal) (bad : ¬ (normalizer (H : Set G)).Normal) :
    Defect H 2 ∧ ∀ n, tower H n = ⊤ → 2 < n := by
  have far : tower H 2 ≠ ⊤ := fun e => bad (normalizer_eq_top_iff.mp e)
  have late (n : ℕ) (e : tower H n = ⊤) : 2 < n := by
    by_contra! h
    exact far (top_le_iff.mp (e ▸ tower_mono H h))
  refine ⟨⟨?_,?_⟩,late⟩
  · let f : ℕ → Subgroup G := fun n => if n = 0 then H else if n = 1 then K else ⊤
    refine ⟨f, monotone_nat_of_le_succ ?_, ?_,rfl,rfl⟩
    · rintro (_|(_|_)) <;> simp [f,le]
    · rintro (_|(_|_)) <;> simp [f,hn] <;> first | infer_instance | exact ⟨fun _ _ _ => trivial⟩
  · rintro n ⟨J,mono,nrm,start,last⟩
    by_contra! hlt
    have top : J 1 = ⊤ := top_le_iff.mp (last ▸ mono (show n ≤ 1 by omega))
    have step := (normal_subgroupOf_iff_le_normalizer (mono (Nat.zero_le 1))).mp (nrm 0)
    rw [top,start] at step
    exact (by decide : ¬ 2 < 1) (late 1 (top_le_iff.mp step))

-- A binary function on D₄ supported on the two elements of a reflection
-- subgroup. Its stabilizer in the left regular action is not normal.
namespace Binary
open SemidirectProduct
abbrev D := DihedralGroup 4
abbrev V := D → Multiplicative (ZMod 2)
def act : D →* MulAut V where
  toFun g :=
    { toFun := fun v x => v (g⁻¹*x)
      invFun := fun v x => v (g*x)
      left_inv := by intro v; ext x; simp
      right_inv := by intro v; ext x; simp
      map_mul' := by intros; rfl }
  map_one' := by ext v x; simp
  map_mul' g h := by ext v x; simp [mul_assoc]
abbrev W := V ⋊[act] D
def v : V := fun x => if x = 1 ∨ x = sr 0 then Multiplicative.ofAdd 1 else 1
def a : W := inl v
lemma sq : a * a = 1 := by
  have e : v * v = 1 := by funext x; simp [v]; split <;> decide
  rw [a,← map_mul,e,map_one]
def H : Subgroup W := invol a sq

lemma mem (g : D) (e : act g v = v) : (inr g : W) ∈ normalizer H := by
  have fixed : (inr g : W) * a * (inr g)⁻¹ = a := by
    rw [a,← map_inv,← inl_aut,e]
  apply mem_normalizer_iff.mpr
  intro x
  change (x = 1 ∨ x = a) ↔ _ = 1 ∨ _ = a
  exact or_congr (by simp [mul_inv_eq_one]) (by
    conv_rhs => rhs; rw [← fixed]
    simp)

lemma bad : ¬ (normalizer (H : Set W)).Normal := by
  intro h
  have ok : act (sr 0) v = v := by
    funext x
    cases x with
    | r i => fin_cases i <;> decide
    | sr i => fin_cases i <;> decide
  have moved := h.conj_mem _ (mem _ ok) (inr (r 1) : W)
  have miss := (mem_normalizer_iff.mp moved a).mp (show a ∈ H from Or.inr rfl)
  rcases miss with e|e
  · have := congrArg (fun w : W => w.left (r 2)) e
    exact absurd this (by decide)
  · have := congrArg (fun w : W => w.left (r 2)) e
    exact absurd this (by decide)

theorem gap : IsNilpotent W ∧ Defect H 2 ∧ ∀ n, tower H n = ⊤ → 2 < n := by
  have c : Nat.card W = 2^11 := by
    rw [SemidirectProduct.card, Nat.card_fun, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod,DihedralGroup.nat_card]
    decide
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [c]; decide)
  refine ⟨(IsPGroup.of_card c).isNilpotent,?_⟩
  let K := (inl : V →* W).range
  have le : H ≤ K := by
    rintro x (rfl|rfl)
    · exact K.one_mem
    · exact ⟨v,rfl⟩
  apply gap_of_not_normal H K le _ _ bad
  · rw [normal_subgroupOf_iff le]
    intro x g hx hg
    obtain ⟨y,rfl⟩ := le hx
    obtain ⟨z,rfl⟩ := hg
    rw [← map_inv,← map_mul,← map_mul,mul_comm z,mul_inv_cancel_right]
    exact hx
  · unfold K
    rw [range_inl_eq_ker_rightHom]
    infer_instance
end Binary

theorem upper [IsNilpotent G] (H : Subgroup G) :
    Chain H (nilpotencyClass G) (U H) ∧
    (∀ i, (U H i : Set G) = H * (upperCentralSeries G i : Set G)) ∧ H.IsSubnormal ∧
    (∀ k, U H k ≤ tower H k) ∧ tower H (nilpotencyClass G) = ⊤ ∧
    (∀ k : ℕ, 1 ≤ k → IsNilpotent (DihedralGroup (2^k)) ∧
      nilpotencyClass (DihedralGroup (2^k)) = k ∧
      ∃ J : Subgroup (DihedralGroup (2^k)), Defect J k) ∧
    (IsNilpotent Binary.W ∧ Defect Binary.H 2 ∧ ∀ n, tower Binary.H n = ⊤ → 2 < n) := by
  have hc := up H
  refine ⟨hc,fun _ => mul_normal _ _,IsSubnormal.isSubnormal_iff.mpr ⟨_,_,hc⟩,
    climb H,?_,sharp,Binary.gap⟩
  exact top_le_iff.mp (hc.2.2.2.ge.trans (climb H _))

end Arche.Lessons.Astra.NilpotentNormaliserCondition1.Chains
