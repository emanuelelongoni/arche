import Arche.Lessons.Astra.ProbSharingHardQuestions1.Gain

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Digits

open Arche.Lessons.FiniteChance Space Entropy Finset Gain

noncomputable section

/-- Only both people together form an allowed group. -/
def both : Rule Bool where
  allowed A := false ∈ A ∧ true ∈ A
  empty := by simp
  full := by simp
  upward h ha := ⟨h ha.1, h ha.2⟩

/-- The first coordinate is the secret and the second an independent fair bit. -/
def experiment : Law (Bool × Bool) where
  w ω := if ω.1 then 1 / 8 else 3 / 8
  pos _ := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def bit (i : Bool) (ω : Bool × Bool) : Bool :=
  if i then ω.2 ^^ ω.1 else ω.2

/-- For a disallowed group, changing the secret preserves the two views,
possibly interchanging them. This includes the empty group. -/
private theorem views (A : Finset Bool) (ha : ¬ both.allowed A) :
    (view bit A (true, false) = view bit A (false, false) ∧
     view bit A (true, true) = view bit A (false, true)) ∨
    (view bit A (true, false) = view bit A (false, true) ∧
     view bit A (true, true) = view bit A (false, false)) := by
  by_cases ht : true ∈ A
  · have hf : false ∉ A := fun h => ha ⟨h, ht⟩
    right
    simp [view_eq, Bool.forall_bool, hf, bit]
  · left
    simp [view_eq, Bool.forall_bool, ht, bit]

/-- A method with two single-bit shares for a biased binary secret. -/
def binary : Method both (fun _ => Bool) (Bool × Bool) Bool where
  law := experiment
  secret := Prod.fst
  share := bit
  nontrivial := by
    refine ⟨(false, false), (true, false), ?_⟩
    norm_num [experiment]
  recovery A ha := by
    apply sub_eq_zero.mpr
    apply Entropy.same
    intro u v
    rw [pair, pair, Prod.mk.injEq, view_eq]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have h₀ : u.2 = v.2 := h false ha.1
    have h₁ : (u.2 ^^ u.1) = (v.2 ^^ v.1) := h true ha.2
    exact Bool.xor_right_inj.mp (h₀ ▸ h₁)
  privacy A ha s x := by
    rcases views A ha with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> cases s <;>
      simp [mass, pair, Fintype.sum_prod_type, experiment, h₀, h₁] <;>
      split_ifs <;> norm_num

private theorem binary_bound (X : (Bool × Bool) → Bool) :
    H binary.law X ≤ 1 ∧ (H binary.law X = 1 ↔ mass binary.law X = (uniform Bool).w) := by
  simpa [div_self Entropy.two.ne'] using (Entropy.bounds binary.law X).2

/-- The ratio in `prob.sharing.scheme` can exceed the number of binary digits
in the share. Here both shares have a two-letter alphabet and entropy one. -/
theorem digit_bound_fails :
    (∀ A : Finset Bool, both.allowed A ↔ false ∈ A ∧ true ∈ A) ∧
    mass binary.law binary.secret true = 1 / 4 ∧
    0 < H binary.law binary.secret ∧ H binary.law binary.secret < 1 ∧
    ∀ i : Bool, (univ.image (binary.share i)).card = 2 ^ 1 ∧
      H binary.law (binary.share i) = 1 ∧ 1 < Gain.f binary {i} := by
  have hs : mass binary.law binary.secret true = 1 / 4 := by
    norm_num [mass, binary, experiment, Fintype.sum_prod_type]
  have lt : H binary.law binary.secret < 1 := by
    obtain ⟨le, eq⟩ := binary_bound binary.secret
    refine le.lt_of_ne fun h => ?_
    have he := congrFun (eq.mp h) true
    norm_num [hs, uniform] at he
  refine ⟨fun _ => Iff.rfl, hs, Gain.secret_pos binary, lt, fun i => ?_⟩
  have image : univ.image (binary.share i) = univ := by
    ext b
    exact ⟨fun _ => mem_univ _, fun _ =>
      mem_image.mpr ⟨(false, b), mem_univ _, by cases i <;> simp [binary, bit]⟩⟩
  have fair : H binary.law (binary.share i) = 1 := by
    apply (binary_bound _).2.mpr
    funext b
    cases i <;> cases b <;>
      norm_num [mass, binary, experiment, bit, uniform, Fintype.sum_prod_type]
  have same_share : H binary.law (view binary.share {i}) = H binary.law (binary.share i) := by
    apply Entropy.same
    simp [view_eq]
  refine ⟨by simp [image], fair, (one_lt_div (Gain.secret_pos binary)).mpr ?_⟩
  rwa [same_share, fair]

end

end Arche.Lessons.Astra.ProbSharingHardQuestions1.Digits
