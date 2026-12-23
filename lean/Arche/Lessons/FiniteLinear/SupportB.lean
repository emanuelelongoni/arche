import Arche.Lessons.Induction.Recognise

/-!
# Occurrence of irreducible characters and inner products

Common tools for `IndexTwo.lean`, `Cuspidal.lean`, `FalseOneDimensional.lean` and `Psl.lean`.
The sets `Irr`, `Chars`, `Virt` and the pairing `pr` are those of `Arche.Lessons.Induction.Support`.
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.SupportB
open Representation Module _root_.Arche.Lessons.Induction.Support
open scoped Classical ComplexConjugate
attribute [local instance 2000] Fintype.ofFinite

section
variable {G : Type*} [Group G]

/-- The inner product `⟨a, b⟩ = |G|⁻¹ ∑ a(g) conj b(g)` of `grp.finite-linear.setting`. -/
def ip [Finite G] (a b : G → ℂ) : ℂ := (Nat.card G : ℂ)⁻¹ * ∑ g : G, a g * conj (b g)

/-- `ψ` occurs in `f`: the character `f` is the sum of `ψ` and a character (or `0`). -/
def Occurs (ψ f : G → ℂ) : Prop := ∃ c ∈ Chars ℂ G, f = ψ + c

lemma chars_zero : (0 : G → ℂ) ∈ Chars ℂ G :=
  ⟨0, 1, by ext g; simp [character, Subsingleton.elim ((1 : Representation ℂ G (Fin 0 → ℂ)) g) 0]⟩

lemma chars_add {a b : G → ℂ} (ha : a ∈ Chars ℂ G) (hb : b ∈ Chars ℂ G) : a + b ∈ Chars ℂ G := by
  obtain ⟨n, ρ, rfl⟩ := ha
  obtain ⟨m, σ, rfl⟩ := hb
  have : (ρ.prod σ).character = ρ.character + σ.character := by
    ext g; exact LinearMap.trace_prodMap' _ _
  rw [← this]
  exact char_mem _

lemma chars_sum {n : ℕ} (s : Fin n → G → ℂ) (F : Finset (Fin n)) (h : ∀ i, s i ∈ Chars ℂ G) :
    ∑ i ∈ F, s i ∈ Chars ℂ G := by
  induction F using Finset.induction_on with
  | empty => exact chars_zero
  | insert a F ha ih => rw [Finset.sum_insert ha]; exact chars_add (h a) ih

end

variable {G : Type*} [Group G] [Finite G]

lemma ip_eq_pr (a : G → ℂ) {b : G → ℂ} (hb : b ∈ Virt ℂ G) : ip a b = pr a b := by
  unfold ip pr
  simp_rw [Induction.Recognise.virt_inv hb]

omit [Finite G] in
lemma chars_virt {a : G → ℂ} (h : a ∈ Chars ℂ G) : a ∈ Virt ℂ G := AddSubgroup.subset_closure h

omit [Finite G] in
lemma irr_virt {a : G → ℂ} (h : a ∈ Irr ℂ G) : a ∈ Virt ℂ G := chars_virt (irr_sub h)

/-- The inner product of irreducible characters is `1` or `0`. -/
lemma pr_irr_irr {a b : G → ℂ} (ha : a ∈ Irr ℂ G) (hb : b ∈ Irr ℂ G) :
    pr a b = if a = b then 1 else 0 := by
  split_ifs with h
  · rw [h, pr_self hb]
  · obtain ⟨n, ρ, _, rfl⟩ := ha
    obtain ⟨m, σ, _, rfl⟩ := hb
    exact pr_ne σ ρ h

lemma pr_add_right (a b c : G → ℂ) : pr a (b + c) = pr a b + pr a c := by
  rw [pr_symm, pr_add, pr_symm b, pr_symm c]

lemma pr_sum {ι : Type*} (F : Finset ι) (s : ι → G → ℂ) (b : G → ℂ) :
    pr (∑ i ∈ F, s i) b = ∑ i ∈ F, pr (s i) b := by
  induction F using Finset.induction_on with
  | empty => simp [pr]
  | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pr_add, ih]

/-- A character is a sum of irreducible ones. -/
lemma decompose {f : G → ℂ} (hf : f ∈ Chars ℂ G) :
    ∃ (n : ℕ) (s : Fin n → G → ℂ), (∀ i, s i ∈ Irr ℂ G) ∧ f = ∑ i, s i := by
  obtain ⟨m, ρ, rfl⟩ := hf
  obtain ⟨n, S, hS, h⟩ := splitChars ρ
  exact ⟨n, _, fun i => (have := hS i; irr_mem _), h⟩

/-- The pairing of a sum with an irreducible character counts the equal terms. -/
lemma pr_mult {n : ℕ} {s : Fin n → G → ℂ} (hs : ∀ i, s i ∈ Irr ℂ G) {ψ : G → ℂ}
    (hψ : ψ ∈ Irr ℂ G) : pr (∑ i, s i) ψ = ((Finset.univ.filter fun i => s i = ψ).card : ℂ) := by
  rw [pr_sum, Finset.sum_congr rfl fun i _ => pr_irr_irr (hs i) hψ]
  simp

lemma pr_chars_nat {f ψ : G → ℂ} (hf : f ∈ Chars ℂ G) (hψ : ψ ∈ Irr ℂ G) :
    ∃ n : ℕ, pr f ψ = n := by
  obtain ⟨n, s, hs, rfl⟩ := decompose hf
  exact ⟨_, pr_mult hs hψ⟩

lemma occurs_iff {f ψ : G → ℂ} (hf : f ∈ Chars ℂ G) (hψ : ψ ∈ Irr ℂ G) :
    Occurs ψ f ↔ pr f ψ ≠ 0 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨n, hn⟩ := pr_chars_nat hc hψ
    rw [pr_add, pr_self hψ, hn]
    exact_mod_cast (by omega : 1 + n ≠ 0)
  · intro h
    obtain ⟨n, s, hs, rfl⟩ := decompose hf
    rw [pr_mult hs hψ, Nat.cast_ne_zero, Finset.card_ne_zero] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨∑ j ∈ Finset.univ.erase i, s j, chars_sum _ _ fun j => irr_sub (hs j), ?_⟩
    rw [← (Finset.mem_filter.mp hi).2, Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- In a character of positive degree an irreducible character occurs. -/
lemma exists_occurs {f : G → ℂ} (hf : f ∈ Chars ℂ G) (h : f 1 ≠ 0) :
    ∃ χ ∈ Irr ℂ G, pr f χ ≠ 0 := by
  obtain ⟨n, s, hs, rfl⟩ := decompose hf
  rcases n with _ | n
  · simp at h
  · refine ⟨s 0, hs 0, ?_⟩
    rw [pr_mult hs (hs 0), Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨0, by simp⟩

/-- For a character that is a sum of `n` irreducible ones, `⟨f, f⟩` counts the equal pairs. -/
lemma pr_pairs {n : ℕ} {s : Fin n → G → ℂ} (hs : ∀ i, s i ∈ Irr ℂ G) :
    pr (∑ i, s i) (∑ i, s i) = ((∑ j, (Finset.univ.filter fun i => s i = s j).card : ℕ) : ℂ) := by
  rw [pr_symm, pr_sum]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [pr_symm, pr_mult hs (hs j)]

/-- A character of norm two is a sum of two different irreducible characters. -/
lemma norm_two {f : G → ℂ} (hf : f ∈ Chars ℂ G) (h : pr f f = 2) :
    ∃ ψ₁ ∈ Irr ℂ G, ∃ ψ₂ ∈ Irr ℂ G, ψ₁ ≠ ψ₂ ∧ f = ψ₁ + ψ₂ := by
  obtain ⟨n, s, hs, rfl⟩ := decompose hf
  rw [pr_pairs hs] at h
  have h' : ∑ j, (Finset.univ.filter fun i => s i = s j).card = 2 := by exact_mod_cast h
  have pos (j : Fin n) : 1 ≤ (Finset.univ.filter fun i => s i = s j).card :=
    Finset.card_pos.mpr ⟨j, by simp⟩
  have hn : n ≤ 2 := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => pos j
    rw [h'] at this
    simpa using this
  interval_cases n
  · simp at h'
  · simp [Finset.filter_singleton] at h'
  · refine ⟨s 0, hs 0, s 1, hs 1, fun e => ?_, by simp [Fin.sum_univ_two]⟩
    simp [e, Fin.forall_fin_two, Finset.filter_true_of_mem] at h'

/-- There is a homomorphism `ρ → σ` that is not `0` exactly if the inner product is not `0`. -/
lemma pr_ne_iff {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) :
    pr σ.character ρ.character ≠ 0 ↔ ∃ f : ρ.IntertwiningMap σ, f ≠ 0 := by
  rw [pr_char, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, finrank_pos_iff_exists_ne_zero]

end Arche.Lessons.FiniteLinear.SupportB
