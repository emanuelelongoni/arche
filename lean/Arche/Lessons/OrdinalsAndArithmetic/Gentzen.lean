import Mathlib.SetTheory.Ordinal.Veblen
import Arche.Lessons.OrdinalsAndArithmetic.Translation

/-!
# Gentzen's consistency proof

The rules, weakening, inversion and the removal of one cut are in `Derivations.lean`, the
translation of proofs in `PA` is in `Translation.lean`.
-/

open Ordinal
open scoped Ordinal
namespace Arche.Lessons.OrdinalsAndArithmetic.Gentzen
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.OrdinalsAndArithmetic.Derivations
open Arche.Lessons.OrdinalsAndArithmetic.Translation

/-- No account is kept. -/
instance : Account Unit where
  up _ _ := ()
  up_mono _ _ := le_rfl
  le_up _ _ := le_rfl
  up_comm _ _ _ := rfl
  up_idem _ _ := rfl

/-- There are no conditions on heights and named numbers. -/
def free : Ctl Unit where
  hgt _ _ := True
  num _ _ := True
  hgt_mono _ _ := trivial
  num_mono _ _ := trivial

/-- `⊢^α_r Γ` -/
def D (α : Ordinal.{0}) (r : ℕ) (Γ : Set F) : Prop := Der free r () α Γ

/-- The definition in the atom, by recursion on `α`. -/
theorem D_iff (α : Ordinal.{0}) (r : ℕ) (Γ : Set F) : D α r Γ ↔
    (∃ X ∈ Γ, ∃ p, X.view = .lit p ∧ p) ∨
    (∃ X ∈ Γ, ∃ A B, X.view = .and A B ∧
      ∃ β < α, ∃ γ < α, D β r (insert A Γ) ∧ D γ r (insert B Γ)) ∨
    (∃ X ∈ Γ, ∃ A B, X.view = .or A B ∧
      ∃ β < α, D β r (insert A Γ) ∨ D β r (insert B Γ)) ∨
    (∃ X ∈ Γ, ∃ A, X.view = .all A ∧ ∀ n, ∃ β < α, D β r (insert (A n) Γ)) ∨
    (∃ X ∈ Γ, ∃ A, X.view = .ex A ∧ ∃ n, ∃ β < α, D β r (insert (A n) Γ)) ∨
    (∃ C : F, C.rank < r ∧
      ∃ β < α, ∃ γ < α, D β r (insert C Γ) ∧ D γ r (insert C.neg Γ)) := by
  constructor
  · intro h
    cases h with
    | ax _ hX v p => exact .inl ⟨_, hX, _, v, p⟩
    | and _ hX v h1 h2 d1 d2 => exact .inr (.inl ⟨_, hX, _, _, v, _, h1, _, h2, d1, d2⟩)
    | or₁ _ hX v h1 d => exact .inr (.inr (.inl ⟨_, hX, _, _, v, _, h1, .inl d⟩))
    | or₂ _ hX v h1 d => exact .inr (.inr (.inl ⟨_, hX, _, _, v, _, h1, .inr d⟩))
    | all b _ hX v h1 d => exact .inr (.inr (.inr (.inl ⟨_, hX, _, v, fun n => ⟨_, h1 n, d n⟩⟩)))
    | ex n _ hX v _ h1 d => exact .inr (.inr (.inr (.inr (.inl ⟨_, hX, _, v, n, _, h1, d⟩))))
    | cut C _ hC h1 h2 d1 d2 =>
      exact .inr (.inr (.inr (.inr (.inr ⟨C, hC, _, h1, _, h2, d1, d2⟩))))
  · rintro (⟨X, hX, p, v, hp⟩ | ⟨X, hX, A, B, v, β, h1, γ, h2, d1, d2⟩ |
      ⟨X, hX, A, B, v, β, h1, d | d⟩ | ⟨X, hX, A, v, d⟩ | ⟨X, hX, A, v, n, β, h1, d⟩ |
      ⟨C, hC, β, h1, γ, h2, d1, d2⟩)
    · exact .ax trivial hX v hp
    · exact .and trivial hX v h1 h2 d1 d2
    · exact .or₁ trivial hX v h1 d
    · exact .or₂ trivial hX v h1 d
    · choose b hb d using d
      exact .all b trivial hX v hb d
    · exact .ex n trivial hX v trivial h1 d
    · exact .cut C trivial hC h1 h2 d1 d2

lemma room (m : ℕ) : Room free m fun _ _ => True where
  zero _ := trivial
  le _ _ := trivial
  up _ _ := trivial
  self _ _ := trivial
  term _ _ := trivial
  num _ := trivial
  fin _ _ := trivial
  omega _ := trivial

/-- Step 3, part (a). -/
lemma partA {A : Fm Empty 0} (h : PA A) : ∃ m r : ℕ, D (ω + (m : Ordinal)) r {cls A} := by
  obtain ⟨m, hm⟩ := translation h
  exact ⟨m, m, hm Unit free _ (room m) ()⟩

lemma joins : Joins free free free (fun _ _ => True) (fun _ _ => True) where
  add _ _ := trivial
  num _ := trivial
  left := ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  left_refl _ := trivial
  right := ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  right_refl _ := trivial
  back _ := trivial

/-- Step 6, part (b): remove all cuts of the highest rank. -/
lemma partB {α : Ordinal.{0}} {r : ℕ} {Γ : Set F} (h : D α (r + 1) Γ) : D (ω ^ α) r Γ := by
  have pw : ∀ {a b : Ordinal.{0}}, a < b → ω ^ a < ω ^ b :=
    fun h => (opow_lt_opow_iff_right one_lt_omega0).2 h
  unfold D at h
  generalize hk : () = k at h
  induction h with
  | ax _ hX v p => exact .ax trivial hX v p
  | and _ hX v h1 h2 _ _ i1 i2 => exact .and trivial hX v (pw h1) (pw h2) (i1 rfl) (i2 rfl)
  | or₁ _ hX v h1 _ i1 => exact .or₁ trivial hX v (pw h1) (i1 rfl)
  | or₂ _ hX v h1 _ i1 => exact .or₂ trivial hX v (pw h1) (i1 rfl)
  | all b _ hX v h1 _ i1 => exact .all _ trivial hX v (fun n => pw (h1 n)) fun n => i1 n rfl
  | ex n _ hX v _ h1 _ i1 => exact .ex n trivial hX v trivial (pw h1) (i1 rfl)
  | @cut k α β γ Γ C _ hC h1 h2 _ _ i1 i2 =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hC with hr | hr
    · exact .cut C trivial hr (pw h1) (pw h2) (i1 rfl) (i2 rfl)
    · -- a cut of the rank `r`: one of `C`, `¬C` has the form that the fifth step requires
      rcases positive_or C with pos | pos
      · exact Der.mono (reduce joins hr.le pos (i1 rfl) (i2 rfl)) le_rfl subset_rfl
          (sum_lt h2 h1).le le_rfl trivial
      · exact Der.mono (reduce joins (by rw [F.rank_neg]; exact hr.le) pos (i2 rfl)
          (by rw [F.neg_neg]; exact i1 rfl)) le_rfl subset_rfl (sum_lt h1 h2).le le_rfl trivial

/-- `ω_k(α)` -/
noncomputable def om : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0, α => α
  | k + 1, α => ω ^ om k α

lemma om_mono (k : ℕ) {a b : Ordinal.{0}} (h : a ≤ b) : om k a ≤ om k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact opow_le_opow_right omega0_pos ih

lemma om_lt (k : ℕ) {a : Ordinal.{0}} (h : a < ε₀) : om k a < ε₀ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ((opow_lt_opow_iff_right one_lt_omega0).2 ih).trans_eq (omega0_opow_epsilon 0)

lemma omega_add_lt (m : ℕ) : ω + (m : Ordinal.{0}) < ε₀ := by
  have h : ω + (m : Ordinal.{0}) < om 2 ω := by
    refine isPrincipal_add_omega0_opow _ ?_ ?_
    · exact left_lt_opow one_lt_omega0 (one_lt_omega0.trans_le (right_le_opow _ one_lt_omega0))
    · exact (natCast_lt_omega0 m).trans
        (left_lt_opow one_lt_omega0 (one_lt_omega0.trans_le (right_le_opow _ one_lt_omega0)))
  exact h.trans (om_lt 2 (omega0_lt_epsilon 0))

/-- `ε₀` as in the atom. -/
lemma epsilon : IsLUB (Set.range fun k => om k ω) ε₀ ∧ ω ^ (ε₀ : Ordinal.{0}) = ε₀ ∧
    ∀ ε : Ordinal.{0}, ω ^ ε = ε → ε₀ ≤ ε := by
  refine ⟨⟨?_, fun b hb => ?_⟩, omega0_opow_epsilon 0,
    fun ε h => epsilon_zero_le_of_omega0_opow_le h.le⟩
  · rintro _ ⟨k, rfl⟩; exact (om_lt k (omega0_lt_epsilon 0)).le
  · by_contra! h
    obtain ⟨n, hn⟩ := lt_epsilon_zero.1 h
    have e : ∀ n, (fun a : Ordinal.{0} => ω ^ a)^[n] 0 = om n 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [e] at hn
    exact (hn.trans_le ((om_mono n bot_le).trans (hb ⟨n, rfl⟩))).false

lemma remove_all {r : ℕ} {Γ : Set F} : ∀ {α : Ordinal.{0}}, D α r Γ → D (om r α) 0 Γ := by
  have shift : ∀ (r : ℕ) (α : Ordinal.{0}), om r (ω ^ α) = om (r + 1) α := by
    intro r α
    induction r with
    | zero => rfl
    | succ r ih => rw [om, ih]; rfl
  induction r with
  | zero => exact fun h => h
  | succ r ih => intro α h; rw [← shift]; exact ih (partB h)

/-- There is no derivation without cuts of the empty set. -/
lemma no_empty (α : Ordinal.{0}) : ¬ D α 0 ∅ := by
  intro h
  cases h with
  | ax _ hX => exact hX
  | and _ hX => exact hX
  | or₁ _ hX => exact hX
  | or₂ _ hX => exact hX
  | all _ _ hX => exact hX
  | ex _ _ hX => exact hX
  | cut _ _ hC => exact absurd hC (Nat.not_lt_zero _)

/-- `logic.proof-theory.gentzen.proof`: the description of `ε₀`, and parts (a), (b), (c). -/
theorem gentzen :
    (IsLUB (Set.range fun k => om k ω) ε₀ ∧ ω ^ (ε₀ : Ordinal.{0}) = ε₀ ∧
      ∀ ε : Ordinal.{0}, ω ^ ε = ε → ε₀ ≤ ε) ∧
    (∀ A : Fm Empty 0, PA A → ∃ m r : ℕ, D (ω + (m : Ordinal)) r {cls A}) ∧
    (∀ (α : Ordinal.{0}) (r : ℕ) (Γ : Set F), D α (r + 1) Γ → D (ω ^ α) r Γ) ∧
    (∀ A : Fm Empty 0, PA A → ∃ α < ε₀, D α 0 {cls A}) ∧
    (∀ α : Ordinal.{0}, ¬ D α 0 ∅) ∧
    ¬ PA (.eq .zero (.succ .zero)) := by
  have c : ∀ A : Fm Empty 0, PA A → ∃ α < ε₀, D α 0 {cls A} := by
    intro A h
    obtain ⟨m, r, d⟩ := partA h
    exact ⟨_, om_lt r (omega_add_lt m), remove_all d⟩
  refine ⟨epsilon, fun A => partA, fun α r Γ => partB, c, no_empty, fun h => ?_⟩
  obtain ⟨α, _, d⟩ := c _ h
  have v : (cls (.eq .zero (.succ .zero))).view = .lit (0 = 0 + 1) := rfl
  exact no_empty α (Der.drop v (by omega) d (by rintro x rfl; exact .inl rfl))

end Arche.Lessons.OrdinalsAndArithmetic.Gentzen
