import Arche.Lessons.CertFour.LinBasics.Shared

namespace Arche.Lessons.CertFour.LinBasics.CountTuples

open Module Shared

variable {F : Type*} [Field F] {n k : ℕ}

/-- One more vector keeps an independent tuple independent exactly when it avoids the span. -/
theorem extend_iff {v : Fin k → Fin n → F} (hv : LinearIndependent F v) (x : Fin n → F) :
    LinearIndependent F (Fin.snoc v x : Fin (k + 1) → Fin n → F) ↔
      x ∉ Submodule.span F (Set.range v) := by
  constructor
  · -- `x` in the span gives a non-trivial relation
    intro h hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have rel := Fintype.linearIndependent_iff.mp h (Fin.snoc a (-1)) (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [ha, neg_one_smul, add_neg_cancel]) (Fin.last k)
    rw [Fin.snoc_last] at rel
    exact one_ne_zero (neg_eq_zero.mp rel)
  · intro hx
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_castSucc] at ha
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha
    -- the last coefficient is 0, otherwise `x` would lie in the span
    have last : a (Fin.last k) = 0 := by
      by_contra ne
      apply hx
      have mem : a (Fin.last k) • x ∈ Submodule.span F (Set.range v) := by
        rw [eq_neg_of_add_eq_zero_right ha]
        exact neg_mem (sum_mem fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
      exact (Submodule.smul_mem_iff _ ne).mp mem
    rw [last, zero_smul, add_zero] at ha
    intro i
    refine Fin.lastCases last (fun j => ?_) i
    exact Fintype.linearIndependent_iff.mp hv (fun j => a j.castSucc) ha j

/-- The span of `k` independent vectors has `q^k` elements: coefficients are a bijection. -/
theorem card_span [Finite F] {v : Fin k → Fin n → F} (hv : LinearIndependent F v) :
    Nat.card (Submodule.span F (Set.range v)) = Nat.card F ^ k := by
  let f : (Fin k → F) → Submodule.span F (Set.range v) := fun a =>
    ⟨∑ i, a i • v i, sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have eq : ∑ i, a i • v i = ∑ i, b i • v i := congrArg Subtype.val h
      funext i
      refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv (fun i => a i - b i) ?_ i)
      simp only [sub_smul, Finset.sum_sub_distrib, eq, sub_self]
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
      exact ⟨a, Subtype.ext ha⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fun, Nat.card_fin]

/-- There are `q^n - q^k` ways to extend an independent `k`-tuple. -/
theorem card_extensions [Finite F] (v : Tuples F n k) :
    Nat.card {x : Fin n → F // x ∉ Submodule.span F (Set.range v.1)} =
      Nat.card F ^ n - Nat.card F ^ k := by
  have total := Set.ncard_add_ncard_compl (Submodule.span F (Set.range v.1) : Set (Fin n → F))
  have span : (Submodule.span F (Set.range v.1) : Set (Fin n → F)).ncard = Nat.card F ^ k :=
    card_span v.2
  rw [span, Nat.card_fun, Nat.card_fin] at total
  change ((Submodule.span F (Set.range v.1) : Set (Fin n → F))ᶜ).ncard = _
  omega

/-- An independent `(k+1)`-tuple is an independent `k`-tuple and a vector outside its span. -/
def choose : Tuples F n (k + 1) ≃
    Σ v : Tuples F n k, {x : Fin n → F // x ∉ Submodule.span F (Set.range v.1)} where
  toFun w :=
    have hv : LinearIndependent F (Fin.init w.1 : Fin k → Fin n → F) :=
      w.2.comp Fin.castSucc (Fin.castSucc_injective k)
    ⟨⟨Fin.init w.1, hv⟩, w.1 (Fin.last k), (extend_iff hv _).mp (by
      rw [Fin.snoc_init_self]; exact w.2)⟩
  invFun p := ⟨Fin.snoc p.1.1 p.2.1, (extend_iff p.1.2 _).mpr p.2.2⟩
  left_inv w := Subtype.ext (Fin.snoc_init_self w.1)
  right_inv := by
    rintro ⟨⟨v, hv⟩, ⟨x, hx⟩⟩
    have a : (Fin.init (Fin.snoc v x : Fin (k + 1) → Fin n → F) : Fin k → Fin n → F) = v :=
      Fin.init_snoc (α := fun _ => Fin n → F) x v
    have b : (Fin.snoc v x : Fin (k + 1) → Fin n → F) (Fin.last k) = x :=
      Fin.snoc_last (α := fun _ => Fin n → F) x v
    refine Sigma.ext (Subtype.ext a) ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr b
    intro y
    dsimp only
    rw [a]

/-- grp.linear.count-independent-tuples.proof-avoid-the-span.

For `0 ≤ k ≤ n` and a field with `q` elements, `F^n` has `∏_{i<k} (q^n - q^i)` linearly
independent `k`-tuples. -/
theorem count (F : Type*) [Field F] [Finite F] (n k : ℕ) (_ : k ≤ n) :
    Nat.card {v : Fin k → Fin n → F // LinearIndependent F v} =
      ∏ i ∈ Finset.range k, (Nat.card F ^ n - Nat.card F ^ i) := by
  induction k with
  | zero =>
    have : Unique (Tuples F n 0) :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun v => Subtype.ext (Subsingleton.elim _ _) }
    rw [Finset.prod_range_zero]
    exact Nat.card_unique
  | succ k ih =>
    have := Fintype.ofFinite (Tuples F n k)
    rw [Nat.card_congr choose, Nat.card_sigma, Finset.sum_congr rfl fun v _ => card_extensions v,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
      ih (by omega), Finset.prod_range_succ]

end Arche.Lessons.CertFour.LinBasics.CountTuples
