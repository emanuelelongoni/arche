import Arche.Lessons.Species.Branches
import Mathlib.RingTheory.PowerSeries.Substitution

/-! Rooted trees in which every vertex has at most three children. -/

namespace Arche.Lessons.Species.Alkanes
open Shared Shared.Joyal ParentMaps Branches PowerSeries Finset
noncomputable section
set_option linter.unusedSectionVars false

/-! ### The trees -/

section
variable {U V : Type} [Finite U] [Finite V]

lemma dist_comap (σ : U ≃ V) (G : SimpleGraph U) (x y : V) :
    (G.comap σ.symm).dist x y = G.dist (σ.symm x) (σ.symm y) := by
  exact ((SimpleGraph.Iso.comap σ.symm G).dist_eq x y).symm

lemma children_comap (σ : U ≃ V) (G : SimpleGraph U) (o : U) (x : V) :
    (children (G.comap σ.symm) (σ o) x).ncard = (children G o (σ.symm x)).ncard := by
  have : children (G.comap σ.symm) (σ o) x = σ.symm ⁻¹' children G o (σ.symm x) := by
    ext y
    simp [children, dist_comap]
  rw [this, ← Equiv.image_eq_preimage_symm, Set.ncard_image_of_injective _ σ.injective]
end

/-- The trees with a marked vertex, the root, in which each vertex has at most three children. The
children of a vertex are its neighbours that are further from the root. -/
def alcohols : Joyal where
  Str U _ := {t : SimpleGraph U × U // t.1.IsTree ∧ ∀ x, (children t.1 t.2 x).ncard ≤ 3}
  map σ t := ⟨(t.1.1.comap σ.symm, σ t.1.2),
    (SimpleGraph.Iso.comap σ.symm t.1.1).isTree_iff.mpr t.2.1, fun x =>
      (children_comap σ t.1.1 t.1.2 x).trans_le (t.2.2 _)⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `b_n`: the number of unlabelled rooted trees with `n` vertices in which every vertex has at
most three children. -/
def b (n : ℕ) : ℕ := Nat.card (Unlabelled alcohols n)

/-- `B(x) = 1 + ∑ b_n x^n`, with the sum over `n ≥ 1`. -/
def B : ℚ⟦X⟧ := 1 + mk fun n => if n = 0 then 0 else (b n : ℚ)

/-- A parent map on a nonempty set gives a tree with a root. -/
def toTree {n : ℕ} (f : branches.Str (Fin (n + 1))) : alcohols.Str (Fin (n + 1)) :=
  have h : ∃ o, OneRoot f.1 o := by
    obtain ⟨o, ho⟩ := exists_root f.2.1
    exact ⟨o, f.2.1, fun x => ⟨fun h => f.2.2.1 _ _ h ho, fun h => h ▸ ho⟩⟩
  ⟨(tree f.1, h.choose), isTree h.choose_spec, fun x => by
    rw [children_eq h.choose_spec]; exact f.2.2.2 x⟩

lemma toTree_eq {n : ℕ} (f : branches.Str (Fin (n + 1))) {o} (h : f.1 o = o) :
    (toTree f).1 = (tree f.1, o) := by
  refine Prod.ext rfl (f.2.2.1 _ _ ?_ h)
  exact (Exists.choose_spec (p := fun o => OneRoot f.1 o) _).fixed

lemma toTree_bijective (n : ℕ) : Function.Bijective (toTree (n := n)) := by
  constructor
  · intro f g h
    obtain ⟨o, ho⟩ := exists_root f.2.1
    obtain ⟨o', ho'⟩ := exists_root g.2.1
    have h := congrArg Subtype.val h
    rw [toTree_eq f ho, toTree_eq g ho'] at h
    obtain ⟨hG, rfl⟩ : tree f.1 = tree g.1 ∧ o = o' := Prod.mk.inj h
    exact Subtype.ext (map_unique
      ⟨f.2.1, fun x => ⟨fun h => f.2.2.1 _ _ h ho, fun h => h ▸ ho⟩⟩
      ⟨g.2.1, fun x => ⟨fun h => g.2.2.1 _ _ h ho', fun h => h ▸ ho'⟩⟩ hG)
  · rintro ⟨⟨G, o⟩, hG, small⟩
    obtain ⟨f, hf, rfl⟩ := exists_map hG o
    refine ⟨⟨f, hf.1, fun x y hx hy => ((hf.2 x).mp hx).trans ((hf.2 y).mp hy).symm, fun x => ?_⟩,
      Subtype.ext (toTree_eq _ hf.fixed)⟩
    have := small x
    rwa [children_eq hf] at this

lemma toTree_smul {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (f : branches.Str (Fin (n + 1))) :
    toTree (branches.map σ f) = alcohols.map σ (toTree f) := by
  obtain ⟨o, ho⟩ := exists_root f.2.1
  refine Subtype.ext ?_
  have h : (branches.map σ f).1 (σ o) = σ o := by
    change σ (f.1 (σ.symm (σ o))) = σ o
    rw [Equiv.symm_apply_apply, ho]
  rw [toTree_eq _ h]
  refine Prod.ext (tree_conj σ f.1) ?_
  exact congrArg (fun t : SimpleGraph (Fin (n + 1)) × Fin (n + 1) => σ t.2) (toTree_eq f ho).symm

/-- For `n ≥ 1` the trees are counted by the parent maps. -/
lemma b_succ (n : ℕ) : b (n + 1) = Nat.card (Unlabelled branches (n + 1)) := by
  let e := Equiv.ofBijective _ (toTree_bijective n)
  refine (Nat.card_congr (Quotient.congr e fun f g => ?_)).symm
  change (MulAction.orbitRel _ _) f g ↔ (MulAction.orbitRel _ _) (e f) (e g)
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  refine exists_congr fun σ => ?_
  change branches.map σ g = f ↔ alcohols.map σ (toTree g) = toTree f
  rw [← toTree_smul]
  exact (toTree_bijective n).1.eq_iff.symm

/-! ### Series of sets with a size -/

/-- The series that counts the elements of `T` by their size. -/
def sizeSeries {T : Type} (s : T → ℕ) : ℚ⟦X⟧ := mk fun n => (Nat.card {t // s t = n} : ℚ)

lemma coeff_sizeSeries {T : Type} (s : T → ℕ) (n : ℕ) :
    coeff n (sizeSeries s) = Nat.card {t // s t = n} := coeff_mk _ _

def prodEquiv {S T : Type} (s : S → ℕ) (t : T → ℕ) (n : ℕ) :
    {p : S × T // s p.1 + t p.2 = n} ≃
      Σ q : antidiagonal n, {x // s x = q.1.1} × {x // t x = q.1.2} :=
  ⟨fun p => ⟨⟨(s p.1.1, t p.1.2), mem_antidiagonal.mpr p.2⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩,
    fun q => ⟨(q.2.1.1, q.2.2.1), by rw [q.2.1.2, q.2.2.2]; exact mem_antidiagonal.mp q.1.2⟩,
    fun _ => rfl, by rintro ⟨⟨⟨a, b⟩, h⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩; dsimp only at hx hy; subst hx hy; rfl⟩

instance {S T : Type} (s : S → ℕ) (t : T → ℕ) [∀ n, Finite {x // s x = n}]
    [∀ n, Finite {x // t x = n}] (n : ℕ) : Finite {p : S × T // s p.1 + t p.2 = n} :=
  Finite.of_equiv _ (prodEquiv s t n).symm

lemma sizeSeries_prod {S T : Type} (s : S → ℕ) (t : T → ℕ) [∀ n, Finite {x // s x = n}]
    [∀ n, Finite {x // t x = n}] :
    sizeSeries (fun p : S × T => s p.1 + t p.2) = sizeSeries s * sizeSeries t := by
  ext n
  rw [coeff_sizeSeries, coeff_mul, Nat.card_congr (prodEquiv s t n), Nat.card_sigma,
    ← sum_coe_sort (antidiagonal n)]
  push_cast
  exact sum_congr rfl fun q _ => by
    rw [Nat.card_prod, coeff_sizeSeries, coeff_sizeSeries]; push_cast; rfl

/-- If all sizes are multiplied by `k`, then `x` is replaced by `x^k`. -/
lemma sizeSeries_mul {T : Type} (s : T → ℕ) {k : ℕ} (hk : k ≠ 0) :
    sizeSeries (fun t => k * s t) = (sizeSeries s).subst (X ^ k : ℚ⟦X⟧) := by
  ext n
  rw [coeff_sizeSeries, coeff_subst_X_pow hk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk), coeff_sizeSeries]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun t => Nat.mul_right_inj hk)
  · have : IsEmpty {t // k * s t = n} := ⟨fun t => h ⟨_, t.2.symm⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl this), Nat.cast_zero]

/-- The number of vertices of an unlabelled tree. -/
def size (t : Kinds) : ℕ := t.1

def kindEquiv (n : ℕ) : {t : Kinds // size t = n} ≃ Unlabelled branches n :=
  ⟨fun t => t.2 ▸ t.1.2, fun q => ⟨⟨n, q⟩, rfl⟩, by rintro ⟨⟨m, q⟩, rfl⟩; rfl, fun _ => rfl⟩

instance (n : ℕ) : Finite {t : Kinds // size t = n} := Finite.of_equiv _ (kindEquiv n).symm

/-- There is one empty tree. -/
lemma card_empty : Nat.card (Unlabelled branches 0) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨id, ?_⟩⟩⟩
  · induction p using Quotient.inductionOn with
    | _ f =>
    induction q using Quotient.inductionOn with
    | _ g => exact congrArg _ (Subtype.ext (funext fun x => x.elim0))
  · exact ⟨fun P _ _ x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩

/-- `B` counts the unlabelled trees, the empty one included. -/
lemma B_eq : B = sizeSeries size := by
  ext n
  rw [coeff_sizeSeries, Nat.card_congr (kindEquiv n), B, map_add, coeff_one, coeff_mk]
  cases n with
  | zero => simp [card_empty]
  | succ n => simp [b_succ]

/-! ### Step 1: the fixed triples -/

/-- The triples with `n` vertices in total that `π` fixes. -/
abbrev Fixed (π : Equiv.Perm (Fin 3)) (n : ℕ) : Type := MulAction.fixedBy (Triples n) π

/-- A triple has three entries. -/
def tripleEquiv (n : ℕ) : Triples n ≃
    {p : (Kinds × Kinds) × Kinds // (size p.1.1 + size p.1.2) + size p.2 = n} where
  toFun t := ⟨((t.1 0, t.1 1), t.1 2), (Fin.sum_univ_three fun i => (t.1 i).1).symm.trans t.2⟩
  invFun p := ⟨![p.1.1.1, p.1.1.2, p.1.2], (Fin.sum_univ_three _).trans p.2⟩
  left_inv t := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv p := rfl

instance (n : ℕ) : Finite (Triples n) :=
  Finite.of_equiv _ ((tripleEquiv n).trans
    (prodEquiv (fun q : Kinds × Kinds => size q.1 + size q.2) size n)).symm

lemma fixed_iff {π : Equiv.Perm (Fin 3)} {n : ℕ} (t : Triples n) :
    t ∈ MulAction.fixedBy (Triples n) π ↔ ∀ i, t.1 (π i) = t.1 i := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h i
    have := smul_apply π t (π i)
    rwa [h, Equiv.symm_apply_apply] at this
  · intro h
    refine Subtype.ext (funext fun i => ?_)
    rw [smul_apply, ← h, Equiv.apply_symm_apply]

/-- The identity fixes all triples. -/
lemma fixed_one (n : ℕ) : (Nat.card (Fixed 1 n) : ℚ) = coeff n (B ^ 3) := by
  have e : Fixed 1 n ≃ Triples n := Equiv.subtypeUnivEquiv fun t => one_smul _ t
  rw [pow_succ, pow_two, B_eq, ← sizeSeries_prod, ← sizeSeries_prod, coeff_sizeSeries,
    Nat.card_congr (e.trans (tripleEquiv n))]

/-- A transposition fixes the triples with two equal entries. -/
lemma fixed_swap {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (n : ℕ) :
    (Nat.card (Fixed (Equiv.swap i j) n) : ℚ) = coeff n (B * B.subst (X ^ 2 : ℚ⟦X⟧)) := by
  have all (l : Fin 3) : l = i ∨ l = j ∨ l = k := by omega
  have sum (g : Fin 3 → ℕ) : ∑ l, g l = g k + (g i + g j) := by
    have u : (univ : Finset (Fin 3)) = {k, i, j} := by
      ext l; simpa [or_comm, or_assoc, or_left_comm] using all l
    rw [u, sum_insert (by simp [hik.symm, hjk.symm]), sum_insert (by simpa using hij),
      sum_singleton]
  have : ∀ n, Finite {t : Kinds // 2 * size t = n} := fun n =>
    Finite.of_injective (β := {t : Kinds // size t = n / 2}) (fun t => ⟨t.1, by have := t.2; omega⟩)
      fun s t h => Subtype.ext (by simpa using h)
  rw [B_eq, ← sizeSeries_mul size two_ne_zero, ← sizeSeries_prod, coeff_sizeSeries]
  have two (t : Fixed (Equiv.swap i j) n) : t.1.1 j = t.1.1 i := by
    have := (fixed_iff t.1).mp t.2 i
    rwa [Equiv.swap_apply_left] at this
  refine congrArg _ (Nat.card_congr ⟨fun t => ⟨(t.1.1 k, t.1.1 i), ?_⟩,
    fun p => ⟨⟨fun l => if l = k then p.1.1 else p.1.2, ?_⟩, ?_⟩, fun t => ?_, fun p => ?_⟩)
  · have := (sum fun l => (t.1.1 l).1).symm.trans t.1.2
    rw [two t] at this
    change (t.1.1 k).1 + 2 * (t.1.1 i).1 = n
    omega
  · have := p.2
    rw [sum]
    simp only [hik, hjk, ite_true, ite_false]
    change p.1.1.1 + 2 * p.1.2.1 = n at this
    omega
  · refine (fixed_iff _).mpr fun l => ?_
    rcases all l with rfl | rfl | rfl
    · simp [hik, hjk]
    · simp [hik, hjk]
    · rw [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  · refine Subtype.ext (Subtype.ext (funext fun l => ?_))
    rcases all l with rfl | rfl | rfl
    · simp [hik]
    · simp [hjk, two t]
    · simp
  · exact Subtype.ext (Prod.ext (ite_eq_left rfl) (ite_eq_right hik))

/-- A cycle of length three fixes the triples with equal entries. -/
lemma fixed_cycle {π : Equiv.Perm (Fin 3)} (h : ∀ i, π i ≠ i) (n : ℕ) :
    (Nat.card (Fixed π n) : ℚ) = coeff n (B.subst (X ^ 3 : ℚ⟦X⟧)) := by
  have all : ∀ i, i = 0 ∨ i = π 0 ∨ i = π (π 0) := by
    revert h; revert π; decide
  have const (t : Fixed π n) (i) : t.1.1 i = t.1.1 0 := by
    have f := (fixed_iff t.1).mp t.2
    rcases all i with rfl | rfl | rfl
    · rfl
    · exact f 0
    · exact (f _).trans (f 0)
  rw [B_eq, ← sizeSeries_mul size three_ne_zero, coeff_sizeSeries]
  refine congrArg _ (Nat.card_congr ⟨fun t => ⟨t.1.1 0, ?_⟩,
    fun p => ⟨⟨fun _ => p.1, ?_⟩, (fixed_iff _).mpr fun _ => rfl⟩, fun t => ?_, fun p => rfl⟩)
  · have := t.1.2
    simp only [const t, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact this
  · rw [sum_const, card_univ, Fintype.card_fin]; exact p.2
  · exact Subtype.ext (Subtype.ext (funext fun i => (const t i).symm))

/-- Step 1. The mean number of fixed triples. -/
lemma step (n : ℕ) : coeff (n + 1) B = 1 / 6 * (coeff n (B ^ 3) +
    3 * coeff n (B * B.subst (X ^ 2 : ℚ⟦X⟧)) + 2 * coeff n (B.subst (X ^ 3 : ℚ⟦X⟧))) := by
  classical
  have := Fintype.ofFinite (Triples n)
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 3)) (Triples n))
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin 3))
    (Triples n)
  have six : (univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
    Equiv.swap 1 2, finRotate 3, (finRotate 3)⁻¹} := by decide
  simp only [← Nat.card_eq_fintype_card, card_orbits] at h
  rw [Nat.card_perm, Nat.card_fin, six, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  have h := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h
  rw [fixed_one, fixed_swap (k := 2) (by decide) (by decide) (by decide),
    fixed_swap (k := 1) (by decide) (by decide) (by decide),
    fixed_swap (k := 0) (by decide) (by decide) (by decide), fixed_cycle (by decide),
    fixed_cycle (by decide)] at h
  have e : coeff (n + 1) B = Nat.card (Unlabelled branches (n + 1)) := by
    simp [B, coeff_one, b_succ]
  rw [show ((3 : ℕ).factorial : ℚ) = 6 by norm_num [Nat.factorial], ← e] at h
  linarith

lemma coeff_zero_B : coeff 0 B = 1 := by simp [B]

/-- Step 1. The equation. -/
theorem equation : B = 1 + C (1 / 6 : ℚ) * (X * (B ^ 3 + 3 * (B * B.subst (X ^ 2 : ℚ⟦X⟧)) +
      2 * B.subst (X ^ 3 : ℚ⟦X⟧))) := by
  have cast (k n : ℕ) (f : ℚ⟦X⟧) : coeff n ((k : ℚ⟦X⟧) * f) = k * coeff n f := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have h2 := cast 2
  have h3 := cast 3
  push_cast at h2 h3
  ext n
  cases n with
  | zero => simp [coeff_zero_B]
  | succ n => simp [step, coeff_C_mul, coeff_succ_X_mul, coeff_one, h2, h3]

/-- Step 2. The first coefficients. -/
theorem numbers : [b 1, b 2, b 3, b 4, b 5] = [1, 1, 2, 4, 8] := by
  have c₀ := coeff_zero_B
  have cube : B ^ 3 = B * B * B := by ring
  have c₁ : coeff 1 B = 1 := by
    rw [step, cube]
    simp [coeff_mul, coeff_subst_X_pow, c₀]; norm_num
  have c₂ : coeff 2 B = 1 := by
    rw [step, cube]
    simp [coeff_mul, Nat.antidiagonal_succ, coeff_subst_X_pow, c₀, c₁]; norm_num
  have c₃ : coeff 3 B = 2 := by
    rw [step, cube]
    simp [coeff_mul, Nat.antidiagonal_succ, coeff_subst_X_pow, c₀, c₁, c₂]; norm_num
  have c₄ : coeff 4 B = 4 := by
    rw [step, cube]
    simp [coeff_mul, Nat.antidiagonal_succ, coeff_subst_X_pow, c₀, c₁, c₂, c₃]; norm_num
  have c₅ : coeff 5 B = 8 := by
    rw [step, cube]
    simp [coeff_mul, Nat.antidiagonal_succ, coeff_subst_X_pow, c₀, c₁, c₂, c₃, c₄]
    norm_num
  have e (n : ℕ) : (b (n + 1) : ℚ) = coeff (n + 1) B := by simp [B, coeff_one]
  have h₁ := e 0; have h₂ := e 1; have h₃ := e 2; have h₄ := e 3; have h₅ := e 4
  norm_num only at h₁ h₂ h₃ h₄ h₅
  rw [c₁] at h₁; rw [c₂] at h₂; rw [c₃] at h₃; rw [c₄] at h₄; rw [c₅] at h₅
  norm_cast at h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]

/-- `x.comb.species.alkanes.solution`. Here `b n` is the number of unlabelled rooted trees with `n`
vertices in which every vertex has at most three children, and `B` is `1 + ∑ b_n x^n`. -/
theorem solution :
    B = 1 + C (1 / 6 : ℚ) * (X * (B ^ 3 + 3 * (B * B.subst (X ^ 2 : ℚ⟦X⟧)) +
      2 * B.subst (X ^ 3 : ℚ⟦X⟧))) ∧
    [b 1, b 2, b 3, b 4, b 5] = [1, 1, 2, 4, 8] := ⟨equation, numbers⟩

end
end Arche.Lessons.Species.Alkanes
