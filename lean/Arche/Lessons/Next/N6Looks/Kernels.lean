import Arche.Lessons.Next.N6Looks.Lemma
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Mul
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
The rules that turn matrices with `n` rows into subspaces and agree with all operations on columns.
Yoneda's lemma is the one certified for `cat.looks.lemma`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.Kernels

open CategoryTheory Opposite Matrix Arche.Lessons.Category.ContravariantHom

universe u

variable (K : Type u) [Field K]

/-- The subspaces of `K^k`. -/
abbrev Sub (k : ℕ) : Type u := Submodule K (Fin k → K)

variable {K}

/-- The condition of the problem for a family of maps from the `n × k` matrices to the subspaces of
`K^k`: `κ_l(AQ) = {q : Qq ∈ κ_k(A)}`. -/
def IsRule {n : ℕ} (κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k) : Prop :=
  ∀ (k l : ℕ) (A : Matrix (Fin n) (Fin k) K) (Q : Matrix (Fin k) (Fin l) K),
    (κ l (A * Q) : Set (Fin l → K)) = {q | Q *ᵥ q ∈ κ k A}

/-! ### Step 1 -/

/-- The kernel `{q : Aq = 0}`. -/
def ker {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin k) K) : Sub K k := LinearMap.ker A.mulVecLin

theorem mem_ker {n k : ℕ} (A : Matrix (Fin n) (Fin k) K) (q : Fin k → K) :
    q ∈ ker k A ↔ A *ᵥ q = 0 := Iff.rfl

/-- Step 1. `q ∈ ker(AQ)` means `A(Qq) = 0`, that is, `Qq ∈ ker A`. -/
theorem ker_isRule (n : ℕ) : IsRule (K := K) (n := n) ker := by
  intro k l A Q
  ext q
  change (A * Q) *ᵥ q = 0 ↔ A *ᵥ (Q *ᵥ q) = 0
  rw [mulVec_mulVec]

/-! ### Step 2, the category of matrices and the presheaf of subspaces -/

/-- The category with the objects `0, 1, 2, …`; the field is remembered for the arrows. -/
structure Sizes (_K : Type u) where
  /-- the number -/
  size : ℕ

/-- An arrow `l → k` is a `k × l` matrix, and arrows are composed by multiplying. -/
instance : Category.{u} (Sizes K) where
  Hom l k := Matrix (Fin k.size) (Fin l.size) K
  id k := (1 : Matrix (Fin k.size) (Fin k.size) K)
  comp {j l k} R Q := (show Matrix (Fin k.size) (Fin l.size) K from Q) *
    (show Matrix (Fin l.size) (Fin j.size) K from R)
  id_comp A := Matrix.mul_one A
  comp_id A := Matrix.one_mul A
  assoc R Q A := (Matrix.mul_assoc A Q R).symm

/-- `V · Q = {q : Qq ∈ V}`. -/
def pull {k l : ℕ} (V : Sub K k) (Q : Matrix (Fin k) (Fin l) K) : Sub K l := V.comap Q.mulVecLin

theorem mem_pull {k l : ℕ} (V : Sub K k) (Q : Matrix (Fin k) (Fin l) K) (q : Fin l → K) :
    q ∈ pull V Q ↔ Q *ᵥ q ∈ V := Iff.rfl

/-- `V · I = V`. -/
theorem pull_one {k : ℕ} (V : Sub K k) : pull V (1 : Matrix (Fin k) (Fin k) K) = V := by
  ext q
  rw [mem_pull, one_mulVec]

/-- `(V · Q) · R = {r : QRr ∈ V} = V · (QR)`. -/
theorem pull_mul {k l j : ℕ} (V : Sub K k) (Q : Matrix (Fin k) (Fin l) K)
    (R : Matrix (Fin l) (Fin j) K) : pull (pull V Q) R = pull V (Q * R) := by
  ext r
  rw [mem_pull, mem_pull, mem_pull, mulVec_mulVec]

variable (K) in
/-- The presheaf of subspaces. -/
def subspaces : (Sizes K)ᵒᵖ ⥤ Type u where
  obj k := Sub K k.unop.size
  map Q := ↾fun V => pull V Q.unop
  map_id _ := congrArg TypeCat.ofHom (funext fun V => pull_one V)
  map_comp Q R := congrArg TypeCat.ofHom (funext fun V => (pull_mul V Q.unop R.unop).symm)

/-- The condition of the problem is `κ_l(AQ) = κ_k(A) · Q`. -/
theorem isRule_iff {n : ℕ} {κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k} :
    IsRule κ ↔ ∀ (k l : ℕ) (A : Matrix (Fin n) (Fin k) K) (Q : Matrix (Fin k) (Fin l) K),
      κ l (A * Q) = pull (κ k A) Q :=
  forall₄_congr fun _ _ _ _ => SetLike.coe_set_eq (p := κ _ _) (q := pull _ _)

/-- A rule is a natural transformation from the arrows into `n` to the presheaf of subspaces. -/
def transformation {n : ℕ} {κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k} (h : IsRule κ) :
    contravariant (⟨n⟩ : Sizes K) ⟶ subspaces K where
  app k := ↾fun A => κ k.unop.size A
  naturality k l Q := congrArg TypeCat.ofHom
    (funext fun A => isRule_iff.1 h k.unop.size l.unop.size A Q.unop)

/-- The rule `κ_k(A) = {q : Aq ∈ W}` of a subspace `W` of `K^n`. -/
def ruleOf {n : ℕ} (W : Sub K n) (k : ℕ) (A : Matrix (Fin n) (Fin k) K) : Sub K k := pull W A

/-- Step 2. Any subspace `W` occurs. -/
theorem ruleOf_isRule {n : ℕ} (W : Sub K n) : IsRule (ruleOf W) :=
  isRule_iff.2 fun _ _ A Q => (pull_mul W A Q).symm

/-- Step 2, by Yoneda's lemma. `κ` is the rule of `W` if and only if `W = κ_n(I_n)`. -/
theorem eq_ruleOf_iff {n : ℕ} {κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k} (h : IsRule κ)
    (W : Sub K n) : κ = ruleOf W ↔ W = κ n 1 := by
  have yoneda := (Lemma.yoneda.1 (subspaces K) (⟨n⟩ : Sizes K)).2 (transformation h) W
  refine Iff.trans ⟨fun e => ?_, fun e => ?_⟩ yoneda
  · subst e
    rfl
  · funext k A
    exact congrArg (fun α : contravariant (⟨n⟩ : Sizes K) ⟶ subspaces K =>
      α.app (op ⟨k⟩) A) e

/-- Step 2. The kernel belongs to `W = 0`. -/
theorem ker_eq (n : ℕ) : (ker : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k) = ruleOf ⊥ := rfl

/-- Step 2. The rules correspond to the subspaces of `K^n`. -/
def rulesEquiv (n : ℕ) :
    {κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k // IsRule κ} ≃ Sub K n where
  toFun κ := κ.1 n 1
  invFun W := ⟨ruleOf W, ruleOf_isRule W⟩
  left_inv κ := Subtype.ext ((eq_ruleOf_iff κ.2 _).2 rfl).symm
  right_inv W := ((eq_ruleOf_iff (ruleOf_isRule W) W).1 rfl).symm

/-! ### The subspaces of the line and of the plane over the field with two elements -/

section Two

/-- In a field with two elements every element is `0` or `1`. -/
theorem zero_or_one (two : Nat.card K = 2) (x : K) : x = 0 ∨ x = 1 := by
  have := Nat.finite_of_card_ne_zero (two.trans_ne two_ne_zero)
  have := Fintype.ofFinite K
  classical
  by_contra! h
  have three : ({x, 0, 1} : Finset K).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨x, 0, 1, h.1, h.2, zero_ne_one, rfl⟩
  have := Finset.card_le_univ ({x, 0, 1} : Finset K)
  rw [Nat.card_eq_fintype_card] at two
  omega

/-- `K¹` has the two subspaces `0` and `K¹`. -/
theorem card_line : Nat.card (Sub K 1) = 2 := by
  have all : ∀ V : Sub K 1, V = ⊥ ∨ V = ⊤ := by
    intro V
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨v, hv, h0⟩ := V.ne_bot_iff.1 h
    have h0' : v 0 ≠ 0 := fun z => h0 (funext fun j => by rw [Fin.fin_one_eq_zero j, z]; rfl)
    refine Submodule.eq_top_iff'.2 fun w => ?_
    have : w = (w 0 / v 0) • v := funext fun j => by
      rw [Fin.fin_one_eq_zero j, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0']
    rw [this]
    exact V.smul_mem _ hv
  have : (Set.univ : Set (Sub K 1)) = {⊥, ⊤} := (Set.eq_univ_of_forall all).symm
  rw [← Set.ncard_univ, this, Set.ncard_pair bot_ne_top]

/-- The three columns of the plane that are not `0`. -/
def column : Fin 3 → Fin 2 → K := ![![1, 0], ![0, 1], ![1, 1]]

theorem column_ne_zero (j : Fin 3) : (column j : Fin 2 → K) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases j <;> simp [column] at h0 h1

theorem column_injective : Function.Injective (column (K := K)) := by
  intro j j' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases j <;> fin_cases j' <;> simp [column] at h0 h1 ⊢

variable (two : Nat.card K = 2)
include two

theorem zero_or_column (v : Fin 2 → K) : v = 0 ∨ ∃ j, v = column j := by
  have hv : v = ![v 0, v 1] := by
    ext j
    fin_cases j <;> rfl
  rcases zero_or_one two (v 0) with h0 | h0 <;> rcases zero_or_one two (v 1) with h1 | h1 <;>
    rw [h0, h1] at hv
  · left
    rw [hv]
    ext j
    fin_cases j <;> rfl
  · exact .inr ⟨1, hv⟩
  · exact .inr ⟨0, hv⟩
  · exact .inr ⟨2, hv⟩

/-- A line has one column that is not `0`. -/
theorem column_mem_line {j j' : Fin 3} :
    column j' ∈ Submodule.span K {(column j : Fin 2 → K)} ↔ j' = j := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    rcases zero_or_one two a with rfl | rfl
    · exact absurd (ha.symm.trans (zero_smul K _)) (column_ne_zero j')
    · exact column_injective (ha.symm.trans (one_smul K _))
  · rintro rfl
    exact ⟨1, one_smul K _⟩

omit two in
/-- A subspace with two of the three columns is the plane, since each two of them are a basis. -/
theorem eq_top_of_two {V : Sub K 2} {j j' : Fin 3} (ne : j ≠ j') (h : column j ∈ V)
    (h' : column j' ∈ V) : V = ⊤ := by
  have basis : ![1, 0] ∈ V ∧ ![0, 1] ∈ V := by
    have e1 : (![1, 1] : Fin 2 → K) - ![1, 0] = ![0, 1] := by
      ext i
      fin_cases i <;> simp
    have e2 : (![1, 1] : Fin 2 → K) - ![0, 1] = ![1, 0] := by
      ext i
      fin_cases i <;> simp
    have s1 := V.sub_mem (x := ![1, 1]) (y := ![1, 0])
    have s2 := V.sub_mem (x := ![1, 1]) (y := ![0, 1])
    rw [e1] at s1
    rw [e2] at s2
    fin_cases j <;> fin_cases j' <;> try exact absurd rfl ne
    all_goals simp only [column] at h h'
    · exact ⟨h, h'⟩
    · exact ⟨h, s1 h' h⟩
    · exact ⟨h', h⟩
    · exact ⟨s2 h' h, h⟩
    · exact ⟨h', s1 h h'⟩
    · exact ⟨s2 h h', h'⟩
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext j
    fin_cases j <;> simp
  rw [this]
  exact V.add_mem (V.smul_mem _ basis.1) (V.smul_mem _ basis.2)

/-- Step 2. The plane over the field with two elements has five subspaces: `0`, three lines and the
plane. -/
theorem card_plane : Nat.card (Sub K 2) = 5 := by
  let list : Option (Option (Fin 3)) → Sub K 2 := fun
    | none => ⊥
    | some none => ⊤
    | some (some j) => Submodule.span K {column j}
  have line_ne_bot (j : Fin 3) : Submodule.span K {(column j : Fin 2 → K)} ≠ ⊥ := fun h =>
    column_ne_zero (K := K) j (Submodule.span_singleton_eq_bot.1 h)
  have line_ne_top (j : Fin 3) : Submodule.span K {(column j : Fin 2 → K)} ≠ ⊤ := fun h => by
    have all (j' : Fin 3) : j' = j :=
      (column_mem_line two).1 (h ▸ (Submodule.mem_top : column j' ∈ (⊤ : Sub K 2)))
    exact absurd ((all 0).trans (all 1).symm) (by decide)
  have inj : Function.Injective list := by
    rintro (_ | _ | j) (_ | _ | j') h
    · rfl
    · exact absurd h bot_ne_top
    · exact absurd h.symm (line_ne_bot j')
    · exact absurd h.symm bot_ne_top
    · rfl
    · exact absurd h.symm (line_ne_top j')
    · exact absurd h (line_ne_bot j)
    · exact absurd h (line_ne_top j)
    · have h : Submodule.span K {(column j : Fin 2 → K)} = Submodule.span K {column j'} := h
      have := (column_mem_line two (j := j) (j' := j)).2 rfl
      rw [h, column_mem_line two] at this
      rw [this]
  have surj : Function.Surjective list := by
    intro V
    by_cases some_column : ∃ j, column j ∈ V
    · obtain ⟨j, hj⟩ := some_column
      by_cases other : ∃ j', j ≠ j' ∧ column j' ∈ V
      · obtain ⟨j', ne, hj'⟩ := other
        exact ⟨some none, (eq_top_of_two ne hj hj').symm⟩
      · refine ⟨some (some j), le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 hj) ?_⟩
        intro v hv
        rcases zero_or_column two v with rfl | ⟨j', rfl⟩
        · exact Submodule.zero_mem _
        · by_cases e : j = j'
          · exact (column_mem_line two).2 e.symm
          · exact absurd ⟨j', e, hv⟩ other
    · refine ⟨none, ((Submodule.eq_bot_iff V).2 fun v hv => ?_).symm⟩
      rcases zero_or_column two v with rfl | ⟨j, rfl⟩
      · rfl
      · exact absurd ⟨j, hv⟩ some_column
  rw [← Nat.card_congr (Equiv.ofBijective list ⟨inj, surj⟩)]
  simp

/-! ### Step 3 -/

omit [Field K] in
/-- The number of `m × k` matrices is `2^(mk)`. -/
theorem card_tables (m k : ℕ) : Nat.card (Matrix (Fin m) (Fin k) K) = 2 ^ (m * k) := by
  have : Nat.card (Fin m → Fin k → K) = 2 ^ (m * k) := by
    rw [Nat.card_fun, Nat.card_fun, two, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]
  exact this

/-- Step 3. For no `m` are there bijections from the `m × k` matrices to the subspaces of `K^k` for
`k = 1` and for `k = 2`. -/
theorem not_tables (m : ℕ) (β : ∀ k : ℕ, Matrix (Fin m) (Fin k) K → Sub K k)
    (bij : ∀ k, Function.Bijective (β k)) : False := by
  have count (k : ℕ) : 2 ^ (m * k) = Nat.card (Sub K k) := by
    rw [← card_tables two m k]
    exact Nat.card_congr (Equiv.ofBijective _ (bij k))
  have one : m = 1 := by
    have h := count 1
    rw [card_line, mul_one] at h
    exact Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)
  have h := count 2
  rw [card_plane two, one] at h
  norm_num at h

end Two

/-- **`x.cat.looks.kernels.solution`.** (a) The kernel is a rule. (b) For each subspace `W` of `K^n`
the maps `A ↦ {q : Aq ∈ W}` are a rule, and each rule is this one for exactly one `W`, namely its
value at the identity matrix; the kernel belongs to `W = 0`. For `n = 2` and a field with two
elements there are five rules. (c) Over a field with two elements there are no `m` and bijections
`β_k` from the `m × k` matrices to the subspaces of `K^k` with `β_l(BQ) = {q : Qq ∈ β_k(B)}`. -/
theorem solution (K : Type u) [Field K] :
    (∀ n : ℕ, IsRule (K := K) (n := n) fun _ A => LinearMap.ker A.mulVecLin) ∧
    (∀ n : ℕ,
      (∀ W : Submodule K (Fin n → K), ∃ κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k,
        IsRule κ ∧ ∀ k A, (κ k A : Set (Fin k → K)) = {q | A *ᵥ q ∈ W}) ∧
      (∀ κ : ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Sub K k, IsRule κ →
        ∀ W : Submodule K (Fin n → K),
          (∀ k A, (κ k A : Set (Fin k → K)) = {q | A *ᵥ q ∈ W}) ↔ W = κ n 1) ∧
      ∀ k (A : Matrix (Fin n) (Fin k) K),
        (LinearMap.ker A.mulVecLin : Set (Fin k → K)) =
          {q | A *ᵥ q ∈ (⊥ : Submodule K (Fin n → K))}) ∧
    (Nat.card K = 2 →
      Nat.card {κ : ∀ k : ℕ, Matrix (Fin 2) (Fin k) K → Sub K k // IsRule κ} = 5) ∧
    (Nat.card K = 2 →
      ¬ ∃ (m : ℕ) (β : ∀ k : ℕ, Matrix (Fin m) (Fin k) K → Sub K k),
        (∀ k, Function.Bijective (β k)) ∧ IsRule β) := by
  refine ⟨ker_isRule, fun n => ⟨fun W => ⟨ruleOf W, ruleOf_isRule W, fun _ _ => rfl⟩,
    fun κ h W => ?_, fun _ _ => rfl⟩, fun two => ?_, ?_⟩
  · rw [← eq_ruleOf_iff h W]
    exact ⟨fun e => funext fun k => funext fun A => SetLike.coe_injective (e k A),
      fun e k A => e ▸ rfl⟩
  · rw [Nat.card_congr (rulesEquiv 2), card_plane two]
  · rintro two ⟨m, β, bij, -⟩
    exact not_tables two m β bij

end Arche.Lessons.Next.N6Looks.Kernels
