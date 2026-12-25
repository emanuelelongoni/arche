import Mathlib.Basic.Real.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/dimension.yaml` assert. -/

namespace Arche.Drills.Claims.Dimensions

open Module

/-! ### Water in a network of pipes -/

section Pipes

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The flows in a network. `V` is the set of places and `E` the set of pipes. The pipe `e` has the chosen
direction from `s e` to `t e`. A flow gives a real number to each pipe, such that at each place as much
arrives as leaves. -/
def flows (s t : E → V) : Submodule ℝ (E → ℝ) where
  carrier := {f | ∀ v, ∑ e with t e = v, f e = ∑ e with s e = v, f e}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg v
    simp only [Pi.add_apply, Finset.sum_add_distrib, hf v, hg v]
  smul_mem' := by
    intro c f hf v
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf v]

/-- The pieces of a network: places joined by a pipe are identified, and so all places that are joined by a
way along pipes, whatever their directions. -/
abbrev Pieces (s t : E → V) : Type _ := Quot fun a b : V => ∃ e, s e = a ∧ t e = b

/-- The table with a row for each place and a column for each pipe: what arrives minus what leaves. -/
def balance (s t : E → V) : Matrix V E ℝ :=
  Matrix.of fun v e => (if t e = v then 1 else 0) - (if s e = v then 1 else 0)

omit [Fintype V] in
/-- The flows are the kernel of the map that takes the balance at every place. -/
theorem flows_eq_ker (s t : E → V) : flows s t = LinearMap.ker (balance s t).mulVecLin := by
  ext f
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun v => ?_
  simp [balance, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, sub_eq_zero,
    Finset.sum_filter]

/-- The functions on the places that do not change along any pipe are the functions on the pieces. -/
noncomputable def constantOnPieces (s t : E → V) :
    LinearMap.ker (balance s t).transpose.mulVecLin ≃ₗ[ℝ] (Pieces s t → ℝ) :=
  have key : ∀ g : V → ℝ, g ∈ LinearMap.ker (balance s t).transpose.mulVecLin ↔
      ∀ e, g (t e) = g (s e) := fun g => by
    rw [LinearMap.mem_ker, funext_iff]
    refine forall_congr' fun e => ?_
    simp [balance, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  { toFun := fun g => Quot.lift g.1 (by rintro _ _ ⟨e, rfl, rfl⟩; exact ((key _).1 g.2 e).symm)
    invFun := fun h => ⟨fun v => h (Quot.mk _ v), (key _).2 fun e =>
      congrArg h (Quot.sound ⟨e, rfl, rfl⟩).symm⟩
    map_add' := fun g h => by ext ⟨v⟩; rfl
    map_smul' := fun c g => by ext ⟨v⟩; rfl
    left_inv := fun g => rfl
    right_inv := fun h => by ext ⟨v⟩; rfl }

/-- Assignment `pipes`, the formula of its second part, for every finite network. Two places may be joined by
several pipes, a pipe may return to the place where it begins, and there may be several pieces. The
dimension of the space of flows is the number of pipes, minus the number of places, plus the number of
pieces. -/
theorem flows_formula (s t : E → V) :
    finrank ℝ (flows s t) + Fintype.card V = Fintype.card E + Nat.card (Pieces s t) := by
  classical
  have : Finite (Pieces s t) := Quot.finite _
  have : Fintype (Pieces s t) := Fintype.ofFinite _
  have h1 := (balance s t).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (balance s t).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 := (balance s t).rank_transpose
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h3
  rw [← flows_eq_ker, finrank_fintype_fun_eq_card] at h1
  rw [(constantOnPieces s t).finrank_eq, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, h3] at h2
  rw [Nat.card_eq_fintype_card]
  omega

end Pipes

/-- The six pipes of a square with both diagonals: one for each pair of different corners. -/
abbrev SixPipes : Type := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Assignment `pipes`, its note. In a square with both diagonals, which do not meet, there are four places
and six pipes. Let `d` choose a direction for each of them, in any way. Then the space of flows has
dimension `3`: three numbers can be chosen freely. -/
theorem square_with_diagonals (d : SixPipes → Bool) :
    Fintype.card SixPipes = 6 ∧
    finrank ℝ (flows (fun e : SixPipes => if d e then e.1.1 else e.1.2)
      (fun e : SixPipes => if d e then e.1.2 else e.1.1)) = 3 := by
  have h6 : Fintype.card SixPipes = 6 := by decide
  refine ⟨h6, ?_⟩
  have h := flows_formula (fun e : SixPipes => if d e then e.1.1 else e.1.2)
    (fun e : SixPipes => if d e then e.1.2 else e.1.1)
  have one : Nat.card (Pieces (fun e : SixPipes => if d e then e.1.1 else e.1.2)
      (fun e : SixPipes => if d e then e.1.2 else e.1.1)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨Quot.mk _ 0⟩⟩
    have lt : ∀ a b : Fin 4, a < b →
        (Quot.mk _ a : Pieces (fun e : SixPipes => if d e then e.1.1 else e.1.2)
          (fun e : SixPipes => if d e then e.1.2 else e.1.1)) = Quot.mk _ b := by
      intro a b hab
      by_cases hd : d ⟨(a, b), hab⟩ = true
      · exact Quot.sound ⟨⟨(a, b), hab⟩, by simp [hd], by simp [hd]⟩
      · exact (Quot.sound ⟨⟨(a, b), hab⟩, by simp [hd], by simp [hd]⟩).symm
    rintro ⟨a⟩ ⟨b⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact lt a b hab
    · rfl
    · exact (lt b a hab).symm
  rw [one, h6, Fintype.card_fin] at h
  omega

/-! ### Sets and spaces, side by side -/

section Subspaces

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

/-- A subspace of dimension `k`, together with an independent list of `k` vectors in it, is the same as an
independent list of `k` vectors: the subspace is what the list reaches. -/
noncomputable def listsBySpan (k : ℕ) :
    (Σ W : {W : Submodule K V // finrank K W = k}, {s : Fin k → W.1 // LinearIndependent K s}) ≃
      {s : Fin k → V // LinearIndependent K s} :=
  Equiv.ofBijective
    (fun p => ⟨fun i => (p.2.1 i : V), p.2.2.map' _ (Submodule.ker_subtype _)⟩) <| by
    constructor
    · have reach : ∀ (W : Submodule K V), finrank K W = k → ∀ s : Fin k → W,
          LinearIndependent K s → Submodule.span K (Set.range fun i => (s i : V)) = W := by
        intro W hW s hs
        refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
        · rintro _ ⟨i, rfl⟩
          exact (s i).2
        · rw [hW]
          exact (finrank_span_eq_card (hs.map' _ (Submodule.ker_subtype W))).trans
            (Fintype.card_fin k)
      rintro ⟨⟨W, hW⟩, s, hs⟩ ⟨⟨W', hW'⟩, s', hs'⟩ h
      have h : (fun i => (s i : V)) = fun i => (s' i : V) := congrArg Subtype.val h
      obtain rfl : W = W' := by rw [← reach W hW s hs, h, reach W' hW' s' hs']
      obtain rfl : s = s' := funext fun i => Subtype.ext (congrFun h i)
      rfl
    · rintro ⟨s, hs⟩
      exact ⟨⟨⟨Submodule.span K (Set.range s), by simpa using finrank_span_eq_card hs⟩,
        ⟨_, linearIndependent_span hs⟩⟩, rfl⟩

/-- Assignment `sets-and-spaces`, the count of its second part. Let the field have `q` elements and the space
the dimension `n`, and let `k ≤ n`. The number of the subspaces of dimension `k`, times
`(q^k - 1)(q^k - q)…(q^k - q^(k-1))`, is `(q^n - 1)(q^n - q)…(q^n - q^(k-1))`. Both sides count the
independent lists of `k` vectors. -/
theorem count_subspaces {k : ℕ} (hk : k ≤ finrank K V) :
    Nat.card {W : Submodule K V // finrank K W = k} *
        ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ (i : ℕ)) =
      ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ (i : ℕ)) := by
  classical
  have : Fintype {W : Submodule K V // finrank K W = k} := Fintype.ofFinite _
  rw [← card_linearIndependent hk, ← Nat.card_congr (listsBySpan k), Nat.card_sigma,
    Finset.sum_congr rfl fun W _ => (card_linearIndependent (K := K) (V := W.1) W.2.ge).trans
      (by rw [W.2])]
  simp [Nat.card_eq_fintype_card]

/-- Assignment `sets-and-spaces`, its note. Over a field with two elements a space of dimension `3` has `7`
subspaces of dimension `1` and `7` of dimension `2`. A space of dimension `4` has `35` of dimension `2`. -/
theorem two_elements (h2 : Fintype.card K = 2) :
    (finrank K V = 3 → Nat.card {W : Submodule K V // finrank K W = 1} = 7 ∧
      Nat.card {W : Submodule K V // finrank K W = 2} = 7) ∧
    (finrank K V = 4 → Nat.card {W : Submodule K V // finrank K W = 2} = 35) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · have := count_subspaces (K := K) (V := V) (k := 1) (by omega)
    simpa [h, h2] using this
  · have := count_subspaces (K := K) (V := V) (k := 2) (by omega)
    simp [h, h2, Fin.prod_univ_two] at this
    omega
  · have := count_subspaces (K := K) (V := V) (k := 2) (by omega)
    simp [h, h2, Fin.prod_univ_two] at this
    omega

end Subspaces

/-! ### Messages that repair themselves -/

/-- The lists of `n` digits, each `0` or `1`. `hammingDist x y` is the number of places at which `x` and `y`
differ. -/
abbrev Lists (n : ℕ) : Type := Fin n → ZMod 2

/-- One wrong digit can be repaired: no list can come from two different messages, if at most one digit of
each was changed. -/
def Repairs {n : ℕ} (C : Set (Lists n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ x, hammingDist x a ≤ 1 → hammingDist x b ≤ 1 → a = b

/-- Assignment `errors`, the second property of its first part. One wrong digit can always be repaired if and
only if any two different messages differ in at least `3` places. -/
theorem repairs_iff {n : ℕ} (C : Set (Lists n)) :
    Repairs C ↔ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ hammingDist a b := by
  constructor
  · intro h a ha b hb hab
    by_contra hlt
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    refine hab (h a ha b hb (Function.update a i (b i)) ?_ ?_)
    · refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans (Finset.card_singleton i).le
      by_contra hne
      simp_all
    · have hsub : (Finset.univ.filter fun j => Function.update a i (b i) j ≠ b j) ⊆
          (Finset.univ.filter fun j => a j ≠ b j).erase i := fun j hj => by
        by_cases hji : j = i
        · subst hji
          simp at hj
        · simpa [hji] using hj
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simpa using hi)] at hc
      change _ ≤ hammingDist a b - 1 at hc
      change hammingDist _ _ ≤ _ at hc
      omega
  · intro h a ha b hb x hxa hxb
    by_contra hab
    have h3 := h a ha b hb hab
    have := hammingDist_triangle_left a b x
    omega

/-- The list with one digit changed, or with none. -/
def disturb {n : ℕ} (a : Lists n) : Option (Fin n) → Lists n
  | none => a
  | some i => a + Pi.single i 1

theorem disturb_near {n : ℕ} (a : Lists n) (o : Option (Fin n)) : hammingDist (disturb a o) a ≤ 1 := by
  cases o with
  | none => simp [disturb]
  | some i =>
    refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans (Finset.card_singleton i).le
    by_contra hne
    simp_all [disturb]

/-- Assignment `errors`, the bound by counting. If one wrong digit can be repaired, then the number of
messages, times `n + 1`, is at most the number `2 ^ n` of all lists. The messages need not form a
subspace. -/
theorem repairs_bound {n : ℕ} (C : Finset (Lists n)) (h : Repairs (C : Set (Lists n))) :
    C.card * (n + 1) ≤ 2 ^ n := by
  have inj : Function.Injective fun p : C × Option (Fin n) => disturb p.1.1 p.2 := by
    rintro ⟨⟨a, ha⟩, o⟩ ⟨⟨b, hb⟩, o'⟩ hab
    have hab : disturb a o = disturb b o' := hab
    obtain rfl := h a ha b hb _ (disturb_near a o) (hab ▸ disturb_near b o')
    have : o = o' := by
      cases o with
      | none => cases o' with
        | none => rfl
        | some j => simp [disturb] at hab
      | some i => cases o' with
        | none => simp [disturb] at hab
        | some j =>
          have hij := congrFun (add_left_cancel hab) i
          by_contra hne
          have : i ≠ j := fun e => hne (e ▸ rfl)
          simp [Pi.single_eq_of_ne this] at hij
    rw [this]
  simpa using Fintype.card_le_of_injective _ inj

/-- If the combinations of the rows of a table are, except for the zero combination, lists with at least
three digits `1`, then they form a subspace that repairs one wrong digit, and its dimension is the number of
rows. -/
theorem subspace_of_rows {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (h : ∀ x : Fin k → ZMod 2, x ≠ 0 → 3 ≤ hammingNorm (Matrix.vecMul x G)) :
    ∃ W : Submodule (ZMod 2) (Lists n), finrank (ZMod 2) W = k ∧ Repairs (W : Set (Lists n)) := by
  have hi : Function.Injective G.vecMulLinear := (injective_iff_map_eq_zero _).2 fun x hx => by
    by_contra h0
    have h3 := h x h0
    rw [show Matrix.vecMul x G = 0 from hx, hammingNorm_zero] at h3
    omega
  refine ⟨LinearMap.range G.vecMulLinear, by simp [LinearMap.finrank_range_of_inj hi],
    (repairs_iff _).2 ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  rw [hammingDist_eq_hammingNorm, ← map_neg, ← map_add]
  exact h _ fun e => hxy (congrArg _ (neg_add_eq_zero.1 e))

theorem finrank_le_of_repairs {n d : ℕ} (hd : 2 ^ n < 2 ^ (d + 1) * (n + 1))
    (W : Submodule (ZMod 2) (Lists n)) (h : Repairs (W : Set (Lists n))) :
    finrank (ZMod 2) W ≤ d := by
  classical
  have hb := repairs_bound (W : Set (Lists n)).toFinset (by simpa using h)
  have hc : (W : Set (Lists n)).toFinset.card = 2 ^ finrank (ZMod 2) W := by
    rw [Set.toFinset_card]
    simpa using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [hc] at hb
  by_contra hlt
  have : 2 ^ (d + 1) ≤ 2 ^ finrank (ZMod 2) W := Nat.pow_le_pow_right two_pos (by omega)
  have := Nat.mul_le_mul_right (n + 1) this
  omega

/-- `d` is the greatest dimension of a subspace of the lists of length `n` that repairs one wrong digit. -/
def Greatest (n d : ℕ) : Prop :=
  IsGreatest {d | ∃ W : Submodule (ZMod 2) (Lists n),
    finrank (ZMod 2) W = d ∧ Repairs (W : Set (Lists n))} d

theorem greatest_of_rows {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (h : ∀ x : Fin k → ZMod 2, x ≠ 0 → 3 ≤ hammingNorm (Matrix.vecMul x G))
    (hd : 2 ^ n < 2 ^ (k + 1) * (n + 1)) : Greatest n k := by
  refine ⟨subspace_of_rows G h, ?_⟩
  rintro _ ⟨W, rfl, hW⟩
  exact finrank_le_of_repairs hd W hW

/-- Assignment `errors`, its fourth part. If one wrong digit is to be repaired, the greatest dimension of a
subspace is `1, 1, 2, 3, 4` for the lengths `3, 4, 5, 6, 7`. -/
theorem greatest_dimensions :
    Greatest 3 1 ∧ Greatest 4 1 ∧ Greatest 5 2 ∧ Greatest 6 3 ∧ Greatest 7 4 :=
  ⟨greatest_of_rows !![1, 1, 1] (by decide) (by norm_num),
    greatest_of_rows !![1, 1, 1, 0] (by decide) (by norm_num),
    greatest_of_rows !![1, 0, 1, 1, 0; 0, 1, 1, 0, 1] (by decide) (by norm_num),
    greatest_of_rows !![1, 0, 0, 1, 1, 0; 0, 1, 0, 1, 0, 1; 0, 0, 1, 0, 1, 1]
      (by decide) (by norm_num),
    greatest_of_rows !![1, 0, 0, 0, 1, 1, 0; 0, 1, 0, 0, 1, 0, 1; 0, 0, 1, 0, 0, 1, 1;
      0, 0, 0, 1, 1, 1, 1] (by decide) (by norm_num)⟩

/-- Assignment `errors`, its note, in terms of the places at which two lists differ. Among the lists of
length `7` there is a subspace of dimension `4` in which any two different lists differ in at least `3`
places. No subspace with this property has a greater dimension, and no set of lists with this property,
subspace or not, has more than `16` members. -/
theorem length_seven :
    (∃ W : Submodule (ZMod 2) (Lists 7), finrank (ZMod 2) W = 4 ∧
      ∀ a ∈ W, ∀ b ∈ W, a ≠ b → 3 ≤ hammingDist a b) ∧
    (∀ W : Submodule (ZMod 2) (Lists 7), (∀ a ∈ W, ∀ b ∈ W, a ≠ b → 3 ≤ hammingDist a b) →
      finrank (ZMod 2) W ≤ 4) ∧
    ∀ C : Finset (Lists 7), (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ hammingDist a b) → C.card ≤ 16 := by
  obtain ⟨⟨W, hW, hr⟩, hmax⟩ := greatest_dimensions.2.2.2.2
  refine ⟨⟨W, hW, (repairs_iff _).1 hr⟩, fun W h => hmax ⟨W, rfl, (repairs_iff _).2 h⟩,
    fun C h => ?_⟩
  have := repairs_bound C ((repairs_iff _).2 (by simpa using h))
  omega

end Arche.Drills.Claims.Dimensions
