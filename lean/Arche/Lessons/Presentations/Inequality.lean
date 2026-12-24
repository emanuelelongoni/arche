import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

namespace Arche.Lessons.Presentations.Inequality
open Module MonoidAlgebra
noncomputable section

variable (k : Type*) [Field k] (d : ℕ)

/-- Polynomials in `d` variables that do not commute: the words are a basis. -/
abbrev F := MonoidAlgebra k (FreeMonoid (Fin d))

variable {d} in
/-- The length of a word. -/
abbrev len (u : FreeMonoid (Fin d)) : ℕ := u.toList.length

variable {d} in
lemma len_mul (u v : FreeMonoid (Fin d)) : len (u * v) = len u + len v := List.length_append

variable {d} in
lemma len_of (j : Fin d) : len (FreeMonoid.of j) = 1 := rfl

variable {d} in
lemma len_zero {u : FreeMonoid (Fin d)} (h : len u = 0) : u = 1 :=
  FreeMonoid.ext (List.length_eq_zero_iff.mp h)

variable {d} in
lemma len_one {u : FreeMonoid (Fin d)} (h : len u = 1) : ∃ j, u = FreeMonoid.of j := by
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp h
  exact ⟨j, FreeMonoid.ext hj⟩

variable {d} in
/-- A word as an element of the algebra. -/
abbrev word (u : FreeMonoid (Fin d)) : F k d := single u 1

/-- The part `F_n`, spanned by the words of length `n`. -/
def part (n : ℕ) : Submodule k (F k d) := supported k k {u | len u = n}

lemma part_span (n : ℕ) : part k d n = .span k (word k '' {u | len u = n}) :=
  supported_eq_span_single _ _

variable {k d}

lemma word_mem {u : FreeMonoid (Fin d)} {n : ℕ} (h : len u = n) : word k u ∈ part k d n :=
  part_span k d n ▸ Submodule.subset_span ⟨u, h, rfl⟩

lemma part_mul {m n : ℕ} {x y : F k d} (hx : x ∈ part k d m) (hy : y ∈ part k d n) :
    x * y ∈ part k d (m + n) := by
  have : part k d m * part k d n ≤ part k d (m + n) := by
    rw [part_span k d m, part_span k d n, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    have := word_mem (k := k) (u := u * v) (n := m + n) (by
      rw [len_mul, hu, hv])
    simpa [single_mul_single] using this
  exact this (Submodule.mul_mem_mul hx hy)

/-- A homogeneous element of degree `m + 1` is a sum of products `g x_j`. -/
lemma part_succ (m : ℕ) : part k d (m + 1) ≤ part k d m * part k d 1 := by
  rw [part_span k d (m + 1), Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, j, rfl⟩ : ∃ v j, u = v * FreeMonoid.of j := by
    obtain ⟨l⟩ := u
    rcases List.eq_nil_or_concat l with rfl | ⟨v, j, rfl⟩
    · simp [len] at hu
    · exact ⟨.ofList v, j, by ext1; simp⟩
  rw [Set.mem_ofPred, len_mul, len_of, add_left_inj] at hu
  have := Submodule.mul_mem_mul (word_mem (k := k) hu)
    (word_mem (k := k) (len_of j))
  simpa [single_mul_single] using this

/-- `F_n` has the dimension `d ^ n`. -/
lemma words_card (n : ℕ) : Nat.card {u : FreeMonoid (Fin d) | len u = n} = d ^ n := by
  have e : {u : FreeMonoid (Fin d) | len u = n} ≃ List.Vector (Fin d) n :=
    { toFun := fun u => ⟨u.1.toList, u.2⟩
      invFun := fun v => ⟨.ofList v.1, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_vector, Fintype.card_fin]

instance words_finite (n : ℕ) : Finite {u : FreeMonoid (Fin d) | len u = n} :=
  Finite.of_injective (β := List.Vector (Fin d) n) (fun u => ⟨u.1.toList, u.2⟩) fun _ _ h =>
    Subtype.ext (FreeMonoid.ext (congrArg Subtype.val h))

instance (n : ℕ) : FiniteDimensional k (part k d n) :=
  Module.Finite.equiv (supportedEquivFinsupp (R := k) (S := k) _).symm

lemma finrank_part (n : ℕ) : finrank k (part k d n) = d ^ n := by
  have := Fintype.ofFinite {u : FreeMonoid (Fin d) | len u = n}
  rw [part, (supportedEquivFinsupp (R := k) (S := k) {u : FreeMonoid (Fin d) | len u = n}).finrank_eq,
    finrank_finsupp_self, ← Nat.card_eq_fintype_card, words_card]

open Classical in
/-- The homogeneous part of degree `n` of an element. -/
def proj (n : ℕ) : F k d →ₗ[k] F k d where
  toFun x := ofCoeff (x.coeff.filter fun u => len u = n)
  map_add' x y := by simp [Finsupp.filter_add]
  map_smul' c x := by simp [Finsupp.filter_smul]

lemma proj_coeff (n : ℕ) (x : F k d) (u : FreeMonoid (Fin d)) [Decidable (len u = n)] :
    (proj n x).coeff u = if len u = n then x.coeff u else 0 := by
  classical
  change (Finsupp.filter (fun u : FreeMonoid (Fin d) => len u = n) x.coeff) u = _
  rw [Finsupp.filter_apply]
  split_ifs <;> rfl

lemma mem_part {n : ℕ} {x : F k d} : x ∈ part k d n ↔ ∀ u, len u ≠ n → x.coeff u = 0 :=
  mem_supported' ..

lemma proj_mem (n : ℕ) (x : F k d) : proj n x ∈ part k d n := by
  classical
  exact mem_part.mpr fun u hu => by simp [proj_coeff, hu]

lemma proj_same {n : ℕ} {x : F k d} (h : x ∈ part k d n) : proj n x = x := by
  classical
  ext u
  rw [proj_coeff]
  split_ifs with hu
  · rfl
  · exact (mem_part.mp h u hu).symm

lemma proj_other {m n : ℕ} (ne : m ≠ n) {x : F k d} (h : x ∈ part k d m) : proj n x = 0 := by
  classical
  ext u
  rw [proj_coeff]
  split_ifs with hu
  · exact mem_part.mp h u (hu ▸ ne.symm)
  · rfl

section relations
variable {ι : Type*} (f : ι → F k d)

/-- The two-sided ideal generated by the relations. -/
def J : Ideal (F k d) := (TwoSidedIdeal.span (Set.range f)).asIdeal

instance : (J f).IsTwoSided := inferInstanceAs (TwoSidedIdeal.asIdeal _).IsTwoSided

lemma rel_mem (i : ι) : f i ∈ J f :=
  TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨i, rfl⟩)

/-- The algebra `A = F / J`. -/
abbrev A := F k d ⧸ J f

/-- The part `A_n`, the image of `F_n`. -/
def apart (n : ℕ) : Submodule k (A f) :=
  (part k d n).map (Ideal.Quotient.mkₐ k (J f)).toLinearMap

/-- The number `a_n`. -/
def a (n : ℕ) : ℕ := finrank k (apart f n)

/-- The space `J_n = J ∩ F_n`. -/
def Jn (n : ℕ) : Submodule k (F k d) := (J f).restrictScalars k ⊓ part k d n

/-- `J` is spanned by the products `u f v` with words `u`, `v`. -/
lemma J_span {x : F k d} (hx : x ∈ J f) :
    x ∈ Submodule.span k {y | ∃ u i v, y = word k u * f i * word k v} := by
  set S := Submodule.span k {y | ∃ u i v, y = word k u * f i * word k v}
  have left (x y : F k d) (hy : y ∈ S) : x * y ∈ S := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul]; exact add_mem ha hb
    | single w c =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, i, v, rfl⟩ := hy
        have : (single w c : F k d) * (word k u * f i * word k v) =
            c • (word k (w * u) * f i * word k v) := by
          simp only [← mul_assoc, single_mul_single, mul_one, ← smul_mul_assoc, smul_single,
            smul_eq_mul]
        rw [this]
        exact S.smul_mem _ (Submodule.subset_span ⟨_, _, _, rfl⟩)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul e a _ ha => rw [mul_smul_comm]; exact S.smul_mem _ ha
  have right (x y : F k d) (hy : x ∈ S) : x * y ∈ S := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add]; exact add_mem ha hb
    | single w c =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, i, v, rfl⟩ := hy
        have : word k u * f i * word k v * (single w c : F k d) =
            c • (word k u * f i * word k (v * w)) := by
          simp only [mul_assoc, single_mul_single, one_mul, ← mul_smul_comm, smul_single,
            smul_eq_mul, mul_one]
        rw [this]
        exact S.smul_mem _ (Submodule.subset_span ⟨_, _, _, rfl⟩)
      | zero => simp
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
      | smul e a _ ha => rw [smul_mul_assoc]; exact S.smul_mem _ ha
  let I : TwoSidedIdeal (F k d) := .mk' S S.zero_mem S.add_mem S.neg_mem
    (fun {x y} h => left x y h) (fun {x y} h => right x y h)
  have le : TwoSidedIdeal.span (Set.range f) ≤ I := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨i, rfl⟩
    refine (TwoSidedIdeal.mem_mk' ..).mpr (Submodule.subset_span ⟨1, i, 1, ?_⟩)
    simp [word, ← one_def]
  exact (TwoSidedIdeal.mem_mk' ..).mp (le (TwoSidedIdeal.mem_asIdeal.mp hx))

variable {f} {δ : ι → ℕ} (hf : ∀ i, f i ∈ part k d (δ i))

include hf in
/-- The ideal is homogeneous: it contains the homogeneous parts of its elements. -/
lemma J_proj (n : ℕ) {x : F k d} (hx : x ∈ J f) : proj n x ∈ J f := by
  have hs := J_span f hx
  clear hx
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, i, v, rfl⟩ := hy
    have h := part_mul (part_mul (word_mem (k := k) (u := u) rfl) (hf i))
      (word_mem (k := k) (u := v) rfl)
    by_cases e : len u + δ i + len v = n
    · rw [e] at h
      rw [proj_same h]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (rel_mem f i))
    · rw [proj_other e h]; exact zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul e a _ ha => rw [map_smul]; exact ((J f).restrictScalars k).smul_mem _ ha

/-- `F_n = J_n ⊕ B_n`. -/
lemma complement (n : ℕ) : ∃ B : Submodule k (F k d), B ≤ part k d n ∧
    Jn f n ⊔ B = part k d n ∧ Jn f n ⊓ B = ⊥ := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Jn f n)
  refine ⟨C ⊓ part k d n, inf_le_right, ?_, ?_⟩
  · rw [← sup_inf_assoc_of_le C (show Jn f n ≤ part k d n from inf_le_right), hC.sup_eq_top,
      top_inf_eq]
  · rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]

variable (f) in
/-- `B_n`, a complement of `J_n` in `F_n`. -/
def Bn (n : ℕ) : Submodule k (F k d) := (complement (f := f) n).choose

lemma Bn_le (n : ℕ) : Bn f n ≤ part k d n := (complement n).choose_spec.1
lemma Bn_sup (n : ℕ) : Jn f n ⊔ Bn f n = part k d n := (complement n).choose_spec.2.1
lemma Bn_inf (n : ℕ) : Jn f n ⊓ Bn f n = ⊥ := (complement n).choose_spec.2.2

instance (n : ℕ) : FiniteDimensional k (Jn f n) :=
  Submodule.finiteDimensional_of_le (show Jn f n ≤ part k d n from inf_le_right)
instance (n : ℕ) : FiniteDimensional k (Bn f n) := Submodule.finiteDimensional_of_le (Bn_le n)

variable (f) in
/-- `a_n = d ^ n - dim J_n`. -/
lemma dim_add (n : ℕ) : a f n + finrank k (Jn f n) = d ^ n := by
  let g := (Ideal.Quotient.mkₐ k (J f)).toLinearMap.domRestrict (part k d n)
  have r : g.range = apart f n := LinearMap.range_domRestrict _ _
  have ke : g.ker = (Jn f n).comap (part k d n).subtype := by
    ext x
    simp only [g, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, Jn, Submodule.mem_inf, x.2, and_true,
      Submodule.restrictScalars_mem]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h := g.finrank_range_add_finrank_ker
  rwa [r, ke, (Submodule.comapSubtypeEquivOfLe (show Jn f n ≤ part k d n from
    inf_le_right)).finrank_eq, finrank_part] at h

/-- `dim B_n = a_n`. -/
lemma dim_B (n : ℕ) : finrank k (Bn f n) = a f n := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Jn f n) (Bn f n)
  rw [Bn_sup, Bn_inf, finrank_bot, finrank_part] at h
  have := dim_add f n
  omega

/-- Right multiplication by an element. -/
abbrev mulR (y : F k d) : F k d →ₗ[k] F k d := LinearMap.mulRight k y

/-- If `y F_c` lies in `J_m`, then `y F_{c+1}` lies in `J_m F_1`. -/
lemma shift {y : F k d} {c m : ℕ} (h : ∀ g ∈ part k d c, y * g ∈ Jn f m) {z : F k d}
    (hz : z ∈ part k d (c + 1)) : y * z ∈ Jn f m * part k d 1 := by
  have : part k d (c + 1) ≤ (Jn f m * part k d 1).comap (LinearMap.mulLeft k y) :=
    (part_succ c).trans (Submodule.mul_le.mpr fun g hg x hx => by
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
      exact Submodule.mul_mem_mul (h g hg) hx)
  exact this hz

include hf in
/-- Step 1, for one product `u f v` with a word `v` that is not empty. -/
lemma lastLetter {m l : ℕ} (u v : FreeMonoid (Fin d)) (i : ι) (hv : len v = l + 1)
    (e : len u + δ i + l = m) : word k u * f i * word k v ∈ Jn f m * part k d 1 := by
  refine shift (c := l) (fun g hg => ⟨?_, ?_⟩) (word_mem hv)
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (rel_mem f i))
  · have := part_mul (part_mul (word_mem (k := k) (u := u) rfl) (hf i)) hg
    rwa [e] at this

variable (f δ) in
/-- The right-hand side in step 1. -/
def rhs (m : ℕ) : Submodule k (F k d) := Jn f m * part k d 1 ⊔
  ⨆ i : {i // δ i ≤ m + 1}, (Bn f (m + 1 - δ i)).map (mulR (f i))

include hf in
/-- Step 1, for one product `u f`: here `F_{n-i} f = J_{n-i} f + B_{n-i} f`, and `J_{n-i} f` lies in
`J_{n-1} F_1`, since `f` is a sum of products `g x_j`. -/
lemma noLetter (hδ : ∀ i, 2 ≤ δ i) {m : ℕ} (u : FreeMonoid (Fin d)) (i : ι)
    (e : len u + δ i = m + 1) : word k u * f i ∈ rhs f δ m := by
  have hu : word k u ∈ part k d (m + 1 - δ i) := word_mem (by omega)
  rw [← Bn_sup (f := f), Submodule.mem_sup] at hu
  obtain ⟨y, hy, z, hz, e'⟩ := hu
  rw [← e', add_mul]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · obtain ⟨c, hc⟩ : ∃ c, δ i = c + 1 := ⟨δ i - 1, by have := hδ i; omega⟩
    refine shift (c := c) (fun g hg => ⟨Ideal.mul_mem_right _ _ hy.1, ?_⟩) (hc ▸ hf i)
    have := part_mul hy.2 hg
    rwa [show m + 1 - δ i + c = m by omega] at this
  · exact Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ⟨z, hz, rfl⟩

include hf in
/-- Step 1. `J_n = J_{n-1} F_1 + ∑ B_{n-i(f)} f`, where `n = m + 1`. -/
theorem generators (hδ : ∀ i, 2 ≤ δ i) (m : ℕ) : Jn f (m + 1) = rhs f δ m := by
  apply le_antisymm
  · -- the products `u f v` of degree `m + 1` lie on the right
    have key : ∀ x ∈ J f, proj (m + 1) x ∈ rhs f δ m := by
      intro x hx
      have hs := J_span f hx
      clear hx
      induction hs using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul e a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
      | mem y hy =>
        obtain ⟨u, i, v, rfl⟩ := hy
        have h := part_mul (part_mul (word_mem (k := k) (u := u) rfl) (hf i))
          (word_mem (k := k) (u := v) rfl)
        by_cases e : len u + δ i + len v = m + 1
        swap
        · rw [proj_other e h]; exact zero_mem _
        rw [e] at h
        rw [proj_same h]
        rcases hv : len v with _ | l
        · rw [len_zero hv, show word k (1 : FreeMonoid (Fin d)) = 1 from rfl, mul_one]
          exact noLetter hf hδ u i (by omega)
        · exact Submodule.mem_sup_left (lastLetter hf u v i hv (by omega))
    intro x hx
    have := key x hx.1
    rwa [proj_same hx.2] at this
  · refine sup_le (Submodule.mul_le.mpr fun x hx y hy =>
      ⟨Ideal.mul_mem_right _ _ hx.1, part_mul hx.2 hy⟩) (iSup_le ?_)
    rintro ⟨i, hi⟩ _ ⟨z, hz, rfl⟩
    refine ⟨Ideal.mul_mem_left _ _ (rel_mem f i), ?_⟩
    have := part_mul (Bn_le _ hz) (hf i)
    rwa [Nat.sub_add_cancel hi] at this

/-- The dimension of a finite sum of subspaces. -/
lemma finrank_iSup {V κ : Type*} [AddCommGroup V] [Module k V] [Fintype κ]
    (S : κ → Submodule k V) [∀ i, FiniteDimensional k (S i)] :
    finrank k (⨆ i, S i : Submodule k V) ≤ ∑ i, finrank k (S i) := by
  classical
  have : ∀ s : Finset κ, finrank k (s.sup S : Submodule k V) ≤ ∑ i ∈ s, finrank k (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
  rw [← Finset.sup_univ_eq_iSup]
  exact this Finset.univ

/-- `dim J_{n-1} F_1 ≤ d dim J_{n-1}`: the products with the letters span. -/
lemma letters (m : ℕ) : finrank k (Jn f m * part k d 1 : Submodule k (F k d)) ≤
    d * finrank k (Jn f m) := by
  have le : Jn f m * part k d 1 ≤ ⨆ j : Fin d, (Jn f m).map (mulR (word k (.of j))) := by
    rw [Submodule.mul_le]
    intro x hx y hy
    rw [part_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨j, rfl⟩ := len_one hu
      exact Submodule.mem_iSup_of_mem j ⟨x, hx, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul e a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  calc _ ≤ _ := Submodule.finrank_mono le
    _ ≤ _ := finrank_iSup _
    _ ≤ ∑ _j : Fin d, finrank k (Jn f m) := Finset.sum_le_sum fun j _ => Submodule.finrank_map_le _ _
    _ = _ := by simp

include hf in
/-- grp.presentations.inequality.proof (a), Golod and Shafarevich. The number of relations of
degree `i` is `r_i = Nat.card {j // δ j = i}`. -/
theorem recursion (hδ : ∀ i, 2 ≤ δ i) (fin : ∀ n, Finite {i // δ i = n}) (n : ℕ) (hn : 1 ≤ n) :
    (a f n : ℤ) ≥ d * a f (n - 1) -
      ∑ i ∈ Finset.Icc 2 n, (Nat.card {j // δ j = i} : ℤ) * a f (n - i) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e : {i // δ i ≤ m + 1} ≃ Σ l : Finset.Icc 2 (m + 1), {i // δ i = l} :=
    { toFun := fun i => ⟨⟨δ i, Finset.mem_Icc.mpr ⟨hδ i, i.2⟩⟩, i, rfl⟩
      invFun := fun p => ⟨p.2, p.2.2.le.trans (Finset.mem_Icc.mp p.1.2).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨l, hl⟩, ⟨i, hi⟩⟩
        change δ i = l at hi
        subst hi; rfl }
  have : Finite {i // δ i ≤ m + 1} := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite {i // δ i ≤ m + 1}
  have := fun n => Fintype.ofFinite {i // δ i = n}
  have sum : ∑ i : {i // δ i ≤ m + 1}, a f (m + 1 - δ i) =
      ∑ i ∈ Finset.Icc 2 (m + 1), Nat.card {j // δ j = i} * a f (m + 1 - i) := by
    rw [← e.symm.sum_comp, Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.Icc 2 (m + 1))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.card_eq_fintype_card, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i _ => by
      show a f (m + 1 - δ i.1) = _
      rw [i.2]
  have h1 : finrank k (Jn f (m + 1)) ≤ d * finrank k (Jn f m) +
      ∑ i ∈ Finset.Icc 2 (m + 1), Nat.card {j // δ j = i} * a f (m + 1 - i) := by
    have : FiniteDimensional k (Jn f m * part k d 1 : Submodule k (F k d)) :=
      Submodule.finiteDimensional_of_le (S₂ := part k d (m + 1))
        (Submodule.mul_le.mpr fun x hx y hy => part_mul hx.2 hy)
    rw [generators hf hδ m, ← sum]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (add_le_add (letters m) ((finrank_iSup _).trans (Finset.sum_le_sum fun i _ => ?_)))
    exact (Submodule.finrank_map_le _ _).trans (dim_B _).le
  have h2 := dim_add f (m + 1)
  have h3 := dim_add f m
  have h4 : d * a f m + d * finrank k (Jn f m) = d ^ (m + 1) := by rw [← mul_add, h3, pow_succ']
  rw [Nat.add_sub_cancel]
  have h1 := Int.ofNat_le.mpr h1
  have h2 := congrArg (Nat.cast (R := ℤ)) h2
  have h4 := congrArg (Nat.cast (R := ℤ)) h4
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h1 h2 h4
  linarith

/-- The sum of the powers of `2/3` from the exponent `5` on stays below `32/81`. -/
lemma tail (M : ℕ) : ∑ i ∈ Finset.range M, (if 6 ≤ i then ((2 : ℝ) / 3) ^ (i - 1) else 0) ≤
    32 / 81 := by
  have closed (M : ℕ) : ∑ i ∈ Finset.range (M + 6),
      (if 6 ≤ i then ((2 : ℝ) / 3) ^ (i - 1) else 0) = 32 / 81 - 3 * (2 / 3) ^ (M + 5) := by
    induction M with
    | zero => norm_num [Finset.sum_range_succ]
    | succ M ih =>
      rw [show M + 1 + 6 = M + 6 + 1 by ring, Finset.sum_range_succ, ih]
      simp only [show 6 ≤ M + 6 by omega, ite_true, show M + 6 - 1 = M + 5 by omega]
      ring
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show M ≤ M + 6 by omega)) fun i _ _ => ?_).trans ?_
  · split_ifs <;> positivity
  · rw [closed]
    have : (0 : ℝ) ≤ 3 * (2 / 3) ^ (M + 5) := by positivity
    linarith

/-- Step 3, the induction. -/
lemma growthStep (b r : ℕ → ℝ) (d : ℝ) (hd : 2 ≤ d) (pos : ∀ n, 0 ≤ b n)
    (r5 : ∀ i ≤ 5, r i = 0) (r1 : ∀ i, r i ≤ 1)
    (h : ∀ n, b (n + 1) ≥ d * b n - ∑ i ∈ Finset.Icc 2 (n + 1), r i * b (n + 1 - i)) (n : ℕ) :
    b (n + 1) ≥ 3 / 2 * b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have back : ∀ l ≤ n, b (n - l) ≤ (2 / 3) ^ l * b n := by
      intro l
      induction l with
      | zero => simp
      | succ l ihl =>
        intro hl
        have := ih (n - (l + 1)) (by omega)
        rw [show n - (l + 1) + 1 = n - l by omega] at this
        have := ihl (by omega)
        rw [pow_succ]
        linarith
    have sum : ∑ i ∈ Finset.Icc 2 (n + 1), r i * b (n + 1 - i) ≤ 32 / 81 * b n := by
      calc _ ≤ ∑ i ∈ Finset.Icc 2 (n + 1),
            (if 6 ≤ i then ((2 : ℝ) / 3) ^ (i - 1) else 0) * b n := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi := Finset.mem_Icc.mp hi
            split_ifs with h6
            · have := back (i - 1) (by omega)
              rw [show n - (i - 1) = n + 1 - i by omega] at this
              exact (mul_le_of_le_one_left (pos _) (r1 i)).trans this
            · rw [r5 i (by omega)]; simp
        _ ≤ (∑ i ∈ Finset.range (n + 2),
            (if 6 ≤ i then ((2 : ℝ) / 3) ^ (i - 1) else 0)) * b n := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (pos n)
            · intro i hi
              have := Finset.mem_Icc.mp hi
              exact Finset.mem_range.mpr (by omega)
            · intro i _ _; split_ifs <;> positivity
        _ ≤ _ := mul_le_mul_of_nonneg_right (tail _) (pos n)
    have := h n
    have := mul_le_mul_of_nonneg_right hd (pos n)
    have := pos n
    linarith

include hf in
/-- `a_0 = 1`, as the ideal has no elements of degree `0`. -/
lemma a_zero (hδ : ∀ i, 2 ≤ δ i) : a f 0 = 1 := by
  have z : ∀ x ∈ J f, proj 0 x = 0 := by
    intro x hx
    have hs := J_span f hx
    clear hx
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, i, v, rfl⟩ := hy
      have h := part_mul (part_mul (word_mem (k := k) (u := u) rfl) (hf i))
        (word_mem (k := k) (u := v) rfl)
      exact proj_other (by have := hδ i; omega) h
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul e a _ ha => rw [map_smul, ha, smul_zero]
  have : Jn f 0 = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => by
    rw [← proj_same hx.2]; exact z x hx.1
  have h := dim_add f 0
  rwa [this, finrank_bot, add_zero, pow_zero] at h

include hf in
/-- grp.presentations.inequality.proof (b). -/
theorem growth (hd : 2 ≤ d) (hδ : ∀ i, 2 ≤ δ i) (fin : ∀ n, Finite {i // δ i = n})
    (r5 : ∀ i ≤ 5, Nat.card {j // δ j = i} = 0) (r1 : ∀ i, Nat.card {j // δ j = i} ≤ 1) :
    (∀ n, (a f n : ℝ) ≥ (3 / 2) ^ n) ∧ ¬ FiniteDimensional k (A f) := by
  have step := growthStep (fun n => a f n) (fun i => Nat.card {j // δ j = i}) d
    (by exact_mod_cast hd) (fun n => Nat.cast_nonneg _) (fun i hi => by simp [r5 i hi])
    (fun i => by exact_mod_cast r1 i) (fun n => by
      have := recursion hf hδ fin (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this)
  have low : ∀ n, (a f n : ℝ) ≥ (3 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [a_zero hf hδ]
    | succ n ih =>
      have := step n
      rw [pow_succ]
      linarith
  refine ⟨low, fun h => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (finrank k (A f) : ℝ) (show (1 : ℝ) < 3 / 2 by norm_num)
  have : (a f n : ℝ) ≤ finrank k (A f) := by exact_mod_cast Submodule.finrank_le (apart f n)
  have := low n
  linarith

/-- grp.presentations.inequality.proof. Both parts. -/
theorem inequality {k : Type*} [Field k] {d : ℕ} {ι : Type*} (f : ι → F k d) (δ : ι → ℕ)
    (hf : ∀ i, f i ∈ part k d (δ i)) (hδ : ∀ i, 2 ≤ δ i) (fin : ∀ n, Finite {i // δ i = n}) :
    (∀ n ≥ 1, (a f n : ℤ) ≥ d * a f (n - 1) -
      ∑ i ∈ Finset.Icc 2 n, (Nat.card {j // δ j = i} : ℤ) * a f (n - i)) ∧
    (2 ≤ d → (∀ i ≤ 5, Nat.card {j // δ j = i} = 0) → (∀ i, Nat.card {j // δ j = i} ≤ 1) →
      (∀ n, (a f n : ℝ) ≥ (3 / 2) ^ n) ∧ ¬ FiniteDimensional k (A f)) :=
  ⟨recursion hf hδ fin, fun hd => growth hf hd hδ fin⟩

end relations

end
end Arche.Lessons.Presentations.Inequality
