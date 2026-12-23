import Arche.Lessons.Presentations.Inequality
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Presentations.Golod
open MonoidAlgebra Inequality

section relations
variable {k : Type*} [Field k] {d : ℕ}

lemma supp_mul {S T U : Set (FreeMonoid (Fin d))} (h : ∀ u ∈ S, ∀ v ∈ T, u * v ∈ U)
    {x y : F k d} (hx : x ∈ supported k k S) (hy : y ∈ supported k k T) :
    x * y ∈ supported k k U := by
  have : supported k k S * supported k k T ≤ supported k k U := by
    rw [supported_eq_span_single k S, supported_eq_span_single k T, supported_eq_span_single k U,
      Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, h u hu v hv, by simp [single_mul_single]⟩
  exact this (Submodule.mul_mem_mul hx hy)

variable (k d) in
/-- The combinations of words whose lengths lie between `a` and `b`. -/
def btw (a b : ℕ) : Submodule k (F k d) := supported k k {u | a ≤ len u ∧ len u ≤ b}

variable (k d) in
/-- The elements without constant term. -/
def plus : Submodule k (F k d) := supported k k {u | 1 ≤ len u}

lemma mem_plus {x : F k d} : x ∈ plus k d ↔ x.coeff 1 = 0 := by
  rw [plus, mem_supported']
  constructor
  · intro h; exact h 1 (by simp)
  · intro h u hu
    rwa [len_zero (u := u) (by simpa using hu)]

lemma btw_pow {x : F k d} {m : ℕ} (hx : x ∈ btw k d 1 m) (n : ℕ) :
    x ^ n ∈ btw k d n (n * m) := by
  induction n with
  | zero =>
    rw [btw, supported_eq_span_single]
    exact Submodule.subset_span ⟨1, by simp, rfl⟩
  | succ n ih =>
    rw [pow_succ]
    refine supp_mul ?_ ih hx
    rintro u ⟨h1, h2⟩ v ⟨h3, h4⟩
    rw [Set.mem_ofPred, len_mul]
    exact ⟨by omega, by rw [add_mul]; omega⟩

/-- An element is the sum of its homogeneous parts. -/
lemma sum_proj {x : F k d} {a b : ℕ} (hx : x ∈ btw k d a b) :
    x = ∑ n ∈ Finset.range (b + 1), proj n x := by
  ext u
  rw [coeff_sum, sum_apply]
  simp only [proj_coeff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (mem_supported' ..).mp hx u fun hu => h (Finset.mem_range.mpr (by have := hu.2; omega))

lemma proj_out {x : F k d} {a b n : ℕ} (hx : x ∈ btw k d a b) (h : proj n x ≠ 0) :
    a ≤ n ∧ n ≤ b := by
  by_contra H
  apply h
  ext u
  rw [proj_coeff]
  split_ifs with hu
  · subst hu; exact (mem_supported' ..).mp hx u H
  · rfl

/-- The largest degree `m_j` of a word in an element, and at least `1`. -/
def top (x : F k d) : ℕ := max 1 (x.coeff.support.sup len)

lemma mem_btw {x : F k d} (hx : x ∈ plus k d) : x ∈ btw k d 1 (top x) := by
  intro u hu
  exact ⟨hx hu, (Finset.le_sup (f := len) hu).trans (le_max_right _ _)⟩

instance : Countable (FreeMonoid (Fin d)) :=
  Function.Injective.countable (f := fun u : FreeMonoid (Fin d) => u.toList)
    fun _ _ h => FreeMonoid.ext h

instance [Countable k] : Countable (F k d) := coeffEquiv.countable_iff.mpr inferInstance

/-- The exponents `N_j`. -/
def N (u : ℕ → F k d) : ℕ → ℕ
  | 0 => 6
  | j + 1 => N u j * top (u j) + 1

lemma N_step (u : ℕ → F k d) {i j : ℕ} (h : i < j) : N u i * top (u i) < N u j := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.lt_succ_self _
  | succ j _ ih =>
    exact ih.trans (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (le_max_left 1 _)))

lemma N_six (u : ℕ → F k d) (j : ℕ) : 6 ≤ N u j := by
  rcases j with _ | j
  · exact le_rfl
  · have h : N u 0 * top (u 0) < N u (j + 1) := N_step u (Nat.succ_pos j)
    have : 6 * 1 ≤ N u 0 * top (u 0) := Nat.mul_le_mul le_rfl (le_max_left 1 _)
    have : N u 0 = 6 := rfl
    omega

variable (k d) in
/-- Step 1. Homogeneous relations of degrees at least `6`, at most one of each degree, such that a
power of each element without constant term lies in the ideal. -/
theorem relations [Countable k] : ∃ (ι : Type) (f : ι → F k d) (δ : ι → ℕ),
    (∀ i, f i ∈ part k d (δ i)) ∧ (∀ i, 6 ≤ δ i) ∧ Function.Injective δ ∧
    ∀ v ∈ plus k d, ∃ n, v ^ n ∈ J f := by
  obtain ⟨u, hu⟩ := exists_surjective_nat (plus k d)
  let w : ℕ → F k d := fun j => u j
  have pw (j : ℕ) : w j ^ N w j ∈ btw k d (N w j) (N w j * top (w j)) :=
    btw_pow (mem_btw (u j).2) _
  let ι := {q : ℕ × ℕ // proj q.2 (w q.1 ^ N w q.1) ≠ 0}
  refine ⟨ι, fun q => proj q.1.2 (w q.1.1 ^ N w q.1.1), fun q => q.1.2, fun q => proj_mem _ _,
    fun q => (N_six w _).trans (proj_out (pw _) q.2).1, ?_, ?_⟩
  · -- for different `j` the degrees are different
    rintro ⟨⟨i, n⟩, hi⟩ ⟨⟨j, n'⟩, hj⟩ (rfl : n = n')
    have h1 := proj_out (pw i) hi
    have h2 := proj_out (pw j) hj
    rcases lt_trichotomy i j with h | rfl | h
    · have := N_step w h; simp only at h1 h2; omega
    · rfl
    · have := N_step w h; simp only at h1 h2; omega
  · intro v hv
    obtain ⟨j, hj⟩ := hu ⟨v, hv⟩
    have e : w j = v := congrArg Subtype.val hj
    refine ⟨N w j, ?_⟩
    rw [← e, sum_proj (pw j)]
    refine sum_mem fun n _ => ?_
    by_cases h : proj n (w j ^ N w j) = 0
    · rw [h]; exact zero_mem _
    · exact rel_mem (fun q : ι => proj q.1.2 (w q.1.1 ^ N w q.1.1)) ⟨(j, n), h⟩

end relations

section group
variable {p : ℕ} [Fact p.Prime] {d : ℕ} {ι : Type} (f : ι → F (ZMod p) d)

/-- The image in `A` of an element of `F`. -/
abbrev mk (x : F (ZMod p) d) : A f := Ideal.Quotient.mk (J f) x

/-- The invertible elements `1 + u` of `A`, where `u` comes from an element without constant
term. -/
def one_plus : Submonoid (A f)ˣ where
  carrier := {v | ∃ w ∈ plus (ZMod p) d, (v : A f) = 1 + mk f w}
  one_mem' := ⟨0, zero_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    have hxy : x * y ∈ plus (ZMod p) d := supp_mul (fun u (hu : 1 ≤ len u) v (hv : 1 ≤ len v) => by
      rw [Set.mem_ofPred, len_mul]; omega) hx hy
    refine ⟨x + y + x * y, add_mem (add_mem hx hy) hxy, ?_⟩
    rw [Units.val_mul, ha, hb]
    simp only [mk, map_add, map_mul]
    noncomm_ring

variable {f} (nil : ∀ v ∈ plus (ZMod p) d, ∃ n, v ^ n ∈ J f) [Nontrivial (A f)]

include nil in
/-- `(1 + u) ^ (p ^ e) = 1 + u ^ (p ^ e) = 1` for large `e`. -/
lemma torsion (v : (A f)ˣ) (hv : v ∈ one_plus f) : ∃ e, v ^ p ^ e = 1 := by
  obtain ⟨w, hw, h⟩ := hv
  obtain ⟨n, hn⟩ := nil w hw
  have : CharP (A f) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (A f)).injective p
  have z : mk f w ^ p ^ n = 0 := by
    refine pow_eq_zero_of_le (m := n) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le ?_
    rw [mk, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  refine ⟨n, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, h, add_pow_char_pow_of_commute (p := p) (h := Commute.one_left (mk f w)), z]
  simp

/-- A letter. -/
abbrev x (i : Fin d) : F (ZMod p) d := word (ZMod p) (.of i)

lemma x_plus (i : Fin d) : (x i : F (ZMod p) d) ∈ plus (ZMod p) d :=
  supported_mono (fun _ hu => (Eq.ge hu : _)) (word_mem (k := ZMod p) (len_of i))

include nil in
omit [Nontrivial (A f)] in
/-- The elements `1 + x_i` are invertible. -/
lemma gens : ∃ g : Fin d → (A f)ˣ, ∀ i, (g i : A f) = 1 + mk f (x i) := by
  have : ∀ i, IsUnit (1 + mk f (x i)) := fun i => by
    obtain ⟨n, hn⟩ := nil _ (x_plus i)
    exact IsNilpotent.isUnit_one_add ⟨n, by
      rw [mk, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  exact ⟨fun i => (this i).unit, fun i => rfl⟩

variable (g : Fin d → (A f)ˣ) (hg : ∀ i, (g i : A f) = 1 + mk f (x i))

include nil hg in
/-- The elements `1 + u` form a group that contains `G`. -/
lemma le_plus (v : (A f)ˣ) (hv : v ∈ Subgroup.closure (Set.range g)) : v ∈ one_plus f := by
  induction hv using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨x i, x_plus i, hg i⟩
  | one => exact one_mem _
  | mul _ _ _ _ ha hb => exact mul_mem ha hb
  | inv v _ hv =>
    obtain ⟨e, he⟩ := torsion nil v hv
    have : v⁻¹ = v ^ (p ^ e - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel
        (Nat.pow_pos (Fact.out : p.Prime).pos), he]
    rw [this]
    exact pow_mem hv _

include hg in
omit [Nontrivial (A f)] in
/-- If `G` is finite, its span is all of `A`. -/
lemma infinite (inf : ¬ FiniteDimensional (ZMod p) (A f)) :
    Infinite (Subgroup.closure (Set.range g)) := by
  by_contra fin
  rw [not_infinite_iff_finite] at fin
  set G := Subgroup.closure (Set.range g)
  let E : Set (A f) := Set.range fun v : G => (v.1 : A f)
  let S : Submodule (ZMod p) (A f) := Submodule.span (ZMod p) E
  have one : (1 : A f) ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have mul : S * S ≤ S := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, rfl⟩
  have letter (i : Fin d) : mk f (x i) ∈ S := by
    have : mk f (x i) = (g i : A f) - 1 := by rw [hg]; simp
    rw [this]
    exact sub_mem (Submodule.subset_span ⟨⟨g i, Subgroup.subset_closure ⟨i, rfl⟩⟩, rfl⟩) one
  have words (u : FreeMonoid (Fin d)) : mk f (word (ZMod p) u) ∈ S := by
    induction u using FreeMonoid.inductionOn with
    | one => exact one
    | of i => exact letter i
    | mul a b ha hb =>
      have : mk f (word (ZMod p) (a * b)) = mk f (word (ZMod p) a) * mk f (word (ZMod p) b) := by
        rw [mk, ← map_mul]; simp [single_mul_single]
      rw [this]
      exact mul (Submodule.mul_mem_mul ha hb)
  have all : S = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single u c =>
      have : Ideal.Quotient.mk (J f) (single u c) = c • mk f (word (ZMod p) u) := by
        have h := map_smul (Ideal.Quotient.mkₐ (ZMod p) (J f)) c (word (ZMod p) u)
        simpa using h
      rw [this]
      exact S.smul_mem _ (words u)
  exact inf ⟨by
    rw [← all]; exact Submodule.fg_span (Set.finite_range _)⟩

/-- The elements with words of length more than `n` only, a two-sided ideal. -/
def high (p d n : ℕ) [Fact p.Prime] : TwoSidedIdeal (F (ZMod p) d) :=
  .mk' (supported (ZMod p) (ZMod p) {u : FreeMonoid (Fin d) | n < len u})
    (zero_mem _) (add_mem) (neg_mem)
    (fun {a b} h => supp_mul (S := Set.univ) (T := {u | n < len u}) (U := {u | n < len u})
      (fun u _ v (hv : n < len v) => by rw [Set.mem_ofPred, len_mul]; omega)
      (fun _ _ => trivial) h)
    (fun {a b} h => supp_mul (S := {u | n < len u}) (T := Set.univ) (U := {u | n < len u})
      (fun u (hu : n < len u) v _ => by rw [Set.mem_ofPred, len_mul]; omega)
      h (fun _ _ => trivial))

lemma mem_high {n : ℕ} {y : F (ZMod p) d} : y ∈ high p d n ↔
    y ∈ supported (ZMod p) (ZMod p) {u : FreeMonoid (Fin d) | n < len u} :=
  TwoSidedIdeal.mem_mk' ..

omit [Nontrivial (A f)] in
/-- The remark: the quotients of `A` by the parts of large degree are finite rings, and they separate
the elements of `A`. -/
theorem separated {δ : ι → ℕ} (hf : ∀ i, f i ∈ part (ZMod p) d (δ i)) (v : (A f)ˣ) (hv : v ≠ 1) :
    ∃ (Q : Type) (_ : Ring Q) (_ : Finite Q) (r : (A f)ˣ →* Qˣ), r v ≠ 1 := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((v : A f) - 1)
  have hwJ : w ∉ J f := fun h => hv (Units.ext (sub_eq_zero.mp
    (hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))))
  -- a degree `n` in which `u` has a part that is not `0`
  obtain ⟨n, hn⟩ : ∃ n, proj n w ∉ J f := by
    by_contra! h
    have hb : w ∈ btw (ZMod p) d 0 (w.coeff.support.sup len) :=
      fun u hu => ⟨Nat.zero_le _, Finset.le_sup (f := len) hu⟩
    exact hwJ (by rw [sum_proj hb]; exact sum_mem fun n _ => h n)
  let T : TwoSidedIdeal (F (ZMod p) d) := TwoSidedIdeal.span (Set.range f) ⊔ high p d n
  let I : Ideal (F (ZMod p) d) := T.asIdeal
  have le : J f ≤ I := fun y hy => TwoSidedIdeal.mem_asIdeal.mpr
    ((le_sup_left : _ ≤ T) (TwoSidedIdeal.mem_asIdeal.mp hy))
  have le' : ∀ y ∈ supported (ZMod p) (ZMod p) {u : FreeMonoid (Fin d) | n < len u}, y ∈ I :=
    fun y hy => TwoSidedIdeal.mem_asIdeal.mpr
      ((le_sup_right : high p d n ≤ T) (mem_high.mpr hy))
  -- the quotient is finite, as finitely many words span it
  have fin : Finite (F (ZMod p) d ⧸ I) := by
    have sf : {u : FreeMonoid (Fin d) | len u ≤ n}.Finite := by
      have : {u : FreeMonoid (Fin d) | len u ≤ n} ⊆ ⋃ m ∈ Finset.range (n + 1), {u | len u = m} :=
        fun u hu => Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le hu))) rfl
      exact (Set.Finite.biUnion (Finset.finite_toSet _) fun m _ =>
        Set.toFinite {u : FreeMonoid (Fin d) | len u = m}).subset this
    have : Module.Finite (ZMod p) (F (ZMod p) d ⧸ I) := ⟨by
      have : (⊤ : Submodule (ZMod p) (F (ZMod p) d ⧸ I)) = Submodule.span (ZMod p)
          ((fun u => Ideal.Quotient.mk I (word (ZMod p) u)) '' {u | len u ≤ n}) := by
        symm
        refine Submodule.eq_top_iff'.mpr fun y => ?_
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | single u c =>
          have e : Ideal.Quotient.mk I (single u c) = c • Ideal.Quotient.mk I (word (ZMod p) u) := by
            have h := map_smul (Ideal.Quotient.mkₐ (ZMod p) I) c (word (ZMod p) u)
            simpa using h
          rw [e]
          refine Submodule.smul_mem _ _ ?_
          by_cases h : len u ≤ n
          · exact Submodule.subset_span ⟨u, h, rfl⟩
          · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le' _ (by
              rw [supported_eq_span_single]
              exact Submodule.subset_span ⟨u, not_le.mp h, rfl⟩))]
            exact zero_mem _
      rw [this]
      exact Submodule.fg_span (sf.image _)⟩
    exact Module.finite_of_finite (ZMod p)
  refine ⟨_, inferInstance, fin, Units.map (Ideal.Quotient.factor le).toMonoidHom, fun h => ?_⟩
  have h1 : Ideal.Quotient.factor le (v : A f) = 1 := congrArg Units.val h
  have h2 : Ideal.Quotient.mk I w = 0 := by
    have : Ideal.Quotient.factor le (Ideal.Quotient.mk (J f) w) = 0 := by
      rw [hw, map_sub, h1, map_one, sub_self]
    simpa using this
  -- `w = y + z` with `y` in `J` and `z` of degree more than `n`
  have h3 : w ∈ T := TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  obtain ⟨y, hy, z, hz, e⟩ := TwoSidedIdeal.mem_sup.mp h3
  have pz : proj n z = 0 := by
    ext u
    rw [proj_coeff]
    split_ifs with hu
    · exact (mem_supported' ..).mp (mem_high.mp hz) u (by rw [Set.mem_ofPred, hu]; exact lt_irrefl _)
    · rfl
  apply hn
  rw [← e, map_add, pz, add_zero]
  exact J_proj hf n (TwoSidedIdeal.mem_asIdeal.mpr hy)

end group

/-- grp.free.golod-infinite-p-groups.proof. The last statement is the remark on residual
finiteness. -/
theorem golod (p : ℕ) (pp : p.Prime) (d : ℕ) (hd : 2 ≤ d) :
    ∃ (G : Type) (_ : Group G), Infinite G ∧
      (∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤) ∧
      (∀ x : G, ∃ e, orderOf x = p ^ e) ∧
      ∀ x : G, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (r : G →* Q), r x ≠ 1 := by
  have : Fact p.Prime := ⟨pp⟩
  -- Step 1
  obtain ⟨ι, f, δ, hf, h6, inj, nil⟩ := relations (ZMod p) d
  have sub (n) : Subsingleton {i // δ i = n} :=
    ⟨fun a b => Subtype.ext (inj (a.2.trans b.2.symm))⟩
  -- Step 2
  have inf := (growth hf hd (fun i => (by omega : 2 ≤ 6).trans (h6 i)) (fun n => inferInstance)
    (fun i hi => by
      have : IsEmpty {j // δ j = i} := ⟨fun j => by have := h6 j; have := j.2; omega⟩
      simp)
    (fun i => Finite.card_le_one_iff_subsingleton.mpr (sub i))).2
  have : Nontrivial (A f) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact inf inferInstance
  -- Step 3
  obtain ⟨g, hg⟩ := gens nil
  refine ⟨Subgroup.closure (Set.range g), inferInstance, infinite g hg inf,
    ⟨fun i => ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩⟩, ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · have := Subgroup.closure_closure_coe_preimage (k := Set.range g)
    convert this
    ext ⟨y, hy⟩
    simp [Subtype.ext_iff]
  · obtain ⟨e, he⟩ := torsion nil x.1 (le_plus nil g hg x.1 x.2)
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow pp).mp
      (orderOf_dvd_of_pow_eq_one (x := x) (n := p ^ e) (Subtype.ext he))
    exact ⟨m, hm⟩
  · obtain ⟨Q, _, _, r, hr⟩ := separated hf x.1 (fun h => hx (Subtype.ext h))
    exact ⟨Qˣ, inferInstance, inferInstance, r.comp (Subgroup.subtype _), hr⟩

end Arche.Lessons.Presentations.Golod
