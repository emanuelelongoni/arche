import Arche.Lessons.First.W4Topology.CountableComplements
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/opens.yaml` assert. -/

namespace Arche.Drills.Claims.Opens

open Set Topology

/-! ### One digit a day -/

/-- The infinite sequences of zeros and ones. The digit `d₁` of the text is `x 0`. -/
abbrev M : Type := ℕ → Fin 2

/-- The first `n` digits of `x` and of `y` are the same. -/
def Agree (n : ℕ) (x y : M) : Prop := ∀ i < n, y i = x i

/-- A property can be confirmed: whenever a sequence has it, there is a day `n` such that every
sequence with the same first `n` digits has it. -/
def Confirmable (P : Set M) : Prop := ∀ x ∈ P, ∃ n, ∀ y, Agree n x y → y ∈ P

/-- A property can be refuted: whenever a sequence lacks it, there is a day `n` such that every
sequence with the same first `n` digits lacks it. -/
def Refutable (P : Set M) : Prop := ∀ x ∉ P, ∃ n, ∀ y, Agree n x y → y ∉ P

/-- The sequence that follows `x` for `n` digits and `z` from then on. -/
def splice (n : ℕ) (x z : M) : M := fun i => if i < n then x i else z i

theorem agree_splice (n : ℕ) (x z : M) : Agree n x (splice n x z) := fun i hi => by
  simp [splice, hi]

theorem splice_of_le {n i : ℕ} (h : n ≤ i) (x z : M) : splice n x z i = z i := by
  simp [splice, not_lt.2 h]

/-- Assignment `digits`, note: the property "from some place on there are only zeros" can be neither
confirmed nor refuted. -/
theorem zeros_at_the_end :
    ¬ Confirmable {x | ∃ N, ∀ n ≥ N, x n = 0} ∧ ¬ Refutable {x | ∃ N, ∀ n ≥ N, x n = 0} := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h (fun _ => 0) ⟨0, fun _ _ => rfl⟩
    obtain ⟨N, hN⟩ := hn _ (agree_splice n _ fun _ => 1)
    have := hN (max N n) (le_max_left _ _)
    rw [splice_of_le (le_max_right _ _)] at this
    exact one_ne_zero this
  · intro h
    obtain ⟨n, hn⟩ := h (fun _ => 1) fun ⟨N, hN⟩ => one_ne_zero (hN N le_rfl)
    exact hn _ (agree_splice n _ fun _ => 0) ⟨n, fun i hi => splice_of_le hi _ _⟩

/-- Assignment `digits`, part 1: "a `1` occurs" can be confirmed and not refuted. -/
theorem a_one_occurs :
    Confirmable {x | ∃ n, x n = 1} ∧ ¬ Refutable {x | ∃ n, x n = 1} := by
  constructor
  · rintro x ⟨n, hn⟩
    exact ⟨n + 1, fun y hy => ⟨n, (hy n n.lt_succ_self).trans hn⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := h (fun _ => 0) fun ⟨n, hn⟩ => zero_ne_one hn
    exact hn _ (agree_splice n _ fun _ => 1) ⟨n, splice_of_le le_rfl _ _⟩

/-- Assignment `digits`, part 1: "there are no two ones in a row" can be refuted and not
confirmed. -/
theorem no_two_ones :
    ¬ Confirmable {x | ∀ n, ¬ (x n = 1 ∧ x (n + 1) = 1)} ∧
      Refutable {x | ∀ n, ¬ (x n = 1 ∧ x (n + 1) = 1)} := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h (fun _ => 0) fun n h => zero_ne_one h.1
    exact hn _ (agree_splice n _ fun _ => 1) n
      ⟨splice_of_le le_rfl _ _, splice_of_le n.le_succ _ _⟩
  · intro x hx
    simp only [mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨n, h1, h2⟩ := hx
    exact ⟨n + 2, fun y hy h =>
      h n ⟨(hy n (by omega)).trans h1, (hy (n + 1) (by omega)).trans h2⟩⟩

/-- Assignment `digits`, part 1: "the tenth digit is `0`" can be confirmed and refuted. -/
theorem tenth_digit : Confirmable {x | x 9 = 0} ∧ Refutable {x | x 9 = 0} :=
  ⟨fun _ hx => ⟨10, fun _ hy => (hy 9 (by omega)).trans hx⟩,
    fun _ hx => ⟨10, fun _ hy h => hx ((hy 9 (by omega)).symm.trans h)⟩⟩

/-- The number `0.d₁d₂d₃…` in base two. -/
noncomputable def value (x : M) : ℝ := ∑' i, (x i : ℕ) / (2 : ℝ) ^ (i + 1)

theorem value_eq (x : M) : value x = Real.ofDigits x := by
  simp [value, Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv]

/-- The sets whose property can be confirmed are the open sets of the product topology, where
`{0, 1}` has all sets open. -/
theorem confirmable_iff_isOpen (P : Set M) : Confirmable P ↔ IsOpen P := by
  rw [(PiNat.isTopologicalBasis_cylinders fun _ => Fin 2).isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨_, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder x n, fun y hy => hn y hy⟩
  · intro h x hx
    obtain ⟨_, ⟨z, n, rfl⟩, hxz, hz⟩ := h x hx
    exact ⟨n, fun y hy => hz fun i hi => (hy i hi).trans (hxz i hi)⟩

/-- The sequence `010101…` is one third. -/
theorem value_third : value (fun i => if i % 2 = 1 then 1 else 0) = 1 / 3 := by
  set x : M := fun i => if i % 2 = 1 then 1 else 0 with hx
  have h := Real.ofDigits_eq_sum_add_ofDigits x 2
  have hs : (fun i => x (i + 2)) = x := by
    funext i
    simp [hx]
  rw [hs] at h
  rw [value_eq]
  norm_num [Finset.sum_range_succ, Real.ofDigitsTerm, hx] at h
  linarith

/-- Assignment `digits`, part 1: "the digits, read as `0.d₁d₂d₃…` in base two, give a number greater
than `1/3`" can be confirmed and not refuted. -/
theorem more_than_a_third :
    Confirmable {x | 1 / 3 < value x} ∧ ¬ Refutable {x | 1 / 3 < value x} := by
  constructor
  · rw [confirmable_iff_isOpen]
    simp only [value_eq]
    exact isOpen_lt continuous_const Real.continuous_ofDigits
  · intro h
    obtain ⟨n, hn⟩ := h (fun i => if i % 2 = 1 then 1 else 0) (by simp [value_third])
    refine hn _ (agree_splice n _ fun _ => 1) ?_
    rw [mem_ofPred_eq, ← value_third]
    set x : M := fun i => if i % 2 = 1 then 1 else 0 with hx
    have hle : ∀ i, Real.ofDigitsTerm x i ≤ Real.ofDigitsTerm (splice n x fun _ => 1) i := by
      intro i
      unfold Real.ofDigitsTerm
      have : (x i : ℕ) ≤ (splice n x (fun _ => 1) i : ℕ) := by
        by_cases hi : i < n
        · simp [splice, hi]
        · rw [splice_of_le (not_lt.1 hi)]
          exact Fin.le_last (x i)
      gcongr
    rw [value_eq, value_eq]
    refine Summable.tsum_lt_tsum (i := 2 * n) hle ?_ Real.summable_ofDigitsTerm
      Real.summable_ofDigitsTerm
    unfold Real.ofDigitsTerm
    rw [splice_of_le (by omega)]
    simp [hx]

/-- The sets whose property can be confirmed are the open sets of a topology. -/
@[instance_reducible]
def confirmTop : TopologicalSpace M where
  IsOpen := Confirmable
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    rintro U V hU hV x ⟨hxU, hxV⟩
    obtain ⟨m, hm⟩ := hU x hxU
    obtain ⟨n, hn⟩ := hV x hxV
    exact ⟨max m n, fun y hy => ⟨hm y fun i hi => hy i (lt_max_of_lt_left hi),
      hn y fun i hi => hy i (lt_max_of_lt_right hi)⟩⟩
  isOpen_sUnion := by
    rintro S hS x ⟨U, hU, hx⟩
    obtain ⟨n, hn⟩ := hS U hU x hx
    exact ⟨n, fun y hy => ⟨U, hU, hn y hy⟩⟩

theorem confirmTop_eq : confirmTop = (Pi.topologicalSpace : TopologicalSpace M) :=
  TopologicalSpace.ext (funext fun P => propext (confirmable_iff_isOpen P))

/-- Assignment `digits`, part 2: the sets of sequences whose property can be confirmed are the open
sets of a topology on `M`. It is the product topology. A distance gives the same open sets: two
different sequences have the distance `(1/2)^k` if they agree in exactly the first `k` digits. A
countable list of confirmable sets is a base, so every confirmable set is a union of sets of the
list. Two different sequences lie in disjoint confirmable sets. The refutable sets are the closed
ones. -/
theorem confirmable_topology :
    ∃ T : TopologicalSpace M, (∀ P, IsOpen[T] P ↔ Confirmable P) ∧
      (∀ P, IsClosed[T] P ↔ Refutable P) ∧
      T = Pi.topologicalSpace ∧
      (∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = T ∧
        ∀ x y k, Agree k x y → x k ≠ y k → m.dist x y = (1 / 2) ^ k) ∧
      (∃ 𝓑 : Set (Set M), 𝓑.Countable ∧ (∀ B ∈ 𝓑, Confirmable B) ∧
        ∀ P, Confirmable P → ∃ 𝓒 ⊆ 𝓑, P = ⋃₀ 𝓒) ∧
      ∀ x y : M, x ≠ y → ∃ P Q, Confirmable P ∧ Confirmable Q ∧ x ∈ P ∧ y ∈ Q ∧ Disjoint P Q := by
  refine ⟨confirmTop, fun _ => Iff.rfl, fun P => ?_, confirmTop_eq,
    ⟨PiNat.metricSpace (E := fun _ => Fin 2), confirmTop_eq.symm, ?_⟩, ?_, ?_⟩
  · rw [← @isOpen_compl_iff M P confirmTop]
    exact Iff.rfl
  · intro x y k hk hne
    have hxy : x ≠ y := fun h => hne (congrFun h k)
    refine (PiNat.dist_eq_of_ne hxy).trans ?_
    congr 1
    have h1 := (PiNat.mem_cylinder_iff_le_firstDiff hxy.symm k).1 hk
    rw [PiNat.firstDiff_comm] at h1
    by_contra h
    exact hne (PiNat.apply_eq_of_lt_firstDiff (by omega))
  · have hb := TopologicalSpace.isBasis_countableBasis M
    refine ⟨_, TopologicalSpace.countable_countableBasis M,
      fun B hB => (confirmable_iff_isOpen B).2 (hb.isOpen hB), fun P hP => ?_⟩
    exact hb.open_eq_sUnion ((confirmable_iff_isOpen P).1 hP)
  · intro x y hne
    obtain ⟨P, Q, hP, hQ, hx, hy, hd⟩ := t2_separation hne
    exact ⟨P, Q, (confirmable_iff_isOpen P).2 hP, (confirmable_iff_isOpen Q).2 hQ, hx, hy, hd⟩

/-- The word of the first `n` digits. -/
def read (n : ℕ) (x : M) : List (Fin 2) := List.ofFn fun i : Fin n => x i

/-- A machine that reads digits and prints digits: `g w` is what is printed after `w` has been read.
What is printed stays. No program is asked for: `g` may be any function. -/
def Machine (g : List (Fin 2) → List (Fin 2)) : Prop := ∀ v w, v <+: w → g v <+: g w

/-- On input `x` the machine `g` prints the digits of `f x`: each digit appears on some day. -/
def Prints (g : List (Fin 2) → List (Fin 2)) (f : M → M) : Prop :=
  ∀ x k, ∃ n, (g (read n x))[k]? = some (f x k)

theorem read_eq {n : ℕ} {x y : M} (h : Agree n x y) : read n y = read n x := by
  simp only [read]
  congr 1
  funext i
  exact h i i.2

/-- Each printed digit depends on finitely many digits that have been read. -/
def FinitelyMany (f : M → M) : Prop := ∀ x k, ∃ n, ∀ y, Agree n x y → f y k = f x k

theorem finitelyMany_iff (f : M → M) : FinitelyMany f ↔ Continuous f := by
  rw [continuous_pi_iff]
  constructor
  · intro h k
    refine ⟨fun V _ => (confirmable_iff_isOpen _).1 fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := h x k
    exact ⟨n, fun y hy => by rw [mem_preimage, hn y hy]; exact hx⟩
  · intro h x k
    exact (confirmable_iff_isOpen _).2 ((h k).isOpen_preimage {f x k} (isOpen_discrete _)) x rfl

/-- All sequences that begin with `w` give under `f` the same first `m` digits. -/
def Settled (f : M → M) (w : List (Fin 2)) (m : ℕ) : Prop :=
  ∀ x y, read w.length x = w → read w.length y = w → Agree m (f x) (f y)

/-- A sequence that begins with `w`. -/
def extend (w : List (Fin 2)) : M := fun i => w.getD i 0

theorem read_extend (w : List (Fin 2)) : read w.length (extend w) = w := by
  apply List.ext_getElem <;> simp [read, extend]

theorem read_of_prefix {v w : List (Fin 2)} (h : v <+: w) {x : M} (hx : read w.length x = w) :
    read v.length x = v := by
  apply List.ext_getElem
  · simp [read]
  · intro i h1 h2
    have := h.getElem h2
    rw [this]
    have h3 : i < w.length := h2.trans_le h.length_le
    have h4 : (read w.length x)[i]'(by simpa [read] using h3) = w[i] := by simp only [hx]
    simpa [read] using h4

open Classical in
/-- The machine that prints what is settled, and never more digits than it has read. -/
noncomputable def patient (f : M → M) (w : List (Fin 2)) : List (Fin 2) :=
  read (Nat.findGreatest (Settled f w) w.length) (f (extend w))

theorem patient_machine (f : M → M) : Machine (patient f) := by
  classical
  intro v w hvw
  have h0 : ∀ u, Settled f u 0 := fun u x y _ _ i hi => absurd hi (Nat.not_lt_zero i)
  have hv := Nat.findGreatest_spec (P := Settled f v) (Nat.zero_le v.length) (h0 v)
  have hw : Settled f w (Nat.findGreatest (Settled f v) v.length) := fun x y hx hy =>
    hv x y (read_of_prefix hvw hx) (read_of_prefix hvw hy)
  have hle := Nat.le_findGreatest
    ((Nat.findGreatest_le (P := Settled f v) v.length).trans hvw.length_le) hw
  have hag := hv _ _ (read_extend v) (read_of_prefix hvw (read_extend w))
  unfold patient
  rw [← read_eq hag, List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [read, hle]
  · intro i h1 h2
    simp [read]

theorem read_agree {n : ℕ} {x y : M} (h : read n y = read n x) : Agree n x y := fun i hi => by
  have := congrFun (List.ofFn_injective h) ⟨i, hi⟩
  exact this

theorem read_mono {m n : ℕ} (h : m ≤ n) (x : M) : read m x <+: read n x := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [read, h]
  · intro i h1 h2
    simp [read]

/-- What is printed stays. -/
theorem kept {v w : List (Fin 2)} (h : v <+: w) {k : ℕ} {a : Fin 2} (hv : v[k]? = some a) :
    w[k]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1, hv]

theorem patient_prints {f : M → M} (hf : FinitelyMany f) : Prints (patient f) f := by
  classical
  intro x k
  have key : ∀ m, ∃ n, ∀ y, Agree n x y → Agree m (f x) (f y) := by
    intro m
    induction m with
    | zero => exact ⟨0, fun y _ i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'⟩ := hf x m
      refine ⟨max n n', fun y hy i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact hn y (fun j hj => hy j (lt_max_of_lt_left hj)) i h
      · exact hn' y fun j hj => hy j (lt_max_of_lt_right hj)
  obtain ⟨n, hn⟩ := key (k + 1)
  let N := max n (k + 1)
  have hlen : (read N x).length = N := by simp [read]
  have hbeg : ∀ y, read (read N x).length y = read N x → Agree (k + 1) (f x) (f y) := by
    intro y hy
    rw [hlen] at hy
    exact hn y fun i hi => read_agree hy i (lt_max_of_lt_left hi)
  have hs : Settled f (read N x) (k + 1) := fun y z hy hz i hi =>
    (hbeg z hz i hi).trans (hbeg y hy i hi).symm
  have hN : k + 1 ≤ (read N x).length := hlen.symm ▸ le_max_right n (k + 1)
  have hle := Nat.le_findGreatest hN hs
  refine ⟨N, ?_⟩
  unfold patient
  have hk := hbeg _ (read_extend (read N x)) k k.lt_succ_self
  rw [List.getElem?_eq_getElem (by simpa [read] using hle)]
  simp only [read, List.getElem_ofFn]
  exact congrArg some hk

/-- Assignment `digits`, part 3: the maps `M → M` that a machine computes are the continuous maps.
A machine may wait as long as it likes, and what is printed stays. Equivalently, each printed digit
depends on finitely many digits that have been read. The machine is any function on finite words, so
nothing is said about programs. -/
theorem machines_are_continuous (f : M → M) :
    ((∃ g, Machine g ∧ Prints g f) ↔ Continuous f) ∧ (FinitelyMany f ↔ Continuous f) := by
  refine ⟨⟨?_, fun h => ⟨patient f, patient_machine f,
    patient_prints ((finitelyMany_iff f).2 h)⟩⟩, finitelyMany_iff f⟩
  rintro ⟨g, hm, hg⟩
  refine (finitelyMany_iff f).1 fun x k => ?_
  obtain ⟨n, hn⟩ := hg x k
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨m, hy'⟩ := hg y k
  rw [← read_eq hy] at hn
  have h1 := kept (hm _ _ (read_mono (le_max_left n m) y)) hn
  have h2 := kept (hm _ _ (read_mono (le_max_right n m) y)) hy'
  exact Option.some.inj (h2.symm.trans h1)

open Classical in
/-- Assignment `digits`, part 3: a task that no machine can do, whatever program is in it: "print `1`
if a `1` ever occurs, and else `0`". Not even the first printed digit can be right on every input. -/
theorem no_machine_decides (g : List (Fin 2) → List (Fin 2)) (hg : Machine g) :
    ¬ ∀ x : M, ∃ n, (g (read n x))[0]? = some (if ∃ i, x i = 1 then 1 else 0) := by
  intro h
  obtain ⟨n, hn⟩ := h fun _ => 0
  rw [ite_eq_right (by simp)] at hn
  let y : M := splice n (fun _ => 0) fun _ => 1
  obtain ⟨m, hm⟩ := h y
  rw [ite_eq_left ⟨n, splice_of_le le_rfl _ _⟩] at hm
  rw [← read_eq (agree_splice n _ fun _ => 1)] at hn
  have h1 := kept (hg _ _ (read_mono (le_max_left n m) y)) hn
  have h2 := kept (hg _ _ (read_mono (le_max_right n m) y)) hm
  rw [h1] at h2
  exact absurd (Option.some.inj h2) (by decide)

/-! ### A table with empty boxes -/

open Arche.Lessons.First.W4Topology.CountableComplements
open Arche.Lessons.First.W4Topology.Products (ConvergesTo)

/-- The open sets are the empty set and the sets that leave out finitely many numbers. -/
@[instance_reducible]
def cofinite : TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite
  isOpen_univ := .inr (by simp)
  isOpen_inter U V := by
    rintro (rfl | hU) (rfl | hV)
    · simp
    · simp
    · simp
    · exact .inr (by rw [compl_inter]; exact hU.union hV)
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, Uᶜ.Finite
    · obtain ⟨U, hU, hc⟩ := h
      exact .inr (hc.subset (compl_subset_compl.2 (subset_sUnion_of_mem hU)))
    · refine .inl (sUnion_eq_empty.2 fun U hU => ?_)
      exact (hS U hU).resolve_right fun hc => h ⟨U, hU, hc⟩

/-- The usual topology of the real numbers. -/
abbrev usual : TopologicalSpace ℝ := inferInstance

/-- The five topologies of the table, in the order of the text. In `⊥` all sets are open, and in `⊤`
only the empty set and the whole. -/
@[instance_reducible]
def five : Fin 5 → TopologicalSpace ℝ := ![usual, ⊥, ⊤, cofinite, cocountable]

/-- The same sequences converge, with the same limits. -/
def SameLimits (s t : TopologicalSpace ℝ) : Prop :=
  ∀ (a : ℕ → ℝ) (x : ℝ), @ConvergesTo ℝ s a x ↔ @ConvergesTo ℝ t a x

/-- Assignment `table`, note: the topology with all sets open and the topology of countable
complements have the same convergent sequences with the same limits, and different open sets. -/
theorem same_limits :
    SameLimits ⊥ cocountable ∧ ∃ U : Set ℝ, IsOpen[⊥] U ∧ ¬ IsOpen[cocountable] U :=
  ⟨fun a x => (converges_discrete a x).trans (converges_cocountable a x).symm,
    {0}, trivial, not_isOpen_singleton 0⟩

theorem const_top : @ConvergesTo ℝ ⊤ (fun _ => 0) 1 := by
  intro U hU h1
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact h1.elim
  · exact ⟨0, fun _ _ => trivial⟩

theorem numbers_cofinite : @ConvergesTo ℝ cofinite (fun n => (n : ℝ)) 0 := by
  intro U hU h0
  have hf : (Uᶜ).Finite := hU.resolve_left (nonempty_of_mem h0).ne_empty
  have hf' := hf.preimage (f := fun n : ℕ => (n : ℝ)) (Nat.cast_injective.injOn)
  obtain ⟨N, hN⟩ := hf'.bddAbove
  refine ⟨N + 1, fun n hn => by_contra fun h => ?_⟩
  have : n ≤ N := hN h
  omega

theorem usual_iff (a : ℕ → ℝ) (x : ℝ) :
    @ConvergesTo ℝ usual a x ↔ Filter.Tendsto a Filter.atTop (𝓝 x) := by
  rw [tendsto_atTop_nhds]
  exact ⟨fun h U hx hU => h U hU hx, fun h U hU hx => h U hx hU⟩

theorem const_not {t : TopologicalSpace ℝ} (ht : IsOpen[t] {0}ᶜ) :
    ¬ @ConvergesTo ℝ t (fun _ => 0) 1 := fun h => by
  obtain ⟨N, hN⟩ := h _ ht one_ne_zero
  exact hN N le_rfl rfl

theorem numbers_not_usual : ¬ @ConvergesTo ℝ usual (fun n => (n : ℝ)) 0 := fun h =>
  not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop 0 ((usual_iff _ _).1 h)

theorem numbers_not_discrete : ¬ @ConvergesTo ℝ ⊥ (fun n => (n : ℝ)) 0 := fun h => by
  obtain ⟨N, hN⟩ := (converges_discrete _ _).1 h
  exact N.succ_ne_zero (Nat.cast_eq_zero.1 (hN (N + 1) N.le_succ))

theorem fractions_usual : @ConvergesTo ℝ usual (fun n => 1 / ((n : ℝ) + 1)) 0 :=
  (usual_iff _ _).2 tendsto_one_div_add_atTop_nhds_zero_nat

theorem fractions_not_discrete : ¬ @ConvergesTo ℝ ⊥ (fun n => 1 / ((n : ℝ) + 1)) 0 := fun h => by
  obtain ⟨N, hN⟩ := (converges_discrete _ _).1 h
  have h0 := hN N le_rfl
  have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  exact this.ne' h0

/-- Assignment `table`, note: among the five topologies this is the only such pair. -/
theorem only_pair (i j : Fin 5) (hij : i < j) : SameLimits (five i) (five j) ↔ i = 1 ∧ j = 4 := by
  have hc := same_limits.1
  have u0 := const_not (t := usual) isOpen_compl_singleton
  have d0 := const_not (t := ⊥) trivial
  have f0 := const_not (t := cofinite) (.inr (by simp))
  have c0 := const_not (t := cocountable) (.inr (by simp))
  have nc : ¬ @ConvergesTo ℝ cocountable (fun n => (n : ℝ)) 0 := fun h =>
    numbers_not_discrete ((hc _ _).2 h)
  have fc : ¬ @ConvergesTo ℝ cocountable (fun n => 1 / ((n : ℝ) + 1)) 0 := fun h =>
    fractions_not_discrete ((hc _ _).2 h)
  have h01 : ¬ SameLimits usual ⊥ := fun h => fractions_not_discrete ((h _ _).1 fractions_usual)
  have h02 : ¬ SameLimits usual ⊤ := fun h => u0 ((h _ _).2 const_top)
  have h03 : ¬ SameLimits usual cofinite := fun h => numbers_not_usual ((h _ _).2 numbers_cofinite)
  have h04 : ¬ SameLimits usual cocountable := fun h => fc ((h _ _).1 fractions_usual)
  have h12 : ¬ SameLimits ⊥ ⊤ := fun h => d0 ((h _ _).2 const_top)
  have h13 : ¬ SameLimits ⊥ cofinite := fun h => numbers_not_discrete ((h _ _).2 numbers_cofinite)
  have h23 : ¬ SameLimits ⊤ cofinite := fun h => f0 ((h _ _).1 const_top)
  have h24 : ¬ SameLimits ⊤ cocountable := fun h => c0 ((h _ _).1 const_top)
  have h34 : ¬ SameLimits cofinite cocountable := fun h => nc ((h _ _).1 numbers_cofinite)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact iff_of_true hc ⟨rfl, rfl⟩
    | exact iff_of_false (by assumption) (by decide)

end Arche.Drills.Claims.Opens
