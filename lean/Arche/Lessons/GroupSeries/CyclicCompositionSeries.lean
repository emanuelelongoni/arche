import Arche.Lessons.GroupSeries.UnrefinableSeries
import Arche.Lessons.First.W9Counting.Multinomial
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic

/-!
The composition series of a finite cyclic group: they are the ordered factorisations of its order
into primes, and their number is a multinomial coefficient. The number is found twice, by reading
the series as words in the primes and by a recursion through the top factor.
-/

namespace Arche.Lessons.GroupSeries.CyclicCompositionSeries

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Arche.Lessons.First.W9Counting

universe u

section Subgroups

variable {G : Type u} [Group G]

/-- The subgroup `U_d` of order `d`, for a divisor `d` of the order of a cyclic group (see
`card_ofOrder` and `eq_ofOrder`). -/
noncomputable def ofOrder (G : Type u) [Group G] (d : ℕ) : Subgroup G :=
  Classical.epsilon fun H : Subgroup G => Nat.card H = d

theorem card_ofOrder [Finite G] [IsCyclic G] {d : ℕ} (hd : d ∣ Nat.card G) :
    Nat.card (ofOrder G d) = d := by
  refine Classical.epsilon_spec (p := fun H : Subgroup G => Nat.card H = d) ?_
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨e, he⟩ := hd
  have hpos : 0 < Nat.card G := Nat.card_pos
  have he0 : e ≠ 0 := by rintro rfl; omega
  refine ⟨Subgroup.zpowers (g ^ e), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd he0 (hg ▸ he ▸ Dvd.intro_left d rfl), hg, he]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)

theorem eq_ofOrder [Finite G] [IsCyclic G] {H : Subgroup G} {d : ℕ} (h : Nat.card H = d) :
    H = ofOrder G d := by
  subst h
  exact IsCyclic.subgroup_eq_iff_card_eq.2 (card_ofOrder H.card_subgroup_dvd_card).symm

theorem relIndex_mul_card {H K : Subgroup G} (h : K ≤ H) :
    K.relIndex H * Nat.card K = Nat.card H := by
  rw [← Subgroup.relIndex_bot_left K, ← Subgroup.relIndex_bot_left H, mul_comm]
  exact Subgroup.relIndex_mul_relIndex _ _ _ bot_le h

theorem normal_of_cyclic [IsCyclic G] (H K : Subgroup G) : (K.subgroupOf H).Normal :=
  normalIn_iff.2 fun g _ k hk _ => by
    have : g * k = k * g := (IsCyclic.isMulCommutative (α := G)).is_comm.comm g k
    rwa [this, mul_inv_cancel_right]

/-- A factor `H / K` of a cyclic group is cyclic of order `[H : K]`. -/
theorem factor_cyclic [IsCyclic G] (H K : Subgroup G) :
    FactorHas (fun Q _ => Nonempty (Q ≃* Multiplicative (ZMod (K.relIndex H)))) H K :=
  ⟨normal_of_cyclic H K, by
    have := normal_of_cyclic H K
    have : IsCyclic (Factor H K) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)
    exact ⟨mulEquivOfCyclicCardEq (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl)⟩⟩

/-- A factor `H / K` of a cyclic group is simple exactly when its order is prime. -/
theorem factor_simple_iff [IsCyclic G] (H K : Subgroup G) :
    FactorHas (fun Q _ => IsSimpleGroup Q) H K ↔ (K.relIndex H).Prime := by
  have hn := normal_of_cyclic H K
  have : IsCyclic (Factor H K) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)
  have : IsMulCommutative (Factor H K) := IsCyclic.isMulCommutative
  have h : IsSimpleGroup (Factor H K) ↔ (K.relIndex H).Prime := Group.is_simple_iff_prime_card
  exact ⟨fun ⟨_, hs⟩ => h.1 hs, fun hp => ⟨hn, h.2 hp⟩⟩

theorem isComposition_iff [IsCyclic G] {S : Series G} :
    S.IsComposition ↔ ∀ i < S.length, ((tm S (i + 1)).relIndex (tm S i)).Prime :=
  factorsHave_iff.trans (forall₂_congr fun _ _ => factor_simple_iff _ _)

end Subgroups

section Divisors

variable {G : Type u} [Group G] [IsCyclic G] [Finite G]

/-- `q` is a sequence of primes with product `|G|`. -/
def IsFactorisation (G : Type u) (q : List ℕ) : Prop := (∀ r ∈ q, r.Prime) ∧ q.prod = Nat.card G

/-- The series `S` is `G = U_{d₀} > U_{d₁} > ⋯ > U_{dₘ} = 1` with `dᵢ = n / (q₁ ⋯ qᵢ)`, where `n` is
the order of `G`. -/
def Arises (S : Series G) (q : List ℕ) : Prop := S.length = q.length ∧
  ∀ i ≤ q.length, tm S i = ofOrder G (Nat.card G / (q.take i).prod)

omit [Group G] [IsCyclic G] [Finite G] in
/-- `n / (q₁ ⋯ qᵢ) = qᵢ₊₁ ⋯ qₘ`. -/
theorem div_take {q : List ℕ} (hq : IsFactorisation G q) (i : ℕ) :
    Nat.card G / (q.take i).prod = (q.drop i).prod := by
  have h0 : (q.take i).prod ≠ 0 := fun h =>
    Nat.not_prime_zero (hq.1 0 (List.mem_of_mem_take (List.prod_eq_zero_iff.1 h)))
  rw [← hq.2, ← List.prod_take_mul_prod_drop q i,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0)]

theorem card_term {q : List ℕ} (hq : IsFactorisation G q) (i : ℕ) :
    Nat.card (ofOrder G (Nat.card G / (q.take i).prod)) = (q.drop i).prod := by
  rw [div_take hq]
  exact card_ofOrder (hq.2 ▸ ⟨_, ((mul_comm _ _).trans (List.prod_take_mul_prod_drop q i)).symm⟩)

/-- Part 1: a sequence of primes with product `n` gives a composition series with the factors
`C_{q₁}, …, C_{qₘ}`. -/
theorem exists_series {q : List ℕ} (hq : IsFactorisation G q) :
    ∃ S : Series G, S.IsComposition ∧ Arises S q ∧ ∀ (i : ℕ) (hi : i < q.length),
      FactorHas (fun Q _ => Nonempty (Q ≃* Multiplicative (ZMod q[i]))) (tm S i) (tm S (i + 1)) := by
  let f : ℕ → Subgroup G := fun i => ofOrder G (Nat.card G / (q.take i).prod)
  have hcard : ∀ i, Nat.card (f i) = (q.drop i).prod := card_term hq
  have hdrop : ∀ i (hi : i < q.length), Nat.card (f i) = q[i] * Nat.card (f (i + 1)) :=
    fun i hi => by rw [hcard, hcard, List.drop_eq_getElem_cons hi, List.prod_cons]
  have hle : ∀ i < q.length, f (i + 1) ≤ f i := fun i hi =>
    IsCyclic.subgroup_le_iff_card_dvd.2 (hdrop i hi ▸ Dvd.intro_left _ rfl)
  have hrel : ∀ i (hi : i < q.length), (f (i + 1)).relIndex (f i) = q[i] := fun i hi =>
    Nat.eq_of_mul_eq_mul_right Nat.card_pos ((relIndex_mul_card (hle i hi)).trans (hdrop i hi))
  have h0 : f 0 = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hcard]; exact hq.2)
  have hn : f q.length = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hcard]; simp)
  refine ⟨mkSeries q.length f h0 hn hle, isComposition_iff.2 fun i hi => ?_, ⟨rfl, fun i hi =>
    tm_mkSeries hi⟩, fun i hi => ?_⟩
  · have hi : i < q.length := hi
    rw [tm_mkSeries hi, tm_mkSeries hi.le, hrel i hi]
    exact hq.1 _ (List.getElem_mem hi)
  · rw [tm_mkSeries (show i + 1 ≤ q.length from hi), tm_mkSeries hi.le, ← hrel i hi]
    exact factor_cyclic _ _

/-- The orders of the factors of `S`, from the top. -/
noncomputable def factorOrders (S : Series G) : List ℕ :=
  (List.range S.length).map fun i => (tm S (i + 1)).relIndex (tm S i)

omit [IsCyclic G] [Finite G] in
theorem take_factorOrders (S : Series G) {i : ℕ} (hi : i ≤ S.length) :
    ((factorOrders S).take i).prod * Nat.card (tm S i) = Nat.card G := by
  have h : (factorOrders S).take i =
      (List.range i).map fun i => (tm S (i + 1)).relIndex (tm S i) := by
    rw [factorOrders, ← List.map_take, List.take_range, min_eq_left hi]
  rw [h]
  clear h hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_assoc, relIndex_mul_card (tm_antitone S i.le_succ), ih]

theorem factorOrders_spec {S : Series G} (hS : S.IsComposition) :
    IsFactorisation G (factorOrders S) ∧ Arises S (factorOrders S) := by
  have hl : (factorOrders S).length = S.length := by simp [factorOrders]
  refine ⟨⟨fun r hr => ?_, ?_⟩, hl.symm, fun i hi => eq_ofOrder ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact isComposition_iff.1 hS i (List.mem_range.1 hi)
  · have := take_factorOrders S le_rfl
    rw [tm_length, ← hl, List.take_length] at this
    simpa using this
  · have h := take_factorOrders S (hl ▸ hi)
    have h0 : 0 < ((factorOrders S).take i).prod := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at h; exact Nat.card_pos.ne h
    rw [← h, Nat.mul_div_cancel_left _ h0]

/-- The divisors determine the primes. -/
theorem arises_unique {S : Series G} {q q' : List ℕ} (hq : IsFactorisation G q)
    (hq' : IsFactorisation G q') (h : Arises S q) (h' : Arises S q') : q = q' := by
  have hl : q.length = q'.length := h.1.symm.trans h'.1
  have hd : ∀ i ≤ q.length, (q.drop i).prod = (q'.drop i).prod := fun i hi => by
    rw [← card_term hq, ← card_term hq', ← h.2 i hi, ← h'.2 i (hl ▸ hi)]
  refine List.ext_getElem hl fun i hi hi' => ?_
  have h1 := hd i hi.le
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hi', List.prod_cons, List.prod_cons,
    hd (i + 1) hi] at h1
  exact Nat.eq_of_mul_eq_mul_right (card_term hq' (i + 1) ▸ Nat.card_pos) h1

/-- The two rules are inverse to each other: the composition series correspond to the sequences of
primes with product `n`. -/
theorem card_series_eq_card_lists : Nat.card {S : Series G // S.IsComposition} =
    Nat.card {q : List ℕ // IsFactorisation G q} := by
  refine Nat.card_eq_of_bijective (fun S => ⟨factorOrders S.1, (factorOrders_spec S.2).1⟩)
    ⟨fun S T h => ?_, fun q => ?_⟩
  · have h : factorOrders S.1 = factorOrders T.1 := congrArg Subtype.val h
    obtain ⟨-, a, b⟩ := factorOrders_spec S.2
    obtain ⟨-, a', b'⟩ := factorOrders_spec T.2
    rw [← h] at a' b'
    exact Subtype.ext (series_ext (a.trans a'.symm) fun i hi =>
      (b i (a ▸ hi)).trans (b' i (a ▸ hi)).symm)
  · obtain ⟨S, hS, ha, _⟩ := exists_series q.2
    obtain ⟨h1, h2⟩ := factorOrders_spec hS
    exact ⟨⟨S, hS⟩, Subtype.ext (arises_unique h1 q.2 h2 ha)⟩

end Divisors

section Words

variable {k : ℕ} {p : Fin k → ℕ}

/-- The product of a word in the primes, by the number of times each occurs. -/
theorem prod_word {m : ℕ} (w : Fin m → Fin k) :
    ∏ i, p (w i) = ∏ j, p j ^ Nat.card {i // w i = j} := by
  classical
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := w)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Uniqueness of the exponents of distinct primes. -/
theorem exponents_unique (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) {a b : Fin k → ℕ}
    (h : ∏ j, p j ^ a j = ∏ j, p j ^ b j) : a = b := by
  have key : ∀ (c : Fin k → ℕ) (i : Fin k), (∏ j, p j ^ c j).factorization (p i) = c i :=
    fun c i => by
      rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (hp j).ne_zero, sum_apply,
        Finset.sum_eq_single i]
      · simp [(hp i).factorization_self]
      · intro j _ hj
        rw [Nat.factorization_pow, (hp j).factorization]
        simp [hinj.ne hj]
      · simp
  funext i
  rw [← key a i, h, key b i]

/-- A sequence of primes with product `∏ pⱼ ^ aⱼ` is a word of length `∑ aⱼ` in the `pⱼ`, in which
`pⱼ` occurs `aⱼ` times. -/
theorem exists_word {G : Type u} (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    {a : Fin k → ℕ} (hn : Nat.card G = ∏ j, p j ^ a j) {q : List ℕ} (hq : IsFactorisation G q) :
    ∃ w : Multinomial.Word (∑ j, a j) a, List.ofFn (fun i => p (w.1 i)) = q := by
  obtain ⟨hq, hprod⟩ := hq
  have hex : ∀ i : Fin q.length, ∃ j, p j = q.get i := fun i => by
    have h1 := hq _ (q.get_mem i)
    have h2 : q.get i ∣ ∏ j, p j ^ a j := hn ▸ hprod ▸ List.dvd_prod (q.get_mem i)
    obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff h1.prime _).1 h2
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq h1 (hp j)).1 (h1.dvd_of_dvd_pow hj)).symm⟩
  choose w hw using hex
  have hcount : (fun j => Nat.card {i // w i = j}) = a := by
    refine exponents_unique hp hinj ?_
    rw [← prod_word, ← hn, ← hprod]
    simp only [hw]
    rw [← List.prod_ofFn, List.ofFn_get]
  have hlen : ∑ j, a j = q.length := by
    rw [← hcount, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv w), Nat.card_fin]
  have h : ∃ w : Fin q.length → Fin k, (∀ j, Nat.card {i // w i = j} = a j) ∧
      List.ofFn (fun i => p (w i)) = q :=
    ⟨w, congrFun hcount, by simp only [hw]; exact List.ofFn_get q⟩
  rw [← hlen] at h
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨⟨w, h1⟩, h2⟩

/-- The sequences of primes with product `∏ pⱼ ^ aⱼ` are counted by the words of length `m = ∑ aⱼ`
in which each `pⱼ` occurs `aⱼ` times. -/
theorem card_lists {G : Type u} (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    {a : Fin k → ℕ} (hn : Nat.card G = ∏ j, p j ^ a j) :
    Nat.card {q : List ℕ // IsFactorisation G q} = Multinomial.multinom (∑ j, a j) a := by
  symm
  refine Nat.card_eq_of_bijective (fun w => ⟨List.ofFn fun i => p (w.1 i), fun r hr => ?_, ?_⟩)
    ⟨fun v w h => ?_, fun q => ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hr
    exact hp _
  · rw [List.prod_ofFn, prod_word, hn]
    exact Finset.prod_congr rfl fun j _ => by rw [w.2 j]
  · have h := List.ofFn_injective (congrArg Subtype.val h)
    exact Subtype.ext (funext fun i => hinj (congrFun h i))
  · obtain ⟨w, hw⟩ := exists_word hp hinj hn q.2
    exact ⟨w, Subtype.ext hw⟩

/-- The count of words by choosing the places of one prime after another. -/
theorem card_words (a : Fin k → ℕ) : (Multinomial.multinom (∑ j, a j) a : ℚ) =
    (∑ j, a j).factorial / ∏ j, ((a j).factorial : ℚ) := by
  cases k with
  | zero =>
    have : Multinomial.multinom (∑ j, a j) a = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun v w => Subtype.ext (funext fun i => (v.1 i).elim0)⟩,
        ⟨⟨fun i => absurd i.2 (by simp), fun j => j.elim0⟩⟩⟩
    rw [this]; simp
  | succ r => exact Multinomial.formula_by_places r _ a rfl

end Words

/-- grp.series.composition-series-of-cyclic-groups.proof-chains-of-divisors. In part 3 the number
`n` is `∏ pⱼ ^ aⱼ`. -/
theorem composition_series_of_cyclic (G : Type u) [Group G] [IsCyclic G] [Finite G] :
    (∀ d, d ∣ Nat.card G → Nat.card (ofOrder G d) = d ∧
      ∀ H : Subgroup G, Nat.card H = d → H = ofOrder G d) ∧
    (∀ q : List ℕ, IsFactorisation G q → ∃ S : Series G, S.IsComposition ∧ Arises S q ∧
      ∀ (i : ℕ) (hi : i < q.length), FactorHas
        (fun Q _ => Nonempty (Q ≃* Multiplicative (ZMod q[i]))) (tm S i) (tm S (i + 1))) ∧
    (∀ S : Series G, S.IsComposition → ∃! q : List ℕ, IsFactorisation G q ∧ Arises S q) ∧
    ∀ (k : ℕ) (p a : Fin k → ℕ), (∀ j, (p j).Prime) → Function.Injective p → (∀ j, 1 ≤ a j) →
      Nat.card G = ∏ j, p j ^ a j →
      (∀ S : Series G, S.IsComposition → S.length = ∑ j, a j) ∧
      (Nat.card {S : Series G // S.IsComposition} : ℚ) =
        (∑ j, a j).factorial / ∏ j, ((a j).factorial : ℚ) := by
  refine ⟨fun d hd => ⟨card_ofOrder hd, fun H hH => eq_ofOrder hH⟩, fun q hq => exists_series hq,
    fun S hS => ⟨factorOrders S, factorOrders_spec hS, fun q hq =>
      arises_unique hq.1 (factorOrders_spec hS).1 hq.2 (factorOrders_spec hS).2⟩,
    fun k p a hp hinj _ hn => ⟨fun S hS => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := exists_word hp hinj hn (factorOrders_spec hS).1
    rw [(factorOrders_spec hS).2.1, ← hw, List.length_ofFn]
  · rw [card_series_eq_card_lists, card_lists hp hinj hn, card_words]

section Recursion

variable {G : Type u} [Group G]

/-- The composition series of `G` with second term `M` are the composition series of `M` with `G`
put on top. -/
theorem card_with_top_factor {M : Subgroup G} [M.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M) :
    Nat.card {S : {S : Series G // S.IsComposition} // tm S.1 1 = M} =
      Nat.card {T : Series M // T.IsComposition} := by
  have hlt : M < ⊤ := ((factorHas_isSimpleGroup_iff le_top).1 hM).2.1
  symm
  refine Nat.card_eq_of_bijective (fun T => ⟨⟨addTop T.1, addTop_isComposition hM T.2⟩, ?_⟩)
    ⟨fun T T' h => ?_, ?_⟩
  · rw [tm_addTop_succ, tm_zero, ← MonoidHom.range_eq_map, M.range_subtype]
  · have h : addTop T.1 = addTop T'.1 := congrArg (fun S => S.1.1) h
    refine Subtype.ext (series_ext (Nat.succ_injective (congrArg Series.length h)) fun i _ => ?_)
    have h1 := congrArg (fun S => tm S (i + 1)) h
    simp only [tm_addTop_succ] at h1
    exact Subgroup.map_injective M.subtype_injective h1
  · rintro ⟨⟨S, hS⟩, hSM⟩
    have hSM : tm S 1 = M := hSM
    subst hSM
    have h1 : 1 ≤ S.length := by
      by_contra h
      have h0 := tm_of_le S (show S.length ≤ 0 by omega)
      rw [tm_zero] at h0
      exact hlt.not_ge (h0 ▸ bot_le)
    refine ⟨⟨tail S, tail_isComposition hS⟩, Subtype.ext (Subtype.ext (series_ext
      (Nat.sub_add_cancel h1) fun i _ => ?_))⟩
    cases i with
    | zero => simp
    | succ i =>
      change tm (addTop (tail S)) (i + 1) = _
      rw [tm_addTop_succ, tm_tail]
      exact Subgroup.map_subgroupOf_eq_of_le (tm_antitone S (by omega))

/-- A trivial group has one composition series, of length `0`. -/
theorem trivial_group [Subsingleton G] : Nat.card {S : Series G // S.IsComposition} = 1 ∧
    ∀ S : Series G, S.IsComposition → S.length = 0 := by
  have h0 : ∀ S : Series G, S.IsComposition → S.length = 0 := fun S hS => by
    by_contra h
    exact strict_iff.1 (strict_of_isComposition hS) 0 (Nat.pos_of_ne_zero h)
      (Subsingleton.elim _ _)
  exact ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun S T => Subtype.ext (series_ext
    ((h0 _ S.2).trans (h0 _ T.2).symm) fun _ _ => Subsingleton.elim _ _)⟩,
    ⟨⟨trivialSeries G, fun i => i.elim0⟩⟩⟩, h0⟩

variable {k : ℕ} {p : Fin k → ℕ}

/-- The second term of a composition series of `Cₙ` is `U_{n/p}` for exactly one prime `p`, one of
those that divide `n`. -/
theorem exists_top_prime [IsCyclic G] [Finite G] [Nontrivial G] (hp : ∀ j, (p j).Prime)
    {a : Fin k → ℕ} (hn : Nat.card G = ∏ j, p j ^ a j) {S : Series G} (hS : S.IsComposition) :
    ∃ j, 0 < a j ∧ tm S 1 = ofOrder G (Nat.card G / p j) := by
  have h1 : 0 < S.length := by
    refine Nat.pos_of_ne_zero fun h => top_ne_bot (α := Subgroup G) ?_
    rw [← tm_zero S, tm_of_le S h.le]
  have hr := isComposition_iff.1 hS 0 h1
  have hm := relIndex_mul_card (tm_antitone S (Nat.zero_le 1))
  rw [tm_zero] at hr hm
  rw [Subgroup.card_top] at hm
  obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 (hn ▸ hm ▸ Dvd.intro _ rfl)
  have ha : a j ≠ 0 := fun h => hr.one_lt.ne' (Nat.dvd_one.1 (by simpa [h] using hj))
  refine ⟨j, Nat.pos_of_ne_zero ha, eq_ofOrder ?_⟩
  rw [← (Nat.prime_dvd_prime_iff_eq hr (hp j)).1 (hr.dvd_of_dvd_pow hj)]
  exact Nat.eq_div_of_mul_eq_right hr.ne_zero hm

/-- The recursion `c(n) = ∑ c(n / pⱼ)`, summed over all `j` with the value `0` where `pⱼ` does not
divide `n`, and the same recursion for the multinomial coefficients. -/
theorem count_mul (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (m : ℕ) :
    ∀ (G : Type u) [Group G] [IsCyclic G] [Finite G] (a : Fin k → ℕ), ∑ j, a j = m →
      Nat.card G = ∏ j, p j ^ a j →
      Nat.card {S : Series G // S.IsComposition} * ∏ j, (a j).factorial = m.factorial := by
  classical
  induction m with
  | zero =>
    intro G _ _ _ a hm hn
    have ha : ∀ j, a j = 0 := fun j => Finset.sum_eq_zero_iff.1 hm j (Finset.mem_univ j)
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by rw [hn]; simp [ha])).1
    rw [trivial_group.1]; simp [ha]
  | succ m ih =>
    intro G _ _ _ a hm hn
    have hdvd : ∀ j, 0 < a j → p j ∣ Nat.card G := fun j hj => hn ▸
      (dvd_pow_self _ hj.ne').trans (Finset.dvd_prod_of_mem (fun j => p j ^ a j) (Finset.mem_univ j))
    have : Nontrivial G := by
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm.trans_ne m.succ_ne_zero)
      refine Finite.one_lt_card_iff_nontrivial.1 (lt_of_lt_of_le (hp j).one_lt ?_)
      exact Nat.le_of_dvd Nat.card_pos (hdvd j (Nat.pos_of_ne_zero hj))
    choose f hf0 hf using fun S : {S : Series G // S.IsComposition} => exists_top_prime hp hn S.2
    -- the number of composition series with the top factor of order `pⱼ`
    have hfib : ∀ j, Finite {S // f S = j} ∧
        Nat.card {S // f S = j} * ∏ i, (a i).factorial = a j * m.factorial := fun j => by
      rcases Nat.eq_zero_or_pos (a j) with h0 | h0
      · have : IsEmpty {S // f S = j} := ⟨fun S => by have := hf0 S.1; rw [S.2] at this; omega⟩
        exact ⟨inferInstance, by simp [h0]⟩
      have hU : Nat.card (ofOrder G (Nat.card G / p j)) = Nat.card G / p j :=
        card_ofOrder (Nat.div_dvd_of_dvd (hdvd j h0))
      have hmul : p j * Nat.card (ofOrder G (Nat.card G / p j)) = Nat.card G := by
        rw [hU, Nat.mul_div_cancel' (hdvd j h0)]
      have hrel : (ofOrder G (Nat.card G / p j)).relIndex ⊤ = p j :=
        Nat.eq_of_mul_eq_mul_right Nat.card_pos
          ((relIndex_mul_card le_top).trans (Subgroup.card_top.trans hmul.symm))
      have hsimple := (factor_simple_iff ⊤ (ofOrder G (Nat.card G / p j))).2 (by
        rw [hrel]; exact hp j)
      have hnormal : (ofOrder G (Nat.card G / p j)).Normal := ⟨fun x hx g =>
        normalIn_iff.1 hsimple.1 g trivial x hx trivial⟩
      -- lower the exponent of `pⱼ` by one
      obtain ⟨b, hb, hbj⟩ : ∃ b : Fin k → ℕ, (∀ i ≠ j, b i = a i) ∧ a j = b j + 1 :=
        ⟨Function.update a j (a j - 1), fun i hi => Function.update_of_ne hi _ _, by
          rw [Function.update_self]; omega⟩
      have split : ∀ F G : Fin k → ℕ, (∀ i ≠ j, F i = G i) →
          ∏ i ∈ Finset.univ.erase j, F i = ∏ i ∈ Finset.univ.erase j, G i := fun F G h =>
        Finset.prod_congr rfl fun i hi => h i (Finset.ne_of_mem_erase hi)
      have hsum : ∑ i, b i = m := by
        have h1 : ∑ i ∈ Finset.univ.erase j, b i = ∑ i ∈ Finset.univ.erase j, a i :=
          Finset.sum_congr rfl fun i hi => hb i (Finset.ne_of_mem_erase hi)
        have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
        have h3 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)
        omega
      have hcard : Nat.card (ofOrder G (Nat.card G / p j)) = ∏ i, p i ^ b i := by
        refine Nat.eq_of_mul_eq_mul_left (hp j).pos (hmul.trans (hn.trans ?_))
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun i => p i ^ b i) (Finset.mem_univ j), hbj, pow_succ',
          mul_assoc,
          split (fun i => p i ^ a i) (fun i => p i ^ b i) fun i hi => by simp only [hb i hi]]
      have hfact : ∏ i, (a i).factorial = a j * ∏ i, (b i).factorial := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun i => (b i).factorial) (Finset.mem_univ j), hbj,
          Nat.factorial_succ, mul_assoc,
          split (fun i => (a i).factorial) (fun i => (b i).factorial) fun i hi => by
            simp only [hb i hi]]
      have hrec := ih (ofOrder G (Nat.card G / p j)) b hsum hcard
      have heq : Nat.card {S // f S = j} =
          Nat.card {T : Series (ofOrder G (Nat.card G / p j)) // T.IsComposition} := by
        rw [← card_with_top_factor hsimple]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun S => ⟨fun h => h ▸ hf S, fun h => ?_⟩)
        have h2 := congrArg (fun H : Subgroup G => Nat.card H) ((hf S).symm.trans h)
        simp only [hU] at h2
        rw [card_ofOrder (Nat.div_dvd_of_dvd (hdvd _ (hf0 S)))] at h2
        have h3 := Nat.mul_div_cancel' (hdvd _ (hf0 S))
        rw [h2] at h3
        exact hinj (Nat.eq_of_mul_eq_mul_right (hU ▸ Nat.card_pos)
          (h3.trans (Nat.mul_div_cancel' (hdvd j h0)).symm))
      refine ⟨Nat.finite_of_card_ne_zero fun h => ?_, ?_⟩
      · rw [← heq, h, zero_mul] at hrec
        exact m.factorial_ne_zero hrec.symm
      · rw [hfact, heq, mul_left_comm, hrec]
    have := fun j => (hfib j).1
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_mul,
      Finset.sum_congr rfl fun j _ => (hfib j).2, ← Finset.sum_mul, hm, Nat.factorial_succ]

/-- grp.series.composition-series-of-cyclic-groups.proof-choose-the-top-factor-and-induct, which
proves grp.series.cyclic-composition-series-count -/
theorem count_by_recursion (G : Type u) [Group G] [IsCyclic G] [Finite G] :
    (∀ (k : ℕ) (p a : Fin k → ℕ), (∀ j, (p j).Prime) → Function.Injective p → (∀ j, 1 ≤ a j) →
      Nat.card G = ∏ j, p j ^ a j → (Nat.card {S : Series G // S.IsComposition} : ℚ) =
        (∑ j, a j).factorial / ∏ j, ((a j).factorial : ℚ)) ∧
    (Nat.card G = 1 → Nat.card {S : Series G // S.IsComposition} = 1 ∧
      ∀ S : Series G, S.IsComposition → S.length = 0) := by
  refine ⟨fun k p a hp hinj _ hn => ?_, fun h => ?_⟩
  · rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (a j).factorial_ne_zero)]
    exact_mod_cast count_mul hp hinj _ G a rfl hn
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
    exact trivial_group

end Recursion

end Arche.Lessons.GroupSeries.CyclicCompositionSeries
