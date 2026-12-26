import Arche.Lessons.Next.N8Compact.SpaceOfTheories

/-!
# The space of theories for the language without symbols

Certificate for `logic.compact.eg-sizes`. The numbers `n ≥ 1` are the members of `ℕ+`.
-/

namespace Arche.Lessons.Next.N8Compact.Sizes

open FirstOrder FirstOrder.Language Set Cardinal Topology
open Arche.Lessons.TruthInStructures SpaceOfTheories

universe w w'

/-- The language without symbols. -/
abbrev E : FirstOrder.Language.{0, 0} := Language.empty

/-- Every set is a structure. -/
instance bare (M : Type w) : E.Structure M := Language.emptyStructure

/-- `ε_n`: there are exactly `n` elements, that is at least `n` and not at least `n + 1`. -/
noncomputable def exactly (n : ℕ) : E.Sentence :=
  Sentence.cardGe E n ⊓ ∼(Sentence.cardGe E (n + 1))

theorem true_exactly (M : Type w) [Nonempty M] (n : ℕ+) :
    M ⊨ exactly n ↔ Nat.card M = n := by
  have h1 : M ⊨ exactly n ↔ M ⊨ Sentence.cardGe E n ∧ ¬ M ⊨ Sentence.cardGe E (n + 1) :=
    Formula.realize_inf.trans (and_congr_right' Formula.realize_not)
  rw [h1, Sentence.realize_cardGe, Sentence.realize_cardGe, not_le]
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨m, hm⟩ := lt_aleph0.1 (h3.trans (natCast_lt_aleph0))
    rw [hm, Nat.cast_le] at h2
    rw [hm, Nat.cast_lt] at h3
    rw [Nat.card, hm, toNat_natCast]
    omega
  · intro h
    have : Finite M := Nat.finite_of_card_ne_zero (h ▸ n.ne_zero)
    rw [← Nat.cast_card, h]
    exact ⟨le_rfl, by exact_mod_cast Nat.lt_succ_self _⟩

/-! ### The points -/

/-- `t_n` -/
noncomputable def fin (n : ℕ+) : Space E := pointOf E (Fin n)

/-- `t_∞` -/
noncomputable def inf : Space E := pointOf E ℕ

theorem point_eq {M : Type w} {N : Type w'} [Nonempty M] [Nonempty N]
    (h : ∀ φ : E.Sentence, M ⊨ φ ↔ N ⊨ φ) : pointOf E M = pointOf E N :=
  Subtype.ext <| Set.ext fun φ => (mem_pointOf M φ).trans ((h φ).trans (mem_pointOf N φ).symm)

/-- All sets with `n` elements have the same true sentences. -/
theorem point_finite {M : Type w} [Nonempty M] {n : ℕ+} (h : Nat.card M = n) :
    pointOf E M = fin n := by
  have : Finite M := Nat.finite_of_card_ne_zero (h ▸ n.ne_zero)
  have e : M ≃[E] Fin n := ⟨Finite.equivFinOfCardEq h, fun f => (nomatch f), fun r => (nomatch r)⟩
  exact point_eq fun φ => StrongHomClass.realize_sentence e φ

/-- All infinite sets have the same true sentences, by `logic.truth.eg-only-equality`. -/
theorem point_infinite (M : Type w) [Infinite M] : pointOf E M = inf :=
  point_eq fun φ => (empty_infinite_Theory_isComplete.realize_sentence_iff φ M).trans
    (empty_infinite_Theory_isComplete.realize_sentence_iff φ ℕ).symm

theorem point_cases (t : Space E) : (∃ n, t = fin n) ∨ t = inf := by
  obtain ⟨M, i, _, rfl⟩ := exists_model t
  have hi : i = bare M := Subsingleton.elim _ _
  subst hi
  rcases finite_or_infinite M with h | h
  · exact Or.inl ⟨⟨Nat.card M, Nat.card_pos⟩, point_finite rfl⟩
  · exact Or.inr (point_infinite M)

theorem fin_mem_exactly {m n : ℕ+} : fin m ∈ basic (exactly n) ↔ m = n := by
  rw [fin, mem_pointOf, true_exactly, Nat.card_eq_fintype_card, Fintype.card_fin, PNat.coe_inj]

theorem inf_notMem_exactly (n : ℕ+) : inf ∉ basic (exactly n) := by
  rw [inf, mem_pointOf, true_exactly, Nat.card_eq_zero_of_infinite]
  exact n.ne_zero.symm

theorem fin_injective : Function.Injective fin := fun _ n h =>
  fin_mem_exactly.1 (h ▸ fin_mem_exactly.2 rfl : fin _ ∈ basic (exactly n))

theorem fin_ne_inf (n : ℕ+) : fin n ≠ inf := fun h =>
  inf_notMem_exactly n (h ▸ fin_mem_exactly.2 rfl)

/-! ### The topology -/

/-- The single point `t_n` is the set `[ε_n]`. -/
theorem basic_exactly (n : ℕ+) : basic (exactly n) = {fin n} := by
  ext t
  rcases point_cases t with ⟨m, rfl⟩ | rfl
  · rw [fin_mem_exactly, mem_singleton_iff, fin_injective.eq_iff]
  · exact iff_of_false (inf_notMem_exactly n) (fin_ne_inf n).symm

/-- What `logic.truth.eg-only-equality` says about finite sets: a sentence that is true in the infinite
sets is true in all sets with at least `N` elements. A finite part of the sentences "at least `n`
elements" is enough. -/
theorem large {φ : E.Sentence} (h : inf ∈ basic φ) :
    ∃ N : ℕ, ∀ (M : Type w) [Nonempty M], (N : Cardinal) ≤ #M → M ⊨ φ := by
  classical
  rw [inf, mem_pointOf, empty_infinite_Theory_isComplete.realize_sentence_iff] at h
  obtain ⟨s, hs, h⟩ := Compactness.consequence h
  have hb : ∃ N : ℕ, ∀ ψ ∈ s, ∃ n ≤ N, ψ = Sentence.cardGe E n := by
    have hs' : ∀ ψ ∈ s, ∃ n, Sentence.cardGe E n = ψ := fun ψ hψ => hs hψ
    choose! f hf using hs'
    exact ⟨s.sup f, fun ψ hψ => ⟨f ψ, Finset.le_sup hψ, (hf ψ hψ).symm⟩⟩
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, fun M _ hM => ?_⟩
  have : M ⊨ (s : E.Theory) := (Theory.model_iff _).2 fun ψ hψ => by
    obtain ⟨n, hn, rfl⟩ := hN ψ hψ
    exact (Sentence.realize_cardGe E n).2 ((Nat.cast_le.2 hn).trans hM)
  exact h.realize_sentence M

/-- `[φ]` contains almost all `t_n` if it contains `t_∞`. -/
theorem almost_all {φ : E.Sentence} (h : inf ∈ basic φ) : {n | fin n ∉ basic φ}.Finite := by
  obtain ⟨N, hN⟩ := large.{0} h
  refine (Set.finite_le_nat N).preimage (PNat.coe_injective.injOn) |>.subset fun n hn => ?_
  by_contra hlt
  refine hn ((mem_pointOf _ φ).2 (hN (Fin n) ?_))
  rw [mk_fin, Nat.cast_le]
  exact (not_le.1 hlt).le

/-- A set that contains `t_∞` and almost all `t_n` is described by one sentence. -/
theorem one_sentence {U : Set (Space E)} (h : inf ∈ U) (hf : {n | fin n ∉ U}.Finite) :
    ∃ φ, U = basic φ := by
  classical
  obtain ⟨χ, hχ⟩ := exists_or (hf.toFinset.image fun n => exactly (n : ℕ+))
  refine ⟨∼χ, ?_⟩
  rw [basic_not, hχ, Finset.coe_image, biUnion_image]
  simp only [basic_exactly, Finite.coe_toFinset]
  ext t
  rcases point_cases t with ⟨m, rfl⟩ | rfl
  · simp only [mem_compl_iff, mem_iUnion₂, mem_singleton_iff, fin_injective.eq_iff, mem_ofPred_eq]
    exact ⟨fun h1 ⟨i, h2, h3⟩ => h2 (h3 ▸ h1), fun h1 => by_contra fun h2 => h1 ⟨m, h2, rfl⟩⟩
  · simp [h, (fin_ne_inf _).symm]

theorem open_iff (U : Set (Space E)) : IsOpen U ↔ (inf ∈ U → {n | fin n ∉ U}.Finite) := by
  constructor
  · intro hU h
    obtain ⟨φ, h1, h2⟩ := exists_basic hU h
    exact (almost_all h1).subset fun n hn h3 => hn (h2 h3)
  · intro h
    by_cases hi : inf ∈ U
    · obtain ⟨φ, rfl⟩ := one_sentence hi (h hi)
      exact isOpen_basic φ
    · -- a set without `t_∞` is a union of single points
      have : U = ⋃ n ∈ {n | fin n ∈ U}, basic (exactly (n : ℕ+)) := by
        ext t
        rcases point_cases t with ⟨m, rfl⟩ | rfl
        · simp [fin_mem_exactly]
        · simp [hi, inf_notMem_exactly]
      rw [this]
      exact isOpen_biUnion fun n _ => isOpen_basic _

/-! ### The numbers `1, 1/2, 1/3, …` and `0` -/

/-- The set of the numbers `1/n` and `0`. -/
noncomputable def fractions : Set ℝ := insert 0 (range fun n : ℕ+ => 1 / (n : ℝ))

open Classical in
/-- `t_n ↦ 1/n`, `t_∞ ↦ 0` -/
noncomputable def place (t : Space E) : ℝ := if h : ∃ n, t = fin n then 1 / (h.choose : ℝ) else 0

theorem place_fin (n : ℕ+) : place (fin n) = 1 / (n : ℝ) := by
  have h : ∃ m, fin n = fin m := ⟨n, rfl⟩
  rw [place, dite_eq_left h, ← fin_injective h.choose_spec]

theorem place_inf : place inf = 0 := dite_eq_right fun ⟨n, h⟩ => fin_ne_inf n h.symm

theorem place_bijOn : BijOn place univ fractions := by
  have pos : ∀ n : ℕ+, (0 : ℝ) < 1 / (n : ℝ) := fun n =>
    one_div_pos.2 (by exact_mod_cast n.pos)
  refine ⟨fun t _ => ?_, fun s _ t _ h => ?_, ?_⟩
  · rcases point_cases t with ⟨n, rfl⟩ | rfl
    · exact Or.inr ⟨n, (place_fin n).symm⟩
    · exact Or.inl place_inf
  · rcases point_cases s with ⟨m, rfl⟩ | rfl <;> rcases point_cases t with ⟨n, rfl⟩ | rfl
    · rw [place_fin, place_fin, one_div, one_div, inv_inj] at h
      exact congrArg fin (PNat.coe_injective (by exact_mod_cast h))
    · rw [place_fin, place_inf] at h
      exact absurd h (pos m).ne'
    · rw [place_fin, place_inf] at h
      exact absurd h (pos n).ne
    · rfl
  · rintro _ (rfl | ⟨n, rfl⟩)
    · exact ⟨inf, mem_univ _, place_inf⟩
    · exact ⟨fin n, mem_univ _, place_fin n⟩

theorem continuous_place : Continuous place := by
  refine ⟨fun V hV => (open_iff _).2 fun h => ?_⟩
  rw [mem_preimage, place_inf] at h
  -- `1/n` lies in `V` from some place on
  have lim : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (lim.eventually (hV.mem_nhds h))
  refine (Set.finite_lt_nat N).preimage (PNat.coe_injective.injOn) |>.subset fun n hn => ?_
  by_contra hlt
  exact hn (by rw [mem_preimage, place_fin]; exact hN n (not_lt.1 hlt))

/-- The space is homeomorphic to the set of these numbers. -/
theorem looks_like : ∃ e : Space E ≃ₜ fractions,
    (∀ n, (e (fin n) : ℝ) = 1 / (n : ℝ)) ∧ (e inf : ℝ) = 0 := by
  have := compact (L := E)
  let f : Space E → fractions := fun t => ⟨place t, place_bijOn.mapsTo (mem_univ t)⟩
  have hf : Continuous f := continuous_place.subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun s t h => place_bijOn.injOn (mem_univ _) (mem_univ _) (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨t, -, ht⟩ := place_bijOn.surjOn hy
    exact ⟨t, Subtype.ext ht⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, place_fin, place_inf⟩

/-! ### Only finite structures -/

/-- Without `t_∞` the space is not compact: it is covered by its single points. -/
theorem not_compact : ¬ IsCompact ({inf}ᶜ : Set (Space E)) := by
  intro h
  obtain ⟨s, hs⟩ := h.elim_finite_subcover (fun n => basic (exactly (n : ℕ+)))
    (fun n => isOpen_basic _) fun t ht => by
      obtain ⟨n, rfl⟩ := (point_cases t).resolve_right ht
      exact mem_iUnion.2 ⟨n, fin_mem_exactly.2 rfl⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  obtain ⟨m, hm, h1⟩ := mem_iUnion₂.1 (hs (fin_ne_inf n))
  exact hn (fin_mem_exactly.1 h1 ▸ hm)

/-- Finitely many of the sentences "at least `n` elements" have a finite model, all together have
none. -/
theorem finite_fails :
    (∀ s : Finset ℕ, ∃ (M : Type) (_ : Nonempty M) (_ : Finite M),
      ∀ n ∈ s, M ⊨ Sentence.cardGe E n) ∧
    ¬ ∃ (M : Type w) (_ : Nonempty M) (_ : Finite M), ∀ n : ℕ, M ⊨ Sentence.cardGe E n := by
  constructor
  · intro s
    refine ⟨Fin (s.sup id + 1), inferInstance, inferInstance, fun n hn => ?_⟩
    rw [Sentence.realize_cardGe, mk_fin, Nat.cast_le]
    exact (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
  · rintro ⟨M, _, _, h⟩
    have := (Sentence.realize_cardGe E _).1 (h (Nat.card M + 1))
    rw [← Nat.cast_card, Nat.cast_le] at this
    omega

/-- Certifies `logic.compact.eg-sizes`, for the language without symbols.
* `ε_n` is true exactly in the sets with `n` elements. All sets with `n` elements give the same point
  `t_n`, all infinite sets give the same point `t_∞`, these are all points, and they are different.
* `{t_n} = [ε_n]` is open. For a sentence `φ` that is true in the infinite sets there is `N` such that
  `φ` is true in every set with at least `N` elements. An open set around `t_∞` contains all but
  finitely many `t_n`; conversely a set that contains `t_∞` and all but finitely many `t_n` is some
  `[φ]`, and it is open.
* `t_n ↦ 1/n`, `t_∞ ↦ 0` is a homeomorphism onto `{0, 1, 1/2, 1/3, …}` in the real numbers.
* Without `t_∞` the space is not compact. Finitely many of the sentences "there are at least `n`
  elements" have a finite model, and all together have none. -/
theorem sizes :
    ((∀ (M : Type w) [Nonempty M] (n : ℕ+), M ⊨ exactly n ↔ Nat.card M = n) ∧
      (∀ (M : Type w) [Nonempty M] (n : ℕ+), Nat.card M = n → pointOf E M = fin n) ∧
      (∀ (M : Type w) [Infinite M], pointOf E M = inf) ∧
      (∀ t : Space E, (∃ n, t = fin n) ∨ t = inf) ∧
      Function.Injective fin ∧ ∀ n, fin n ≠ inf) ∧
    ((∀ n : ℕ+, basic (exactly n) = {fin n} ∧ IsOpen {fin n}) ∧
      (∀ φ : E.Sentence, inf ∈ basic φ →
        ∃ N : ℕ, ∀ (M : Type w) [Nonempty M], (N : Cardinal) ≤ #M → M ⊨ φ) ∧
      (∀ U : Set (Space E), IsOpen U → inf ∈ U → {n | fin n ∉ U}.Finite) ∧
      ∀ U : Set (Space E), inf ∈ U → {n | fin n ∉ U}.Finite → (∃ φ, U = basic φ) ∧ IsOpen U) ∧
    (∃ e : Space E ≃ₜ fractions, (∀ n, (e (fin n) : ℝ) = 1 / (n : ℝ)) ∧ (e inf : ℝ) = 0) ∧
    ¬ IsCompact ({inf}ᶜ : Set (Space E)) ∧
    (∀ s : Finset ℕ, ∃ (M : Type) (_ : Nonempty M) (_ : Finite M),
      ∀ n ∈ s, M ⊨ Sentence.cardGe E n) ∧
    ¬ ∃ (M : Type w) (_ : Nonempty M) (_ : Finite M), ∀ n : ℕ, M ⊨ Sentence.cardGe E n :=
  ⟨⟨fun M _ => true_exactly M, fun _ _ _ => point_finite, @point_infinite, point_cases,
      fin_injective, fin_ne_inf⟩,
    ⟨fun n => ⟨basic_exactly n, basic_exactly n ▸ isOpen_basic _⟩, fun _ => large,
      fun U hU => (open_iff U).1 hU,
      fun U h1 h2 => ⟨one_sentence h1 h2, (open_iff U).2 fun _ => h2⟩⟩,
    looks_like, not_compact, finite_fails⟩

end Arche.Lessons.Next.N8Compact.Sizes
