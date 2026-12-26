import Arche.Lessons.GroupSeries.SchreierRefinement
import Arche.Lessons.GroupSeries.UnrefinableSeries

/-!
Which groups have a composition series, and which a chief series: the theorem on chain conditions,
by descending through maximal normal subgroups and bounding chains by the length; and a second
proof that a composition series gives both conditions on subnormal subgroups, by assembling along
the series.
-/

namespace Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Arche.Lessons.GroupSeries.SchreierRefinement

universe u

section FromConditions

variable {G : Type u} [Group G] {P : Subgroup G → Prop}

/-- Max on the subgroups with the property `P`, in the form (b): a non-empty set of such subgroups
has a maximal member. -/
theorem exists_maximal_member (h : MaxOn G P) {F : Set (Subgroup G)} (hF : ∀ X ∈ F, P X)
    (hne : F.Nonempty) : ∃ M ∈ F, ∀ X ∈ F, ¬ M < X := by
  by_contra hc
  push Not at hc
  choose! next hnext hlt using hc
  obtain ⟨X₀, h0⟩ := hne
  let f : ℕ → Subgroup G := fun n => next^[n] X₀
  have hf : ∀ n, f n ∈ F := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => simp only [f, Function.iterate_succ_apply']; exact hnext _ ih
  have hs : ∀ n, f n < f (n + 1) := fun n => by
    have := hlt _ (hf n)
    simpa only [f, Function.iterate_succ_apply'] using this
  obtain ⟨n, hn⟩ := h f (fun i => hF _ (hf i)) (monotone_nat_of_le_succ fun n => (hs n).le)
  exact (hs n).ne (hn (n + 1) n.le_succ).symm

/-- The descent: if below each non-trivial `P`-subgroup `H` there is a smaller one in the relation
`R` to it, and `P` satisfies the descending condition, then the descent from `G` stops at `1`. -/
theorem exists_descent (h : MinOn G P) (htop : P ⊤) {R : Subgroup G → Subgroup G → Prop}
    (hR : ∀ H, P H → H ≠ ⊥ → ∃ K, P K ∧ K < H ∧ R H K) :
    ∃ S : Series G, (∀ i, P (tm S i) ∨ S.length < i) ∧ S.Strict ∧
      ∀ i < S.length, R (tm S i) (tm S (i + 1)) := by
  classical
  choose! next hP hlt hrel using hR
  let g : Subgroup G → Subgroup G := fun H => if H = ⊥ then H else next H
  obtain ⟨f, h0, hsucc⟩ : ∃ f : ℕ → Subgroup G, f 0 = ⊤ ∧ ∀ n, f (n + 1) = g (f n) :=
    ⟨fun n => g^[n] ⊤, rfl, fun n => Function.iterate_succ_apply' _ _ _⟩
  have hf : ∀ n, P (f n) := fun n => by
    induction n with
    | zero => exact h0 ▸ htop
    | succ n ih =>
      rw [hsucc]; simp only [g]; split_ifs with e
      · exact ih
      · exact hP _ ih e
  have hs : ∀ n, f n ≠ ⊥ → f (n + 1) = next (f n) := fun n e => by
    rw [hsucc]; exact ite_eq_right e
  have hle : ∀ n, f (n + 1) ≤ f n := fun n => by
    by_cases e : f n = ⊥
    · rw [hsucc]; simp only [g]; rw [ite_eq_left e]
    · rw [hs n e]; exact (hlt _ (hf n) e).le
  have hex : ∃ n, f n = ⊥ := by
    obtain ⟨n, hn⟩ := h f hf (antitone_nat_of_succ_le hle)
    refine ⟨n, by_contra fun e => (hlt _ (hf n) e).ne ?_⟩
    rw [← hs n e]; exact hn _ n.le_succ
  have hmin : ∀ i < Nat.find hex, f i ≠ ⊥ := fun i hi => Nat.find_min hex hi
  refine ⟨mkSeries (Nat.find hex) f h0 (Nat.find_spec hex) fun i _ => hle i, fun i => ?_,
    strict_iff.2 fun i hi => ?_, fun i hi => ?_⟩
  · rcases le_or_gt i (Nat.find hex) with hi | hi
    · left; rw [tm_mkSeries hi]; exact hf i
    · exact Or.inr hi
  · have hi : i < Nat.find hex := hi
    rw [tm_mkSeries hi, tm_mkSeries hi.le, hs i (hmin i hi)]
    exact (hlt _ (hf i) (hmin i hi)).ne
  · have hi : i < Nat.find hex := hi
    rw [tm_mkSeries hi, tm_mkSeries hi.le, hs i (hmin i hi)]
    exact hrel _ (hf i) (hmin i hi)

/-- A normal subgroup of a subnormal subgroup is subnormal. -/
theorem isSubnormal_step {H K : Subgroup G} (hH : H.IsSubnormal) (hle : K ≤ H)
    (hn : (K.subgroupOf H).Normal) : K.IsSubnormal := .step K H hle hH hn

/-- Under Max-sn a non-trivial subnormal subgroup `H` has a maximal normal subgroup `M`, and `H / M`
is simple. -/
theorem exists_maximal_normal_of_max (h : MaxOn G Subgroup.IsSubnormal) {H : Subgroup G}
    (hH : H.IsSubnormal) (hne : H ≠ ⊥) :
    ∃ M : Subgroup G, M.IsSubnormal ∧ M < H ∧ FactorHas (fun Q _ => IsSimpleGroup Q) H M := by
  obtain ⟨M, ⟨hM, hn⟩, hmax⟩ := exists_maximal_member h
    (F := {K | K < H ∧ (K.subgroupOf H).Normal})
    (fun K hK => isSubnormal_step hH hK.1.le hK.2)
    ⟨⊥, bot_lt_iff_ne_bot.2 hne, normal_of_normal inferInstance⟩
  refine ⟨M, isSubnormal_step hH hM.le hn, hM, (factorHas_isSimpleGroup_iff hM.le).2
    ⟨hn, hM, fun X hMX hXH hX => ?_⟩⟩
  by_contra hc
  rw [not_or] at hc
  exact hmax X ⟨lt_of_le_of_ne hXH hc.2, hX⟩ (lt_of_le_of_ne hMX (Ne.symm hc.1))

theorem exists_composition (h : MaxOn G Subgroup.IsSubnormal) (h' : MinOn G Subgroup.IsSubnormal) :
    ∃ S : Series G, S.IsComposition :=
  let ⟨S, _, _, hS⟩ := exists_descent h' .top fun _ hH hne => exists_maximal_normal_of_max h hH hne
  ⟨S, factorsHave_iff.2 hS⟩

/-- A normal series without repeated terms with no normal subgroup of `G` strictly between two
consecutive terms is a chief series. -/
theorem isChief_of_no_normal_between {S : Series G} (hS : S.IsNormal) (hs : S.Strict)
    (h : ∀ i < S.length, ∀ X : Subgroup G, X.Normal → ¬ (tm S (i + 1) < X ∧ X < tm S i)) :
    S.IsChief := ⟨hS, hs, fun _ hT hr =>
  let ⟨i, hi, _, _, k, _, _, _, _, _, h1, h2⟩ := exists_strictly_between hr
  h i hi _ (isNormal_iff.1 hT k) ⟨h1, h2⟩⟩

theorem exists_chief (h : MaxOn G Subgroup.Normal) (h' : MinOn G Subgroup.Normal) :
    ∃ S : Series G, S.IsChief := by
  obtain ⟨S, hS, hs, hR⟩ := exists_descent h' (inferInstance : (⊤ : Subgroup G).Normal)
    (R := fun H K => ∀ X : Subgroup G, X.Normal → ¬ (K < X ∧ X < H)) fun H _ hne => by
      obtain ⟨M, ⟨hM, hMH⟩, hmax⟩ := exists_maximal_member h (F := {K | K.Normal ∧ K < H})
        (fun K hK => hK.1) ⟨⊥, inferInstance, bot_lt_iff_ne_bot.2 hne⟩
      exact ⟨M, hM, hMH, fun X hX hc => hmax X ⟨hX, hc.2⟩ hc.1⟩
  refine ⟨S, isChief_of_no_normal_between (isNormal_iff.2 fun i => ?_) hs hR⟩
  rcases hS i with h | h
  · exact h
  · rw [tm_of_le S h.le]; infer_instance

end FromConditions

section Bound

variable {G : Type u} [Group G]

/-- A strict series `C` that has no proper refinement among the series with the property `Q` is at
least as long as any strict series that has, with `C`, equivalent strict refinements in `Q`. -/
theorem length_le_of_refinements {Q : Series G → Prop} {C T : Series G} (hC : C.Strict)
    (hno : ∀ C', Q C' → ¬ C'.ProperlyRefines C) {C' T' : Series G} (hQ : Q C')
    (hC' : C'.Strict) (h : C'.Refines C) (h' : T'.Refines T) (e : C'.Equivalent T') :
    T.length ≤ C.length := by
  -- every term of `C'` is a term of `C`, so `C` refines `C'`
  have h1 : C.Refines C' := refines_of_strict hC' hC fun i => by
    by_contra hc
    push Not at hc
    exact hno C' hQ ⟨h, i, hc⟩
  have hlen : ∀ {A B : Series G}, B.Refines A → A.length ≤ B.length := fun {A B} ⟨j, hj, _⟩ => by
    have := Fintype.card_le_of_injective j hj.injective
    simpa using this
  exact (hlen h').trans ((length_eq_of_equivalent e).symm.le.trans (hlen h1))

/-- In a group with a series of length `0` a strict series has length `0`. -/
theorem length_eq_zero {C T : Series G} (hC : C.length = 0) (hT : T.Strict) : T.length = 0 := by
  by_contra h
  have : (⊤ : Subgroup G) = ⊥ := by rw [← tm_zero C, tm_of_le C hC.le]
  refine strict_iff.1 hT 0 (Nat.pos_of_ne_zero h) ?_
  rw [tm_zero, this, eq_bot_iff, ← this]
  exact le_top

/-- A subnormal series without repeated terms is not longer than a composition series, by
Schreier's refinement theorem. -/
theorem length_le_composition {C T : Series G} (hC : C.IsComposition) (hT : T.IsSubnormal)
    (ht : T.Strict) : T.length ≤ C.length := by
  have hCs := isSubnormal_of_factorsHave hC
  have hc := strict_of_isComposition hC
  rcases Nat.eq_zero_or_pos C.length with h0 | h0
  · exact (length_eq_zero h0 ht).le.trans (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos T.length with h1 | h1
  · omega
  obtain ⟨C', T', hC', _, h, h', e, hs, _⟩ := (schreier_by_grid C T hCs hT h0 h1).2 hc ht
  exact length_le_of_refinements (Q := Series.IsSubnormal) hc (fun D hD hr =>
    (isComposition_iff_unrefinable C hCs hc).1 hC ⟨D, hD, hr⟩) hC' hs h h' e

/-- The grid refinement of a normal series by a normal series is normal. -/
theorem grid_isNormal {S T : Series G} (hS : S.IsNormal) (hT : T.IsNormal) (h : 1 ≤ T.length) :
    (grid S T h).IsNormal := fun p => by
  change (cell S T _ _).Normal
  have := fun i => isNormal_iff.1 hS i
  have := fun i => isNormal_iff.1 hT i
  unfold cell
  infer_instance

/-- A normal series without repeated terms is not longer than a chief series. -/
theorem length_le_chief {C T : Series G} (hC : C.IsChief) (hT : T.IsNormal) (ht : T.Strict) :
    T.length ≤ C.length := by
  obtain ⟨hn, hc, hno⟩ := hC
  rcases Nat.eq_zero_or_pos C.length with h0 | h0
  · exact (length_eq_zero h0 ht).le.trans (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos T.length with h1 | h1
  · omega
  exact length_le_of_refinements (Q := Series.IsNormal) hc hno
    (reduced_isNormal (grid_isNormal hn hT h1)) (reduced_strict _)
    (reduced_refines hc (grid_refines h1)) (reduced_refines ht (grid_refines h0))
    (reduced_equivalent (grid_equivalent (isSubnormal_of_isNormal hn) (isSubnormal_of_isNormal hT)
      h0 h1))

/-- A chain of subgroups from `A` down to `B`, each normal in the one before, that passes through
the members of `Z`. -/
def Joined (A B : Subgroup G) (Z : Set (Subgroup G)) : Prop :=
  ∃ (n : ℕ) (f : ℕ → Subgroup G), f 0 = A ∧ f n = B ∧
    (∀ i < n, f (i + 1) ≤ f i ∧ ((f (i + 1)).subgroupOf (f i)).Normal) ∧ ∀ X ∈ Z, ∃ k ≤ n, f k = X

/-- Two chains are joined end to end. -/
theorem Joined.trans {A B C : Subgroup G} {Y Z : Set (Subgroup G)} (h : Joined A B Y)
    (h' : Joined B C Z) : Joined A C (Y ∪ Z) := by
  obtain ⟨n, f, h0, hn, hs, hY⟩ := h
  obtain ⟨m, g, h0', hm, hs', hZ⟩ := h'
  obtain ⟨e, hlow, hhigh⟩ : ∃ e : ℕ → Subgroup G, (∀ i ≤ n, e i = f i) ∧ ∀ i, e (n + i) = g i := by
    refine ⟨fun i => if i ≤ n then f i else g (i - n), fun i hi => ite_eq_left hi, fun i => ?_⟩
    dsimp only
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [add_zero, ite_eq_left le_rfl, hn, h0']
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨n + m, e, ?_, ?_, fun i hi => ?_, ?_⟩
  · exact (hlow 0 (Nat.zero_le _)).trans h0
  · exact (hhigh m).trans hm
  · rcases lt_or_ge i n with hin | hin
    · rw [hlow i hin.le, hlow (i + 1) hin]; exact hs i hin
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hin
      rw [hhigh j, add_assoc, hhigh (j + 1)]
      exact hs' j (by omega)
  · rintro X (hX | hX)
    · obtain ⟨k, hk, rfl⟩ := hY X hX
      exact ⟨k, by omega, hlow k hk⟩
    · obtain ⟨k, hk, rfl⟩ := hZ X hX
      exact ⟨n + k, by omega, hhigh k⟩

theorem joined_of_normal {A B : Subgroup G} (hle : B ≤ A) (hn : (B.subgroupOf A).Normal) :
    Joined A B {A, B} := by
  refine ⟨1, fun i => if i = 0 then A else B, rfl, rfl, fun i hi => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    exact ⟨hle, hn⟩
  · rintro X (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, le_rfl, rfl⟩

/-- A subnormal subgroup is joined to `G`. -/
theorem joined_top {H : Subgroup G} (hH : H.IsSubnormal) : Joined ⊤ H {H} := by
  induction hH with
  | top => exact ⟨0, fun _ => ⊤, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun X hX => ⟨0, le_rfl, hX.symm⟩⟩
  | step H K hle _ hn ih =>
    obtain ⟨n, f, a, b, c, d⟩ := ih.trans (joined_of_normal hle hn)
    exact ⟨n, f, a, b, c, fun X hX => d X (Or.inr (Or.inr hX))⟩

/-- A subnormal subgroup `H` of `G` is joined to each subgroup `K` that contains it: intersect the
chain with `K`. -/
theorem joined_of_le {H K : Subgroup G} (hH : H.IsSubnormal) (hle : H ≤ K) : Joined K H {K, H} := by
  obtain ⟨n, f, a, b, c, _⟩ := joined_top hH
  have h0 : f 0 ⊓ K = K := by rw [a, top_inf_eq]
  have hn : f n ⊓ K = H := by rw [b, inf_eq_left.2 hle]
  refine ⟨n, fun i => f i ⊓ K, h0, hn, fun i hi =>
    ⟨inf_le_inf_right _ (c i hi).1, normalIn_iff.2 fun g hg k hk hk' =>
      ⟨normalIn_iff.1 (c i hi).2 g hg.1 k hk.1 hk'.1,
        K.mul_mem (K.mul_mem hg.2 hk.2) (K.inv_mem hg.2)⟩⟩, ?_⟩
  rintro X (rfl | rfl)
  · exact ⟨0, Nat.zero_le _, h0⟩
  · exact ⟨n, le_rfl, hn⟩

/-- A chain of subnormal subgroups is completed to a subnormal series of `G`. -/
theorem exists_series_through {m : ℕ} {H : Fin (m + 1) → Subgroup G} (hm : Monotone H)
    (hH : ∀ i, (H i).IsSubnormal) :
    ∃ S : Series G, S.IsSubnormal ∧ ∀ i, ∃ k, tm S k = H i := by
  have key : ∀ i : Fin (m + 1), Joined ⊤ (H i) {X | ∃ j ≥ i, H j = X} := by
    refine Fin.reverseInduction ?_ fun i ih => ?_
    · obtain ⟨n, f, a, b, c, d⟩ := joined_top (hH (Fin.last m))
      refine ⟨n, f, a, b, c, ?_⟩
      rintro X ⟨j, hj, rfl⟩
      obtain rfl := Fin.last_le_iff.1 hj
      exact d _ rfl
    · obtain ⟨n, f, a, b, c, d⟩ := ih.trans
        (joined_of_le (hH i.castSucc) (hm (Fin.castSucc_lt_succ (i := i)).le))
      refine ⟨n, f, a, b, c, ?_⟩
      rintro X ⟨j, hj, rfl⟩
      rcases hj.eq_or_lt with rfl | hj
      · exact d _ (Or.inr (Or.inr rfl))
      · exact d _ (Or.inl ⟨j, Fin.castSucc_lt_iff_succ_le.1 hj, rfl⟩)
  obtain ⟨n, f, a, b, c, d⟩ := (key 0).trans
    (joined_of_normal (bot_le (a := H 0)) (normal_of_normal inferInstance))
  refine ⟨mkSeries n f a b fun i hi => (c i hi).1, isSubnormal_iff.2 fun i hi => ?_, fun i => ?_⟩
  · have hi : i < n := hi
    rw [tm_mkSeries hi, tm_mkSeries hi.le]; exact (c i hi).2
  · obtain ⟨k, hk, e⟩ := d (H i) (Or.inl ⟨i, Fin.zero_le i, rfl⟩)
    exact ⟨k, (tm_mkSeries hk).trans e⟩

/-- After the deletion of repeated terms, a series through `m + 1` distinct subgroups has length at
least `m`. -/
theorem le_length_reduced {m : ℕ} {H : Fin (m + 1) → Subgroup G} (hH : Function.Injective H)
    {S : Series G} (h : ∀ i, ∃ k, tm S k = H i) : m ≤ (reduced S).length := by
  classical
  have := card_le_length (T := reduced S) (Finset.univ.image H) fun X hX => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨k, hk⟩ := h i
    exact ⟨jumps S k, (tm_reduced_jumps S k).trans hk⟩
  rw [Finset.card_image_of_injective _ hH, Finset.card_univ, Fintype.card_fin] at this
  omega

theorem chain_le_composition {C : Series G} (hC : C.IsComposition) {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} (hm : StrictMono H) (hH : ∀ i, (H i).IsSubnormal) :
    m ≤ C.length := by
  obtain ⟨S, hS, h⟩ := exists_series_through hm.monotone hH
  exact (le_length_reduced hm.injective h).trans
    (length_le_composition hC (reduced_isSubnormal hS) (reduced_strict S))

/-- The normal series `G ≥ Kₘ > ⋯ > K₀ ≥ 1`. -/
theorem exists_normal_series_through {m : ℕ} {K : Fin (m + 1) → Subgroup G} (hm : Monotone K)
    (hK : ∀ i, (K i).Normal) : ∃ S : Series G, S.IsNormal ∧ ∀ i, ∃ k, tm S k = K i := by
  let f : ℕ → Subgroup G := fun i => if h0 : i = 0 then ⊤ else
    if h : i ≤ m + 1 then K ⟨m + 1 - i, by omega⟩ else ⊥
  have hf : ∀ i (h : i ≤ m), f (i + 1) = K ⟨m - i, by omega⟩ := fun i h => by
    simp only [f]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; omega
  have hlast : f (m + 2) = ⊥ := by simp [f]
  refine ⟨mkSeries (m + 2) f rfl hlast ?_, ?_, fun i => ⟨m - i + 1, ?_⟩⟩
  · rintro (_ | i) hi
    · exact le_top
    · rcases Nat.lt_or_ge i m with h | h
      · rw [hf i h.le, hf (i + 1) h]
        exact hm (Fin.mk_le_mk.2 (by omega))
      · rw [show i + 1 + 1 = m + 2 by omega, hlast]; exact bot_le
  · intro i
    change (f i).Normal
    simp only [f]
    split_ifs
    · infer_instance
    · exact hK _
    · infer_instance
  · rw [tm_mkSeries (by omega), hf _ (Nat.sub_le _ _)]
    congr 1; ext; simp only; omega

theorem chain_le_chief {C : Series G} (hC : C.IsChief) {m : ℕ} {K : Fin (m + 1) → Subgroup G}
    (hm : StrictMono K) (hK : ∀ i, (K i).Normal) : m ≤ C.length := by
  obtain ⟨S, hS, h⟩ := exists_normal_series_through hm.monotone hK
  exact (le_length_reduced hm.injective h).trans
    (length_le_chief hC (reduced_isNormal hS) (reduced_strict S))

/-- If the chains of subgroups with the property `P` have bounded length, then `P` satisfies both
chain conditions: an infinite strictly monotone sequence would contain a chain that is too long. -/
theorem conditions_of_bound {P : Subgroup G → Prop} {l : ℕ}
    (h : ∀ (m : ℕ) (H : Fin (m + 1) → Subgroup G), StrictMono H → (∀ i, P (H i)) → m ≤ l) :
    MaxOn G P ∧ MinOn G P := by
  have seq : ∀ H : ℕ → Subgroup G, (¬ ∃ n, ∀ i ≥ n, H i = H n) →
      ∃ a : ℕ → ℕ, ∀ k, a k ≤ a (k + 1) ∧ H (a (k + 1)) ≠ H (a k) := fun H hc => by
    push Not at hc
    choose g hg hne using hc
    exact ⟨fun k => g^[k] 0, fun k => by
      dsimp only; rw [Function.iterate_succ_apply']; exact ⟨hg _, hne _⟩⟩
  constructor <;> intro H hP hH <;> by_contra hc <;> obtain ⟨a, ha⟩ := seq H hc
  · have hs : StrictMono (H ∘ a) :=
      strictMono_nat_of_lt_succ fun k => lt_of_le_of_ne (hH (ha k).1) (ha k).2.symm
    have := h (l + 1) (fun i => H (a i)) (fun i j hij => hs hij) fun i => hP _
    omega
  · have hs : StrictAnti (H ∘ a) :=
      strictAnti_nat_of_succ_lt fun k => lt_of_le_of_ne (hH (ha k).1) (ha k).2
    have := h (l + 1) (fun i => H (a (l + 1 - i))) (fun i j hij => hs (by
      have := i.2; have := j.2; have : (i : ℕ) < j := hij; omega)) fun i => hP _
    omega

end Bound

/-- grp.series.composition-series-iff-chain-conditions.proof-descend-by-maximal-normal-subgroups -/
theorem composition_and_chief_series (G : Type u) [Group G] :
    (((∃ C : Series G, C.IsComposition) ↔
        MaxOn G Subgroup.IsSubnormal ∧ MinOn G Subgroup.IsSubnormal) ∧
      ∀ C : Series G, C.IsComposition → ∀ (m : ℕ) (H : Fin (m + 1) → Subgroup G), StrictMono H →
        (∀ i, (H i).IsSubnormal) → m ≤ C.length) ∧
    (((∃ C : Series G, C.IsChief) ↔ MaxOn G Subgroup.Normal ∧ MinOn G Subgroup.Normal) ∧
      ∀ C : Series G, C.IsChief → ∀ (m : ℕ) (K : Fin (m + 1) → Subgroup G), StrictMono K →
        (∀ i, (K i).Normal) → m ≤ C.length) ∧
    ((∃ C : Series G, C.IsComposition) → ∃ C : Series G, C.IsChief) := by
  have h1 : (∃ C : Series G, C.IsComposition) ↔
      MaxOn G Subgroup.IsSubnormal ∧ MinOn G Subgroup.IsSubnormal :=
    ⟨fun ⟨_, hC⟩ => conditions_of_bound fun _ _ hm hH => chain_le_composition hC hm hH,
      fun h => exists_composition h.1 h.2⟩
  refine ⟨⟨h1, fun C hC m H hm hH => chain_le_composition hC hm hH⟩,
    ⟨⟨fun ⟨_, hC⟩ => conditions_of_bound fun _ _ hm hK => chain_le_chief hC hm hK,
      fun h => exists_chief h.1 h.2⟩, fun C hC m K hm hK => chain_le_chief hC hm hK⟩,
    fun hC => exists_chief (fun H hH => (h1.1 hC).1 H fun i => (hH i).isSubnormal)
      fun H hH => (h1.1 hC).2 H fun i => (hH i).isSubnormal⟩

section Assemble

variable {G : Type u} [Group G]

/-- Two subgroups, one inside the other, with the same intersection with `N` and the same image in
`G / N` are equal. -/
theorem eq_of_inf_of_map {N H K : Subgroup G} [N.Normal] (hle : H ≤ K)
    (h : H.subgroupOf N = K.subgroupOf N)
    (h' : H.map (QuotientGroup.mk' N) = K.map (QuotientGroup.mk' N)) : H = K := by
  refine le_antisymm hle fun k hk => ?_
  obtain ⟨x, hx, e⟩ : QuotientGroup.mk' N k ∈ H.map (QuotientGroup.mk' N) :=
    h' ▸ Subgroup.mem_map_of_mem _ hk
  have hn : x⁻¹ * k ∈ N := QuotientGroup.eq.1 e
  have : (⟨x⁻¹ * k, hn⟩ : N) ∈ H.subgroupOf N := h ▸ K.mul_mem (K.inv_mem (hle hx)) hk
  simpa using H.mul_mem hx (Subgroup.mem_subgroupOf.1 this)

/-- Max-sn and Min-sn hold in `G` if they hold in `N` and in `G / N`. -/
theorem conditions_of_extension {N : Subgroup G} [N.Normal]
    (hN : MaxOn N Subgroup.IsSubnormal ∧ MinOn N Subgroup.IsSubnormal)
    (hQ : MaxOn (G ⧸ N) Subgroup.IsSubnormal ∧ MinOn (G ⧸ N) Subgroup.IsSubnormal) :
    MaxOn G Subgroup.IsSubnormal ∧ MinOn G Subgroup.IsSubnormal := by
  constructor <;> intro H hH hm
  · obtain ⟨a, ha⟩ := hN.1 (fun i => (H i).subgroupOf N) (fun i => (hH i).subgroupOf)
      fun i j hij => Subgroup.comap_mono (hm hij)
    obtain ⟨b, hb⟩ := hQ.1 (fun i => (H i).map (QuotientGroup.mk' N))
      (fun i => (hH i).map (QuotientGroup.mk'_surjective N)) fun i j hij => Subgroup.map_mono (hm hij)
    refine ⟨max a b, fun i hi => (eq_of_inf_of_map (N := N) (hm hi) ?_ ?_).symm⟩
    · exact (ha _ (le_max_left a b)).trans (ha i (by omega)).symm
    · exact (hb _ (le_max_right a b)).trans (hb i (by omega)).symm
  · obtain ⟨a, ha⟩ := hN.2 (fun i => (H i).subgroupOf N) (fun i => (hH i).subgroupOf)
      fun i j hij => Subgroup.comap_mono (hm hij)
    obtain ⟨b, hb⟩ := hQ.2 (fun i => (H i).map (QuotientGroup.mk' N))
      (fun i => (hH i).map (QuotientGroup.mk'_surjective N)) fun i j hij => Subgroup.map_mono (hm hij)
    refine ⟨max a b, fun i hi => eq_of_inf_of_map (N := N) (hm hi) ?_ ?_⟩
    · exact (ha i (by omega)).trans (ha _ (le_max_left a b)).symm
    · exact (hb i (by omega)).trans (hb _ (le_max_right a b)).symm

/-- A simple group has exactly the subnormal subgroups `1` and itself. -/
theorem eq_bot_or_top [IsSimpleGroup G] {H : Subgroup G} (hH : H.IsSubnormal) :
    H = ⊥ ∨ H = ⊤ := by
  rcases hH.lt_normal with h | ⟨K, hK, hHK, hlt⟩
  · exact Or.inr h
  · rcases hK.eq_bot_or_eq_top with h | h
    · exact Or.inl (le_bot_iff.1 (h ▸ hHK))
    · exact absurd h hlt.ne

theorem conditions_of_simple [IsSimpleGroup G] :
    MaxOn G Subgroup.IsSubnormal ∧ MinOn G Subgroup.IsSubnormal := by
  constructor <;> intro H hH hm
  · by_cases h : ∃ n, H n = ⊤
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, fun i hi => le_antisymm (hn ▸ le_top) (hm hi)⟩
    · have h0 : ∀ n, H n = ⊥ := fun n => (eq_bot_or_top (hH n)).resolve_right fun e => h ⟨n, e⟩
      exact ⟨0, fun i _ => (h0 i).trans (h0 0).symm⟩
  · by_cases h : ∃ n, H n = ⊥
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, fun i hi => le_antisymm (hm hi) (hn ▸ bot_le)⟩
    · have h0 : ∀ n, H n = ⊤ := fun n => (eq_bot_or_top (hH n)).resolve_left fun e => h ⟨n, e⟩
      exact ⟨0, fun i _ => (h0 i).trans (h0 0).symm⟩

/-- grp.series.composition-series-iff-chain-conditions.proof-assemble-along-the-series, which proves
grp.series.composition-series-imply-subnormal-chain-conditions -/
theorem conditions_by_assembling (G : Type u) [Group G] (h : ∃ C : Series G, C.IsComposition) :
    MaxOn G Subgroup.IsSubnormal ∧ MinOn G Subgroup.IsSubnormal := by
  obtain ⟨C, hC⟩ := h
  induction hl : C.length generalizing G with
  | zero =>
    have h1 : (⊤ : Subgroup G) = ⊥ := by rw [← tm_zero C, tm_of_le C hl.le]
    have h2 : ∀ H : Subgroup G, H = ⊥ := fun H => le_bot_iff.1 (h1 ▸ le_top)
    exact ⟨fun H _ _ => ⟨0, fun i _ => (h2 _).trans (h2 _).symm⟩,
      fun H _ _ => ⟨0, fun i _ => (h2 _).trans (h2 _).symm⟩⟩
  | succ l ih =>
    have hs := isSubnormal_of_factorsHave hC
    have hn : (tm C 1).Normal := ⟨fun x hx g => by
      have := isSubnormal_iff.1 hs 0 (by omega)
      rw [tm_zero] at this
      exact normalIn_iff.1 this g trivial x hx trivial⟩
    have hsimple : IsSimpleGroup (G ⧸ tm C 1) := by
      have h0 := factorsHave_iff.1 hC 0 (by omega)
      rw [tm_zero] at h0
      obtain ⟨_, h0⟩ := h0
      exact isSimpleGroup_invariant _ _ (factor_top_equiv (tm C 1)) h0
    exact conditions_of_extension (N := tm C 1) (ih _ (tail C) (tail_isComposition hC)
      (by change C.length - 1 = l; omega)) conditions_of_simple

end Assemble

end Arche.Lessons.GroupSeries.CompositionSeriesChainConditions
