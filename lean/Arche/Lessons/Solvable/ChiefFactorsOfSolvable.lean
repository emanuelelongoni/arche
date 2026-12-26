import Arche.Lessons.Nilpotent.FittingSolvable
import Arche.Lessons.Solvable.AbelianMinimalNormal
import Arche.Lessons.Solvable.ClosureByAbelianSeries

/-!
# Chief factors of finite solvable groups

`grp.solvable.chief-factors-elementary-abelian`: a finite group is solvable if and only if its chief
factors are elementary abelian, if and only if some chief series has abelian factors.
-/

namespace Arche.Lessons.Solvable.ChiefFactorsOfSolvable

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.ClosureByAbelianSeries
open Subgroup

universe u

variable {G : Type u} [Group G]

/-! ### Chief series by their steps, and their existence -/

/-- The normal subgroup `X` inserted between the terms `i` and `i + 1` of `S`. -/
def insert (S : Series G) (i : ℕ) (X : Subgroup G) (hi : i < S.length)
    (h1 : tm S (i + 1) ≤ X) (h2 : X ≤ tm S i) : Series G :=
  mkSeries (S.length + 1)
    (fun j => if j ≤ i then tm S j else if j = i + 1 then X else tm S (j - 1))
    (by simp) (by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, tm_length])
    fun j _ => by
      rcases lt_trichotomy j i with h | rfl | h
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact tm_antitone S j.le_succ
      · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl]
        exact h2
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          Nat.add_sub_cancel]
        split_ifs with e
        · exact e ▸ h1
        · exact tm_antitone S (by omega)

section Insert

variable {S : Series G} {i : ℕ} {X : Subgroup G} (hi : i < S.length) (h1 : tm S (i + 1) ≤ X)
  (h2 : X ≤ tm S i)

theorem tm_insert_left {j : ℕ} (hj : j ≤ i) : tm (insert S i X hi h1 h2) j = tm S j :=
  (tm_mkSeries (by omega)).trans (ite_eq_left hj)

theorem tm_insert_mid : tm (insert S i X hi h1 h2) (i + 1) = X :=
  (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))

theorem tm_insert_right {j : ℕ} (hj : i < j) : tm (insert S i X hi h1 h2) (j + 1) = tm S j := by
  rcases le_or_gt j S.length with h | h
  · exact (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans
      ((ite_eq_right (by omega)).trans (by rw [Nat.add_sub_cancel])))
  · rw [tm_of_le _ (show S.length + 1 ≤ j + 1 by omega), tm_of_le S h.le]

theorem insert_isNormal (hS : S.IsNormal) (hX : X.Normal) :
    (insert S i X hi h1 h2).IsNormal := isNormal_iff.2 fun j => by
  rcases le_or_gt j i with h | h
  · rw [tm_insert_left hi h1 h2 h]; exact isNormal_iff.1 hS j
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h
    · rw [tm_insert_mid]; exact hX
    · rw [tm_insert_right hi h1 h2 h]; exact isNormal_iff.1 hS k

theorem insert_strict (hS : S.Strict) (n1 : tm S (i + 1) ≠ X) (n2 : X ≠ tm S i) :
    (insert S i X hi h1 h2).Strict := strict_iff.2 fun j hj => by
  replace hj : j < S.length + 1 := hj
  rcases lt_trichotomy j i with h | rfl | h
  · rw [tm_insert_left hi h1 h2 h, tm_insert_left hi h1 h2 h.le]
    exact strict_iff.1 hS j (by omega)
  · rw [tm_insert_mid, tm_insert_left hi h1 h2 le_rfl]; exact n2
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [tm_insert_right hi h1 h2 h]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h
    · rw [tm_insert_mid]; exact n1
    · rw [tm_insert_right hi h1 h2 h]; exact strict_iff.1 hS k (by omega)

theorem insert_properlyRefines (l1 : tm S (i + 1) < X) (l2 : X < tm S i) :
    (insert S i X hi h1 h2).ProperlyRefines S := by
  constructor
  · refine refines_iff.2 ⟨fun k => if k ≤ i then k else k + 1, by simp, ?_, fun k _ => ?_,
      fun k _ => ?_⟩
    · exact ite_eq_right (by omega)
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs with h
      · exact (tm_insert_left hi h1 h2 h).symm
      · exact (tm_insert_right hi h1 h2 (by omega)).symm
  · refine ⟨⟨i + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hi)⟩, fun k e => ?_⟩
    rw [← tm_val, ← tm_val S k] at e
    replace e : X = tm S k := (tm_insert_mid hi h1 h2).symm.trans e
    rcases le_or_gt (k : ℕ) i with h | h
    · exact (l2.trans_le (tm_antitone S h)).ne e
    · exact ((tm_antitone S h).trans_lt l1).ne' e

end Insert

/-- `grp.series.chief-iff-minimal-normal-factors`, (i) and (ii): a normal series without repetition
is a chief series exactly when no normal subgroup of `G` lies strictly between two consecutive
terms. -/
theorem isChief_iff {S : Series G} : S.IsChief ↔ S.IsNormal ∧ S.Strict ∧
    ∀ i < S.length, ∀ X : Subgroup G, X.Normal → ¬ (tm S (i + 1) < X ∧ X < tm S i) := by
  constructor
  · rintro ⟨hn, hs, h⟩
    exact ⟨hn, hs, fun i hi X hX hb => h _ (insert_isNormal hi hb.1.le hb.2.le hn hX)
      (insert_properlyRefines hi hb.1.le hb.2.le hb.1 hb.2)⟩
  · rintro ⟨hn, hs, h⟩
    refine ⟨hn, hs, fun T hT hr => ?_⟩
    obtain ⟨⟨j, _, _, _, hj⟩, k, hk⟩ := hr
    -- the first term of `S` that does not contain the new term
    have hex : ∃ i, ¬ T.term k ≤ tm S i := ⟨S.length, fun hle => hk (Fin.last _) (by
      rw [S.last]; exact le_bot_iff.1 (hle.trans_eq (tm_length S)))⟩
    classical
    obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have := Nat.find_spec hex
      rw [h0, tm_zero] at this
      exact this le_top
    have b1 : ¬ T.term k ≤ tm S (i + 1) := hi ▸ Nat.find_spec hex
    have b2 : T.term k ≤ tm S i := not_not.1 (Nat.find_min hex (hi ▸ i.lt_succ_self))
    have hlt : i < S.length := lt_of_not_ge fun hge => b1 (by
      rw [tm_of_le S hge] at b2; exact b2.trans bot_le)
    have e1 : tm S (i + 1) = T.term (j ⟨i + 1, by omega⟩) := by rw [← hj, ← tm_val]
    have e2 : tm S i = T.term (j ⟨i, by omega⟩) := by rw [← hj, ← tm_val]
    have b3 : tm S (i + 1) ≤ T.term k := by
      rw [e1] at b1 ⊢
      rcases le_total k (j ⟨i + 1, by omega⟩) with h' | h'
      · exact term_antitone T h'
      · exact absurd (term_antitone T h') b1
    refine h i hlt _ (hT k) ⟨lt_of_le_not_ge b3 b1, lt_of_le_of_ne b2 fun e => ?_⟩
    exact hk ⟨i, by omega⟩ (by rw [e, ← tm_val])

/-- `grp.series.chief-series-exists`: insert normal subgroups while that is possible. It stops,
because the terms of a series of length `n` without repetition are `n + 1` subgroups. -/
theorem exists_chief (G : Type u) [Group G] [Finite G] : ∃ S : Series G, S.IsChief := by
  by_contra hno
  have key : ∀ n : ℕ, ∃ S : Series G, S.IsNormal ∧ S.Strict ∧ n ≤ S.length := by
    intro n
    induction n with
    | zero => exact ⟨reduced (oneStep G), reduced_isNormal oneStep_isNormal, reduced_strict _,
        Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨S, hn, hs, hl⟩ := ih
      have : ¬ S.IsChief := fun h => hno ⟨S, h⟩
      rw [isChief_iff] at this
      push Not at this
      obtain ⟨i, hi, X, hX, l1, l2⟩ := this hn hs
      exact ⟨insert S i X hi l1.le l2.le, insert_isNormal hi _ _ hn hX,
        insert_strict hi _ _ hs l1.ne l2.ne, Nat.succ_le_succ hl⟩
  obtain ⟨S, _, hs, hl⟩ := key (Nat.card (Subgroup G))
  have inj : Function.Injective S.term := by
    have : StrictAnti S.term := fun a b hab => by
      have := tm_lt_of_strict hs hab (Nat.le_of_lt_succ b.2)
      rwa [tm_val, tm_val] at this
    exact this.injective
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-! ### A chief factor as a minimal normal subgroup of a quotient -/

/-- The factor `H / K` is the subgroup `H / K` of `G / K`. -/
theorem factor_equiv (H K : Subgroup G) [K.Normal] [(K.subgroupOf H).Normal] :
    ∃ e : Factor H K ≃* H.map (QuotientGroup.mk' K),
      ∀ h : H, (e (QuotientGroup.mk h) : G ⧸ K) = QuotientGroup.mk' K h := by
  let f := (QuotientGroup.mk' K).subgroupMap H
  have hk : f.ker = K.subgroupOf H := by
    ext x
    rw [MonoidHom.mem_ker, mem_subgroupOf, ← QuotientGroup.eq_one_iff]
    exact Subtype.ext_iff
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f ((QuotientGroup.mk' K).subgroupMap_surjective H)),
    fun _ => rfl⟩

/-- `grp.series.chief-iff-minimal-normal-factors`: if no normal subgroup of `G` lies strictly between
`K` and `H`, then `H / K` is a minimal normal subgroup of `G / K`, by the correspondence theorem. -/
theorem minimalNormal_of_between {H K : Subgroup G} [K.Normal] (hH : H.Normal) (hlt : K < H)
    (h : ∀ X : Subgroup G, X.Normal → ¬ (K < X ∧ X < H)) :
    MinimalNormal (H.map (QuotientGroup.mk' K)) := by
  have hs := QuotientGroup.mk'_surjective K
  refine ⟨hH.map _ hs, fun e => ?_, fun M hM hle => ?_⟩
  · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at e
    exact hlt.not_ge e
  · have hc : (H.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = H := by
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hlt.le]
    have l1 : K ≤ M.comap (QuotientGroup.mk' K) := by
      conv_lhs => rw [← QuotientGroup.ker_mk' K]
      exact MonoidHom.ker_le_comap _ _
    have l2 : M.comap (QuotientGroup.mk' K) ≤ H := (comap_mono hle).trans_eq hc
    rw [← map_comap_eq_self_of_surjective hs M]
    rcases l1.eq_or_lt with e | n1
    · left; rw [← e, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    · rcases l2.eq_or_lt with e | n2
      · right; rw [e]
      · exact absurd ⟨n1, n2⟩ (h _ (hM.comap _))

theorem minimalNormal_of_isChief {S : Series G} (hS : S.IsChief) {i : ℕ} (hi : i < S.length)
    [(tm S (i + 1)).Normal] : MinimalNormal ((tm S i).map (QuotientGroup.mk' (tm S (i + 1)))) :=
  have h := isChief_iff.1 hS
  minimalNormal_of_between (isNormal_iff.1 h.1 i) (tm_lt_of_strict h.2.1 i.lt_succ_self hi)
    (h.2.2 i hi)

/-- `Q` is a non-trivial elementary abelian `p`-group for a prime `p`: abelian, every non-identity
element of order `p`, and of order `p ^ d` with `d ≥ 1`. -/
def ElementaryAbelian (Q : Type u) [Group Q] : Prop :=
  ∃ p, p.Prime ∧ Ab Q ∧ (∀ x : Q, x ≠ 1 → orderOf x = p) ∧ ∃ d ≥ 1, Nat.card Q = p ^ d

/-- `G` acts irreducibly by conjugation on `H / K`: the factor is not trivial, and a subgroup `X` of
`H / K` with `g · x ∈ X` for all `g ∈ G`, `x ∈ X` is trivial or everything. -/
def ActsIrreducibly (H K : Subgroup G) : Prop :=
  ∃ (_ : (K.subgroupOf H).Normal) (hH : H.Normal), Nontrivial (Factor H K) ∧
    ∀ X : Subgroup (Factor H K),
      (∀ (g : G) (h : H), (QuotientGroup.mk h : Factor H K) ∈ X →
        (QuotientGroup.mk ⟨g * h * g⁻¹, hH.conj_mem h h.2 g⟩ : Factor H K) ∈ X) →
      X = ⊥ ∨ X = ⊤

/-- `grp.solvable.minimal-normal-elementary-abelian` for `H / K` in the solvable group `G / K`. -/
theorem elementary_of_minimalNormal [Finite G] (hG : Group.IsSolvable G) {H K : Subgroup G}
    [K.Normal] (hM : MinimalNormal (H.map (QuotientGroup.mk' K))) :
    FactorHas (fun Q _ => ElementaryAbelian Q) H K := by
  have hQ : Group.IsSolvable (G ⧸ K) := ((closure_properties.{u, u} G).2.1.2 K hG).1
  obtain ⟨hab, -⟩ := Nilpotent.FittingSolvable.minimalNormalOfSolvable _ hM.1 hM.2.1 hM.2.2
  have hab' : ∀ a ∈ H.map (QuotientGroup.mk' K), ∀ b ∈ H.map (QuotientGroup.mk' K),
      a * b = b * a := fun a ha b hb => congrArg Subtype.val (hab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  obtain ⟨p, hp, -, ho, -, d, hd, hc⟩ :=
    AbelianMinimalNormal.elementary_by_torsion _ hM hab' inferInstance
  have hn : (K.subgroupOf H).Normal := normal_of_normal inferInstance
  obtain ⟨e, -⟩ := factor_equiv H K
  refine ⟨hn, p, hp, fun a b => e.injective ?_, fun x hx => ?_, d, hd, ?_⟩
  · rw [map_mul, map_mul]; exact Subtype.ext (hab' _ (e a).2 _ (e b).2)
  · rw [← e.orderOf_eq, ← orderOf_coe]
    exact ho _ (e x).2 fun h => hx (e.injective (by rw [map_one]; exact Subtype.ext h))
  · rw [Nat.card_congr e.toEquiv, hc]

/-- The action on a minimal normal subgroup of `G / K` is irreducible; an invariant subgroup is
normal in `G / K` because `G → G / K` is onto. -/
theorem irreducible_of_minimalNormal {H K : Subgroup G} [K.Normal] (hH : H.Normal)
    (hM : MinimalNormal (H.map (QuotientGroup.mk' K))) : ActsIrreducibly H K := by
  have hn : (K.subgroupOf H).Normal := normal_of_normal inferInstance
  obtain ⟨e, he⟩ := factor_equiv H K
  have : Nontrivial (H.map (QuotientGroup.mk' K)) := (nontrivial_iff_ne_bot _).2 hM.2.1
  refine ⟨hn, hH, e.toEquiv.nontrivial, fun X hX => ?_⟩
  let j : Factor H K →* G ⧸ K := (H.map (QuotientGroup.mk' K)).subtype.comp e.toMonoidHom
  have hj : Function.Injective j := (subtype_injective _).comp e.injective
  have hN : (X.map j).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨x, hx, rfl⟩ g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K g
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨_, hX g h hx, ?_⟩
    change (e _ : G ⧸ K) = _ * (e _ : G ⧸ K) * _
    rw [he, he]
    simp
  have hle : X.map j ≤ H.map (QuotientGroup.mk' K) := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).2
  rcases hM.2.2 _ hN hle with h | h
  · exact Or.inl ((map_eq_bot_iff_of_injective X hj).1 h)
  · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
    have : j x ∈ X.map j := h ▸ (e x).2
    exact (mem_map_iff_mem hj).1 this

/-- `grp.solvable.chief-factors-elementary-abelian.proof-chief-factors-are-minimal-normal` -/
theorem chief_factors (G : Type u) [Group G] [Finite G] :
    List.TFAE [Group.IsSolvable G,
      ∀ S : Series G, S.IsChief → S.FactorsHave fun Q _ => ElementaryAbelian Q,
      ∃ S : Series G, S.IsChief ∧ S.FactorsHave fun Q _ => Ab Q] ∧
    (Group.IsSolvable G → ∀ S : Series G, S.IsChief →
      ∀ i : Fin S.length, ActsIrreducibly (S.term i.castSucc) (S.term i.succ)) := by
  constructor
  · tfae_have 1 → 2 := fun hG S hS => factorsHave_iff.2 fun i hi =>
      have := isNormal_iff.1 hS.1 (i + 1)
      elementary_of_minimalNormal hG (minimalNormal_of_isChief hS hi)
    tfae_have 2 → 3 := fun h => by
      obtain ⟨S, hS⟩ := exists_chief G
      exact ⟨S, hS, fun i => let ⟨a, _, _, b, _⟩ := h S hS i; ⟨a, b⟩⟩
    tfae_have 3 → 1 := fun ⟨S, _, hS⟩ => (derivedLength_le hS).1
    tfae_finish
  · intro _ S hS i
    rw [term_castSucc, term_succ]
    have := isNormal_iff.1 hS.1 (i + 1)
    exact irreducible_of_minimalNormal (isNormal_iff.1 hS.1 i) (minimalNormal_of_isChief hS i.2)

end Arche.Lessons.Solvable.ChiefFactorsOfSolvable
