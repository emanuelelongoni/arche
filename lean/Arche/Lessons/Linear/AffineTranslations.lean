import Mathlib
import Arche.Lessons.Linear.AffineTwoTransitive

namespace Arche.Lessons.Linear.AffineTranslations

open Arche.Lessons.Linear.AffineTwoTransitive

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (H : Subgroup (V ≃ₗ[F] V))

/- Translation coordinates used by both proofs. AffineEquiv.constVAdd adds on the
left, which agrees with addition on the right in V. -/
/-- grp.linear.translations-self-centralising-in-affine-group. Translation by c. -/
def t (c : V) : affineGroup H :=
  ⟨AffineEquiv.constVAdd F V c, H.one_mem⟩

/-- grp.linear.translations-self-centralising-in-affine-group. The zero shift is the identity. -/
lemma t_zero : t H 0 = 1 := Subtype.ext (AffineEquiv.constVAdd_zero F V)

/-- grp.linear.translations-self-centralising-in-affine-group. Composition adds translation vectors. -/
lemma t_add (b c : V) : t H (b + c) = t H b * t H c :=
  Subtype.ext (AffineEquiv.constVAdd_add F V b c)

/-- grp.linear.translations-minimal-normal-in-affine-group. Inversion negates the vector. -/
lemma t_neg (c : V) : t H (-c) = (t H c)⁻¹ :=
  Subtype.ext (AffineEquiv.constVAdd_symm F V c).symm

/-- grp.linear.translations-self-centralising-in-affine-group. Evaluation at zero recovers the vector. -/
lemma t_inj : Function.Injective (t H) := by
  intro b c e
  have he := congrArg (fun f : affineGroup H => f.val (0 : V)) e
  change b + 0 = c + 0 at he
  simpa using he

/-- grp.linear.translations-minimal-normal-in-affine-group. The subgroup T_W. -/
def shifts (W : AddSubgroup V) : Subgroup (affineGroup H) where
  carrier := {f | ∃ c ∈ W, t H c = f}
  one_mem' := ⟨0, W.zero_mem, t_zero H⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨_, W.add_mem hb hc, t_add H b c⟩
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, W.neg_mem hc, t_neg H c⟩

/-- grp.linear.translations-self-centralising-in-affine-group. All translations. -/
abbrev T := shifts H ⊤

/-- grp.linear.translations-minimal-normal-in-affine-group. Coordinate membership in T_W. -/
lemma mem_shifts (W : AddSubgroup V) (c : V) : t H c ∈ shifts H W ↔ c ∈ W := by
  constructor
  · rintro ⟨b, hb, e⟩
    exact t_inj H e ▸ hb
  · exact fun hc => ⟨c, hc, rfl⟩

/-- grp.linear.translations-self-centralising-in-affine-group. Each translation belongs to T. -/
lemma t_mem (c : V) : t H c ∈ T H := ⟨c, trivial, rfl⟩

/-- grp.linear.translations-self-centralising-in-affine-group. The equivalent linear-part description. -/
lemma mem_T (f : affineGroup H) : f ∈ T H ↔ f.val.linear = 1 := by
  constructor
  · rintro ⟨c, _, rfl⟩
    rfl
  · intro e
    refine ⟨f.val 0, trivial, Subtype.ext (AffineEquiv.ext fun v => ?_)⟩
    change f.val 0 + v = f.val v
    have hv := f.val.map_vadd (0 : V) v
    simp only [vadd_eq_add, add_zero, e] at hv
    exact (add_comm _ _).trans hv.symm

/-- grp.linear.translations-self-centralising-in-affine-group. Part 1. -/
def Conjugation : Prop :=
  (∀ f ∈ T H, ∀ g ∈ T H, f * g = g * f) ∧
  (∀ (f : affineGroup H) (c : V), f * t H c * f⁻¹ = t H (f.val.linear c)) ∧
  (T H).Normal ∧
  ∀ (f : affineGroup H) (c : V), f * t H c = t H c * f ↔ f.val.linear c = c

/-- grp.linear.translations-self-centralising-in-affine-group. Part 3. Two distinct nonzero vectors together with zero express the size hypothesis. -/
def CentreFormula : Prop :=
  (∀ f : affineGroup H, f ∈ Subgroup.center (affineGroup H) ↔
    ∃ c : V, t H c = f ∧ ∀ h ∈ H, h c = c) ∧
  ((∀ c w : V, c ≠ 0 → w ≠ 0 → ∃ h ∈ H, h c = w) →
    (∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y) → Subgroup.center (affineGroup H) = ⊥)

/-- grp.linear.translations-self-centralising-in-affine-group.proof-conjugate-a-translation -/
theorem conjugateATranslation :
    Conjugation H ∧ Subgroup.centralizer (T H : Set (affineGroup H)) = T H ∧
    CentreFormula H := by
  -- conjugation: AffineEquiv.map_vadd expresses additivity of the linear part.
  have conjugation : Conjugation H := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨b, _, rfl⟩ _ ⟨c, _, rfl⟩
      rw [← t_add, ← t_add, add_comm]
    have formula (f : affineGroup H) (c : V) :
        f * t H c * f⁻¹ = t H (f.val.linear c) := by
      apply mul_inv_eq_iff_eq_mul.mpr
      exact Subtype.ext (AffineEquiv.ext fun u => f.val.map_vadd u c)
    refine ⟨formula, ⟨?_⟩, ?_⟩
    · rintro _ ⟨c, _, rfl⟩ f
      rw [formula]
      exact t_mem H _
    · intro f c
      rw [← mul_inv_eq_iff_eq_mul, formula, (t_inj H).eq_iff]
  have comm := conjugation.2.2.2
  -- centraliser: Subgroup.mem_centralizer_iff tests every translation.
  have centraliser : Subgroup.centralizer (T H : Set (affineGroup H)) = T H := by
    ext f
    rw [Subgroup.mem_centralizer_iff, mem_T]
    constructor
    · intro hf
      exact LinearEquiv.ext fun c => (comm f c).mp (hf _ (t_mem H c)).symm
    · rintro hf _ ⟨c, _, rfl⟩
      exact ((comm f c).mpr (by rw [hf]; rfl)).symm
  -- centre: Subgroup.mem_center_iff tests every affine map.
  have centre : CentreFormula H := by
    have criterion (f : affineGroup H) : f ∈ Subgroup.center (affineGroup H) ↔
        ∃ c : V, t H c = f ∧ ∀ h ∈ H, h c = c := by
      rw [Subgroup.mem_center_iff]
      constructor
      · intro hf
        have ht : f ∈ T H := by
          rw [← centraliser]
          exact Subgroup.mem_centralizer_iff.mpr fun g _ => hf g
        obtain ⟨c, _, rfl⟩ := ht
        refine ⟨c, rfl, fun h hh => ?_⟩
        exact (comm ⟨h.toAffineEquiv, hh⟩ c).mp (hf _)
      · rintro ⟨c, rfl, hc⟩ g
        exact (comm g c).mpr (hc _ g.property)
    refine ⟨criterion, ?_⟩
    rintro trans ⟨x, y, hx, hy, hxy⟩
    apply eq_bot_iff.mpr
    intro f hf
    obtain ⟨c, rfl, hc⟩ := (criterion f).mp hf
    suffices c = 0 by rw [this, t_zero]; exact Subgroup.one_mem _
    by_contra hn
    obtain ⟨w, hw, hwc⟩ : ∃ w : V, w ≠ 0 ∧ w ≠ c := by
      by_cases e : x = c
      · exact ⟨y, hy, e ▸ hxy.symm⟩
      · exact ⟨x, hx, e⟩
    obtain ⟨h, hh, he⟩ := trans c w hn hw
    exact hwc (he.symm.trans (hc h hh))
  exact ⟨conjugation, centraliser, centre⟩

/-- grp.linear.translations-self-centralising-in-affine-group -/
theorem selfCentralising :
    Conjugation H ∧ Subgroup.centralizer (T H : Set (affineGroup H)) = T H ∧
    CentreFormula H := conjugateATranslation H

/-- grp.linear.translations-minimal-normal-in-affine-group. Additive invariance, without scalar closure. -/
def Invariant (W : AddSubgroup V) : Prop := ∀ h ∈ H, ∀ w ∈ W, h w ∈ W

/-- grp.linear.translations-minimal-normal-in-affine-group. The condition in parts 3 and 4. -/
def OnlyTrivial : Prop := ∀ W : AddSubgroup V, Invariant H W → W = ⊥ ∨ W = ⊤

/-- grp.linear.translations-minimal-normal-in-affine-group. Definition from grp.series.minimal-normal-subgroup, with normality in the ambient group. -/
def MinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- grp.linear.translations-minimal-normal-in-affine-group. Part 1. -/
def Inside : Prop :=
  ∀ N : Subgroup (affineGroup H), N ≤ T H →
    (N.Normal ↔ ∃ W : AddSubgroup V, Invariant H W ∧ N = shifts H W)

/-- grp.linear.translations-minimal-normal-in-affine-group. Part 2. -/
def Commutator : Prop :=
  ∀ N : Subgroup (affineGroup H), N.Normal →
    (∀ f ∈ N, ∀ c : V, t H (f.val.linear c - c) ∈ N ∧
      t H (f.val.linear c - c) = f * t H c * f⁻¹ * (t H c)⁻¹) ∧
    (N ≠ ⊥ → N ⊓ T H ≠ ⊥)

/-- grp.linear.translations-minimal-normal-in-affine-group. Part 4. -/
def UniqueConclusion : Prop :=
  OnlyTrivial H →
    (∀ N : Subgroup (affineGroup H), N.Normal → N ≠ ⊥ → T H ≤ N) ∧
    (∀ M : Subgroup (affineGroup H), MinimalNormal M → M = T H)

/-- grp.linear.translations-minimal-normal-in-affine-group.proof-commutator-with-a-translation -/
theorem commutatorWithATranslation [Nontrivial V] :
    Inside H ∧ Commutator H ∧ (MinimalNormal (T H) ↔ OnlyTrivial H) ∧
    UniqueConclusion H := by
  have formula := (selfCentralising H).1.2.1
  -- normal-inside-translations: pull back N along c ↦ t_c and test conjugates.
  have inside : Inside H := by
    intro N hNT
    constructor
    · intro hn
      let W : AddSubgroup V := {
        carrier := {c | t H c ∈ N}
        zero_mem' := by change t H 0 ∈ N; rw [t_zero]; exact N.one_mem
        add_mem' := by
          intro b c hb hc
          change t H (b + c) ∈ N
          rw [t_add]
          exact N.mul_mem hb hc
        neg_mem' := by
          intro c hc
          change t H (-c) ∈ N
          rw [t_neg]
          exact N.inv_mem hc }
      have he : N = shifts H W := by
        apply le_antisymm
        · intro f hf
          obtain ⟨c, _, rfl⟩ := hNT hf
          exact ⟨c, hf, rfl⟩
        · rintro _ ⟨c, hc, rfl⟩
          exact hc
      refine ⟨W, ?_, he⟩
      intro h hh w hw
      have hc := hn.conj_mem (t H w) hw ⟨h.toAffineEquiv, hh⟩
      rw [formula] at hc
      exact hc
    · rintro ⟨W, hw, rfl⟩
      constructor
      rintro _ ⟨w, hmem, rfl⟩ f
      rw [formula]
      exact (mem_shifts H W _).mpr (hw _ f.property w hmem)
  -- commutator: Subgroup.Normal.conj_mem keeps the bracketed conjugate in N.
  have commutator : Commutator H := by
    intro N hn
    have product (f : affineGroup H) (hf : f ∈ N) (c : V) :
        t H (f.val.linear c - c) ∈ N ∧
        t H (f.val.linear c - c) = f * t H c * f⁻¹ * (t H c)⁻¹ := by
      have hk : f * (t H c * f⁻¹ * (t H c)⁻¹) ∈ N :=
        N.mul_mem hf (hn.conj_mem _ (N.inv_mem hf) _)
      have e : f * t H c * f⁻¹ * (t H c)⁻¹ = t H (f.val.linear c - c) := by
        rw [formula, sub_eq_add_neg, t_add, t_neg]
      refine ⟨?_, e.symm⟩
      rw [← e]
      simpa only [mul_assoc] using hk
    refine ⟨product, ?_⟩
    intro hne
    by_cases hNT : N ≤ T H
    · rwa [inf_eq_left.mpr hNT]
    · obtain ⟨f, hf, hft⟩ : ∃ f ∈ N, f ∉ T H := by
        by_contra! h
        exact hNT (fun _ hx => h _ hx)
      obtain ⟨c, hc⟩ : ∃ c : V, f.val.linear c ≠ c := by
        by_contra! h
        exact hft ((mem_T H f).mpr (LinearEquiv.ext h))
      have hm : t H (f.val.linear c - c) ∈ N ⊓ T H :=
        ⟨(product f hf c).1, t_mem H _⟩
      intro e
      rw [e, Subgroup.mem_bot, ← t_zero H] at hm
      exact hc (sub_eq_zero.mp (t_inj H hm))
  -- minimal: compare the two endpoints under W ↦ T_W.
  have minimal : MinimalNormal (T H) ↔ OnlyTrivial H := by
    have normal : (T H).Normal := (selfCentralising H).1.2.2.1
    have nonzero : T H ≠ ⊥ := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      intro e
      have hm := t_mem H v
      rw [e, Subgroup.mem_bot, ← t_zero H] at hm
      exact hv (t_inj H hm)
    have bottom : shifts H ⊥ = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨c, hc, rfl⟩
      rw [AddSubgroup.mem_bot] at hc
      rw [hc, t_zero]
      exact Subgroup.one_mem _
    have inj : Function.Injective (shifts H) := by
      intro W U e
      ext c
      rw [← mem_shifts H W, ← mem_shifts H U, e]
    constructor
    · intro ht W hw
      have le : shifts H W ≤ T H := by
        rintro _ ⟨c, _, rfl⟩
        exact t_mem H c
      have hn := (inside _ le).mpr ⟨W, hw, rfl⟩
      exact (ht.2.2 _ hn le).imp (fun e => inj (e.trans bottom.symm)) (fun e => inj e)
    · refine fun only => ⟨normal, nonzero, ?_⟩
      intro N hn le
      obtain ⟨W, hw, rfl⟩ := (inside N le).mp hn
      rcases only W hw with rfl | rfl
      · exact Or.inl bottom
      · exact Or.inr rfl
  -- unique: Subgroup.normal_inf_normal gives normality of N ⊓ T.
  have unique : UniqueConclusion H := by
    intro only
    have ht := minimal.mpr only
    have contains (N : Subgroup (affineGroup H)) (hn : N.Normal) (hne : N ≠ ⊥) : T H ≤ N := by
      have htn := ht.1
      have hi : (N ⊓ T H).Normal := Subgroup.normal_inf_normal _ _
      have e := (ht.2.2 _ hi inf_le_right).resolve_left ((commutator N hn).2 hne)
      exact e.ge.trans inf_le_left
    refine ⟨contains, fun M hm => ?_⟩
    exact ((hm.2.2 _ ht.1 (contains M hm.1 hm.2.1)).resolve_left ht.2.1).symm
  exact ⟨inside, commutator, minimal, unique⟩

/-- grp.linear.translations-minimal-normal-in-affine-group -/
theorem minimalNormalTranslations [Nontrivial V] :
    Inside H ∧ Commutator H ∧ (MinimalNormal (T H) ↔ OnlyTrivial H) ∧
    UniqueConclusion H := commutatorWithATranslation H

end Arche.Lessons.Linear.AffineTranslations
