import Mathlib
namespace Arche.Lessons.OrdinalSets.OmegaOne
open Set Ordinal Cardinal
noncomputable abbrev W := Iio (ω₁ : Ordinal.{0})

theorem smallOrd (a : Ordinal.{0}) : (Iio a).Countable ↔ a < ω₁ := by
  rw [← countable_coe_iff, ToType.mk.toEquiv.countable_iff,
    ← mk_le_aleph0_iff, mk_toType, card_le_iff, succ_aleph0, ord_aleph]

-- Transport the predecessor order to the range of its numbering.
theorem presentation (a : Ordinal.{0}) (ha : (Iio a).Countable) :
    ∃ (s : Set ℕ) (r : s → s → Prop), Nonempty (r ≃r ((· < ·) : Iio a → Iio a → Prop)) := by
  obtain ⟨f,hf⟩ := ha.to_subtype.exists_injective_nat
  let e := (Equiv.ofInjective f hf).symm
  exact ⟨range f, fun x y => e x < e y, ⟨⟨e,by intros; rfl⟩⟩⟩

theorem large : ¬ Countable W := by
  change ¬ Countable (Iio (ω₁ : Ordinal.{0}))
  rw [Set.countable_coe_iff]
  exact fun h => lt_irrefl _ ((smallOrd _).mp h)

theorem initial (a : W) : (Iio a).Countable :=
  ((smallOrd _).mpr a.property).preimage Subtype.val_injective

theorem through (a : W) : (Iic a).Countable := by
  rw [← Iio_union_right]
  exact (initial a).union (countable_singleton _)

theorem higher (a : W) : ∃ b : W, a < b := by
  by_contra! h
  exact large (countable_coe_iff.mpr ((through a).mono (show (univ : Set W) ⊆ Iic a from
    fun b _ => h b)) |> fun h' => (Equiv.Set.univ W).countable_iff.mp h')

theorem bound (s : Set W) (hs : s.Countable) : ∃ l, IsLUB s l := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨⟨0, lt_trans omega0_pos omega0_lt_omega_one⟩,
      by simp [IsLUB, IsLeast, lowerBounds, upperBounds, Subtype.mk_le_mk]⟩
  let t := Subtype.val '' s
  have hb : BddAbove t := ⟨ω₁, by rintro _ ⟨x, _, rfl⟩; exact x.property.le⟩
  have hu : Iio (sSup t) = ⋃ a ∈ t, Iio a := by
    ext x
    simp only [mem_Iio, lt_csSup_iff hb (hn.image _), mem_iUnion, exists_prop]
  have hl : sSup t < ω₁ := by
    rw [← smallOrd, hu]
    exact (hs.image _).biUnion (fun _ ⟨x, _, e⟩ => e ▸ (smallOrd _).mpr x.property)
  refine ⟨⟨_, hl⟩, fun x hx => le_csSup hb (mem_image_of_mem _ hx), ?_⟩
  intro b h
  change sSup t ≤ b.val
  exact csSup_le (show t.Nonempty from hn.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h hx)

def Limit (l : W) := (∃ x, x < l) ∧ ∀ x < l, ∃ y < l, x < y
def Closed (C : Set W) := ∀ l, Limit l → (∀ x < l, ∃ y ∈ C, y < l ∧ x < y) → l ∈ C
def UB (C : Set W) := ∀ x : W, ∃ y ∈ C, x < y
def Club (C : Set W) := Closed C ∧ UB C
def Stationary (S : Set W) := ∀ C, Club C → (S ∩ C).Nonempty

theorem climb (a : W) (P : ℕ → W → W → Prop)
    (h : ∀ i x, ∃ y, x < y ∧ P i x y) :
    ∃ (g : ℕ → W) (l : W), a < l ∧ Limit l ∧ StrictMono g ∧
      (∀ i, P i (g i) (g (i+1))) ∧ (∀ i, g i < l) ∧ ∀ x < l, ∃ i, x < g i := by
  classical
  choose f hf using h
  let g : ℕ → W := Nat.rec a f
  have m : StrictMono g := strictMono_nat_of_lt_succ fun i => (hf i (g i)).1
  obtain ⟨l, hl⟩ := bound _ (countable_range g)
  have below (i : ℕ) : g i < l := (m i.lt_succ_self).trans_le (hl.1 (mem_range_self (i+1)))
  have co (x) (hx : x < l) : ∃ i, x < g i := by
    by_contra! h'
    exact hx.not_ge (hl.2 (by rintro _ ⟨i, rfl⟩; exact h' i))
  refine ⟨g, l, below 0, ⟨⟨_, below 0⟩, ?_⟩, m, fun i => (hf i (g i)).2, below, co⟩
  intro x hx
  obtain ⟨i, hi⟩ := co x hx
  exact ⟨_, below i, hi⟩

theorem meet (C : ℕ → Set W) (h : ∀ n, Club (C n)) : Club (⋂ n, C n) := by
  constructor
  · intro l hl co
    refine mem_iInter.mpr fun n => (h n).1 l hl ?_
    intro x hx
    obtain ⟨y, hy, p⟩ := co x hx
    exact ⟨y, mem_iInter.mp hy n, p⟩
  intro a
  obtain ⟨g,l,ha,hl,m,p,b,co⟩ := climb a (fun i _ y => y ∈ C (Nat.unpair i).2)
    (fun i x => by obtain ⟨y,u,v⟩ := (h (Nat.unpair i).2).2 x; exact ⟨y,v,u⟩)
  refine ⟨l, mem_iInter.mpr fun n => (h n).1 l hl ?_, ha⟩
  intro x hx
  obtain ⟨i, hi⟩ := co x hx
  exact ⟨_, by simpa using p (Nat.pair i n), b (Nat.pair i n + 1),
    hi.trans (m (Nat.lt_succ_of_le (Nat.left_le_pair i n)))⟩

def diag (C : W → Set W) := {l | ∀ β < l, l ∈ C β}

theorem diagonal (C : W → Set W) (h : ∀ β, Club (C β)) : Club (diag C) := by
  constructor
  · intro l hl co β hβ
    apply (h β).1 l hl
    intro x hx
    obtain ⟨y, hy, yl, xy⟩ := co _ (max_lt hx hβ)
    exact ⟨y, hy β ((le_max_right _ _).trans_lt xy), yl, (le_max_left _ _).trans_lt xy⟩
  intro a
  have step (_ : ℕ) (x : W) : ∃ y, x < y ∧ ∀ β ≤ x, y ∈ C β := by
    have := (through x).to_subtype
    have : Nonempty (Iic x) := ⟨⟨x, mem_Iic.mpr le_rfl⟩⟩
    obtain ⟨f,hf⟩ := exists_surjective_nat (Iic x)
    obtain ⟨y,hy,xy⟩ := (meet (fun i => C (f i)) (fun i => h _)).2 x
    refine ⟨y,xy,fun β hb => ?_⟩
    obtain ⟨i,hi⟩ := hf ⟨β,hb⟩
    simpa [hi] using mem_iInter.mp hy i
  obtain ⟨g,l,ha,hl,m,p,b,co⟩ := climb a _ step
  refine ⟨l, ?_, ha⟩
  intro β hb
  obtain ⟨k,hk⟩ := co β hb
  apply (h β).1 l hl
  intro x hx
  obtain ⟨i,hi⟩ := co x hx
  exact ⟨_, p (max k i) β (hk.le.trans (m.monotone (le_max_left _ _))), b _,
    hi.trans (m (Nat.lt_succ_of_le (le_max_right _ _)))⟩

/-- logic.sets.omega-one.proof, parts (a), (b) and (c). -/
theorem omegaOne : (∀ a : Ordinal.{0}, (Iio a).Countable →
    ∃ (s : Set ℕ) (r : s → s → Prop), Nonempty (r ≃r ((· < ·) : Iio a → Iio a → Prop))) ∧
    (∀ a : Ordinal.{0}, (Iio a).Countable ↔ a < ω₁) ∧
    ¬ Countable W ∧ (∀ s : Set W, s.Countable → ∃ l, IsLUB s l) ∧
    (∀ C : ℕ → Set W, (∀ n, Club (C n)) → Club (⋂ n, C n)) ∧
    (∀ C : W → Set W, (∀ β, Club (C β)) → Club (diag C)) :=
  ⟨presentation, smallOrd, large, bound, meet, diagonal⟩
end Arche.Lessons.OrdinalSets.OmegaOne
