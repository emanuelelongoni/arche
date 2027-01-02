import Mathlib.Order.ModularLattice
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Lengths of maximal chains in a modular lattice

A chain in the interval `[a, b]` is a set of pairwise comparable elements of the interval, and it is
maximal if no strictly larger set is a chain in the interval. The length of a finite chain is its
number of elements minus one. For the inductions, a finite maximal chain from `a` to `b` is also
recorded as a path of covers `a ⋖ x_1 ⋖ ⋯ ⋖ b`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Order.ModularChainLengths

open Set

/-- `C` is a chain in the interval `[a, b]`, maximal among the chains in `[a, b]`. -/
def IsMaximalChain {L : Type*} [PartialOrder L] (a b : L) (C : Set L) : Prop :=
  C ⊆ Icc a b ∧ IsChain (· ≤ ·) C ∧ ∀ D ⊆ Icc a b, IsChain (· ≤ ·) D → C ⊆ D → D = C

/-- `Path a b n`: there are covers `a = x_0 ⋖ x_1 ⋖ ⋯ ⋖ x_n = b`. -/
inductive Path {L : Type*} [PartialOrder L] : L → L → ℕ → Prop
  | nil (a : L) : Path a a 0
  | cons {a c b : L} {n : ℕ} : a ⋖ c → Path c b n → Path a b (n + 1)

/-! ## The preliminary facts -/

section Preliminary

variable {L : Type*} [PartialOrder L] {a b : L} {C : Set L}

/-- An element of the interval comparable with all of a maximal chain belongs to it. -/
theorem IsMaximalChain.mem_of_comparable (hC : IsMaximalChain a b C) {z : L} (hz : z ∈ Icc a b)
    (h : ∀ c ∈ C, z ≤ c ∨ c ≤ z) : z ∈ C := by
  have hD : IsChain (· ≤ ·) (insert z C) := hC.2.1.insert fun c hc _ => h c hc
  rw [← hC.2.2 _ (insert_subset hz hC.1) hD (subset_insert z C)]
  exact mem_insert z C

theorem IsMaximalChain.left_mem (hC : IsMaximalChain a b C) (hab : a ≤ b) : a ∈ C :=
  hC.mem_of_comparable ⟨le_rfl, hab⟩ fun _ hc => Or.inl (hC.1 hc).1

theorem IsMaximalChain.right_mem (hC : IsMaximalChain a b C) (hab : a ≤ b) : b ∈ C :=
  hC.mem_of_comparable ⟨hab, le_rfl⟩ fun _ hc => Or.inr (hC.1 hc).2

/-- A finite chain from `a` to `b` is maximal exactly when each step is a cover. -/
theorem maximal_iff_covers {n : ℕ} (x : Fin (n + 1) → L) (hx : StrictMono x) (h0 : x 0 = a)
    (hn : x (Fin.last n) = b) :
    IsMaximalChain a b (range x) ↔ ∀ i : Fin n, x i.castSucc ⋖ x i.succ := by
  have hsub : range x ⊆ Icc a b := by
    rintro _ ⟨i, rfl⟩
    exact ⟨h0 ▸ hx.monotone (Fin.zero_le i), hn ▸ hx.monotone (Fin.le_last i)⟩
  constructor
  · intro hC i
    refine ⟨hx Fin.castSucc_lt_succ, fun z h1 h2 => ?_⟩
    have hz : z ∈ range x := by
      refine hC.mem_of_comparable ⟨(hsub ⟨_, rfl⟩).1.trans h1.le, h2.le.trans (hsub ⟨_, rfl⟩).2⟩ ?_
      rintro _ ⟨j, rfl⟩
      rcases le_or_gt j i.castSucc with h | h
      · exact Or.inr ((hx.monotone h).trans h1.le)
      · exact Or.inl (h2.le.trans (hx.monotone (Fin.castSucc_lt_iff_succ_le.1 h)))
    obtain ⟨j, rfl⟩ := hz
    have h3 := hx.lt_iff_lt.1 h1
    have h4 := hx.lt_iff_lt.1 h2
    exact absurd (Fin.castSucc_lt_iff_succ_le.1 h3) (not_le.2 h4)
  · intro hcov
    refine ⟨hsub, ?_, fun D hD hchain hxD => ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact (le_total i j).imp (fun h => hx.monotone h) fun h => hx.monotone h
    · refine Subset.antisymm (fun w hw => ?_) hxD
      by_contra hwx
      have hne : ∀ i, w ≠ x i := fun i h => hwx ⟨i, h.symm⟩
      have hcomp : ∀ i, w < x i ∨ x i < w := fun i => by
        rcases hchain.total hw (hxD ⟨i, rfl⟩) with h | h
        · exact Or.inl (h.lt_of_ne (hne i))
        · exact Or.inr (h.lt_of_ne (hne i).symm)
      -- the least index with `w < x i`
      obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (n + 1)))
        {i | w < x i} ⟨Fin.last n, by
          change w < x (Fin.last n)
          exact (hn ▸ (hD hw).2).lt_of_ne (hne _)⟩
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact (lt_of_lt_of_le (show w < x 0 from hi) (h0 ▸ (hD hw).1)).false
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
      have hj : x j.castSucc < w :=
        (hcomp j.castSucc).resolve_left fun h => hmin _ h Fin.castSucc_lt_succ
      exact (hcov j).2 hj hi

/-- A finite maximal chain with `n + 1` elements is a path of `n` covers: remove the least element
`a`; the least remaining element covers `a`, and the rest is a maximal chain above it. -/
theorem IsMaximalChain.path : ∀ (n : ℕ) {a b : L} {C : Set L}, a ≤ b → IsMaximalChain a b C →
    C.Finite → C.ncard = n + 1 → Path a b n
  | 0, a, b, C, hab, hC, _, hcard => by
    obtain ⟨c, rfl⟩ := ncard_eq_one.1 hcard
    have h1 : a = c := hC.left_mem hab
    have h2 : b = c := hC.right_mem hab
    rw [h1, h2]
    exact Path.nil c
  | n + 1, a, b, C, hab, hC, hfin, hcard => by
    have ha := hC.left_mem hab
    have hcard' : (C \ {a}).ncard = n + 1 := by
      rw [ncard_sdiff_singleton_of_mem ha, hcard]
      rfl
    have hne : (C \ {a}).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨c, hc⟩ := (hfin.sdiff).exists_minimal hne
    have hcC : c ∈ C := hc.prop.1
    have hleast : ∀ d ∈ C \ {a}, c ≤ d := fun d hd => by
      rcases hC.2.1.total hcC hd.1 with h | h
      · exact h
      · exact hc.le_of_le hd h
    have hac : a < c := (hC.1 hcC).1.lt_of_ne fun h => hc.prop.2 h.symm
    have hcov : a ⋖ c := by
      refine ⟨hac, fun z h1 h2 => ?_⟩
      have hz : z ∈ C := by
        refine hC.mem_of_comparable ⟨h1.le, h2.le.trans (hC.1 hcC).2⟩ fun d hd => ?_
        by_cases hda : d = a
        · exact Or.inr (hda ▸ h1.le)
        · exact Or.inl (h2.le.trans (hleast d ⟨hd, hda⟩))
      exact (h2.trans_le (hleast z ⟨hz, h1.ne'⟩)).false
    refine Path.cons hcov (IsMaximalChain.path n (hC.1 hcC).2 ⟨fun d hd => ?_, ?_, ?_⟩
      hfin.sdiff hcard')
    · exact ⟨hleast d hd, (hC.1 hd.1).2⟩
    · exact hC.2.1.mono sdiff_subset
    · intro D hD hchain hCD
      have haD : a ∉ D := fun h => (hac.trans_le (hD h).1).false
      have h := hC.2.2 (insert a D)
        (insert_subset ⟨le_rfl, hab⟩ fun d hd => ⟨hac.le.trans (hD hd).1, (hD hd).2⟩)
        (hchain.insert fun d hd _ => Or.inl (hac.le.trans (hD hd).1))
        (fun d hd => by
          by_cases hda : d = a
          · exact Or.inl hda
          · exact Or.inr (hCD ⟨hd, hda⟩))
      rw [← h, insert_sdiff_of_mem _ (mem_singleton a), sdiff_singleton_eq_self haD]

theorem IsMaximalChain.path_ncard (hab : a ≤ b) (hC : IsMaximalChain a b C) (hfin : C.Finite) :
    Path a b (C.ncard - 1) ∧ 0 < C.ncard := by
  have hpos : 0 < C.ncard := (ncard_pos hfin).2 ⟨a, hC.left_mem hab⟩
  exact ⟨hC.path _ hab hfin (by omega), hpos⟩

theorem Path.le {a b : L} {n : ℕ} (h : Path a b n) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact h.le.trans ih

theorem Path.append {a b c : L} {n m : ℕ} (h : Path a b n) (h' : Path b c m) :
    Path a c (n + m) := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | cons h _ ih =>
    rw [Nat.add_right_comm]
    exact Path.cons h (ih h')

end Preliminary

/-! ## Proof A: induct across a diamond -/

section Diamond

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- Joining each `x_i` with `y` gives a chain in which each step is an equality or a cover; deleting
the repetitions leaves a maximal chain that is not longer. -/
theorem Path.join {x b : L} {n : ℕ} (h : Path x b n) (y : L) :
    ∃ l ≤ n, Path (x ⊔ y) (b ⊔ y) l := by
  induction h with
  | nil a => exact ⟨0, le_rfl, Path.nil _⟩
  | @cons a c b n hac _ ih =>
    obtain ⟨l, hl, hp⟩ := ih
    -- `c ⊓ (a ⊔ y)` lies between `a` and `c`
    have hw : c ⊔ (a ⊔ y) = c ⊔ y := by
      rw [← sup_assoc, sup_eq_left.2 hac.le]
    rcases hac.eq_or_eq (le_inf hac.le le_sup_left) (inf_le_left : c ⊓ (a ⊔ y) ≤ c) with h | h
    · have hcov : a ⊔ y ⋖ c ⊔ (a ⊔ y) :=
        covBy_sup_of_inf_covBy_left (by rw [h]; exact hac)
      rw [hw] at hcov
      exact ⟨l + 1, Nat.succ_le_succ hl, Path.cons hcov hp⟩
    · have hle : c ≤ a ⊔ y := inf_eq_left.1 h
      have heq : c ⊔ y = a ⊔ y := by rw [← hw, sup_eq_right.2 hle]
      rw [← heq]
      exact ⟨l, Nat.le_succ_of_le hl, hp⟩

/-- The induction of Proof A: two paths of covers between the same elements have the same length. -/
theorem Path.length_unique : ∀ (n : ℕ) {a b : L} {m : ℕ}, Path a b n → Path a b m → m = n
  | 0, _, _, _, hx, hy => by
    cases hx
    cases hy with
    | nil => rfl
    | cons h hp => exact absurd h.lt hp.le.not_gt
  | n + 1, a, b, m, hx, hy => by
    cases hx with
    | @cons _ x₁ _ _ hax hxb =>
    cases hy with
    | nil => exact absurd hax.lt hxb.le.not_gt
    | @cons _ y₁ _ m hay hyb =>
    by_cases hxy : x₁ = y₁
    · subst hxy
      rw [Path.length_unique n hxb hyb]
    · -- the two first steps meet in `a`, so their join covers both
      have hmeet : x₁ ⊓ y₁ = a := by
        rcases hax.eq_or_eq (le_inf hax.le hay.le) (inf_le_left : x₁ ⊓ y₁ ≤ x₁) with h | h
        · exact h
        · rcases hay.eq_or_eq hax.le (inf_eq_left.1 h) with h' | h'
          · exact absurd h' hax.ne'
          · exact absurd h' hxy
      have hcy : y₁ ⋖ x₁ ⊔ y₁ := covBy_sup_of_inf_covBy_left (by rw [hmeet]; exact hax)
      have hcx : x₁ ⋖ x₁ ⊔ y₁ := covBy_sup_of_inf_covBy_right (by rw [hmeet]; exact hay)
      obtain ⟨l, _, hcb⟩ := hxb.join y₁
      rw [sup_eq_left.2 hyb.le] at hcb
      have h1 : l + 1 = n := Path.length_unique n hxb (Path.cons hcx hcb)
      have h2 : Path y₁ b n := h1 ▸ Path.cons hcy hcb
      rw [Path.length_unique n h2 hyb]

end Diamond

/-- `grp.order.modular-chain-lengths.proof-induct-across-a-diamond`. In an interval `[a, b]` of a
modular lattice: a maximal chain contains `a` and `b`; a finite chain `a = x_0 < ⋯ < x_n = b` is
maximal exactly when each step is a cover; any two finite maximal chains have the same length, for
chains given as sets and for chains given as increasing sequences. -/
theorem same_length_by_diamonds {L : Type*} [Lattice L] [IsModularLattice L] (a b : L)
    (hab : a ≤ b) :
    (∀ C : Set L, IsMaximalChain a b C → a ∈ C ∧ b ∈ C) ∧
    (∀ (n : ℕ) (x : Fin (n + 1) → L), StrictMono x → x 0 = a → x (Fin.last n) = b →
      (IsMaximalChain a b (range x) ↔ ∀ i : Fin n, x i.castSucc ⋖ x i.succ)) ∧
    (∀ C D : Set L, IsMaximalChain a b C → IsMaximalChain a b D → C.Finite → D.Finite →
      C.ncard = D.ncard) ∧
    (∀ (n m : ℕ) (x : Fin (n + 1) → L) (y : Fin (m + 1) → L), StrictMono x → StrictMono y →
      IsMaximalChain a b (range x) → IsMaximalChain a b (range y) → n = m) := by
  have main : ∀ C D : Set L, IsMaximalChain a b C → IsMaximalChain a b D → C.Finite → D.Finite →
      C.ncard = D.ncard := by
    intro C D hC hD hCf hDf
    obtain ⟨hp, hp0⟩ := hC.path_ncard hab hCf
    obtain ⟨hq, hq0⟩ := hD.path_ncard hab hDf
    have := Path.length_unique _ hp hq
    omega
  refine ⟨fun C hC => ⟨hC.left_mem hab, hC.right_mem hab⟩,
    fun n x hx h0 hn => maximal_iff_covers x hx h0 hn, main, fun n m x y hx hy hC hD => ?_⟩
  have h := main _ _ hC hD (finite_range x) (finite_range y)
  rw [ncard_range_of_injective hx.injective, ncard_range_of_injective hy.injective,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-! ## Proof B: push the chain above the first cover -/

section Push

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- The cited cancellation in a modular lattice. -/
theorem cancellation {x y z : L} (hxy : x ≤ y) (hinf : x ⊓ z = y ⊓ z) (hsup : x ⊔ z = y ⊔ z) :
    x = y := by
  have h : x ⊔ z ⊓ y = (x ⊔ z) ⊓ y := (sup_inf_assoc_of_le z hxy).symm
  rw [hsup, inf_comm (y ⊔ z), inf_sup_self, inf_comm z, ← hinf, sup_inf_self] at h
  exact h

/-- If two elements `c < d` above `a` have the same join with the cover `x` of `a`, then `x` does not
lie below `c` and lies below `d`. -/
theorem collapse {a x c d : L} (hax : a ⋖ x) (hac : a ≤ c) (hcd : c < d)
    (h : c ⊔ x = d ⊔ x) : ¬x ≤ c ∧ x ≤ d := by
  have hne : c ⊓ x ≠ d ⊓ x := fun h' => hcd.ne (cancellation hcd.le h' h)
  have hle : c ⊓ x ≤ d ⊓ x := inf_le_inf_right x hcd.le
  have hc := hax.eq_or_eq (le_inf hac hax.le) (inf_le_right : c ⊓ x ≤ x)
  have hd := hax.eq_or_eq (le_inf (hac.trans hcd.le) hax.le) (inf_le_right : d ⊓ x ≤ x)
  rcases hc with hc | hc
  · rcases hd with hd | hd
    · exact absurd (hc.trans hd.symm) hne
    · exact ⟨fun h => hax.ne (hc.symm.trans (inf_eq_right.2 h)), inf_eq_right.1 hd⟩
  · exact absurd (le_antisymm hle (hc.symm ▸ inf_le_right)) hne

open Classical in
/-- At most one step of a finite chain collapses: the joins with `x` take at least `k` values on a
chain of `k + 1` elements. If the step from `c` to `d` collapses, the join with `x` is injective on
the chain without `c`, since a second collapsing step would lie entirely below or above it. -/
theorem card_le_card_join {a x : L} (hax : a ⋖ x) (s : Finset L) (hs : ∀ c ∈ s, a ≤ c)
    (hchain : IsChain (· ≤ ·) (s : Set L)) : s.card ≤ (s.image (· ⊔ x)).card + 1 := by
  by_cases hinj : ∀ c ∈ s, ∀ d ∈ s, c < d → c ⊔ x ≠ d ⊔ x
  · have : Set.InjOn (· ⊔ x) (s : Set L) := by
      intro c hc d hd h
      by_contra hne
      rcases hchain.total hc hd with h' | h'
      · exact hinj c hc d hd (h'.lt_of_ne hne) h
      · exact hinj d hd c hc (h'.lt_of_ne (Ne.symm hne)) h.symm
    rw [Finset.card_image_of_injOn this]
    exact Nat.le_succ _
  · push Not at hinj
    obtain ⟨c, hc, d, hd, hcd, h⟩ := hinj
    obtain ⟨h1, h2⟩ := collapse hax (hs c hc) hcd h
    have key : ∀ e ∈ s.erase c, ∀ f ∈ s.erase c, e < f → e ⊔ x ≠ f ⊔ x := by
      intro e he f hf hef h'
      obtain ⟨hec, hes⟩ := Finset.mem_erase.1 he
      obtain ⟨hfc, hfs⟩ := Finset.mem_erase.1 hf
      obtain ⟨h3, h4⟩ := collapse hax (hs e hes) hef h'
      -- neither `c` nor `e` lies above `x`, so the step between them cannot collapse
      rcases hchain.total hc hes with hce | hce
      · -- `c < e`, and `e < d` because `x ≤ d` and not `x ≤ e`
        have hed : e ≤ d := (hchain.total hes hd).resolve_right fun hde => h3 (h2.trans hde)
        have : c ⊔ x = e ⊔ x := le_antisymm (sup_le_sup_right hce x)
          ((sup_le_sup_right hed x).trans h.ge)
        exact h3 (collapse hax (hs c hc) (hce.lt_of_ne (Ne.symm hec)) this).2
      · have hcf : c ≤ f := (hchain.total hc hfs).resolve_right fun hfc => h1 (h4.trans hfc)
        have : e ⊔ x = c ⊔ x := le_antisymm (sup_le_sup_right hce x)
          ((sup_le_sup_right hcf x).trans h'.ge)
        exact h1 (collapse hax (hs e hes) (hce.lt_of_ne hec) this).2
    have hinj' : Set.InjOn (· ⊔ x) (s.erase c : Set L) := by
      intro e he f hf h'
      by_contra hne
      rcases hchain.total (Finset.mem_of_mem_erase he) (Finset.mem_of_mem_erase hf) with h'' | h''
      · exact key e he f hf (h''.lt_of_ne hne) h'
      · exact key f hf e he (h''.lt_of_ne (Ne.symm hne)) h'.symm
    have h5 := Finset.card_image_of_injOn hinj'
    have h6 := Finset.card_le_card (Finset.image_subset_image (f := (· ⊔ x)) (Finset.erase_subset c s))
    have h7 := Finset.card_erase_add_one hc
    omega

open Classical in
/-- The induction of Proof B: a path of `n` covers from `a` to `b` bounds every finite chain in
`[a, b]` by `n + 1` elements. -/
theorem Path.finset_bound {a b : L} {n : ℕ} (h : Path a b n) :
    ∀ s : Finset L, (s : Set L) ⊆ Icc a b → IsChain (· ≤ ·) (s : Set L) → s.card ≤ n + 1 := by
  induction h with
  | nil a =>
    intro s hs _
    rw [Icc_self] at hs
    exact Finset.card_le_one.2 fun c hc d hd => (hs hc).trans (hs hd).symm
  | @cons a x b n hax hp ih =>
    intro s hs hchain
    have h1 := card_le_card_join hax s (fun c hc => (hs hc).1) hchain
    have h2 := ih (s.image (· ⊔ x)) (by
        intro z hz
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨le_sup_right, sup_le (hs hc).2 hp.le⟩) (by
        intro z hz w hw _
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hw
        exact (hchain.total hc hd).imp (fun h => sup_le_sup_right h x)
          fun h => sup_le_sup_right h x)
    omega

/-- Hence every chain in `[a, b]` is finite, with at most `n + 1` elements: a larger one would
contain a finite chain with `n + 2` elements. -/
theorem Path.bound {a b : L} {n : ℕ} (h : Path a b n) (C : Set L) (hC : C ⊆ Icc a b)
    (hchain : IsChain (· ≤ ·) C) : C.Finite ∧ C.ncard ≤ n + 1 := by
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    have := h.finset_bound t (ht.trans hC) (hchain.mono ht)
    omega
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card C hfin]
  exact h.finset_bound _ (by simpa using hC) (by simpa using hchain)

end Push

/-- `grp.order.modular-chain-lengths.proof-push-the-chain-above-the-first-cover`. If the interval
`[a, b]` of a modular lattice has a maximal chain of length `n`, every chain in the interval has at
most `n + 1` elements, and every maximal chain is finite of length `n`. -/
theorem bound_by_pushing {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) (hab : a ≤ b)
    (n : ℕ) (hn : ∃ C : Set L, IsMaximalChain a b C ∧ C.Finite ∧ C.ncard = n + 1) :
    (∀ C ⊆ Icc a b, IsChain (· ≤ ·) C → C.Finite ∧ C.ncard ≤ n + 1) ∧
    (∀ C : Set L, IsMaximalChain a b C → C.Finite ∧ C.ncard = n + 1) := by
  obtain ⟨X, hX, hXfin, hXn⟩ := hn
  have hp := hX.path n hab hXfin hXn
  refine ⟨hp.bound, fun C hC => ?_⟩
  obtain ⟨hfin, hle⟩ := hp.bound C hC.1 hC.2.1
  -- exchange the two chains
  obtain ⟨hq, hpos⟩ := hC.path_ncard hab hfin
  have := (hq.bound X hX.1 hX.2.1).2
  exact ⟨hfin, by omega⟩

/-! ## The rank identity -/

section Rank

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- The diamond isomorphism carries covers in `[x ⊓ y, x]` to covers in `[y, x ⊔ y]`: its inverse is
the meet with `x`. -/
theorem cover_across {x y z w : L} (hz : x ⊓ y ≤ z) (hw : w ≤ x) (h : z ⋖ w) :
    z ⊔ y ⋖ w ⊔ y := by
  have back : ∀ u, x ⊓ y ≤ u → u ≤ x → (u ⊔ y) ⊓ x = u := fun u h1 h2 => by
    rw [sup_inf_assoc_of_le y h2, inf_comm, sup_eq_left.2 h1]
  have forth : ∀ t, y ≤ t → t ≤ x ⊔ y → t ⊓ x ⊔ y = t := fun t h1 h2 => by
    rw [inf_sup_assoc_of_le x h1, inf_eq_left.2 h2]
  have hzx : z ≤ x := h.le.trans hw
  refine ⟨(sup_le_sup_right h.le y).lt_of_ne fun he => h.ne ?_, fun t h1 h2 => ?_⟩
  · rw [← back z hz hzx, he, back w (hz.trans h.le) hw]
  · have hyt : y ≤ t := le_sup_right.trans h1.le
    have ht := forth t hyt (h2.le.trans (sup_le_sup_right hw y))
    have h3 : z ≤ t ⊓ x := le_inf (le_sup_left.trans h1.le) hzx
    have h4 : t ⊓ x ≤ w := by
      rw [← back w (hz.trans h.le) hw]
      exact inf_le_inf_right x h2.le
    rcases h.eq_or_eq h3 h4 with e | e
    · exact h1.ne (by rw [← ht, e])
    · exact h2.ne (by rw [← ht, e])

theorem Path.across {x y : L} : ∀ {n : ℕ} {z w : L}, Path z w n → x ⊓ y ≤ z → w ≤ x →
    Path (z ⊔ y) (w ⊔ y) n := by
  intro n z w h
  induction h with
  | nil a => exact fun _ _ => Path.nil _
  | cons h hp ih =>
    exact fun hz hw => Path.cons (cover_across hz (hp.le.trans hw) h) (ih (hz.trans h.le) hw)

omit [IsModularLattice L] in
/-- An interval in which the chains have bounded size has a finite maximal chain: take one with the
greatest number of elements. -/
theorem exists_maximal_of_bound {u v : L} {N : ℕ} (huv : u ≤ v)
    (h : ∀ C ⊆ Icc u v, IsChain (· ≤ ·) C → C.Finite ∧ C.ncard ≤ N) : ∃ l, Path u v l := by
  classical
  let P : ℕ → Prop := fun k => ∃ C ⊆ Icc u v, IsChain (· ≤ ·) C ∧ C.ncard = k
  have hP : P 0 := ⟨∅, empty_subset _, IsChain.empty, ncard_empty L⟩
  obtain ⟨C, hC, hchain, hk⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) hP
  have hmax : IsMaximalChain u v C := by
    refine ⟨hC, hchain, fun D hD hDc hCD => ?_⟩
    obtain ⟨hDf, hDN⟩ := h D hD hDc
    have := Nat.le_findGreatest hDN (show P D.ncard from ⟨D, hD, hDc, rfl⟩)
    exact (eq_of_subset_of_ncard_le hCD (by omega) hDf).symm
  exact ⟨_, (hmax.path_ncard huv (h C hC hchain).1).1⟩

end Rank

/-- `grp.order.modular-chain-lengths.proof-measure-both-sides-of-the-diamond`. In a modular lattice
with least element, in which each interval `[0, x]` has a finite maximal chain of length `d x`: every
maximal chain of `[0, x]` has length `d x`, the function `d` is strictly increasing, and
`d x + d y = d (x ⊓ y) + d (x ⊔ y)`. -/
theorem rank_identity {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] (d : L → ℕ)
    (hd : ∀ x, ∃ C : Set L, IsMaximalChain ⊥ x C ∧ C.Finite ∧ C.ncard = d x + 1) :
    (∀ (x : L) (C : Set L), IsMaximalChain ⊥ x C → C.Finite ∧ C.ncard = d x + 1) ∧
    (∀ x y, x < y → d x < d y) ∧
    (∀ x y, d x + d y = d (x ⊓ y) + d (x ⊔ y)) := by
  have hpath : ∀ x, Path ⊥ x (d x) := fun x => by
    obtain ⟨C, hC, hfin, hcard⟩ := hd x
    exact hC.path _ bot_le hfin hcard
  -- a path from `u` to `v` exists, and its length is `d v - d u`
  have hex : ∀ u v, u ≤ v → ∃ l, Path u v l := fun u v huv =>
    exists_maximal_of_bound huv fun C hC hchain =>
      (hpath v).bound C (hC.trans (Icc_subset_Icc_left bot_le)) hchain
  have hlen : ∀ u v l, Path u v l → d v = d u + l := fun u v l h =>
    (Path.length_unique _ (hpath v) ((hpath u).append h)).symm
  refine ⟨fun x => (bound_by_pushing ⊥ x bot_le (d x) (hd x)).2, fun x y hxy => ?_, fun x y => ?_⟩
  · obtain ⟨l, hl⟩ := hex x y hxy.le
    have h := hlen x y l hl
    cases hl with
    | nil => exact absurd hxy (lt_irrefl _)
    | cons _ _ => omega
  · obtain ⟨l, hl⟩ := hex (x ⊓ y) x inf_le_left
    have h1 := hlen _ _ l hl
    have h2 := hl.across (y := y) le_rfl le_rfl
    rw [sup_eq_right.2 (inf_le_right : x ⊓ y ≤ y)] at h2
    have h3 := hlen _ _ l h2
    omega

end Arche.Lessons.GroupProofs.Order.ModularChainLengths
