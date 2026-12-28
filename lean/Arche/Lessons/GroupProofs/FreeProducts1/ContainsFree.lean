import Arche.Lessons.GroupProofs.FreeProducts1.TwoFactors
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.SetTheory.Cardinal.Basic

/-! Two commutators that generate a free subgroup of rank two in a free product: in a product of the
four elements `u, v, u⁻¹, v⁻¹` a term of each factor survives. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.ContainsFree

open Relation Shared Diamond Evaluate TwoFactors

universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The number of terms from `H` in a sequence. -/
def countH (s : Sequence (Fam G H)) : ℕ := s.countP fun l => !l.1

section
variable {X : Type w} (g : X → G) (h : H)

/-- The commutator of `g x` and `h`. -/
noncomputable def com (x : X) : FreeProd G H := inG (g x) * inH h * (inG (g x))⁻¹ * (inH h)⁻¹

/-- The sequence of four terms of `u` or `v` (positive type) and of their inverses (negative type). -/
def term : X × Bool → Sequence (Fam G H)
  | (x, true) => [letG (g x), letH h, letG (g x)⁻¹, letH h⁻¹]
  | (x, false) => [letH h, letG (g x), letH h⁻¹, letG (g x)⁻¹]

/-- The last two terms of the sequence of four. -/
def lastTwo : X × Bool → Sequence (Fam G H)
  | (x, true) => [letG (g x)⁻¹, letH h⁻¹]
  | (x, false) => [letH h⁻¹, letG (g x)⁻¹]

/-- The value of a word in `G ∗ H`. -/
noncomputable def value (L : List (X × Bool)) : FreeProd G H := FreeGroup.lift (com g h) (.mk L)

theorem value_singleton (c : X × Bool) : value g h [c] = rho (term g h c) := by
  obtain ⟨x, b⟩ := c
  cases b
  · have : value g h [(x, false)] = (com g h x)⁻¹ := by simp [value]
    rw [this, com, term, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← map_inv,
      ← map_inv, inG_eq_rho, inG_eq_rho, inH_eq_rho, inH_eq_rho, ← rho_append, ← rho_append,
      ← rho_append]
    rfl
  · have : value g h [(x, true)] = com g h x := by simp [value]
    rw [this, com, commutator_eq_rho]
    rfl

/-- The value of a longer word is the reduced form of the concatenation. -/
theorem value_concat (L : List (X × Bool)) (c : X × Bool) :
    value g h (L ++ [c]) = rho ((value g h L).1 ++ term g h c) := by
  have : value g h (L ++ [c]) = value g h L * value g h [c] := by
    rw [value, ← FreeGroup.mul_mk, map_mul]
    rfl
  rw [this, value_singleton, mul_def, rho_right]

variable {g h}

/-- The four terms alternate and are not the identity. -/
theorem isReduced_term (hg : ∀ x, g x ≠ 1) (hh : h ≠ 1) (c : X × Bool) :
    IsReduced (term g h c) := by
  obtain ⟨x, b⟩ := c
  cases b
  · rw [Shared.isReduced_iff]
    simp only [term, List.forall_mem_cons, letG_ne_one, letH_ne_one]
    simp [hg, hh, letG, letH]
  · exact isReduced_commutator (hg x) hh

/-- The merge of two neighbours from `G`. -/
theorem steps_mergeG (p q : Sequence (Fam G H)) (a b : G) :
    Steps (p ++ letG a :: letG b :: q) (p ++ letG (a * b) :: q) :=
  .single <| by
    have h := Step.mk p (Rule.merge (G := Fam G H) true (ULift.up a) (ULift.up b)) q
    rw [List.append_assoc, List.append_assoc] at h
    exact h

/-- The cancellation of `k⁻¹, k` for `k` in `H`. -/
theorem steps_cancelH (p q : Sequence (Fam G H)) (k : H) :
    Steps (p ++ letH k⁻¹ :: letH k :: q) (p ++ q) := by
  have e : (ULift.up k⁻¹ * ULift.up k : ULift.{u} H) = 1 := congrArg ULift.up (inv_mul_cancel k)
  have h₁ := Step.mk p (Rule.merge (G := Fam G H) false (ULift.up k⁻¹) (ULift.up k)) q
  have h₂ := Step.mk p (Rule.del (G := Fam G H) false) q
  refine .head (b := p ++ [⟨false, 1⟩] ++ q) ?_ (.single (by simpa using h₂))
  have e' : (HMul.hMul (α := Fam G H false) (β := Fam G H false) (ULift.up k⁻¹) (ULift.up k)) = 1 := e
  rw [e', List.append_assoc] at h₁
  exact h₁

/-- `(P_r)`: the value of a reduced word ends with the last two terms of its last factor, and the number
of its terms from `H` is at least the number of factors, and one more if the last is of positive
type. -/
theorem survives (inj : Function.Injective g) (hg : ∀ x, g x ≠ 1) (hh : h ≠ 1)
    (L : List (X × Bool)) : ∀ c : X × Bool, FreeGroup.IsReduced (L ++ [c]) →
    ∃ σ, (value g h (L ++ [c])).1 = σ ++ lastTwo g h c ∧
      L.length + 1 + (if c.2 then 1 else 0) ≤ countH (value g h (L ++ [c])).1 := by
  induction L using List.reverseRecOn with
  | nil =>
    intro c _
    rw [List.nil_append, value_singleton, rho_self ⟨_, isReduced_term hg hh c⟩]
    obtain ⟨x, b⟩ := c
    cases b
    · exact ⟨[letH h, letG (g x)], rfl, by simp [term, countH, letG, letH]⟩
    · exact ⟨[letG (g x), letH h], rfl, by simp [term, countH, letG, letH]⟩
  | append_singleton L d ih =>
    intro c hc
    have hd : FreeGroup.IsReduced (L ++ [d]) := hc.infix ⟨[], [c], by simp⟩
    have ne : d.1 = c.1 → d.2 = c.2 := by
      have : FreeGroup.IsReduced [d, c] := hc.infix ⟨L, [], by simp⟩
      simpa [FreeGroup.IsReduced] using this
    obtain ⟨σ, e, n⟩ := ih d hd
    have red : IsReduced (σ ++ lastTwo g h d) := e ▸ (value g h (L ++ [d])).2
    rw [e] at n
    -- it is enough to give a reduced sequence that the concatenation rewrites to
    have key : ∀ t, IsReduced t → Steps (σ ++ lastTwo g h d ++ term g h c) t →
        (value g h (L ++ [d] ++ [c])).1 = t := fun t ht st => by
      rw [value_concat, e, rho_eq (r := ⟨t, ht⟩) st]
    obtain ⟨x, a⟩ := d
    obtain ⟨y, b⟩ := c
    have hr := red
    rw [isReduced_append] at hr
    obtain ⟨hσ, -, hj⟩ := hr
    have len : (L ++ [(x, a)]).length = L.length + 1 := by simp
    rw [len]
    cases a <;> cases b
    · -- both of negative type: the concatenation is reduced
      rw [key _ (isReduced_append.2 ⟨red, isReduced_term hg hh _, ?_⟩) .refl]
      · refine ⟨σ ++ lastTwo g h (x, false) ++ [letH h, letG (g y)], by simp [lastTwo, term], ?_⟩
        simp only [countH, List.countP_append] at n ⊢
        simp [term, letG, letH] at n ⊢
        omega
      · simp [lastTwo, term, letG, letH]
    · -- negative, then positive: one merge
      have hxy : (g x)⁻¹ * g y ≠ 1 := fun e' => by
        have := ne (inj (inv_mul_eq_one.1 e'))
        simp at this
      have ht : IsReduced (σ ++ [letH h⁻¹, letG ((g x)⁻¹ * g y), letH h, letG (g y)⁻¹, letH h⁻¹]) := by
        refine isReduced_append.2 ⟨hσ, ?_, by simpa [lastTwo] using hj⟩
        rw [Shared.isReduced_iff]
        simp only [List.forall_mem_cons, letG_ne_one, letH_ne_one]
        simp [hg, hh, hxy, letG, letH]
      have st : Steps (σ ++ lastTwo g h (x, false) ++ term g h (y, true))
          (σ ++ [letH h⁻¹, letG ((g x)⁻¹ * g y), letH h, letG (g y)⁻¹, letH h⁻¹]) := by
        have := steps_mergeG (σ ++ [letH h⁻¹]) [letH h, letG (g y)⁻¹, letH h⁻¹] (g x)⁻¹ (g y)
        rw [List.append_assoc, List.append_assoc] at this
        rw [List.append_assoc]
        exact this
      rw [key _ ht st]
      refine ⟨σ ++ [letH h⁻¹, letG ((g x)⁻¹ * g y), letH h], by simp [lastTwo], ?_⟩
      simp only [countH, List.countP_append] at n ⊢
      simp [lastTwo, letG, letH] at n ⊢
      omega
    · -- positive, then negative: `h⁻¹, h` cancels, and then one merge
      have hxy : (g x)⁻¹ * g y ≠ 1 := fun e' => by
        have := ne (inj (inv_mul_eq_one.1 e'))
        simp at this
      have ht : IsReduced (σ ++ [letG ((g x)⁻¹ * g y), letH h⁻¹, letG (g y)⁻¹]) := by
        refine isReduced_append.2 ⟨hσ, ?_, by simpa [lastTwo, letG] using hj⟩
        rw [Shared.isReduced_iff]
        simp only [List.forall_mem_cons, letG_ne_one, letH_ne_one]
        simp [hg, hh, hxy, letG, letH]
      have st : Steps (σ ++ lastTwo g h (x, true) ++ term g h (y, false))
          (σ ++ [letG ((g x)⁻¹ * g y), letH h⁻¹, letG (g y)⁻¹]) := by
        refine ReflTransGen.trans (b := σ ++ [letG (g x)⁻¹] ++ [letG (g y), letH h⁻¹, letG (g y)⁻¹])
          ?_ ?_
        · have := steps_cancelH (σ ++ [letG (g x)⁻¹]) [letG (g y), letH h⁻¹, letG (g y)⁻¹] h
          rw [List.append_assoc σ] at this
          rw [List.append_assoc σ]
          exact this
        · rw [List.append_assoc σ]
          exact steps_mergeG σ [letH h⁻¹, letG (g y)⁻¹] (g x)⁻¹ (g y)
      rw [key _ ht st]
      refine ⟨σ ++ [letG ((g x)⁻¹ * g y)], by simp [lastTwo], ?_⟩
      simp only [countH, List.countP_append] at n ⊢
      simp [lastTwo, letG, letH] at n ⊢
      omega
    · -- both of positive type: the concatenation is reduced
      rw [key _ (isReduced_append.2 ⟨red, isReduced_term hg hh _, ?_⟩) .refl]
      · refine ⟨σ ++ lastTwo g h (x, true) ++ [letG (g y), letH h], by simp [lastTwo, term], ?_⟩
        simp only [countH, List.countP_append] at n ⊢
        simp [term, letG, letH] at n ⊢
        omega
      · simp [lastTwo, term, letG, letH]

/-- The value of a reduced word of `n ≥ 1` letters has at least `n` terms from `H`. -/
theorem length_le_countH (inj : Function.Injective g) (hg : ∀ x, g x ≠ 1) (hh : h ≠ 1)
    {L : List (X × Bool)} (hL : FreeGroup.IsReduced L) (h0 : L ≠ []) :
    L.length ≤ countH (value g h L).1 := by
  obtain ⟨M, c, rfl⟩ := (List.eq_nil_or_concat L).resolve_left h0
  rw [List.concat_eq_append] at hL ⊢
  obtain ⟨σ, -, n⟩ := survives inj hg hh M c hL
  simp only [List.length_append, List.length_singleton]
  omega

/-- No non-empty reduced word has value the identity, so evaluation is injective. -/
theorem lift_injective (inj : Function.Injective g) (hg : ∀ x, g x ≠ 1) (hh : h ≠ 1) :
    Function.Injective (FreeGroup.lift (com g h)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro z hz
  by_contra hne
  have h0 : z.toWord ≠ [] := fun e => hne (FreeGroup.toWord_eq_nil_iff.1 e)
  have n := length_le_countH inj hg hh (FreeGroup.isReduced_toWord (x := z)) h0
  have e : value g h z.toWord = 1 := by rw [value, FreeGroup.mk_toWord, hz]
  rw [e] at n
  exact h0 (List.length_eq_zero_iff.1 (Nat.le_zero.1 n))

end

/-- A family with injective evaluation is a free basis of the subgroup it generates. -/
theorem exists_basis {X : Type w} {K : Type*} [Group K] (f : X → K)
    (hf : Function.Injective (FreeGroup.lift f)) :
    ∃ b : FreeGroupBasis X (Subgroup.closure (Set.range f)), ∀ x, (b x : K) = f x := by
  have e : (FreeGroup.lift f).range = Subgroup.closure (Set.range f) :=
    FreeGroup.range_lift_eq_closure
  refine ⟨.ofRepr ((MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr e)).symm, fun x => ?_⟩
  change FreeGroup.lift f (FreeGroup.of x) = f x
  exact FreeGroup.lift_apply_of

/-- The two commutators, for `g₁` (at `true`) and `g₂` (at `false`). -/
theorem two_commutators {g₁ g₂ : G} {h : H} (h₁ : g₁ ≠ 1) (h₂ : g₂ ≠ 1) (h₁₂ : g₁ ≠ g₂)
    (hh : h ≠ 1) {u v : FreeProd G H} (hu : u = inG g₁ * inH h * (inG g₁)⁻¹ * (inH h)⁻¹)
    (hv : v = inG g₂ * inH h * (inG g₂)⁻¹ * (inH h)⁻¹) :
    u ≠ v ∧
    (∃ b : FreeGroupBasis Bool (Subgroup.closure {u, v}),
      (b true : FreeProd G H) = u ∧ (b false : FreeProd G H) = v) ∧
    ∀ L : List (Bool × Bool), FreeGroup.IsReduced L → L ≠ [] →
      L.length ≤ countH (FreeGroup.lift (fun i => cond i u v) (.mk L)).1 := by
  let g : Bool → G := fun i => cond i g₁ g₂
  have inj : Function.Injective g := by
    rintro (_ | _) (_ | _) e
    · rfl
    · exact absurd e.symm h₁₂
    · exact absurd e h₁₂
    · rfl
  have hg : ∀ i, g i ≠ 1 := by rintro (_ | _) <;> assumption
  have e : com g h = fun i => cond i u v := by
    funext i
    cases i
    · exact hv.symm
    · exact hu.symm
  have hl := lift_injective inj hg hh
  have hr : Set.range (com g h) = {u, v} := by
    rw [e]
    ext z
    simp [eq_comm, or_comm]
  refine ⟨fun huv => ?_, ?_, fun L hL h0 => ?_⟩
  · have : com g h true = com g h false := by rw [e]; exact huv
    have := FreeGroup.of_injective (hl (a₁ := .of true) (a₂ := .of false) (by simpa using this))
    simp at this
  · have := exists_basis _ hl
    rw [hr, e] at this
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb true, hb false⟩
  · rw [← e]
    exact length_le_countH inj hg hh hL h0

/-- `grp.free.free-product-contains-free-group.proof-a-syllable-of-each-factor-survives`: for two
different non-identity elements `g₁, g₂` of `G` and a non-identity element `h` of `H`, the commutators
`u = g₁ h g₁⁻¹ h⁻¹` and `v = g₂ h g₂⁻¹ h⁻¹` in `G ∗ H` are different, they are a free basis of the
subgroup they generate, and the value of a reduced word of `n ≥ 1` letters in them has at least `n`
terms from `H`. So `G ∗ H` has a free subgroup of rank two if `G` has at least three elements and `H`
at least two. -/
theorem contains_free_group :
    (∀ (g₁ g₂ : G) (h : H), g₁ ≠ 1 → g₂ ≠ 1 → g₁ ≠ g₂ → h ≠ 1 → ∀ u v : FreeProd G H,
      u = inG g₁ * inH h * (inG g₁)⁻¹ * (inH h)⁻¹ → v = inG g₂ * inH h * (inG g₂)⁻¹ * (inH h)⁻¹ →
      u ≠ v ∧
      (∃ b : FreeGroupBasis Bool (Subgroup.closure {u, v}),
        (b true : FreeProd G H) = u ∧ (b false : FreeProd G H) = v) ∧
      ∀ L : List (Bool × Bool), FreeGroup.IsReduced L → L ≠ [] →
        L.length ≤ countH (FreeGroup.lift (fun i => cond i u v) (.mk L)).1) ∧
    (3 ≤ Cardinal.mk G → 2 ≤ Cardinal.mk H →
      ∃ S : Subgroup (FreeProd G H), Nonempty (FreeGroupBasis Bool S)) := by
  refine ⟨fun g₁ g₂ h h₁ h₂ h₁₂ hh u v hu hv => two_commutators h₁ h₂ h₁₂ hh hu hv, fun hG hH => ?_⟩
  obtain ⟨g₁, h₁, -⟩ := Cardinal.exists_ne_ne_of_three_le hG 1 1
  obtain ⟨g₂, h₂, h₂₁⟩ := Cardinal.exists_ne_ne_of_three_le hG 1 g₁
  have : Nontrivial H := Cardinal.one_lt_iff_nontrivial.1 (lt_of_lt_of_le Cardinal.one_lt_two hH)
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  obtain ⟨-, ⟨b, -⟩, -⟩ := two_commutators h₁ h₂ h₂₁.symm hh rfl rfl
  exact ⟨_, ⟨b⟩⟩

end Arche.Lessons.GroupProofs.FreeProducts1.ContainsFree
