import Arche.Lessons.Amenable.Equidecomposable
import Arche.Lessons.Geometric.Amenable
import Arche.Lessons.Matchings.HallInfinite

namespace Arche.Lessons.Amenable.Means

open Finset
open scoped Classical Pointwise
open Arche.Lessons.Geometric.FreeNotAmenable (Amen loss)
open Arche.Lessons.Amenable.Equidecomposable

variable {G : Type*} [Group G]

/-- A finitely additive probability on all subsets that is invariant from the left. -/
structure IsMean (μ : Set G → ℝ) : Prop where
  mem_Icc : ∀ A, μ A ∈ Set.Icc (0 : ℝ) 1
  whole : μ Set.univ = 1
  add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B
  invariant : ∀ (g : G) A, μ (g • A) = μ A

/-! ### Step 1: from Følner sets to a mean -/

/-- Additive functions that every `k ∈ K` changes by at most `ε`. -/
def Nearly (K : Finset G) (ε : ℝ) : Set (Set G → ℝ) :=
  {μ | μ Set.univ = 1 ∧ (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    ∀ k ∈ K, ∀ A, |μ (k • A) - μ A| ≤ ε}

lemma nearly_closed (K : Finset G) (ε : ℝ) : IsClosed (Nearly K ε) := by
  have ev (A : Set G) : Continuous fun μ : Set G → ℝ => μ A := continuous_apply A
  simp only [Nearly, Set.ofPred_and]
  refine (isClosed_eq (ev _) continuous_const).inter (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_eq (ev _) ((ev _).add (ev _))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun A =>
      isClosed_le ((ev _).sub (ev _)).abs continuous_const

/-- `|kF ∖ F| = |k⁻¹F ∖ F|`, since both sets complement the common part. -/
lemma loss_inv (F : Finset G) (k : G) : loss F k⁻¹ = loss F k := by
  have common : (F.filter fun x => k * x ∈ F).card = (F.filter fun x => k⁻¹ * x ∈ F).card := by
    apply card_bij (fun x _ => k * x)
    · intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.2, by simpa using hx.1⟩
    · exact fun _ _ _ _ e => mul_left_cancel e
    · intro y hy
      simp only [mem_filter] at hy
      exact ⟨k⁻¹ * y, by simpa using hy.symm, by simp⟩
  have a := card_filter_add_card_filter_not (s := F) fun x => k * x ∈ F
  have b := card_filter_add_card_filter_not (s := F) fun x => k⁻¹ * x ∈ F
  unfold loss
  omega

noncomputable def count (F : Finset G) (A : Set G) : ℝ := (F.filter (· ∈ A)).card / F.card

lemma count_shift (F : Finset G) (k : G) (A : Set G) :
    (F.filter (· ∈ A)).card ≤ (F.filter (· ∈ k • A)).card + loss F k := by
  have : (F.filter (· ∈ A)).card ≤
      ((F.filter fun x => x ∈ A ∧ k * x ∈ F) ∪ F.filter fun x => k * x ∉ F).card := by
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    tauto
  refine this.trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  apply card_le_card_of_injOn (k * ·) _ (mul_right_injective k).injOn
  intro x hx
  simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
  exact ⟨hx.2.2, Set.smul_mem_smul_set (a := k) hx.2.1⟩

/-- Counting in a Følner set for `K⁻¹` and `ε`. -/
lemma nearly_nonempty (am : Amen G) (K : Finset G) (ε : ℝ) (he : 0 < ε) :
    ∃ μ ∈ Nearly K ε, ∀ A, μ A ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨F, hF, h⟩ := am K⁻¹ ε he
  have pos : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  refine ⟨count F, ⟨?_, ?_, ?_⟩, fun A => ⟨by unfold count; positivity, ?_⟩⟩
  · simp [count, pos.ne']
  · intro A B hd
    unfold count
    rw [← add_div]
    congr 1
    norm_cast
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_union, Set.mem_union]
      tauto
    · exact disjoint_filter.mpr fun x _ hA hB => Set.disjoint_left.mp hd hA hB
  · intro k hk A
    have small : (loss F k⁻¹ : ℝ) ≤ ε * F.card := h _ (inv_mem_inv hk)
    have a := count_shift F k A
    have b := count_shift F k⁻¹ (k • A)
    rw [inv_smul_smul] at b
    rw [← loss_inv] at a
    have a' : ((F.filter (· ∈ A)).card : ℝ) ≤ (F.filter (· ∈ k • A)).card + loss F k⁻¹ := by
      exact_mod_cast a
    have b' : ((F.filter (· ∈ k • A)).card : ℝ) ≤ (F.filter (· ∈ A)).card + loss F k⁻¹ := by
      exact_mod_cast b
    unfold count
    rw [← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
    constructor <;> linarith
  · unfold count
    rw [div_le_one pos]
    exact_mod_cast card_filter_le _ _

/-- Step 1. By compactness one function lies in all the closed sets. -/
lemma mean_of_amen (am : Amen G) : ∃ μ : Set G → ℝ, IsMean μ := by
  have cpt : IsCompact (Set.univ.pi fun _ : Set G => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨μ, hμ, all⟩ := cpt.inter_iInter_nonempty
    (fun i : Finset G × ℕ => Nearly i.1 (1 / (i.2 + 1 : ℝ))) (fun i => nearly_closed _ _) (by
      intro u
      obtain ⟨μ, ⟨h1, h2, h3⟩, h4⟩ := nearly_nonempty am (u.biUnion Prod.fst)
        (1 / ((u.sup Prod.snd : ℕ) + 1 : ℝ)) (by positivity)
      refine ⟨μ, fun A _ => h4 A, Set.mem_iInter₂.mpr fun i hi => ⟨h1, h2, fun k hk A => ?_⟩⟩
      refine (h3 k (mem_biUnion.mpr ⟨i, hi, hk⟩) A).trans ?_
      have : (i.2 : ℝ) ≤ (u.sup Prod.snd : ℕ) := by
        exact_mod_cast le_sup (f := Prod.snd) hi
      gcongr)
  have all (i : Finset G × ℕ) := Set.mem_iInter.mp all i
  refine ⟨μ, fun A => hμ A trivial, (all (∅, 0)).1, (all (∅, 0)).2.1, fun g A => ?_⟩
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (abs_nonneg _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  linarith [(all ({g}, n)).2.2 g (by simp) A]

/-! ### Step 2: a mean forbids a paradox -/

section action
variable {X : Type*} [MulAction G X]

/-- The measure of the times at which the orbit of `p` is in `A`. -/
def push (μ : Set G → ℝ) (p : X) (A : Set X) : ℝ := μ {g | g • p ∈ A}

lemma push_add {μ : Set G → ℝ} (hμ : IsMean μ) (p : X) {A B : Set X} (h : Disjoint A B) :
    push μ p (A ∪ B) = push μ p A + push μ p B :=
  hμ.add {g | g • p ∈ A} {g | g • p ∈ B}
    (Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp h ha hb)

lemma push_smul {μ : Set G → ℝ} (hμ : IsMean μ) (p : X) (h : G) (A : Set X) :
    push μ p (h • A) = push μ p A := by
  have : {g : G | g • p ∈ h • A} = h • {g : G | g • p ∈ A} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_smul]
  exact (congrArg μ this).trans (hμ.invariant h _)

lemma push_empty {μ : Set G → ℝ} (hμ : IsMean μ) (p : X) : push μ p ∅ = 0 := by
  have := push_add hμ p (Set.disjoint_empty (∅ : Set X))
  rw [Set.union_empty] at this
  linarith

lemma push_union {μ : Set G → ℝ} (hμ : IsMean μ) (p : X) {n : ℕ} (P : Fin n → Set X)
    (h : Pairwise (Function.onFun Disjoint P)) : push μ p (⋃ i, P i) = ∑ i, push μ p (P i) := by
  have (s : Finset (Fin n)) : push μ p (⋃ i ∈ s, P i) = ∑ i ∈ s, push μ p (P i) := by
    induction s using Finset.induction_on with
    | empty => simpa using push_empty hμ p
    | insert i s hi ih =>
      rw [set_biUnion_insert, push_add hμ, ih, sum_insert hi]
      refine Set.disjoint_iUnion₂_right.mpr fun j hj => h ?_
      rintro rfl
      exact hi hj
  simpa using this univ

lemma push_equi {μ : Set G → ℝ} (hμ : IsMean μ) (p : X) {A B : Set X} (h : Equi G A B) :
    push μ p A = push μ p B := by
  obtain ⟨n, P, g, hP, rfl, hQ, rfl⟩ := h
  rw [push_union hμ p P hP, push_union hμ p _ hQ]
  exact sum_congr rfl fun i _ => (push_smul hμ p _ _).symm

/-- Step 2, for every action on a nonempty set. -/
lemma no_paradox {μ : Set G → ℝ} (hμ : IsMean μ) : ¬ Paradoxical G (Set.univ : Set X) := by
  rintro ⟨⟨p, -⟩, B, C, hd, hu, hB, hC⟩
  have one : push μ p Set.univ = 1 := by simpa [push] using hμ.whole
  have := push_add hμ p hd
  rw [hu, push_equi hμ p hB, push_equi hμ p hC, one] at this
  norm_num at this

end action

/-! ### Step 3: expansion -/

lemma expansion (h : ¬ Amen G) : ∃ S : Finset G, ∀ F : Finset G, 2 * F.card ≤ (S * F).card := by
  unfold Amen at h
  push Not at h
  obtain ⟨K, ε, he, bad⟩ := h
  let K' := insert 1 K
  have once (F : Finset G) : (1 + ε) * F.card ≤ (K' * F).card := by
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    obtain ⟨k, hk, hlt⟩ := bad F hF
    have size : F.card + loss F k ≤ (K' * F).card := by
      have moved : ((F.filter fun x => k * x ∉ F).image (k * ·)).card = loss F k := by
        rw [card_image_of_injective _ (mul_right_injective k)]
        rfl
      rw [← moved, ← card_union_of_disjoint]
      · apply card_le_card
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_mul.mpr ⟨1, mem_insert_self _ _, x, hx, one_mul x⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact mul_mem_mul (mem_insert_of_mem hk) (mem_filter.mp hy).1
      · refine disjoint_left.mpr fun x hx hx' => ?_
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
        exact (mem_filter.mp hy).2 hx
    have : (F.card : ℝ) + loss F k ≤ (K' * F).card := by exact_mod_cast size
    linarith
  have many (m : ℕ) (F : Finset G) : (1 + ε) ^ m * F.card ≤ (K' ^ m * F).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (once _)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) (by linarith : 1 < 1 + ε)
  refine ⟨K' ^ m, fun F => ?_⟩
  have : (2 : ℝ) * F.card ≤ (K' ^ m * F).card :=
    (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans (many m F)
  exact_mod_cast this

/-! ### Step 4: a paradox -/

lemma paradox_of_not_amen (h : ¬ Amen G) : Paradoxical G (Set.univ : Set G) := by
  obtain ⟨S, hS⟩ := expansion h
  let N : G × Bool → Finset G := fun q => S.image (· * q.1)
  have hall (E : Finset (G × Bool)) : E.card ≤ (E.biUnion N).card := by
    let F := E.image Prod.fst
    have upper : E.card ≤ 2 * F.card := by
      calc E.card ≤ (F ×ˢ (univ : Finset Bool)).card := by
            apply card_le_card
            intro q hq
            exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_univ _⟩
        _ = 2 * F.card := by rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    have partners : E.biUnion N = S * F := by
      ext x
      simp only [N, F, mem_biUnion, mem_image, mem_mul]
      constructor
      · rintro ⟨q, hq, s, hs, rfl⟩
        exact ⟨s, hs, q.1, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨s, hs, _, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, s, hs, rfl⟩
    rw [partners]
    exact upper.trans (hS F)
  obtain ⟨φ, inj, mem⟩ := Matchings.HallInfinite.compactMatching N hall
  have copy (i : Bool) : Equi G (Set.range fun g => φ (g, i)) (Set.univ : Set G) := by
    apply Equi.symm
    rw [← Set.image_univ]
    refine equi_of_motion (S := (S : Set G)) ⟨Set.InjOn.bijOn_image ?_, S.finite_toSet, ?_⟩
    · intro g _ h _ e
      exact congrArg Prod.fst (inj e)
    · intro g _
      obtain ⟨s, hs, e⟩ := mem_image.mp (mem (g, i))
      exact ⟨s, hs, e.symm⟩
  have disj : Disjoint (Set.range fun g => φ (g, false)) (Set.range fun g => φ (g, true)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨g, rfl⟩ ⟨h, e⟩
    simpa using congrArg Prod.snd (inj e)
  exact (paradoxical_of_two (Set.subset_univ _) (Set.subset_univ _) disj (copy _) (copy _)).resolve_right
    Set.univ_nonempty.ne_empty

/-- grp.amenable.means.proof: Følner's condition, a mean, and the absence of a paradox are
equivalent, and an amenable group has no paradoxical action on a nonempty set. -/
theorem means (G : Type*) [Group G] :
    [Amen G, ∃ μ : Set G → ℝ, IsMean μ, ¬ Paradoxical G (Set.univ : Set G)].TFAE ∧
    (Amen G → ∀ (X : Type*) [MulAction G X] [Nonempty X],
      ¬ Paradoxical G (Set.univ : Set X)) := by
  constructor
  · tfae_have 1 → 2 := mean_of_amen
    tfae_have 2 → 3 := fun ⟨_, hμ⟩ => no_paradox hμ
    tfae_have 3 → 1 := fun h => by_contra fun ha => h (paradox_of_not_amen ha)
    tfae_finish
  · intro am X _ _
    obtain ⟨μ, hμ⟩ := mean_of_amen am
    exact no_paradox hμ

end Arche.Lessons.Amenable.Means
