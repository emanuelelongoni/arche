import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

open Set TopologicalSpace Topology

namespace Arche.Lessons.Recognition.Indecomposable

/-- The closed interval `[0,1]`. -/
abbrev I : Type := Icc (0 : ℝ) 1

/-- The tent map. -/
noncomputable def tent (x : I) : I :=
  ⟨if (x : ℝ) ≤ 1 / 2 then 2 * x else 2 - 2 * x, by
    have h₀ := x.2.1
    have h₁ := x.2.2
    split_ifs <;> constructor <;> linarith⟩

/-- The inverse limit of the tent map, as a set of sequences. -/
def limit : Set (ℕ → I) := {x | ∀ n, tent (x (n + 1)) = x n}

/-- A space is not the union of two smaller continua. (Subspaces of a metrizable space are
metrizable.) -/
def NotTwoParts (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ A B : Set Y, IsCompact A → IsConnected A → IsCompact B → IsConnected B → A ∪ B = univ →
    A = univ ∨ B = univ

/-- An indecomposable continuum. -/
structure IsIndecomposable (Y : Type*) [TopologicalSpace Y] : Prop where
  compact : CompactSpace Y
  connected : ConnectedSpace Y
  metrizable : MetrizableSpace Y
  nontrivial : Nontrivial Y
  notTwoParts : NotTwoParts Y

lemma tent_continuous : Continuous tent := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
  intro x h
  rw [h]; norm_num

/-- The point `t/2` of the first half, sent to `t`. -/
noncomputable def low (t : I) : I :=
  ⟨t / 2, by have := t.2.1; positivity, by have := t.2.2; linarith⟩

/-- The point `1 - t/2` of the second half, sent to `t`. -/
noncomputable def high (t : I) : I :=
  ⟨1 - t / 2, by have := t.2.2; linarith, by have := t.2.1; linarith⟩

lemma tent_of_le {x : I} (h : (x : ℝ) ≤ 1 / 2) : (tent x : ℝ) = 2 * x := by
  unfold tent; exact ite_eq_left h

lemma tent_of_ge {x : I} (h : 1 / 2 ≤ (x : ℝ)) : (tent x : ℝ) = 2 - 2 * x := by
  rcases h.eq_or_lt with e | l
  · rw [tent_of_le e.symm.le, ← e]; norm_num
  · unfold tent; exact ite_eq_right l.not_ge

lemma tent_low (t : I) : tent (low t) = t := by
  have := t.2.2
  apply Subtype.ext
  rw [tent_of_le (by change (t : ℝ) / 2 ≤ 1 / 2; linarith)]
  change 2 * ((t : ℝ) / 2) = t; ring

lemma tent_high (t : I) : tent (high t) = t := by
  have := t.2.2
  apply Subtype.ext
  rw [tent_of_ge (by change 1 / 2 ≤ 1 - (t : ℝ) / 2; linarith)]
  change 2 - 2 * (1 - (t : ℝ) / 2) = t; ring

/-- Earlier coordinates are obtained from later ones with the tent map. -/
lemma iterate_eq {n : ℕ} {x : ℕ → I} (hx : ∀ k < n, tent (x (k + 1)) = x k) (j : ℕ) :
    ∀ k, k + j ≤ n → tent^[j] (x (k + j)) = x k := by
  induction j with
  | zero => intro k _; rfl
  | succ j ih =>
    intro k hk
    rw [Function.iterate_succ_apply', show k + (j + 1) = k + 1 + j by ring, ih (k + 1) (by omega)]
    exact hx k (by omega)

/-! ### Step 1. The space is a continuum with more than one point -/

/-- The sequences that satisfy the first `n` conditions. -/
def stage (n : ℕ) : Set (ℕ → I) := {x | ∀ k < n, tent (x (k + 1)) = x k}

lemma stage_closed (n : ℕ) : IsClosed (stage n) := by
  have e : stage n = ⋂ k, ⋂ _ : k < n, {x | tent (x (k + 1)) = x k} := by
    ext x; simp [stage]
  rw [e]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq
    (tent_continuous.comp (continuous_apply (k + 1))) (continuous_apply k)

/-- The map that keeps the coordinates from `n` on and computes the others. -/
noncomputable def fold (n : ℕ) (y : ℕ → I) (k : ℕ) : I := tent^[n - k] (y (max n k))

lemma fold_continuous (n : ℕ) : Continuous (fold n) :=
  continuous_pi fun k => (tent_continuous.iterate (n - k)).comp (continuous_apply (max n k))

lemma range_fold (n : ℕ) : range (fold n) = stage n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ k hk
    simp only [fold]
    rw [← Function.iterate_succ_apply' tent, max_eq_left hk.le, max_eq_left (by omega : k + 1 ≤ n),
      show (n - (k + 1)).succ = n - k by omega]
  · intro hx
    refine ⟨x, funext fun k => ?_⟩
    simp only [fold]
    rcases le_total n k with h | h
    · rw [Nat.sub_eq_zero_of_le h, max_eq_right h]; rfl
    · rw [max_eq_left h]
      have := iterate_eq hx (n - k) k (by omega)
      rwa [show k + (n - k) = n by omega] at this

instance : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc zero_le_one)

lemma stage_connected (n : ℕ) : IsConnected (stage n) := by
  rw [← range_fold]; exact isConnected_range (fold_continuous n)

lemma stage_antitone : Antitone stage := fun _ _ h _ hx k hk => hx k (hk.trans_le h)

lemma limit_eq : limit = ⋂ n, stage n := by
  ext x
  simp only [mem_iInter]
  exact ⟨fun h _ k _ => h k, fun h n => h (n + 1) n (Nat.lt_succ_self n)⟩

lemma limit_closed : IsClosed limit := limit_eq ▸ isClosed_iInter stage_closed

lemma limit_nonempty : limit.Nonempty := by
  rw [limit_eq]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed stage
    (fun n => stage_antitone n.le_succ) (fun n => (stage_connected n).nonempty)
    (stage_closed 0).isCompact stage_closed

lemma limit_connected : IsConnected limit := by
  refine ⟨limit_nonempty, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro S T hS hT cover meet
  by_contra! h
  obtain ⟨⟨p, hp, pS⟩, q, hq, qT⟩ := h.imp not_subset.mp not_subset.mp
  have disj : Disjoint (limit ∩ S) (limit ∩ T) := disjoint_left.mpr fun x h₁ h₂ =>
    eq_empty_iff_forall_notMem.mp meet x ⟨h₁.1, h₁.2, h₂.2⟩
  obtain ⟨O, P, oO, oP, sO, sP, OP⟩ :=
    normal_separation (limit_closed.inter hS) (limit_closed.inter hT) disj
  have cover' : limit ⊆ O ∪ P := fun x hx =>
    (cover hx).imp (fun h => sO ⟨hx, h⟩) fun h => sP ⟨hx, h⟩
  obtain ⟨n, hn⟩ : ∃ n, stage n ⊆ O ∪ P :=
    exists_subset_nhds_of_isCompact stage_antitone.directed_ge
      (fun n => (stage_closed n).isCompact)
      ((oO.union oP).mem_nhdsSet.mpr (limit_eq ▸ cover'))
  have sub : limit ⊆ stage n := limit_eq ▸ iInter_subset stage n
  obtain ⟨z, -, h₁, h₂⟩ := (stage_connected n).isPreconnected O P oO oP hn
    ⟨q, sub hq, sO ⟨hq, (cover hq).resolve_right qT⟩⟩
    ⟨p, sub hp, sP ⟨hp, (cover hp).resolve_left pS⟩⟩
  exact disjoint_left.mp OP h₁ h₂

/-- As the tent map is surjective, every number is the coordinate `n` of a point of the limit. -/
lemma exists_coordinate (n : ℕ) (t : I) : ∃ x ∈ limit, x n = t := by
  refine ⟨fun k => tent^[n - k] (low^[k - n] t), fun k => ?_, by simp⟩
  change tent (tent^[n - (k + 1)] (low^[k + 1 - n] t)) = tent^[n - k] (low^[k - n] t)
  rcases lt_or_ge k n with h | h
  · rw [← Function.iterate_succ_apply' tent, show (n - (k + 1)).succ = n - k by omega,
      show k + 1 - n = k - n by omega]
  · rw [show n - (k + 1) = 0 by omega, show n - k = 0 by omega,
      show k + 1 - n = (k - n).succ by omega, Function.iterate_succ_apply']
    exact tent_low _

/-- top.characterisations.tent-limit.proof. The inverse limit of the tent map is compact, connected
and metrizable, it has more than one point, and every number in `[0,1]` is the coordinate `n` of one
of its points, for every `n`. -/
theorem tent_limit :
    (CompactSpace limit ∧ ConnectedSpace limit ∧ MetrizableSpace limit ∧ Nontrivial limit) ∧
    ∀ (n : ℕ) (t : I), ∃ x ∈ limit, x n = t := by
  refine ⟨⟨isCompact_iff_compactSpace.mp limit_closed.isCompact,
    isConnected_iff_connectedSpace.mp limit_connected, inferInstance, ?_⟩, exists_coordinate⟩
  obtain ⟨x, hx, x₀⟩ := exists_coordinate 0 0
  obtain ⟨y, hy, y₀⟩ := exists_coordinate 0 1
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun e => ?_⟩
  have : x = y := congrArg Subtype.val e
  rw [this, y₀] at x₀
  exact one_ne_zero x₀

/-! ### Step 2. Smaller continua are seen in the coordinates -/

lemma image_step {A : Set (ℕ → I)} (sub : A ⊆ limit) (k : ℕ) :
    (fun x => x k) '' A = tent '' ((fun x => x (k + 1)) '' A) := by
  rw [image_image]
  exact image_congr fun x hx => (sub hx k).symm

lemma exists_not_onto {A : Set (ℕ → I)} (closed : IsClosed A) (sub : A ⊆ limit)
    (ne : A ≠ limit) : ∃ m, ∀ n, m ≤ n → (fun x => x n) '' A ≠ univ := by
  obtain ⟨z, zL, zA⟩ : ∃ z ∈ limit, z ∉ A := by
    by_contra! h; exact ne (sub.antisymm h)
  obtain ⟨F, u, hu, box⟩ := isOpen_pi_iff.mp closed.isOpen_compl z zA
  let n := F.sup id
  have miss : z n ∉ (fun x => x n) '' A := by
    rintro ⟨x, xA, e⟩
    refine box (fun k hk => ?_) xA
    have kn : k ≤ n := Finset.le_sup (f := id) hk
    have back {y : ℕ → I} (hy : y ∈ limit) : tent^[n - k] (y n) = y k := by
      have := iterate_eq (n := n) (fun j _ => hy j) (n - k) k (by omega)
      rwa [show k + (n - k) = n by omega] at this
    have : x k = z k := by
      rw [← back (sub xA), ← back zL]; exact congrArg _ e
    rw [this]; exact (hu k hk).2
  refine ⟨n, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact fun h => miss (h ▸ mem_univ _)
  | succ k _ ih =>
    intro h
    apply ih
    rw [image_step sub, h, image_univ]
    exact Function.Surjective.range_eq fun t => ⟨low t, tent_low t⟩

/-! ### Step 3. The space is indecomposable -/

/-- The midpoint of the interval. -/
noncomputable def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A connected set with two of the points `0`, `1/2`, `1` is sent onto the interval. -/
lemma onto_of_two {J : Set I} (hJ : IsPreconnected J)
    (h : (0 ∈ J ∧ mid ∈ J) ∨ (mid ∈ J ∧ 1 ∈ J) ∨ (0 ∈ J ∧ 1 ∈ J)) : tent '' J = univ := by
  have first (t : I) : low t ≤ mid := by
    have := t.2.2
    change (t : ℝ) / 2 ≤ 1 / 2; linarith
  have second (t : I) : mid ≤ high t := by
    have := t.2.2
    change (1 : ℝ) / 2 ≤ 1 - t / 2; linarith
  refine eq_univ_of_forall fun t => ?_
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨low t, hJ.Icc_subset a b ⟨(low t).2.1, first t⟩, tent_low t⟩
  · exact ⟨high t, hJ.Icc_subset a b ⟨second t, (high t).2.2⟩, tent_high t⟩
  · exact ⟨low t, hJ.Icc_subset a b ⟨(low t).2.1, (low t).2.2⟩, tent_low t⟩

lemma two_parts {A B : Set (ℕ → I)} (cA : IsClosed A) (cB : IsClosed B) (pA : IsPreconnected A)
    (pB : IsPreconnected B) (e : A ∪ B = limit) : A = limit ∨ B = limit := by
  by_contra! ne
  have sA : A ⊆ limit := e ▸ subset_union_left
  have sB : B ⊆ limit := e ▸ subset_union_right
  obtain ⟨m, hm⟩ := exists_not_onto cA sA ne.1
  obtain ⟨m', hm'⟩ := exists_not_onto cB sB ne.2
  let n := max m m'
  have nA := hm n (le_max_left _ _)
  have nB := hm' n (le_max_right _ _)
  rw [image_step sA] at nA
  rw [image_step sB] at nB
  have qA := pA.image (fun x => x (n + 1)) (continuous_apply (n + 1)).continuousOn
  have qB := pB.image (fun x => x (n + 1)) (continuous_apply (n + 1)).continuousOn
  have cover (t : I) : t ∈ (fun x => x (n + 1)) '' A ∨ t ∈ (fun x => x (n + 1)) '' B := by
    obtain ⟨x, hx, hxt⟩ := tent_limit.2 (n + 1) t
    rw [← e] at hx
    exact hx.imp (fun h => ⟨x, h, hxt⟩) fun h => ⟨x, h, hxt⟩
  have noA := fun h => nA (onto_of_two qA h)
  have noB := fun h => nB (onto_of_two qB h)
  have h₀ := cover 0
  have h₁ := cover mid
  have h₂ := cover 1
  tauto

/-- top.characterisations.indecomposable.proof. The inverse limit of the tent map is a continuum
with more than one point that is not the union of two smaller continua, that is, it is
indecomposable. The interval is not. The first part is `tent_limit`. -/
theorem indecomposable :
    (CompactSpace limit ∧ ConnectedSpace limit ∧ MetrizableSpace limit ∧ Nontrivial limit) ∧
    (∀ A B : Set limit, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
      A ∪ B = univ → A = univ ∨ B = univ) ∧
    IsIndecomposable limit ∧ ¬ IsIndecomposable I := by
  have partA := tent_limit.1
  have partB : NotTwoParts limit := by
    intro A B cA nA cB nB e
    have full {C : Set limit} (h : Subtype.val '' C = limit) : C = univ :=
      Subtype.val_injective.image_injective (h.trans (image_univ.trans Subtype.range_coe).symm)
    refine (two_parts (cA.image continuous_subtypeVal).isClosed
      (cB.image continuous_subtypeVal).isClosed
      (nA.isPreconnected.image _ continuous_subtypeVal.continuousOn)
      (nB.isPreconnected.image _ continuous_subtypeVal.continuousOn) ?_).imp full full
    rw [← image_union, e, image_univ, Subtype.range_coe]
  refine ⟨partA, partB, ⟨partA.1, partA.2.1, partA.2.2.1, partA.2.2.2, partB⟩, fun h => ?_⟩
  have low_half := h.notTwoParts (Iic mid) (Ici mid) isClosed_Iic.isCompact
    ⟨⟨mid, self_mem_Iic⟩, isPreconnected_Iic⟩ isClosed_Ici.isCompact ⟨⟨mid, self_mem_Ici⟩, isPreconnected_Ici⟩
    Iic_union_Ici
  rcases low_half with e | e
  · have : (1 : I) ∈ Iic mid := e ▸ mem_univ _
    have : (1 : ℝ) ≤ 1 / 2 := this
    norm_num at this
  · have : (0 : I) ∈ Ici mid := e ▸ mem_univ _
    have : (1 / 2 : ℝ) ≤ 0 := this
    norm_num at this

end Arche.Lessons.Recognition.Indecomposable
