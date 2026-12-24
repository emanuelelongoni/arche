import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic

namespace Arche.Lessons.SecondProofs.Tietze
open Set Topology

/-- Objects `H 0, H 1, …` can be chosen one after another if each choice only has to respect the
earlier ones. -/
lemma one_by_one {β : Type*} [Nonempty β] (Q : (ℕ → β) → ℕ → Prop)
    (past : ∀ n H H', (∀ k ≤ n, H k = H' k) → Q H n → Q H' n)
    (step : ∀ n H, (∀ k < n, Q H k) → ∃ S, Q (Function.update H n S) n) : ∃ H, ∀ n, Q H n := by
  let G (n : ℕ) := {H : ℕ → β // ∀ k < n, Q H k}
  have next (n) (H : G n) : ∃ H' : G (n + 1), ∀ k < n, H'.val k = H.val k := by
    obtain ⟨S, hS⟩ := step n H.val H.property
    have same (k) (h : k < n) : Function.update H.val n S k = H.val k :=
      Function.update_of_ne h.ne _ _
    refine ⟨⟨Function.update H.val n S, fun k hk => ?_⟩, same⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact past k _ _ (fun j hj => (same j (hj.trans_lt h)).symm) (H.property k h)
    · exact hS
  choose F hF using next
  let R : ∀ n, G n := Nat.rec ⟨fun _ => Classical.arbitrary β, by simp⟩ F
  have keep (n k) (h : k < n) : (R n).val k = (R (k + 1)).val k := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (hF n (R n) k h).trans ih
  exact ⟨fun n => (R (n + 1)).val n, fun n =>
    past n _ _ (fun k hk => keep (n + 1) k (by omega)) ((R (n + 1)).property n (by omega))⟩

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The set `A_r` of all points of `A` with `f ≤ r`. -/
def low (f : C(A, ℝ)) (r : ℚ) : Set X := {x | ∃ h : x ∈ A, f ⟨x, h⟩ ≤ r}
/-- The set `U_r`, the complement of the set of all points of `A` with `r ≤ f`. -/
def up (f : C(A, ℝ)) (r : ℚ) : Set X := {x | ∃ h : x ∈ A, (r : ℝ) ≤ f ⟨x, h⟩}ᶜ

lemma low_closed (hA : IsClosed A) (f : C(A, ℝ)) (r : ℚ) : IsClosed (low f r) := by
  convert hA.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Iic.preimage f.continuous (t := Iic (r:ℝ)))
  ext x; simp [low]
lemma up_open (hA : IsClosed A) (f : C(A, ℝ)) (r : ℚ) : IsOpen (up f r) := by
  rw [up, isOpen_compl_iff]
  convert hA.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Ici.preimage f.continuous (t := Ici (r:ℝ))) using 1
  ext x; simp
lemma low_mono (f : C(A, ℝ)) {r s : ℚ} (h : r ≤ s) : low f r ⊆ low f s := by
  rintro x ⟨a, b⟩; exact ⟨a, b.trans (by exact_mod_cast h)⟩
lemma up_mono (f : C(A, ℝ)) {r s : ℚ} (h : r ≤ s) : up f r ⊆ up f s :=
  compl_subset_compl.2 fun _ ⟨a, b⟩ => ⟨a, le_trans (by exact_mod_cast h) b⟩
lemma low_up (f : C(A, ℝ)) {r s : ℚ} (h : r < s) : low f r ⊆ up f s := by
  rintro x ⟨a, b⟩ ⟨_, c⟩
  exact absurd (c.trans b) (not_le.2 (by exact_mod_cast h))

/-- The set `T` of pairs of rational numbers with `0 ≤ r < s < 1`. -/
abbrev T := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

/-- Step 1. Closed sets between closed and open ones, for all pairs of rational numbers. -/
lemma pairs [NormalSpace X] (hA : IsClosed A) (f : C(A, ℝ)) :
    ∃ H : T → Set X, (∀ p, IsClosed (H p) ∧ low f p.val.1 ⊆ interior (H p) ∧
      H p ⊆ up f p.val.2) ∧
      ∀ p q : T, p.val.1 < q.val.1 → p.val.2 < q.val.2 → H p ⊆ interior (H q) := by
  have : Nonempty T := ⟨⟨(0, 1 / 2), by norm_num⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T
  let r n := (e n).val.1
  let s n := (e n).val.2
  obtain ⟨H, hH⟩ := one_by_one (β := Set X) (fun H n =>
      (IsClosed (H n) ∧ low f (r n) ⊆ interior (H n) ∧ H n ⊆ up f (s n)) ∧
      ∀ k < n, (r k < r n → s k < s n → H k ⊆ interior (H n)) ∧
        (r n < r k → s n < s k → H n ⊆ interior (H k)))
    (fun n H H' h => by
      rintro ⟨h1, h2⟩
      rw [h n le_rfl] at h1
      refine ⟨h1, fun k hk => ?_⟩
      rw [← h n le_rfl, ← h k hk.le]
      exact h2 k hk)
    (fun n H old => by
      let C := low f (r n) ∪ ⋃ j ∈ {j | j < n ∧ r j < r n ∧ s j < s n}, H j
      let O := up f (s n) ∩ ⋂ k ∈ {k | k < n ∧ r n < r k ∧ s n < s k}, interior (H k)
      have fin (P : ℕ → Prop) : {j | j < n ∧ P j}.Finite :=
        (finite_lt_nat n).subset fun _ h => h.1
      have hC : IsClosed C := (low_closed hA f _).union
        ((fin _).isClosed_biUnion fun j hj => (old j hj.1).1.1)
      have hO : IsOpen O := (up_open hA f _).inter
        ((fin _).isOpen_biInter fun k _ => isOpen_interior)
      have CO : C ⊆ O := by
        refine union_subset (subset_inter ?_ (subset_iInter₂ ?_))
          (iUnion₂_subset fun j hj => subset_inter ?_ (subset_iInter₂ ?_))
        · exact low_up f (e n).property.2.1
        · exact fun k hk => (low_mono f hk.2.1.le).trans (old k hk.1).1.2.1
        · exact (old j hj.1).1.2.2.trans (up_mono f hj.2.2.le)
        · intro k hk
          have rr := hj.2.1.trans hk.2.1
          have ss := hj.2.2.trans hk.2.2
          rcases lt_trichotomy j k with h | rfl | h
          · exact ((old k hk.1).2 j h).1 rr ss
          · exact absurd rr (lt_irrefl _)
          · exact ((old j hj.1).2 k h).2 rr ss
      obtain ⟨V, hV, CV, VO⟩ := normal_exists_closure_subset hC hO CO
      have CV' : C ⊆ interior (closure V) := CV.trans (interior_maximal subset_closure hV)
      refine ⟨closure V, ?_⟩
      simp only [Function.update_self]
      refine ⟨⟨isClosed_closure, subset_union_left.trans CV', VO.trans inter_subset_left⟩,
        fun k hk => ?_⟩
      rw [Function.update_of_ne hk.ne]
      constructor
      · intro h1 h2
        exact (subset_union_of_subset_right (subset_biUnion_of_mem (u := H)
          (show k ∈ {j | j < n ∧ r j < r n ∧ s j < s n} from ⟨hk, h1, h2⟩)) _).trans CV'
      · intro h1 h2
        exact VO.trans (inter_subset_right.trans (biInter_subset_of_mem
          (show k ∈ {k | k < n ∧ r n < r k ∧ s n < s k} from ⟨hk, h1, h2⟩))))
  -- every pair has a number
  let N := Function.surjInv he
  have hN p : e (N p) = p := Function.surjInv_eq he p
  refine ⟨fun p => H (N p), fun p => ?_, fun p q h1 h2 => ?_⟩
  · have := (hH (N p)).1
    simpa only [r, s, hN] using this
  · have h1' : r (N p) < r (N q) := by simpa only [r, hN] using h1
    have h2' : s (N p) < s (N q) := by simpa only [s, hN] using h2
    rcases lt_trichotomy (N p) (N q) with h | h | h
    · exact ((hH _).2 _ h).1 h1' h2'
    · rw [h] at h1'; exact absurd h1' (lt_irrefl _)
    · exact ((hH _).2 _ h).2 h1' h2'

/-- Step 2. One closed set for each rational number `r` with `0 ≤ r < 1`. -/
lemma numbers [NormalSpace X] (hA : IsClosed A) (f : C(A, ℝ)) :
    ∃ H : ℚ → Set X, (∀ r, 0 ≤ r → r < 1 → IsClosed (H r) ∧ H r ∩ A = low f r) ∧
      ∀ r s, 0 ≤ r → r < s → s < 1 → H r ⊆ interior (H s) := by
  obtain ⟨K, h1, h2⟩ := pairs hA f
  refine ⟨fun r => ⋂ p : {p : T // p.val.1 = r}, K p, fun r h0 hr => ⟨?_, ?_⟩, fun r s h0 rs hs => ?_⟩
  · exact isClosed_iInter fun p => (h1 p).1
  · ext x
    constructor
    · rintro ⟨hx, xA⟩
      refine ⟨xA, le_of_not_gt fun lt => ?_⟩
      obtain ⟨s, rs, sf⟩ := exists_rat_btwn (lt_min lt (show (r:ℝ) < 1 by exact_mod_cast hr))
      have rs : r < s := by exact_mod_cast rs
      have s1 : s < 1 := by exact_mod_cast sf.trans_le (min_le_right _ _)
      have := (h1 ⟨(r, s), h0, rs, s1⟩).2.2 (mem_iInter.1 hx ⟨⟨(r, s), h0, rs, s1⟩, rfl⟩)
      exact this ⟨xA, (sf.trans_le (min_le_left _ _)).le⟩
    · intro hx
      refine ⟨mem_iInter.2 ?_, hx.1⟩
      rintro ⟨p, rfl⟩
      exact interior_subset ((h1 p).2.1 hx)
  · obtain ⟨t, rt, ts⟩ := exists_between rs
    have t0 := h0.trans rt.le
    let p : T := ⟨(r, t), h0, rt, ts.trans hs⟩
    let q : T := ⟨(t, s), t0, ts, hs⟩
    calc _ ⊆ K p := iInter_subset_of_subset ⟨p, rfl⟩ subset_rfl
      _ ⊆ interior (K q) := h2 p q rt ts
      _ ⊆ _ := by
        refine interior_mono (subset_iInter ?_)
        rintro ⟨u, hu⟩
        refine (h2 q u ?_ ?_).trans interior_subset
        · rw [hu]; exact ts
        · have := u.property.2.1; rw [hu] at this; exact this

/-- Step 3. A continuous function with values in `[0, 1]` on a closed subset of a normal space has a
continuous extension with values in `[0, 1]`. -/
theorem unit_interval [NormalSpace X] (hA : IsClosed A) (f : C(A, ℝ))
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    ∃ g : C(X, ℝ), (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ ∀ x : A, g x = f x := by
  obtain ⟨H, h1, h2⟩ := numbers hA f
  let V (x : X) : Set ℝ := {1} ∪ {t | ∃ r : ℚ, t = r ∧ 0 ≤ r ∧ r < 1 ∧ x ∈ H r}
  let g (x : X) : ℝ := sInf (V x)
  have ne x : (V x).Nonempty := ⟨1, .inl rfl⟩
  have lower x : (0:ℝ) ∈ lowerBounds (V x) := by
    rintro _ (rfl | ⟨r, rfl, h, -⟩)
    · exact zero_le_one
    · exact_mod_cast h
  have bdd x : BddBelow (V x) := ⟨0, lower x⟩
  have g0 x : 0 ≤ g x := le_csInf (ne x) (lower x)
  have g1 x : g x ≤ 1 := csInf_le (bdd x) (.inl rfl)
  have below {x} {r : ℚ} (h0 : 0 ≤ r) (hr : r < 1) (h : x ∈ H r) : g x ≤ r :=
    csInf_le (bdd x) (.inr ⟨r, rfl, h0, hr, h⟩)
  have find {x} {c : ℝ} (hc : c ≤ 1) (h : g x < c) : ∃ r : ℚ, 0 ≤ r ∧ r < 1 ∧ (r:ℝ) < c ∧ x ∈ H r := by
    obtain ⟨_, rfl | ⟨r, rfl, a, b, d⟩, h⟩ := exists_lt_of_csInf_lt (ne x) h
    · exact absurd h (not_lt.2 hc)
    · exact ⟨r, a, b, h, d⟩
  have ext (x : A) : g x = f x := by
    have mem {r : ℚ} (h0 : 0 ≤ r) (hr : r < 1) : x.val ∈ H r ↔ f x ≤ r := by
      have := congrArg (x.val ∈ ·) (h1 r h0 hr).2
      simpa [low] using this
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      rcases le_or_gt 1 c with h | h
      · exact (g1 x).trans h
      obtain ⟨r, fr, rc⟩ := exists_rat_btwn hc
      have h0 : 0 ≤ r := by exact_mod_cast (hf x).1.trans fr.le
      have hr : r < 1 := by exact_mod_cast rc.trans h
      exact (below h0 hr ((mem h0 hr).2 fr.le)).trans rc.le
    · refine le_csInf (ne x) ?_
      rintro _ (rfl | ⟨r, rfl, h0, hr, h⟩)
      · exact (hf x).2
      · exact (mem h0 hr).1 h
  have small (c : ℝ) : IsOpen {x | g x < c} := by
    rcases lt_or_ge 1 c with hc | hc
    · convert isOpen_univ using 1; ext x; simpa using (g1 x).trans_lt hc
    have : {x | g x < c} = ⋃ s ∈ {s : ℚ | 0 ≤ s ∧ s < 1 ∧ (s:ℝ) < c}, interior (H s) := by
      ext x
      simp only [mem_iUnion₂]
      constructor
      · intro h
        obtain ⟨r, r0, r1, rc, hr⟩ := find hc h
        obtain ⟨s, rs, sc⟩ := exists_rat_btwn rc
        have rs : r < s := by exact_mod_cast rs
        have s1 : s < 1 := by exact_mod_cast sc.trans_le hc
        exact ⟨s, ⟨r0.trans rs.le, s1, sc⟩, h2 r s r0 rs s1 hr⟩
      · rintro ⟨s, ⟨s0, s1, sc⟩, hs⟩
        exact (below s0 s1 (interior_subset hs)).trans_lt sc
    rw [this]
    exact isOpen_biUnion fun _ _ => isOpen_interior
  have large (c : ℝ) : IsClosed {x | g x ≤ c} := by
    rcases lt_or_ge c 0 with hc | hc
    · convert isClosed_empty using 1; ext x; simpa using hc.trans_le (g0 x)
    rcases le_or_gt 1 c with hc' | hc'
    · convert isClosed_univ using 1; ext x; simpa using (g1 x).trans hc'
    have : {x | g x ≤ c} = ⋂ r ∈ {r : ℚ | c < r ∧ r < 1}, H r := by
      ext x
      simp only [mem_iInter₂]
      constructor
      · rintro h r ⟨cr, r1⟩
        obtain ⟨r', a, b, d, e⟩ := find (by exact_mod_cast r1.le) (lt_of_le_of_lt h cr)
        exact interior_subset (h2 r' r a (by exact_mod_cast d) r1 e)
      · intro h
        change g x ≤ c
        refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
        obtain ⟨r, cr, rd⟩ := exists_rat_btwn (lt_min hd hc')
        have r1 : r < 1 := by exact_mod_cast rd.trans_le (min_le_right _ _)
        exact (below (by exact_mod_cast hc.trans cr.le) r1 (h r ⟨cr, r1⟩)).trans
          (rd.trans_le (min_le_left _ _)).le
    rw [this]
    exact isClosed_biInter fun r hr => (h1 r (by exact_mod_cast hc.trans hr.1.le) hr.2).1
  have cont : Continuous g := by
    rw [OrderTopology.topology_eq_generate_intervals (α := ℝ), continuous_generateFrom_iff]
    rintro _ ⟨c, rfl | rfl⟩
    · convert (large c).isOpen_compl using 1; ext x; simp
    · exact small c
  exact ⟨⟨g, cont⟩, fun x => ⟨g0 x, g1 x⟩, ext⟩

/-- Step 4. Part (a) of the extension theorem. -/
theorem bounded [NormalSpace X] (hA : IsClosed A) (f : C(A, ℝ)) (hf : ∀ x, f x ∈ Icc (-1:ℝ) 1) :
    ∃ F : C(X, ℝ), (∀ x, F x ∈ Icc (-1:ℝ) 1) ∧ ∀ x : A, F x = f x := by
  obtain ⟨g, h1, h2⟩ := unit_interval hA ⟨fun x => (1 + f x) / 2, by fun_prop⟩ fun x => by
    have := hf x
    exact ⟨by change 0 ≤ (1 + f x) / 2; linarith [this.1], by
      change (1 + f x) / 2 ≤ 1; linarith [this.2]⟩
  refine ⟨⟨fun x => 2 * g x - 1, by fun_prop⟩, fun x => ?_, fun x => ?_⟩
  · have := h1 x
    exact ⟨by change -1 ≤ 2 * g x - 1; linarith [this.1], by
      change 2 * g x - 1 ≤ 1; linarith [this.2]⟩
  · change 2 * g x - 1 = f x
    rw [h2 x]; change 2 * ((1 + f x) / 2) - 1 = f x; ring

/-- Step 5 for values in `(-1, 1)`. -/
lemma strict [NormalSpace X] (hA : IsClosed A) (f : C(A, ℝ)) (hf : ∀ x, |f x| < 1) :
    ∃ G : C(X, ℝ), (∀ x, |G x| < 1) ∧ ∀ x : A, G x = f x := by
  classical
  obtain ⟨F, h1, h2⟩ := bounded hA f fun x => abs_le.1 (hf x).le
  let B : Set X := {x | |F x| = 1}
  have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
  have dis {x} (a : x ∈ A) (b : x ∈ B) : False := by
    have := hf ⟨x, a⟩
    rw [← h2 ⟨x, a⟩] at this
    exact this.ne b
  -- the function that is 1 on `A` and 0 on `B`
  let c : ↥(A ∪ B) → ℝ := fun x => if x.val ∈ A then 1 else 0
  have cont : Continuous c := by
    have onA : ContinuousOn (fun x => if x ∈ A then (1:ℝ) else 0) A :=
      continuousOn_const.congr fun x hx => ite_eq_left hx
    have onB : ContinuousOn (fun x => if x ∈ A then (1:ℝ) else 0) B :=
      continuousOn_const.congr fun x hx => ite_eq_right fun a => dis a hx
    exact (onA.union_of_isClosed onB hA hB).domRestrict
  obtain ⟨u, k1, k2⟩ := unit_interval (hA.union hB) ⟨c, cont⟩ fun x => by
    change (if x.val ∈ A then (1:ℝ) else 0) ∈ _
    split_ifs <;> simp
  refine ⟨u * F, fun x => ?_, fun x => ?_⟩
  · change |u x * F x| < 1
    by_cases h : x ∈ B
    · have : u x = 0 := (k2 ⟨x, .inr h⟩).trans (ite_eq_right fun a => dis a h)
      simp [this]
    · have lt : |F x| < 1 := (abs_le.2 (h1 x)).lt_of_ne h
      rw [abs_mul, abs_of_nonneg (k1 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (k1 x).2).trans_lt lt
  · have : u x = 1 := (k2 ⟨x, .inl x.property⟩).trans (ite_eq_left x.property)
    change u x * F x = f x
    rw [this, one_mul, h2]

/-- top.compact.tietze.proof-by-sublevel-sets. A continuous function on a closed subset of a normal
space with values in `[-1, 1]`, or with real values, has a continuous extension of the same kind. -/
theorem extensions [NormalSpace X] (hA : IsClosed A) :
    (∀ f : C(A, ℝ), (∀ x, f x ∈ Icc (-1:ℝ) 1) →
      ∃ F : C(X, ℝ), (∀ x, F x ∈ Icc (-1:ℝ) 1) ∧ ∀ x : A, F x = f x) ∧
    ∀ f : C(A, ℝ), ∃ F : C(X, ℝ), ∀ x : A, F x = f x := by
  refine ⟨bounded hA, fun f => ?_⟩
  have pos (t : ℝ) : 0 < 1 + |t| := by positivity
  obtain ⟨G, h1, h2⟩ := strict hA ⟨fun x => f x / (1 + |f x|),
    f.continuous.div (by fun_prop) fun x => (pos _).ne'⟩ fun x => by
      change |f x / (1 + |f x|)| < 1
      rw [abs_div, abs_of_pos (pos _), div_lt_one (pos _)]; linarith
  refine ⟨⟨fun x => G x / (1 - |G x|), G.continuous.div (by fun_prop) fun x =>
    (sub_pos.2 (h1 x)).ne'⟩, fun x => ?_⟩
  change G x / (1 - |G x|) = f x
  rw [h2 x]
  change f x / (1 + |f x|) / (1 - |f x / (1 + |f x|)|) = f x
  have := (pos (f x)).ne'
  rw [abs_div, abs_of_pos (pos _)]
  field_simp
  simp

end Arche.Lessons.SecondProofs.Tietze
