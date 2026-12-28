import Arche.Lessons.Astra.FldFormulas1.Jordan
import Arche.Lessons.Astra.FldFormulas1.Commutator

/-! The solvability obstruction used in the critical-value and radicals arguments.
We reroute a path on common local sheets, preserving every endpoint germ. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Solvable
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Arche.Lessons.Astra.FldFormulas1.Equation
open Arche.Lessons.Astra.FldFormulas1.Jordan (Transitive path_between)
variable {P : Poly} {a b c : ℂ} {A : Set ℂ} {r : ℝ} {p : Path a b}
    {N i : ℕ} {u : ℕ → Fn} {s : Steps} {ha : Regular P a}

lemma connected (hr : 0 < r) (ct : A.Countable) :
    IsPathConnected (ball c r \ A) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall c r
  have src : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tgt : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have inj : Function.Injective e := Set.injOn_univ.mp (by rw [← src]; exact e.injOn)
  have conn := (ct.preimage inj).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have eq : e '' (e ⁻¹' A)ᶜ = ball c r \ A := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨tgt ▸ e.map_source (show x ∈ e.source by simp [src]), hx⟩
    · rintro ⟨hz, out⟩
      have ez := e.right_inv (show z ∈ e.target by rwa [tgt])
      exact ⟨e.symm z, fun h => out (ez ▸ (show e (e.symm z) ∈ A from h)), ez⟩
  rw [← eq]
  exact conn.image' ((OpenPartialHomeomorph.continuous_univBall c r).continuousOn)

variable {ι : Type} {v g f : ι → Fn}

private def Reach (P : Poly) (A : Set ℂ) (a b : ℂ) (v g : ι → Fn) :=
  ∃ q : Path a b, Inside P q ∧ (∀ t, q t ∉ A) ∧ ∀ x, Along q (v x) (g x)

private lemma Reach.change (h : Reach P A a b v g) (e : ∀ x, g x =ᶠ[𝓝 b] f x) :
    Reach P A a b v f := by
  obtain ⟨q, hq, out, tr⟩ := h
  exact ⟨q, hq, out, fun x => (tr x).change (.refl _ _) (e x)⟩

private lemma spread (ct : A.Countable) (hr : 0 < r)
    (reg : ∀ z ∈ ball c r, Regular P z ∧ ∀ x, AnalyticAt ℂ (g x) z)
    (hb : b ∈ ball c r) (out : b ∉ A) (reach : Reach P A a b v g) :
    ∀ z ∈ ball c r, z ∉ A → Reach P A a z v g := by
  intro z hz hA
  obtain ⟨q, hq⟩ := (connected hr ct).joinedIn b ⟨hb, out⟩ z ⟨hz, hA⟩
  obtain ⟨p, hp, op, tr⟩ := reach
  refine ⟨p.trans q, hp.trans (fun t => (reg _ (hq t).1).1),
    paths (R := fun z => z ∉ A) op (fun t => (hq t).2), ?_⟩
  intro x
  exact (tr x).trans ⟨fun _ => g x, ⟨fun t => (reg _ (hq t).1).2 x,
    fun _ => .of_forall fun _ => .refl _ _⟩, .refl _ _, .refl _ _⟩

/-- Move a finite family along one common path missing A. -/
lemma reroute [Finite ι] (fin : {t | ¬ Regular P t}.Finite) (ct : A.Countable)
    (oa : a ∉ A) (ob : b ∉ A) (hp : Inside P p) (tr : ∀ x, Along p (v x) (f x)) :
    ∃ q : Path a b, Inside P q ∧ (∀ t, q t ∉ A) ∧ ∀ x, Along q (v x) (f x) := by
  choose F hf start finish using (show ∀ x, ∃ F, Follows p F ∧ F 0 =ᶠ[𝓝 a] v x ∧
    F 1 =ᶠ[𝓝 b] f x from tr)
  let G (t : I) (x : ι) := F x t
  have cover (t : I) : ∀ᶠ z in 𝓝 (p t), Regular P z ∧ ∀ x, AnalyticAt ℂ (G t x) z :=
    (eventually_mem_set.mpr ((open_regular fin).mem_nhds (hp t))).and
      (eventually_all.mpr fun x => ((hf x).analytic t).eventually_analyticAt)
  choose r hr reg using fun t => Metric.eventually_nhds_iff_ball.mp (cover t)
  let V (t : I) := interior {s | p s ∈ ball (p t) (r t) ∧ ∀ x, G s x =ᶠ[𝓝 (p s)] G t x}
  have openC (t : I) : t ∈ V t := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (p.continuous.continuousAt.eventually (ball_mem_nhds _ (hr t))).and
      (eventually_all.mpr fun x => (hf x).near t)
  obtain ⟨t, t0, mt, ⟨n, hn⟩, cap⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := V) (fun _ => isOpen_interior)
      fun x _ => mem_iUnion.mpr ⟨x, openC x⟩
  have reach (i : ℕ) : ∀ᶠ z in 𝓝 (p (t i)), z ∉ A → Reach P A a z v (G (t i)) := by
    induction i with
    | zero =>
      rw [t0]
      have ax : Reach P A a a v (G 0) := by
        refine ⟨Path.refl a, fun _ => inside_left hp, fun _ => oa, ?_⟩
        intro x
        have an := (hf x).analytic 0
        rw [p.source] at an
        exact ⟨fun _ => G 0 x, ⟨fun _ => an, fun _ => .of_forall fun _ => .refl _ _⟩,
          start x, .refl _ _⟩
      have am : a ∈ ball (p 0) (r 0) := by rw [p.source]; exact mem_ball_self (hr 0)
      exact Metric.eventually_nhds_iff_ball.mpr ⟨_, hr _, spread ct (hr 0) (reg 0) am oa ax⟩
    | succ i ih =>
      obtain ⟨u, hu⟩ := cap i
      have le := mt (Nat.le_succ i)
      have svc (s : I) (hs : s ∈ Icc (t i) (t (i+1))) :
          p s ∈ ball (p u) (r u) ∧ ∀ x, G s x =ᶠ[𝓝 (p s)] G u x := interior_subset (hu hs)
      obtain ⟨lo, elo⟩ := svc _ (left_mem_Icc.mpr le)
      obtain ⟨hi, ehi⟩ := svc _ (right_mem_Icc.mpr le)
      have chooseZ : ∀ᶠ z in 𝓝 (p (t i)), z ∈ ball (p u) (r u) ∧
          (z ∉ A → Reach P A a z v (G (t i))) ∧ ∀ x, G (t i) x =ᶠ[𝓝 z] G u x :=
        (eventually_mem_set.mpr (isOpen_ball.mem_nhds lo)).and
          (ih.and (eventually_all.mpr fun x => (elo x).eventuallyEq_nhds))
      obtain ⟨z, ⟨hz, move, eq⟩, oz⟩ :=
        mem_closure_iff_nhds.mp (ct.dense_compl ℝ (p (t i))) _ chooseZ
      have cross := spread ct (hr u) (reg u) hz oz ((move oz).change eq)
      have eq' : ∀ᶠ b in 𝓝 (p (t (i+1))), ∀ x, G u x =ᶠ[𝓝 b] G (t (i+1)) x :=
        eventually_all.mpr fun x => (ehi x).symm.eventuallyEq_nhds
      filter_upwards [isOpen_ball.mem_nhds hi, eq'] with b hb e out
      exact (cross b hb out).change e
  have end' := reach n
  rw [hn n le_rfl, p.target] at end'
  exact (end'.self_of_nhds ob).change finish

lemma avoid (hd : P.natDegree ≠ 0) (fin : {t | ¬ Regular P t}.Finite) (ct : A.Countable)
    (oa : a ∉ A) (e : monodromy ha) :
    ∃ p : Path a a, Inside P p ∧ (∀ t, p t ∉ A) ∧ Realizes p e.val := by
  have : Finite (Fiber P a) := Nat.finite_of_card_ne_zero (by rw [card ha]; exact hd)
  obtain ⟨p, hp, m⟩ := e.property
  obtain ⟨q, hq, out, tr⟩ := reroute fin ct oa oa hp
    (v := branch ha) (f := fun x => branch ha (e.val x))
    (fun x => along_of_tracks hp (m x) (branch_sheet ha x) (branch_sheet ha _))
  refine ⟨q, hq, out, fun x => ?_⟩
  obtain ⟨y, hy⟩ := lift hd fin hq x
  have eq := root_injective ha ((carry_root ha ha hq hy).unique
    (carried_iff.mpr (tr x) : Carried q (root ha x) (root ha (e.val x))))
  rwa [← eq]

lemma reverse {p : Path a a} {e : Equiv.Perm (Fiber P a)} (he : Realizes p e) :
    Realizes p.symm e⁻¹ := by
  intro x
  have h := he (e.symm x)
  rw [e.apply_symm_apply] at h
  exact h.symm

lemma product {p q : Path a a} {e d : Equiv.Perm (Fiber P a)}
    (he : Realizes p e) (hd : Realizes q d) : Realizes (p.trans q) (d*e) :=
  fun x => (he x).trans (hd _)

lemma avoids_back (out : ∀ t, p t ∉ A) : ∀ t, p.symm t ∉ A :=
  fun t => out (unitInterval.symm t)

lemma avoids_both {q : Path b c} (out : ∀ t, p t ∉ A) (out' : ∀ t, q t ∉ A) :
    ∀ t, p.trans q t ∉ A := paths (R := fun z => z ∉ A) out out'

/-- The subgroups of permutations realized by loops returning longer and longer
prefixes of the formula. -/
def level (ha : Regular P a) (hu : Formula N (ball c r) s u) (ac : a ∈ ball c r)
    (oa : a ∉ A) (i : ℕ) (hi : i ≤ N) : Subgroup (monodromy ha) where
  carrier := {e | ∃ p : Path a a, Inside P p ∧ (∀ t, p t ∉ A) ∧ Home i p u ∧ Realizes p e.val}
  one_mem' := by
    refine ⟨Path.refl a, fun _ => ha, fun _ => oa, ?_, Tracks.refl⟩
    intro j hj
    exact ⟨fun _ => u j, ⟨fun _ => (hu j (hj.trans_le hi)).1.analyticOnNhd isOpen_ball _ ac,
      fun _ => .of_forall fun _ => .refl _ _⟩, .refl _ _, .refl _ _⟩
  mul_mem' := by
    rintro e d ⟨p, hp, op, fp, ep⟩ ⟨q, hq, oq, fq, eq⟩
    exact ⟨q.trans p, hq.trans hp, avoids_both oq op, (Commutator.compose fq fp).1, product eq ep⟩
  inv_mem' := by
    rintro e ⟨p, hp, op, fp, ep⟩
    exact ⟨p.symm, hp.symm, avoids_back op, (Commutator.compose fp fp).2, reverse ep⟩

variable (ha : Regular P a) (hu : Formula N (ball c r) s u) (ac : a ∈ ball c r)
    (oa : a ∉ A) (hA : Avoids N (ball c r) s u A)
    (hd : P.natDegree ≠ 0) (fin : {t | ¬ Regular P t}.Finite)

include hA in
lemma next_level (hi : i < N) : ⁅level ha hu ac oa i hi.le, level ha hu ac oa i hi.le⁆ ≤
    level ha hu ac oa (i+1) hi := by
  apply Subgroup.commutator_le.mpr
  rintro e ⟨p, hp, op, fp, ep⟩ d ⟨q, hq, oq, fq, eq⟩
  have f := (Commutator.certificate hu hA ac oa).2.2 i hi q.symm p.symm
    (avoids_back oq) (avoids_back op) (Commutator.compose fq fq).2 (Commutator.compose fp fp).2
  refine ⟨comm q.symm p.symm,
    (hq.symm.trans hp.symm).trans (hq.symm.symm.trans hp.symm.symm),
    avoids_both (avoids_both (avoids_back oq) (avoids_back op))
      (avoids_both (avoids_back (avoids_back oq)) (avoids_back (avoids_back op))), f, ?_⟩
  have m := product (product (reverse eq) (reverse ep))
    (product (reverse (reverse eq)) (reverse (reverse ep)))
  rw [commutatorElement_def]
  simpa only [Shared.comm, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, mul_assoc] using m

def cost (s : Steps) : ℕ → ℕ
  | 0 => 0
  | i+1 => match s i with
    | .direct _ => cost s i
    | .pick _ _ => cost s i + 1

include hA hd fin in
lemma reaches (i : ℕ) (hi : i ≤ N) :
    Subgroup.derivedSeries (monodromy ha) (cost s i) ≤ level ha hu ac oa i hi := by
  induction i with
  | zero =>
    intro e _
    obtain ⟨p, hp, op, m⟩ := avoid hd fin hA.1 oa e
    exact ⟨p, hp, op, fun j hj => (Nat.not_lt_zero j hj).elim, m⟩
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hi)
    change Subgroup.derivedSeries (monodromy ha)
      (match s i with | .direct _ => cost s i | .pick _ _ => cost s i + 1) ≤ _
    cases h : s i with
    | direct d =>
      intro e he
      obtain ⟨p, hp, op, fp, ep⟩ := prev he
      refine ⟨p, hp, op, ?_, ep⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
      · exact fp j lt
      · exact (Commutator.certificate hu hA ac oa).2.1 _ hi p op fp ⟨d, h⟩
    | pick k j =>
      exact (Subgroup.commutator_mono prev prev).trans (next_level ha hu ac oa hA hi)

include hu ac oa hA hd fin in
lemma derived_trivial (endIndex : N = i+1)
    (eq : ∀ t ∈ ball c r, P.evalEval t (u i t) = 0)
    (tr : Transitive ha) :
    Subgroup.derivedSeries (monodromy ha) (cost s N) = ⊥ := by
  let x : Fiber P a := ⟨u i a, eq _ ac⟩
  have sheet : Sheet P a x.val (u i) :=
    ⟨(hu _ (show i < N by omega)).1.analyticOnNhd isOpen_ball _ ac, rfl,
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds ac)).mono eq⟩
  have fixed (e : monodromy ha)
      (he : e ∈ Subgroup.derivedSeries (monodromy ha) (cost s N)) : e.val x = x := by
    obtain ⟨p, hp, _, ret, tracks⟩ := reaches ha hu ac oa hA hd fin N le_rfl he
    have m := along_of_tracks hp (tracks x) sheet (branch_sheet ha _)
    have g := m.unique (ret i (by omega))
    exact Subtype.ext ((branch_sheet ha _).val.symm.trans g.eq_of_nhds)
  apply eq_bot_iff.mpr
  intro e he
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨v, hv, rfl⟩ := tr x y
  let μ : monodromy ha := ⟨v, hv⟩
  have normal := Subgroup.derivedSeries_normal (monodromy ha) (cost s N)
  have f := fixed _ (normal.conj_mem _ he μ⁻¹)
  change v.symm (e.val (((μ⁻¹)⁻¹).val x)) = x at f
  rw [inv_inv] at f
  exact (v.apply_symm_apply _).symm.trans (congrArg v f)

/-- A formula for one root forces solvability at a regular point of its disc.
The exponent counts only root, logarithm and integral steps. -/
theorem obstruction (hr : 0 < r) (hu : Formula (i+1) (ball c r) s u)
    (eq : ∀ t ∈ ball c r, P.evalEval t (u i t) = 0)
    (hd : P.natDegree ≠ 0) (fin : {t | ¬ Regular P t}.Finite)
    (tr : ∀ a (ha : Regular P a), Transitive ha) :
    ∃ a ∈ ball c r, ∃ ha : Regular P a,
      Subgroup.derivedSeries (monodromy ha) (cost s (i+1)) = ⊥ ∧ Group.IsSolvable (monodromy ha) := by
  obtain ⟨A, hA⟩ := Continue.certificate hr hu
  obtain ⟨a, ac, out⟩ := mem_closure_iff_nhds.mp
    ((hA.1.union fin.countable).dense_compl ℝ c) _ (ball_mem_nhds c hr)
  have ha : Regular P a := not_not.mp fun h => out (.inr h)
  have oa : a ∉ A := fun h => out (.inl h)
  have trivial := derived_trivial ha hu ac oa hA hd fin rfl eq (tr a ha)
  exact ⟨a, ac, ha, trivial, ⟨_, trivial⟩⟩

end Arche.Lessons.Astra.FldFormulas1.Solvable
