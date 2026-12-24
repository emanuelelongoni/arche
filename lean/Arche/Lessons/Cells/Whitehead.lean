import Arche.Lessons.Cells.OneBall
import Arche.Lessons.Cells.Cylinder

/-! `top.cells.whitehead.proof`, steps 3 to 5. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Whitehead
open Set Metric Topology ContinuousMap CubeSphere Skeleton OneBall
open Arche.Lessons.Cells.Complex
open scoped unitInterval
universe u v
variable {P X Y : Type u} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- What is constructed on `P_n = Q ∪ P^(n-1)`: the lift `w` and the end `v` of the homotopy so far. -/
structure Inv (B : CW.{u, v} P) (Q : B.Sub) (f : C(X, Y)) (u : C(Q.carrier, X)) (n : ℕ)
    (w : P → X) (v : C(P, Y)) : Prop where
  onQ : ∀ q : Q.carrier, w q.1 = u q
  cont : ∀ c : (Σ n, B.Cell n), c.1 < n → Continuous (w ∘ B.Φ c.2)
  lifts : ∀ p ∈ (Q.join n).carrier, v p = f (w p)

/-- Step 3, the passage from `P_n` to `P_(n+1)`. -/
theorem next {B : CW.{u, v} P} {Q : B.Sub} {f : C(X, Y)} (hf : WeakEquiv f) {u : C(Q.carrier, X)}
    {n : ℕ} {w : P → X} {v : C(P, Y)} (h : Inv B Q f u n w v) :
    ∃ (w' : P → X) (v' : C(P, Y)) (G : C(P, C(I, Y))), Inv B Q f u (n + 1) w' v' ∧
      (∀ p ∈ (Q.join n).carrier, w' p = w p ∧ ∀ t, G p t = v p) ∧
      (∀ p, G p 0 = v p) ∧ ∀ p, G p 1 = v' p := by
  classical
  have cw : ContinuousOn w (B.sk n) := by
    rw [continuousOn_iff_isClosed]
    intro V hV
    refine ⟨w ⁻¹' V ∩ B.sk n, B.closed_attach n _ (fun x hx => hx.2) fun m hm e => ?_, ?_⟩
    · convert hV.preimage (h.cont ⟨m, e⟩ hm) using 1
      ext z
      exact and_iff_left (B.sk_mono hm (B.Φ_sk e z))
    · rw [inter_assoc, inter_self]
  -- the second step on each cell of dimension `n` outside `Q`
  have cells : ∀ c : (Σ n, B.Cell n), ∃ (W : C(D c.1, X)) (G : C(D c.1, C(I, Y))), c.1 = n →
      c ∉ Q.cells → (∀ z, ‖z.1‖ = 1 → W z = w (B.Φ c.2 z)) ∧ (∀ z, G z 0 = v (B.Φ c.2 z)) ∧
        (∀ z, G z 1 = f (W z)) ∧ ∀ z, ‖z.1‖ = 1 → ∀ t, G z t = v (B.Φ c.2 z) := by
    rintro ⟨m, e⟩
    by_cases hc : m = n ∧ (⟨m, e⟩ : Σ n, B.Cell n) ∉ Q.cells
    · obtain ⟨rfl, hc⟩ := hc
      obtain ⟨W, W1, G, G1, G2, G3⟩ := ball_case hf (v.comp (B.Φ e))
        ⟨fun z : S m => w (B.Φ e z.1), cw.comp_continuous (by fun_prop) fun z => B.border_sk e _ z.2⟩
        fun z => h.lifts _ (.inr (B.mem_sk.mp (B.border_sk e _ z.2)))
      exact ⟨W, G, fun _ _ => ⟨fun z hz => W1 ⟨z, hz⟩, G1, G2, G3⟩⟩
    · let o : D m := ⟨0, by simp⟩
      exact ⟨.const _ (w (B.Φ e o)), .const _ (.const _ (v (B.Φ e o))),
        fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose W G hWG using cells
  let w' : P → X := fun p => if p ∈ (Q.join n).carrier then w p else W (B.cell p) (B.coord p)
  have old : ∀ p ∈ (Q.join n).carrier, w' p = w p := fun p hp => ite_eq_left hp
  have new : ∀ e : B.Cell n, (⟨n, e⟩ : Σ n, B.Cell n) ∉ Q.cells → ∀ z, w' (B.Φ e z) = W ⟨n, e⟩ z := by
    intro e he z
    rcases (D_le z).lt_or_eq with hz | hz
    · have n1 : B.Φ e z ∉ (Q.join n).carrier := by
        change ¬ (B.cell (B.Φ e z) ∈ Q.cells ∨ (B.cell (B.Φ e z)).1 < n)
        rw [B.cell_eq e z hz]
        exact not_or.mpr ⟨he, lt_irrefl n⟩
      exact (ite_eq_right n1).trans
        (congrArg (fun p : (Σ c : (Σ n, B.Cell n), D c.1) => W p.1 p.2) (B.pos_eq e z hz))
    · rw [old _ (.inr (B.mem_sk.mp (B.border_sk e z hz)))]
      exact ((hWG ⟨n, e⟩ rfl he).1 z hz).symm
  -- the homotopy on `P_(n+1)`, extended to `P`
  obtain ⟨F, F1, F2⟩ := CW.cellwise (A := Q.join n) (u := fun p => ContinuousMap.const I (v p))
    (K := fun p => {γ : C(I, Y) | γ 0 = v p ∧ (p ∈ (Q.join n).carrier → ∀ t, γ t = v p) ∧
      (p ∈ (Q.join (n + 1)).carrier → γ 1 = f (w' p))})
    (ContinuousMap.continuous_const'.comp v.continuous).continuousOn
    (fun p hp => ⟨rfl, fun _ _ => rfl, fun _ => by rw [old p hp]; exact h.lifts p hp⟩)
    (fun m e he b hb => by
      have hnm : n ≤ m := by
        by_contra h
        exact he (.inr (not_le.mp h))
      rcases hnm.eq_or_lt with rfl | hnm
      · have he' : (⟨n, e⟩ : Σ n, B.Cell n) ∉ Q.cells := fun h => he (.inl h)
        obtain ⟨_, g1, g2, g3⟩ := hWG ⟨n, e⟩ rfl he'
        have onS : ∀ z : D n, ‖z.1‖ = 1 → B.Φ e z ∈ (Q.join n).carrier := fun z hz =>
          .inr (B.mem_sk.mp (B.border_sk e z hz))
        refine ⟨G ⟨n, e⟩, fun z => ContinuousMap.ext fun t => ?_, fun z => ⟨g1 z, fun hz t => ?_, fun _ => ?_⟩⟩
        · exact (g3 z.1 z.2 t).trans ((hb z).2.1 (onS _ z.2) t).symm
        · rcases (D_le z).lt_or_eq with h | h
          · exact absurd (B.cell_eq e z h ▸ hz) he
          · exact g3 z h t
        · rw [new e he']; exact g2 z
      · obtain ⟨G, G1, G2⟩ := fill_ball (v.comp (B.Φ e)) b fun z => (hb z).1
        refine ⟨G, G1, fun z => ⟨G2 z, fun hz => ?_, fun hz => ?_⟩⟩
        · rcases (D_le z).lt_or_eq with h | h
          · exact absurd (B.cell_eq e z h ▸ hz) he
          · rw [G1 ⟨z, h⟩]; exact (hb ⟨z, h⟩).2.1 hz
        · rcases (D_le z).lt_or_eq with h | h
          · exfalso
            have hz : B.cell (B.Φ e z) ∈ (Q.join (n + 1)).cells := hz
            rw [B.cell_eq e z h] at hz
            rcases hz with hz | hz
            · exact he (.inl hz)
            · exact absurd hz (by change ¬ m < n + 1; omega)
          · rw [G1 ⟨z, h⟩]; exact (hb ⟨z, h⟩).2.2 hz)
  refine ⟨w', ⟨fun p => F p 1, by fun_prop⟩, F, ⟨fun q => ?_, ?_, fun p hp => (F2 p).2.2 hp⟩,
    fun p hp => ⟨old p hp, (F2 p).2.1 hp⟩, fun p => (F2 p).1, fun p => rfl⟩
  · exact (old q.1 (.inl q.2)).trans (h.onQ q)
  · rintro ⟨m, e⟩ hm
    by_cases he : (⟨m, e⟩ : Σ n, B.Cell n) ∈ Q.cells
    · have : Continuous fun z => u ⟨B.Φ e z, Q.closure _ he z⟩ := by fun_prop
      exact this.congr fun z => ((old _ (.inl (Q.closure _ he z))).trans
        (h.onQ ⟨B.Φ e z, Q.closure _ he z⟩)).symm
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
      · exact (h.cont ⟨m, e⟩ hm).congr fun z =>
          (old _ (.inr (B.mem_sk.mp (B.sk_mono hm (B.Φ_sk e z))))).symm
      · obtain rfl : m = n := hm
        exact (W ⟨m, e⟩).continuous.congr fun z => (new e he z).symm

/-- The time `1 - 2^(-n)`. -/
noncomputable def tm (n : ℕ) : ℝ := 1 - (1 / 2) ^ n
lemma tm_lt (n : ℕ) : tm n < tm (n + 1) := by
  unfold tm; rw [pow_succ]; have : (0:ℝ) < (1 / 2) ^ n := by positivity
  linarith
lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  unfold tm; have : (0:ℝ) < (1 / 2) ^ n := by positivity
  linarith
lemma tm_nonneg (n : ℕ) : 0 ≤ tm n := by
  unfold tm; have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

open Classical in
/-- Carry out `G n` in the time from `1 - 2^(-n)` to `1 - 2^(-n-1)`. -/
noncomputable def run (v : ℕ → C(P, Y)) (G : ℕ → C(P, C(I, Y))) : ℕ → P × I → Y
  | 0 => fun q => v 0 q.1
  | n + 1 => fun q => if q.2.1 ≤ tm n then run v G n q else G n q.1 (cl (2 ^ (n + 1) * (q.2.1 - tm n)))

theorem run_spec (v : ℕ → C(P, Y)) (G : ℕ → C(P, C(I, Y))) (g0 : ∀ n p, G n p 0 = v n p)
    (g1 : ∀ n p, G n p 1 = v (n + 1) p) (n : ℕ) : Continuous (run v G n) ∧
      (∀ p (t : I), tm n ≤ t.1 → run v G n (p, t) = v n p) ∧ ∀ p, run v G n (p, 0) = v 0 p := by
  induction n with
  | zero => exact ⟨(v 0).continuous.comp continuous_fst, fun _ _ _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have c2 : Continuous fun q : P × I => G n q.1 (cl (2 ^ (n + 1) * (q.2.1 - tm n))) := by
      have hG : Continuous fun q : P × I => G n q.1 q.2 := continuous_uncurry_of_continuous (G n)
      exact hG.comp (continuous_fst.prodMk (cl.continuous.comp (by fun_prop)))
    refine ⟨?_, fun p t ht => ?_, fun p => (ite_eq_left (tm_nonneg n)).trans (h3 p)⟩
    · refine continuous_if_le (by fun_prop) continuous_const h1.continuousOn c2.continuousOn ?_
      rintro ⟨p, t⟩ ht
      have ht : t.1 = tm n := ht
      rw [h2 p t ht.ge]
      change _ = G n p (cl (2 ^ (n + 1) * (t.1 - tm n)))
      rw [ht, sub_self, mul_zero, cl_zero le_rfl, g0]
    · refine (ite_eq_right (not_le.mpr ((tm_lt n).trans_le ht))).trans ?_
      rw [cl_one, g1]
      have e : (2:ℝ) ^ (n + 1) * (tm (n + 1) - tm n) = 1 := by
        unfold tm
        rw [show (1 - (1 / 2 : ℝ) ^ (n + 1)) - (1 - (1 / 2) ^ n) = (1 / 2) ^ (n + 1) by
          rw [pow_succ]; ring, ← mul_pow]
        norm_num
      rw [← e]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (by positivity)

/-- If `G n` is constant at `p`, nothing changes there. -/
lemma run_const {v : ℕ → C(P, Y)} {G : ℕ → C(P, C(I, Y))} (g0 : ∀ n p, G n p 0 = v n p)
    (g1 : ∀ n p, G n p 1 = v (n + 1) p) {n : ℕ} {p : P} (h : ∀ t, G n p t = v n p) (t : I) :
    run v G (n + 1) (p, t) = run v G n (p, t) := by
  by_cases ht : t.1 ≤ tm n
  · exact ite_eq_left ht
  · exact (ite_eq_right ht).trans ((h _).trans ((run_spec v G g0 g1 n).2.1 p t (not_le.mp ht).le).symm)

/-- Step 3: the sequence of the stages. -/
theorem stages {f : C(X, Y)} (hf : WeakEquiv f) (B : CW.{u, v} P) (Q : B.Sub) (v : C(P, Y))
    (u : C(Q.carrier, X)) (h : ∀ q, v q.1 = f (u q)) :
    ∃ (W : ℕ → P → X) (V : ℕ → C(P, Y)) (G : ℕ → C(P, C(I, Y))), V 0 = v ∧
      (∀ n, Inv B Q f u n (W n) (V n)) ∧
      (∀ n, ∀ p ∈ (Q.join n).carrier, W (n + 1) p = W n p ∧ ∀ t, G n p t = V n p) ∧
      (∀ n p, G n p 0 = V n p) ∧ ∀ n p, G n p 1 = V (n + 1) p := by
  classical
  let w₀ : P → X := fun p => if hp : p ∈ Q.carrier then u ⟨p, hp⟩ else (hf.near (v p)).choose
  have hw₀ : ∀ q : Q.carrier, w₀ q.1 = u q := fun q => dite_eq_left q.2
  have start : Inv B Q f u 0 w₀ v := ⟨hw₀, fun c hc => absurd hc c.1.not_lt_zero, fun p hp => by
    have hq : p ∈ Q.carrier := (CW.Sub.mem_join.mp hp).resolve_right fun h =>
      absurd (B.mem_sk.mp h) (Nat.not_lt_zero _)
    exact (h ⟨p, hq⟩).trans (congrArg f (hw₀ ⟨p, hq⟩).symm)⟩
  let St : ℕ → Type u := fun n => {s : (P → X) × C(P, Y) // Inv B Q f u n s.1 s.2}
  have step : ∀ n (s : St n), ∃ (s' : St (n + 1)) (G : C(P, C(I, Y))),
      (∀ p ∈ (Q.join n).carrier, s'.1.1 p = s.1.1 p ∧ ∀ t, G p t = s.1.2 p) ∧
      (∀ p, G p 0 = s.1.2 p) ∧ ∀ p, G p 1 = s'.1.2 p := fun n s => by
    obtain ⟨w', v', G, h1, h2⟩ := next hf s.2
    exact ⟨⟨(w', v'), h1⟩, G, h2⟩
  choose nx Gx hG using step
  let sq : ∀ n, St n := fun n => Nat.rec ⟨(w₀, v), start⟩ (fun n s => nx n s) n
  exact ⟨fun n => (sq n).1.1, fun n => (sq n).1.2, fun n => Gx n (sq n), rfl, fun n => (sq n).2,
    fun n => (hG n (sq n)).1, fun n => (hG n (sq n)).2.1, fun n => (hG n (sq n)).2.2⟩

/-- Part (a), step 3. -/
theorem lift_pair {f : C(X, Y)} (hf : WeakEquiv f) (B : CW.{u, v} P) (Q : B.Sub) (v : C(P, Y))
    (u : C(Q.carrier, X)) (h : ∀ q, v q.1 = f (u q)) :
    ∃ w : C(P, X), (∀ q : Q.carrier, w q.1 = u q) ∧ (f.comp w).HomotopicRel v Q.carrier := by
  obtain ⟨W, V, G, rfl, inv, fixed, g0, g1⟩ := stages hf B Q v u h
  have mono : ∀ {N M : ℕ}, N ≤ M → ∀ p ∈ (Q.join N).carrier, p ∈ (Q.join M).carrier :=
    fun h p hp => hp.imp_right fun h' => lt_of_lt_of_le h' h
  have stable : ∀ N M p, p ∈ (Q.join N).carrier → N ≤ M → W M p = W N p ∧
      ∀ t, run V G M (p, t) = run V G N (p, t) := by
    intro N M p hp hNM
    induction M, hNM using Nat.le_induction with
    | base => exact ⟨rfl, fun _ => rfl⟩
    | succ M hNM ih =>
      have := fixed M p (mono hNM p hp)
      exact ⟨this.1.trans ih.1, fun t => (run_const g0 g1 this.2 t).trans (ih.2 t)⟩
  let d : P → ℕ := fun p => (B.cell p).1 + 1
  have hd : ∀ p, p ∈ (Q.join (d p)).carrier := fun p => .inr (Nat.lt_succ_self _)
  have limit : ∀ N p, p ∈ (Q.join N).carrier → W (d p) p = W N p ∧
      ∀ t, run V G (d p) (p, t) = run V G N (p, t) := fun N p hp => by
    rcases le_total N (d p) with h | h
    · exact stable N _ p hp h
    · have := stable _ N p (hd p) h
      exact ⟨this.1.symm, fun t => (this.2 t).symm⟩
  have inSk : ∀ n (e : B.Cell n) z, B.Φ e z ∈ (Q.join (n + 1)).carrier := fun n e z =>
    .inr (B.mem_sk.mp (B.Φ_sk e z))
  let w : C(P, X) := ⟨fun p => W (d p) p, (B.continuous_iff _).mpr fun n e =>
    ((inv (n + 1)).cont ⟨n, e⟩ n.lt_succ_self).congr fun z => (limit _ _ (inSk n e z)).1.symm⟩
  -- the limit of the homotopies, continuous on each `P_n × [0,1]`
  let R : ∀ n, C(P, C(I, Y)) := fun n => (⟨run V G n, (run_spec V G g0 g1 n).1⟩ : C(P × I, Y)).curry
  let H : C(P, C(I, Y)) := ⟨fun p => R (d p) p, (B.continuous_iff _).mpr fun n e =>
    ((R (n + 1)).continuous.comp (B.Φ e).continuous).congr fun z =>
      ContinuousMap.ext fun t => ((limit _ _ (inSk n e z)).2 t).symm⟩
  have hH : Continuous fun q : P × I => H q.1 q.2 := continuous_uncurry_of_continuous H
  have onQ : ∀ p ∈ Q.carrier, ∀ t, H p t = V 0 p := fun p hp t =>
    (limit 0 p (.inl hp)).2 t
  have H0 : ∀ p, H p 0 = V 0 p := fun p => (run_spec V G g0 g1 (d p)).2.2 p
  have H1 : ∀ p, H p 1 = f (w p) := fun p =>
    ((run_spec V G g0 g1 (d p)).2.1 p 1 (tm_le _)).trans ((inv (d p)).lifts p (hd p))
  have wq : ∀ q : Q.carrier, w q.1 = u q := fun q => (limit 0 q.1 (.inl q.2)).1.trans ((inv 0).onQ q)
  clear_value w H
  let K : (V 0).Homotopy (f.comp w) := ⟨⟨fun q => H q.2 q.1, hH.comp continuous_swap⟩, H0, H1⟩
  have hK : (V 0).HomotopicRel (f.comp w) Q.carrier := ⟨⟨K, fun t p hp => onQ p hp t⟩⟩
  exact ⟨w, wq, hK.symm⟩

/-- Part (b), step 4: surjectivity on homotopy classes. -/
theorem classes_surj {f : C(X, Y)} (hf : WeakEquiv f) (B : CW.{u, v} P) (v : C(P, Y)) :
    ∃ w : C(P, X), (f.comp w).Homotopic v := by
  obtain ⟨w, _, h⟩ := lift_pair hf B (.empty B) v ⟨fun q => q.2.elim, by
    have : IsEmpty (CW.Sub.empty B).carrier := ⟨fun q => q.2⟩
    exact continuous_of_const fun q => q.2.elim⟩ fun q => q.2.elim
  exact ⟨w, h.homotopic⟩

/-- Part (b), step 4: injectivity, with the pair `(P×[0,1], P×{0,1})`. -/
theorem classes_inj {f : C(X, Y)} (hf : WeakEquiv f) (B : CW.{u, v} P) (w₀ w₁ : C(P, X))
    (h : (f.comp w₀).Homotopic (f.comp w₁)) : w₀.Homotopic w₁ := by
  classical
  obtain ⟨H⟩ := h
  let g : (Cylinder.ends B).carrier → X := fun q => if q.1.2 = 0 then w₀ q.1.1 else w₁ q.1.1
  have cg : Continuous g := by
    have c0 : IsClosed {q : (Cylinder.ends B).carrier | q.1.2 = 0} := isClosed_eq (by fun_prop) continuous_const
    have c1 : IsClosed {q : (Cylinder.ends B).carrier | q.1.2 = 1} := isClosed_eq (by fun_prop) continuous_const
    have k0 : ContinuousOn g {q | q.1.2 = 0} := 
      (w₀.continuous.comp (continuous_fst.comp continuous_subtypeVal)).continuousOn.congr fun q hq => ite_eq_left hq
    have k1 : ContinuousOn g {q | q.1.2 = 1} := 
      (w₁.continuous.comp (continuous_fst.comp continuous_subtypeVal)).continuousOn.congr fun q hq => ite_eq_right (by
        have hq : q.1.2 = 1 := hq
        rw [hq]; exact one_ne_zero)
    rw [← continuousOn_univ]
    convert k0.union_of_isClosed k1 c0 c1
    exact (eq_univ_of_forall fun q => Cylinder.mem_ends.mp q.2).symm
  obtain ⟨w, hw, _⟩ := lift_pair hf (Cylinder.prod B) (Cylinder.ends B)
    ⟨fun q => H (q.2, q.1), by fun_prop⟩ ⟨g, cg⟩ (by
      rintro ⟨⟨p, t⟩, hp⟩
      change H (t, p) = f (if t = 0 then w₀ p else w₁ p)
      rcases Cylinder.mem_ends.mp hp with rfl | rfl
      · rw [ite_eq_left rfl]; exact H.map_zero_left p
      · rw [ite_eq_right one_ne_zero]; exact H.map_one_left p)
  refine ⟨⟨⟨fun q => w (q.2, q.1), by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
  · exact (hw ⟨(p, 0), Cylinder.mem_ends.mpr (.inl rfl)⟩).trans (ite_eq_left rfl)
  · exact (hw ⟨(p, 1), Cylinder.mem_ends.mpr (.inr rfl)⟩).trans (ite_eq_right one_ne_zero)

/-- Homotopy classes of maps. -/
def Classes (P X : Type u) [TopologicalSpace P] [TopologicalSpace X] : Type u :=
  Quotient (⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩ : Setoid C(P, X))

/-- The map `[w] ↦ [f ∘ w]` of part (b). -/
def compose (f : C(X, Y)) (P : Type u) [TopologicalSpace P] : Classes P X → Classes P Y :=
  Quotient.map f.comp fun _ _ h => (ContinuousMap.Homotopic.refl f).comp h

/-- Part (b), step 4. -/
theorem compose_bijective {f : C(X, Y)} (hf : WeakEquiv f) (B : CW.{u, v} P) :
    Function.Bijective (compose f P) := by
  constructor
  · intro a b h
    induction a using Quotient.ind with | _ w₀ => ?_
    induction b using Quotient.ind with | _ w₁ => ?_
    exact Quotient.sound (classes_inj hf B w₀ w₁ (Quotient.exact h))
  · intro a
    induction a using Quotient.ind with | _ v => ?_
    obtain ⟨w, hw⟩ := classes_surj hf B v
    exact ⟨Quotient.mk _ w, Quotient.sound hw⟩

/-- Part (c), step 5. -/
theorem whitehead {f : C(X, Y)} (hf : WeakEquiv f) (A : CW.{u, v} X) (B : CW.{u, v} Y) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨a, ha⟩ := (compose_bijective hf B).2 (Quotient.mk _ (.id Y))
  induction a using Quotient.ind with | _ g => ?_
  have fg : (f.comp g).Homotopic (.id Y) := Quotient.exact ha
  have gf : (g.comp f).Homotopic (.id X) := by
    have : (f.comp (g.comp f)).Homotopic (f.comp (.id X)) := by
      have h : ((f.comp g).comp f).Homotopic ((ContinuousMap.id Y).comp f) := fg.comp (.refl f)
      exact h
    exact Quotient.exact ((compose_bijective hf A).1 (a₁ := Quotient.mk _ (g.comp f))
      (a₂ := Quotient.mk _ (.id X)) (Quotient.sound this))
  exact ⟨⟨f, g, gf, fg⟩, rfl⟩

/-- top.cells.whitehead.proof. Parts (a), (b) and (c). -/
theorem certificate {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : WeakEquiv f) :
    (∀ (P : Type u) [TopologicalSpace P] (B : CW.{u, v} P) (Q : B.Sub) (v : C(P, Y))
      (u : C(Q.carrier, X)), (∀ q, v q.1 = f (u q)) →
      ∃ w : C(P, X), (∀ q : Q.carrier, w q.1 = u q) ∧ (f.comp w).HomotopicRel v Q.carrier) ∧
    (∀ (P : Type u) [TopologicalSpace P], CW.{u, v} P → Function.Bijective (compose f P)) ∧
    (CW.{u, v} X → CW.{u, v} Y → ∃ e : X ≃ₕ Y, e.toFun = f) :=
  ⟨fun _ _ B Q v u h => lift_pair hf B Q v u h, fun _ _ B => compose_bijective hf B, whitehead hf⟩

end Arche.Lessons.Cells.Whitehead
