import Arche.Lessons.PermutationAlgorithms.SchreierSims

/-! What the algorithm of Schreier and Sims has found when it stops
(`grp.permutation-groups.schreier-sims`, steps 5 and 6 and the whole statement). -/

namespace Arche.Lessons.PermutationAlgorithms.SchreierSims

open Equiv MulAction
open scoped Classical Pointwise

variable {X : Type*} {G : Subgroup (Perm X)} {p : State X}

/-- By step 4 all groups are stabilisers when the algorithm has stopped. -/
lemma Inv.chain (I : Inv G p) (h0 : p.pos = 0) {i : ℕ} (hi : i < p.base.length) :
    Hg p.S (i + 1) = Hg p.S i ⊓ stabilizer (Perm X) p.base[i] :=
  I.stab (List.getElem?_eq_getElem hi) (I.complete i (by omega) hi)

lemma Inv.end_bot (I : Inv G p) : Hg p.S p.base.length = ⊥ := by
  rw [Hg, I.last _ le_rfl]; simp

/-- `u_{i,δ}⁻¹ g` with `δ = g b_i` is in `H_{i+1}`, if `g ∈ H_i`. -/
lemma Inv.strip (I : Inv G p) (h0 : p.pos = 0) {i : ℕ} (hi : i < p.base.length) {g : Perm X}
    (hg : g ∈ Hg p.S i) : g p.base[i] ∈ Δ p.S i p.base[i] ∧
      (p.u i (g p.base[i]))⁻¹ * g ∈ Hg p.S (i + 1) := by
  have hd : g p.base[i] ∈ Δ p.S i p.base[i] := ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨hu, hub⟩ := (I.reps i _ (List.getElem?_eq_getElem hi)).1 _ hd
  refine ⟨hd, ?_⟩
  rw [I.chain h0 hi]
  refine Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem hu) hg, ?_⟩
  change ((p.u i (g p.base[i]))⁻¹ * g) p.base[i] = p.base[i]
  rw [Perm.mul_apply, Perm.inv_eq_iff_eq]; exact hub.symm

/-- Repeating `g = u_{i,δ} g'` from level `i` on gives the normal form and its uniqueness. -/
lemma Inv.normalForm (I : Inv G p) (h0 : p.pos = 0) : ∀ (n i : ℕ) (hn : i + n = p.base.length),
    ∀ g ∈ Hg p.S i, ∃! d : Fin n → X,
      (∀ a : Fin n, d a ∈ Δ p.S (i + a) (p.base[i + a]'(by omega))) ∧
      g = (List.ofFn fun a : Fin n => p.u (i + a) (d a)).prod
  | 0, i, hn, g, hg => by
    obtain rfl : i = p.base.length := by omega
    rw [I.end_bot, Subgroup.mem_bot] at hg
    exact ⟨Fin.elim0, ⟨fun a => a.elim0, by simp [hg]⟩, fun d _ => funext fun a => a.elim0⟩
  | n + 1, i, hn, g, hg => by
    have hi : i < p.base.length := by omega
    obtain ⟨hd, hg'⟩ := I.strip h0 hi hg
    obtain ⟨d, ⟨hd1, hd2⟩, huniq⟩ := I.normalForm h0 n (i + 1) (by omega) _ hg'
    have shift : ∀ a : Fin n, i + (a.succ : Fin (n + 1)).1 = i + 1 + a.1 := fun a => by
      rw [Fin.val_succ]; omega
    refine ⟨Fin.cons (g p.base[i]) d, ⟨fun a => ?_, ?_⟩, ?_⟩
    · refine Fin.cases ?_ (fun a => ?_) a
      · exact hd
      · simp only [Fin.cons_succ, shift]; exact hd1 a
    · rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_succ, shift, Fin.cons_zero, Fin.val_zero, Nat.add_zero]
      rw [← hd2, mul_inv_cancel_left]
    · rintro d' ⟨h1, h2⟩
      rw [List.ofFn_succ, List.prod_cons] at h2
      simp only [shift, Fin.val_zero, Nat.add_zero] at h2
      -- the product of the later elements fixes `b_i`, so `δ = g b_i`
      have hd0 : d' 0 ∈ Δ p.S i p.base[i] := h1 0
      have htail : (List.ofFn fun a : Fin n => p.u (i + 1 + a) (d' a.succ)).prod ∈ Hg p.S (i + 1) := by
        refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).mp hx
        have h3 := h1 a.succ
        simp only [shift] at h3
        exact Hg_le I.sub a.1 (by omega)
          ((I.reps (i + 1 + a) _ (List.getElem?_eq_getElem (by omega))).1 _ h3).1
      have hfix : (List.ofFn fun a : Fin n => p.u (i + 1 + a) (d' a.succ)).prod p.base[i]
          = p.base[i] := by
        rw [I.chain h0 hi] at htail; exact htail.2
      have e0 : d' 0 = g p.base[i] := by
        rw [h2, Perm.mul_apply, hfix]
        exact ((I.reps i _ (List.getElem?_eq_getElem hi)).1 _ hd0).2.symm
      have e1 : (fun a : Fin n => d' a.succ) = d := huniq _ ⟨fun a => by
          have h3 := h1 a.succ
          simp only [shift] at h3; exact h3, by
        rw [← e0, h2, inv_mul_cancel_left]⟩
      rw [← e0, ← e1]
      exact (Fin.cons_self_tail d').symm

/-- `|H_i| = |Δ_i| ⋯ |Δ_{m-1}|`. -/
lemma Inv.order [Finite X] (I : Inv G p) (h0 : p.pos = 0) :
    ∀ (n i : ℕ) (hn : i + n = p.base.length), Nat.card (Hg p.S i) =
      ∏ a : Fin n, Nat.card (Δ p.S (i + a) (p.base[i + a]'(by omega)))
  | 0, i, hn => by
    obtain rfl : i = p.base.length := by omega
    rw [I.end_bot]; simp
  | n + 1, i, hn => by
    have hi : i < p.base.length := by omega
    rw [Fin.prod_univ_succ]
    have shift : ∀ a : Fin n, i + (a.succ : Fin (n + 1)).1 = i + 1 + a.1 := fun a => by
      rw [Fin.val_succ]; omega
    simp only [shift]
    rw [← I.order h0 n (i + 1) (by omega)]
    -- each `g ∈ H_i` is `u_{i,δ} g'` with exactly one `δ ∈ Δ_i` and `g' ∈ H_{i+1}`
    have hr := I.reps i _ (List.getElem?_eq_getElem hi)
    have hle : Hg p.S (i + 1) ≤ Hg p.S i := Hg_le I.sub 1 hi
    have e : Δ p.S i p.base[i] × Hg p.S (i + 1) ≃ Hg p.S i := Equiv.ofBijective
      (fun q => ⟨p.u i q.1 * q.2, mul_mem (hr.1 _ q.1.2).1 (hle q.2.2)⟩) (by
        have hval : ∀ q : Δ p.S i p.base[i] × Hg p.S (i + 1),
            (p.u i q.1 * q.2.1) p.base[i] = q.1 := fun q => by
          have h3 : q.2.1 ∈ Hg p.S i ⊓ stabilizer (Perm X) p.base[i] := (I.chain h0 hi).le q.2.2
          rw [Perm.mul_apply, show q.2.1 p.base[i] = p.base[i] from h3.2]
          exact (hr.1 _ q.1.2).2
        constructor
        · intro q q' h
          have h4 : p.u i q.1 * q.2.1 = p.u i q'.1 * q'.2.1 := congrArg Subtype.val h
          have h5 : q.1 = q'.1 := Subtype.ext (by rw [← hval q, ← hval q', h4])
          rw [h5] at h4
          exact Prod.ext h5 (Subtype.ext (mul_left_cancel h4))
        · rintro ⟨g, hg⟩
          obtain ⟨h1, h2⟩ := I.strip h0 hi hg
          exact ⟨(⟨_, h1⟩, ⟨_, h2⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩)
    rw [← Nat.card_congr e, Nat.card_prod]
    rfl

/-- **Step 6.** An element of `H_i` never stops before the end, and the result there is `1`. -/
lemma Inv.sift_mem (I : Inv G p) (h0 : p.pos = 0) : ∀ (n i : ℕ), i + n = p.base.length →
    ∀ g ∈ Hg p.S i, sift p.S p.u (p.base.drop i) i g = (1, p.base.length)
  | 0, i, hn, g, hg => by
    obtain rfl : i = p.base.length := by omega
    rw [I.end_bot, Subgroup.mem_bot] at hg
    rw [List.drop_length, sift, hg]
  | n + 1, i, hn, g, hg => by
    have hi : i < p.base.length := by omega
    obtain ⟨hd, hg'⟩ := I.strip h0 hi hg
    rw [drop_cons (List.getElem?_eq_getElem hi), sift, ite_eq_left hd]
    exact I.sift_mem h0 n (i + 1) (by omega) _ hg'

/-- What the algorithm has found when it stops: parts (b) and (c). -/
structure Result (G : Subgroup (Perm X)) (p : State X) : Prop where
  /-- `H_{i+1}` is the stabiliser of `b_i` in `H_i`, `H_1 = G`, and the last group is trivial. -/
  first : Hg p.S 0 = G
  chain : ∀ (i : ℕ) (hi : i < p.base.length),
    Hg p.S (i + 1) = Hg p.S i ⊓ stabilizer (Perm X) p.base[i]
  last : Hg p.S p.base.length = ⊥
  /-- The points are different and form a base of `G`. -/
  nodup : p.base.Nodup
  isBase : ∀ g ∈ G, (∀ x ∈ p.base, g x = x) → g = 1
  /-- `|G| = |Δ_0| ⋯ |Δ_{m-1}|`. -/
  order : Nat.card G = ∏ a : Fin p.base.length, Nat.card (Δ p.S a p.base[a.1])
  /-- Each `g ∈ G` is `u_{0,δ_0} ⋯ u_{m-1,δ_{m-1}}` in exactly one way. -/
  normalForm : ∀ g ∈ G, ∃! d : Fin p.base.length → X,
    (∀ a : Fin p.base.length, d a ∈ Δ p.S a p.base[a.1]) ∧
    g = (List.ofFn fun a : Fin p.base.length => p.u a (d a)).prod
  /-- (c) `g` is in `G` exactly if sifting gives `1` after the last level. -/
  membership : ∀ g : Perm X, g ∈ G ↔ sift p.S p.u p.base 0 g = (1, p.base.length)

/-- **Steps 5 and 6.** -/
lemma Inv.result [Finite X] (I : Inv G p) (h0 : p.pos = 0) : Result G p where
  first := I.first
  chain := fun _ hi => I.chain h0 hi
  last := I.end_bot
  nodup := I.nodup
  isBase := fun g hg hx => by
    -- the stabiliser of all points of the list is the last group
    have : ∀ i, i ≤ p.base.length → g ∈ Hg p.S i := by
      intro i
      induction i with
      | zero => intro _; rw [I.first]; exact hg
      | succ i ih =>
        intro hi
        rw [I.chain h0 hi]
        exact ⟨ih (by omega), hx _ (List.getElem_mem _)⟩
    have h1 := this _ le_rfl
    rwa [I.end_bot, Subgroup.mem_bot] at h1
  order := by
    have := I.order h0 p.base.length 0 (by omega)
    rw [I.first] at this
    simpa only [Nat.zero_add] using this
  normalForm := fun g hg => by
    have := I.normalForm h0 p.base.length 0 (by omega) g (by rw [I.first]; exact hg)
    simpa only [Nat.zero_add] using this
  membership := fun g => by
    constructor
    · intro hg
      exact I.sift_mem h0 p.base.length 0 (by omega) g (by rw [I.first]; exact hg)
    · intro h
      obtain ⟨-, -, ⟨ws, -, hw, e⟩, -⟩ := sift_spec I.reps I.fix p.base.length 0 (by omega) g 1 _
        (by simp) h
      rw [e, mul_one, ← I.first]
      exact word_mem I.reps I.sub ws 0 hw

/-- The algorithm can begin: the list of all points, for example, is allowed. -/
lemma exists_start [Finite X] (gens : Finset (Perm X)) : ∃ p, Start gens p := by
  have := Fintype.ofFinite X
  let base := (Finset.univ : Finset X).toList
  let S : ℕ → Finset (Perm X) := fun l =>
    if l < base.length then gens.filter fun s => ∀ x ∈ base.take l, s x = x else ∅
  obtain ⟨u, hu⟩ := exists_reps base S
  exact ⟨⟨base, S, u, base.length⟩, Finset.nodup_toList _,
    fun s _ h => Equiv.ext fun x => h x (by simp [base]), fun l => by
      change S l = _; simp only [S], hu, rfl⟩

end Arche.Lessons.PermutationAlgorithms.SchreierSims

namespace Arche.Lessons.PermutationAlgorithms.SchreierSimsResult

open SchreierSims Equiv
open scoped Classical

variable {X : Type*}

/-- **`grp.permutation-groups.schreier-sims.proof`.** Let `G` be generated by the finite set `gens`
of permutations of the finite set `X`. The algorithm can begin. From each beginning
(a) every sequence of steps is finite, and as long as `pos ≠ 0` there is a next step;
the invariants (I1) and (I2) hold all the time; and
(b), (c) when the algorithm stops, that is, when `pos = 0`, the statements of `Result` hold. -/
theorem schreierSims [Finite X] (gens : Finset (Perm X)) :
    (∃ p, Start gens p) ∧ ∀ p, Start gens p →
      Acc (fun q p => Step p q) p ∧
      ∀ q, Relation.ReflTransGen Step p q →
        Inv (Subgroup.closure (gens : Set (Perm X))) q ∧
        (q.pos ≠ 0 → ∃ r, Step q r) ∧
        (q.pos = 0 → (¬ ∃ r, Step q r) ∧ Result (Subgroup.closure (gens : Set (Perm X))) q) := by
  refine ⟨exists_start gens, fun p hp => ⟨hp.inv.acc, fun q hq => ?_⟩⟩
  have I : Inv (Subgroup.closure (gens : Set (Perm X))) q := by
    induction hq with
    | refl => exact hp.inv
    | tail _ hs ih => exact ih.step hs
  refine ⟨I, I.progress, fun h0 => ⟨?_, I.result h0⟩⟩
  rintro ⟨r, hr⟩
  cases hr <;> omega

end Arche.Lessons.PermutationAlgorithms.SchreierSimsResult
