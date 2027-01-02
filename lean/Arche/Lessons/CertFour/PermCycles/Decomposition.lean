import Mathlib
import Arche.Lessons.Permutations.Cycles

namespace Arche.Lessons.CertFour.PermCycles.Decomposition

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.Cycles

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `L` lists pairwise disjoint cycles of length at least `2` whose product is `σ`. (Mathlib's
`IsCycle` excludes the identity.) -/
def Factorisation (σ : Perm X) (L : List (Perm X)) : Prop :=
  L.prod = σ ∧ (∀ c ∈ L, c.IsCycle) ∧ L.Pairwise Equiv.Perm.Disjoint

/-- The orbits of `σ` with at least two points. -/
def bigOrbits (σ : Perm X) : Set (Set X) :=
  {O | ∃ x, O = {y | σ.SameCycle x y} ∧ 2 ≤ O.ncard}

/-- The three parts of the theorem. -/
def Theorem (σ : Perm X) : Prop :=
  (∃ L, Factorisation σ L) ∧
  (∀ L M, Factorisation σ L → Factorisation σ M → M.length = L.length ∧ M.Perm L) ∧
  ∀ L, Factorisation σ L → {S | ∃ c ∈ L, S = {x | c x ≠ x}} = bigOrbits σ

omit [Fintype X] [DecidableEq X] in
/-- The factors to the right fix the point, the factors to the left fix its image. -/
theorem evaluate {L : List (Perm X)} (dj : L.Pairwise Equiv.Perm.Disjoint) {d : Perm X}
    (hd : d ∈ L) {z : X} (hz : d z ≠ z) : L.prod z = d z := by
  have fixes (M : List (Perm X)) (y : X) (h : ∀ c ∈ M, c y = y) : M.prod y = y := by
    induction M with
    | nil => rfl
    | cons c M ih =>
      rw [List.prod_cons, Perm.mul_apply, ih fun e he => h e (List.mem_cons_of_mem _ he),
        h c List.mem_cons_self]
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hd
  obtain ⟨_, hB, cross⟩ := List.pairwise_append.mp dj
  have right : B.prod z = z :=
    fixes B z fun c hc => ((List.pairwise_cons.mp hB).1 c hc z).resolve_left hz
  have left : A.prod (d z) = d z :=
    fixes A _ fun c hc => (cross c hc d List.mem_cons_self (d z)).resolve_right
      fun e => hz (d.injective e)
  rw [List.prod_append, List.prod_cons, Perm.mul_apply, Perm.mul_apply, right, left]

omit [Fintype X] [DecidableEq X] in
/-- A moved point is moved by some factor. -/
theorem some_factor_moves {L : List (Perm X)} {z : X} (h : L.prod z ≠ z) : ∃ d ∈ L, d z ≠ z := by
  induction L with
  | nil => exact (h rfl).elim
  | cons c L ih =>
    by_cases hz : L.prod z = z
    · exact ⟨c, List.mem_cons_self, by rwa [List.prod_cons, Perm.mul_apply, hz] at h⟩
    · obtain ⟨d, hd, m⟩ := ih hz
      exact ⟨d, List.mem_cons_of_mem _ hd, m⟩

/-- The support of a factor is an orbit of the product. -/
theorem support_is_orbit {σ : Perm X} {L : List (Perm X)} (h : Factorisation σ L) {d : Perm X}
    (hd : d ∈ L) {z : X} (hz : d z ≠ z) : {x | d x ≠ x} = {y | σ.SameCycle z y} := by
  have e := cyclesFactorSupportIsOrbit (h.2.1 d hd) z hz
    fun y hy => (evaluate h.2.2 hd hy).symm.trans (by rw [h.1])
  rw [← e]
  ext x
  simp

omit [DecidableEq X] in
theorem two_le_orbit {σ : Perm X} {z : X} :
    2 ≤ {y | σ.SameCycle z y}.ncard ↔ σ z ≠ z := by
  rw [Nat.succ_le_iff, Set.one_lt_ncard (Set.toFinite _)]
  constructor
  · rintro ⟨a, ha, b, hb, ab⟩ fixed
    exact ab ((SameCycle.eq_of_left ha fixed).symm.trans (SameCycle.eq_of_left hb fixed))
  · intro h
    exact ⟨σ z, ⟨1, by simp⟩, z, SameCycle.refl σ z, h⟩

/-- Part 3 for any factorisation. -/
theorem supports_are_orbits {σ : Perm X} {L : List (Perm X)} (h : Factorisation σ L) :
    {S | ∃ c ∈ L, S = {x | c x ≠ x}} = bigOrbits σ := by
  ext O
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨z, hz, _⟩ := h.2.1 d hd
    have e := support_is_orbit h hd hz
    refine ⟨z, e, ?_⟩
    rw [e, two_le_orbit, ← h.1, evaluate h.2.2 hd hz]
    exact hz
  · rintro ⟨y, rfl, big⟩
    obtain ⟨d, hd, m⟩ := some_factor_moves (L := L) (z := y) (by rw [h.1]; exact two_le_orbit.mp big)
    exact ⟨d, hd, (support_is_orbit h hd m).symm⟩

/-- Source: grp.permutations.cycle-decomposition.proof-orbits-of-the-cyclic-subgroup.
`cyclesOrbitFactors σ` is the finite set of the cycles `c_j`, one on each orbit with at least two
points. -/
theorem oneCycleOnEachOrbit (σ : Perm X) : Theorem σ := by
  have nodup {L : List (Perm X)} (h : Factorisation σ L) : L.Nodup :=
    h.2.2.imp_of_mem fun {a b} ha _ hd e => by
      subst e
      obtain ⟨x, hx, _⟩ := h.2.1 a ha
      exact (hd x).elim hx hx
  refine ⟨?_, fun L M hL hM => ?_, fun L hL => supports_are_orbits hL⟩
  · obtain ⟨L, _, p, c, d⟩ := cyclesDecompositionFromOrbitFactors σ
    exact ⟨L, p, c, d⟩
  · -- both consist of the cycles `c_j`
    have eL := cyclesAnyDisjointFactorsAreOrbitFactors σ L hL.1 hL.2.1 hL.2.2
    have eM := cyclesAnyDisjointFactorsAreOrbitFactors σ M hM.1 hM.2.1 hM.2.2
    have p : M.Perm L := (List.perm_ext_iff_of_nodup (nodup hM) (nodup hL)).mpr fun c => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, eL, eM]
    exact ⟨p.length_eq, p⟩

/-- The factor that moves `a` is the cycle through `a`. -/
theorem factor_eq_cycleOf {σ : Perm X} {L : List (Perm X)} (h : Factorisation σ L) {d : Perm X}
    (hd : d ∈ L) {a : X} (ha : d a ≠ a) : d = σ.cycleOf a := by
  have agree (z : X) (hz : d z ≠ z) : σ z = d z := h.1 ▸ evaluate h.2.2 hd hz
  have pow (k : ℕ) : (d ^ k) a = (σ ^ k) a ∧ d ((d ^ k) a) ≠ (d ^ k) a := by
    induction k with
    | zero => exact ⟨rfl, ha⟩
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih.1, agree _ ih.2]
      exact ⟨rfl, fun e => ih.2 (d.injective e)⟩
  ext y
  by_cases hy : d y = y
  · have off : ¬ σ.SameCycle a y := fun s => by
      obtain ⟨k, _, _, e⟩ := s.exists_pow_eq
      rw [← (pow k).1] at e
      exact (pow k).2 (e ▸ hy)
    rw [hy, cycleOf_apply_of_not_sameCycle off]
  · obtain ⟨k, e⟩ := (h.2.1 d hd).exists_pow_eq ha hy
    have s : σ.SameCycle a y := ⟨k, by rw [zpow_natCast, ← (pow k).1, e]⟩
    rw [s.cycleOf_apply, agree y hy]

/-- Source: grp.permutations.cycle-decomposition.proof-induction-on-support. -/
theorem peelOffOneCycle (σ : Perm X) : Theorem σ := by
  -- the statement (E): a decomposition in which each factor is the cycle on an orbit
  obtain ⟨L₀, p₀, c₀, d₀, orb⟩ := cyclesDecompositionBySupportInduction σ
  have exists₀ : Factorisation σ L₀ := ⟨p₀, c₀, d₀⟩
  suffices unique : ∀ L M, Factorisation σ L → Factorisation σ M → M.Perm L by
    refine ⟨⟨L₀, exists₀⟩, fun L M hL hM => ⟨(unique L M hL hM).length_eq, unique L M hL hM⟩,
      fun L hL => ?_⟩
    have same (c : Perm X) : c ∈ L ↔ c ∈ L₀ := (unique L₀ L exists₀ hL).mem_iff
    have supp {y : X} (hy : σ y ≠ y) : {x | σ.cycleOf y x ≠ x} = {x | σ.SameCycle y x} := by
      ext x
      exact mem_supportFinset_iff.symm.trans (mem_supportFinset_cycleOf_iff' hy)
    ext O
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨y, hy, rfl⟩ := orb c ((same c).mp hc)
      have hy := mem_supportFinset_iff.mp hy
      exact ⟨y, supp hy, by rw [supp hy]; exact two_le_orbit.mpr hy⟩
    · rintro ⟨y, rfl, big⟩
      -- some factor moves `y`, and its support is an orbit that contains `y`
      obtain ⟨c, hc, m⟩ := some_factor_moves (L := L₀) (z := y)
        (by rw [p₀]; exact two_le_orbit.mp big)
      obtain ⟨z, hz, rfl⟩ := orb c hc
      have hz := mem_supportFinset_iff.mp hz
      have zy : σ.SameCycle z y := (Set.ext_iff.mp (supp hz) y).mp m
      refine ⟨_, (same _).mpr hc, ?_⟩
      rw [supp hz]
      ext x
      exact ⟨fun h => zy.trans h, fun h => zy.symm.trans h⟩
  clear exists₀ orb d₀ c₀ p₀ L₀
  intro L M hL hM
  induction hs : σ.supportFinset.card using Nat.strong_induction_on generalizing σ L M with
  | _ s ih =>
    by_cases one : σ = 1
    · have nil {W : List (Perm X)} (hW : Factorisation σ W) : W = [] := by
        rcases W with _ | ⟨d, W⟩
        · rfl
        · obtain ⟨z, hz, _⟩ := hW.2.1 d List.mem_cons_self
          have e := evaluate hW.2.2 List.mem_cons_self hz
          rw [hW.1, one] at e
          exact (hz e.symm).elim
      rw [nil hL, nil hM]
    · obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
        by_contra! no
        exact one (Equiv.ext no)
      have smaller : ((σ.cycleOf a)⁻¹ * σ).supportFinset.card < s := by
        rw [← hs, (cyclesRemoveAnOrbit σ a ha).1]
        refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun sub => ?_⟩
        exact (Finset.mem_sdiff.mp (sub (mem_supportFinset_iff.mpr ha))).2
          ((mem_supportFinset_cycleOf_iff' ha).mpr (SameCycle.refl σ a))
      -- reorder so that the cycle through `a` comes first, and cancel it
      have peel {W : List (Perm X)} (hW : Factorisation σ W) :
          ∃ V, W.Perm (σ.cycleOf a :: V) ∧ Factorisation ((σ.cycleOf a)⁻¹ * σ) V := by
        obtain ⟨d, hd, hda⟩ := some_factor_moves (L := W) (z := a) (by rwa [hW.1])
        obtain rfl := factor_eq_cycleOf hW hd hda
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hd
        have q : (A ++ σ.cycleOf a :: B).Perm (σ.cycleOf a :: (A ++ B)) := List.perm_middle
        have dj := (q.pairwise_iff fun h => h.symm).mp hW.2.2
        have pr := List.Perm.prod_eq' q (hW.2.2.imp Equiv.Perm.Disjoint.commute)
        rw [hW.1, List.prod_cons] at pr
        refine ⟨A ++ B, q, ?_, fun c hc => hW.2.1 c (q.mem_iff.mpr (List.mem_cons_of_mem _ hc)),
          (List.pairwise_cons.mp dj).2⟩
        exact eq_inv_mul_iff_mul_eq.mpr pr.symm
      obtain ⟨V, pV, fV⟩ := peel hL
      obtain ⟨U, pU, fU⟩ := peel hM
      exact (pU.trans ((ih _ smaller _ _ _ fV fU rfl).cons _)).trans pV.symm

end Arche.Lessons.CertFour.PermCycles.Decomposition
