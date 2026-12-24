import Arche.Lessons.MissingAlgebra.Modules.Essential
import Arche.Lessons.NoncommutativeRings.Wedderburn
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! Goldie's theorem for prime rings: Steps 6 and 7 and the certificate of
`ring.ore.goldie.proof`. Steps 1 to 5 are in `Essential.lean`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Goldie
open Shared Essential

universe u v
variable {R : Type u} [Ring R] {Q : Type v} [Ring Q] {i : R →+* Q}

section Denominators
variable (F : Fractions i)
include F

lemma cancel {c : R} (hc : Regular c) {q : Q} (h : i c * q = 0) : q = 0 :=
  ((F.unit c hc).mul_right_eq_zero).mp h

/-- For `c₁`, `c₂` with `c₂` regular write `c₁ c₂⁻¹ = c⁻¹ d`. Then `c c₁ = d c₂`. -/
lemma common (c₁ : R) {c₂ : R} (h : Regular c₂) : ∃ c d, Regular c ∧ c * c₁ = d * c₂ := by
  obtain ⟨d, c, hc, e⟩ := F.frac (i c₁ * ↑(F.unit c₂ h).unit⁻¹)
  refine ⟨c, d, hc, F.inj ?_⟩
  rw [map_mul, map_mul, ← e, mul_assoc, mul_assoc, IsUnit.val_inv_mul, mul_one]

omit F in
lemma regular_mul {c d : R} (hc : Regular c) (hd : Regular d) : Regular (c * d) :=
  ⟨fun r h => hc.1 r (hd.1 _ (by rwa [mul_assoc])),
    fun r h => hd.2 r (hc.2 _ (by rwa [← mul_assoc]))⟩

/-- Every element of `Q N` is `c⁻¹ n` with `n` in the left ideal `N`. -/
lemma extend {N : Ideal R} {q : Q} (hq : q ∈ N.map i) : ∃ c, Regular c ∧ ∃ n ∈ N, i c * q = i n := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    exact ⟨1, ⟨fun r h => by simpa using h, fun r h => by simpa using h⟩, n, hn, by simp⟩
  | zero => exact ⟨1, ⟨fun r h => by simpa using h, fun r h => by simpa using h⟩, 0,
      N.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, n, hn, e⟩ := hx
    obtain ⟨c', hc', n', hn', e'⟩ := hy
    obtain ⟨a, d, ha, ad⟩ := common F c hc'
    refine ⟨a * c, regular_mul ha hc, a * n + d * n',
      N.add_mem (N.mul_mem_left _ hn) (N.mul_mem_left _ hn'), ?_⟩
    rw [mul_add, map_add, map_mul i a n, map_mul i d n', ← e, ← e', ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ad]
  | smul q x _ hx =>
    obtain ⟨c, hc, n, hn, e⟩ := hx
    obtain ⟨a, d, hd, h⟩ := F.frac (q * ↑(F.unit c hc).unit⁻¹)
    refine ⟨d, hd, a * n, N.mul_mem_left _ hn, ?_⟩
    rw [map_mul, ← h, ← e, smul_eq_mul]
    simp only [mul_assoc]
    rw [← mul_assoc _ (i c), IsUnit.val_inv_mul, one_mul]

/-- Finitely many elements `x_n ∈ Q N_n` have a common denominator. -/
lemma denominators {N : ℕ → Ideal R} {x : ℕ → Q} (hx : ∀ n, x n ∈ (N n).map i) (k : ℕ) :
    ∃ c, Regular c ∧ ∀ n < k, ∃ y ∈ N n, i c * x n = i y := by
  induction k with
  | zero => exact ⟨1, ⟨fun r h => by simpa using h, fun r h => by simpa using h⟩,
      fun n hn => by omega⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', y, hy, e⟩ := extend F (hx k)
    obtain ⟨a, d, ha, ad⟩ := common F c hc'
    refine ⟨a * c, regular_mul ha hc, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · obtain ⟨y, hy, e⟩ := h n hn
      exact ⟨a * y, (N n).mul_mem_left _ hy, by rw [map_mul, mul_assoc, e, map_mul]⟩
    · exact ⟨d * y, (N n).mul_mem_left _ hy, by rw [ad, map_mul, mul_assoc, e, map_mul]⟩

end Denominators

section Matrices
variable (F : Fractions i) (P : Prime R) (G : Essential.Goldie R)

include F P G in
/-- Step 6. `Q` is semisimple: for a left ideal `L`, `N = L ∩ R` and `N'` as large as possible
with `N ∩ N' = 0` one has `Q = L ⊕ Q N'`. -/
lemma semisimple : IsSemisimpleRing Q := by
  refine { exists_isCompl := fun L => ?_ }
  let N : Ideal R := Ideal.comap i L
  obtain ⟨N', _, hN'⟩ := zorn_le_nonempty₀ {J : Ideal R | Disjoint N J} (fun c hc chain y hy =>
    ⟨sSup c, by
      rw [Set.mem_ofPred_eq, Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨J, hJ, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ chain.directedOn).mp hx'
      exact (Submodule.disjoint_def.mp (hc hJ)) x hx hxJ, fun J hJ => le_sSup hJ⟩)
    ⊥ disjoint_bot_right
  -- `N + N'` is essential: a left ideal that does not meet it could be added to `N'`.
  have ess : Ess (N ⊔ N') := by
    intro X hX e
    have dis : Disjoint N (N' ⊔ X) :=
      Disjoint.disjoint_sup_right_of_disjoint_sup_left hN'.prop (disjoint_iff.mpr e)
    have le : X ≤ N' := le_sup_right.trans (hN'.le_of_ge dis le_sup_left)
    exact hX (eq_bot_iff.mpr (e ▸ le_inf (le.trans le_sup_right) le_rfl))
  refine ⟨N'.map i, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro q hq hq'
    obtain ⟨c, hc, n, hn, e⟩ := extend F hq'
    have : n ∈ N := by change i n ∈ L; rw [← e]; exact L.smul_mem _ hq
    refine cancel F hc ?_
    rw [e, Submodule.disjoint_def.mp hN'.prop n this hn, map_zero]
  · obtain ⟨c, hc, reg⟩ := exists_regular P G ess
    obtain ⟨n, hn, n', hn', rfl⟩ := Submodule.mem_sup.mp hc
    rw [codisjoint_iff]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (F.unit _ reg)
    rw [map_add]
    exact Submodule.add_mem_sup hn (Ideal.mem_map_of_mem i hn')

include F P G in
/-- Step 6. A two-sided ideal `T ≠ 0` of `Q` is `Q`: `T ∩ R` is essential, because `R` is
prime. -/
lemma simple [Nontrivial R] : IsSimpleRing Q := by
  have : Nontrivial Q := F.inj.nontrivial
  refine ⟨{ eq_bot_or_eq_top := fun T => or_iff_not_imp_left.mpr fun hT => ?_ }⟩
  obtain ⟨q, hq, q0⟩ : ∃ q ∈ T, q ≠ 0 := by
    by_contra! h
    exact hT (eq_bot_iff.mpr fun q hq => (TwoSidedIdeal.mem_bot Q).mpr (h q hq))
  obtain ⟨t, c, hc, e⟩ := F.frac q
  have ht : i t ∈ T := by rw [← e]; exact T.mul_mem_left _ _ hq
  have t0 : t ≠ 0 := by rintro rfl; exact q0 (cancel F hc (by rw [e, map_zero]))
  have ess : Ess (Ideal.comap i (TwoSidedIdeal.asIdeal T)) := by
    intro N hN z
    obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have : ∃ r, t * r * n ≠ 0 := by
      by_contra! h
      exact (P t n h).elim t0 n0
    obtain ⟨r, hr⟩ := this
    have mem : t * r * n ∈ Ideal.comap i (TwoSidedIdeal.asIdeal T) ⊓ N :=
      ⟨by
        change i (t * r * n) ∈ TwoSidedIdeal.asIdeal T
        rw [TwoSidedIdeal.mem_asIdeal, map_mul, map_mul]
        exact T.mul_mem_right _ _ (T.mul_mem_right _ _ ht), N.mul_mem_left _ hn⟩
    rw [z] at mem
    exact hr mem
  obtain ⟨c, hc, reg⟩ := exists_regular P G ess
  rw [Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal] at hc
  have one : (1 : Q) ∈ T := by
    rw [← IsUnit.val_inv_mul (F.unit c reg)]; exact T.mul_mem_left _ _ hc
  exact eq_top_iff.mpr fun x _ => by simpa using T.mul_mem_left x 1 one

/-- Step 6. By Wedderburn's theorem `Q` is a product of matrix rings. As it has no other
two-sided ideals than `0` and `Q`, there is one factor. -/
lemma one_block (hs : IsSemisimpleRing Q) (h : IsSimpleRing Q) :
    ∃ n, 1 ≤ n ∧ ∃ (D : Type v) (_ : DivisionRing D),
      Nonempty (Q ≃+* Matrix (Fin n) (Fin n) D) := by
  obtain ⟨B⟩ := NoncommutativeRings.Wedderburn.decomposition.mp hs
  have k0 : 0 < B.k := by
    by_contra! k
    have : IsEmpty (Fin B.k) := by rw [Nat.le_zero.mp k]; infer_instance
    exact one_ne_zero (α := Q) (B.e.injective (Subsingleton.elim _ _))
  let a : Fin B.k := ⟨0, k0⟩
  have : NeZero (B.d a) := B.pos a
  let f : Q →+* Matrix (Fin (B.d a)) (Fin (B.d a)) (B.D a) :=
    (Pi.evalRingHom _ a).comp B.e.toRingHom
  have surj : Function.Surjective f := fun x => ⟨B.e.symm (Pi.single a x), by
    change B.e (B.e.symm (Pi.single a x)) a = x
    rw [RingEquiv.apply_symm_apply, Pi.single_eq_same]⟩
  exact ⟨B.d a, Nat.one_le_iff_ne_zero.mpr (NeZero.ne _), B.D a, B.div a,
    ⟨RingEquiv.ofBijective f ⟨f.injective, surj⟩⟩⟩

end Matrices

section Converse
variable (F : Fractions i)
include F

/-- Step 7. The sum of the `Q N_n` is direct if the sum of the `N_n` is, and `Q` satisfies the
ascending chain condition. So no infinite direct sum exists in `R`. -/
lemma no_sums [IsNoetherianRing Q] (N : ℕ → Ideal R) (h : iSupIndep N) : ∃ n, N n = ⊥ := by
  by_contra! ne
  have ind : iSupIndep fun n => (N n).map i := indep fun k x hx e n hn => by
    obtain ⟨c, hc, y⟩ := denominators F hx k
    choose! y hy hxy using y
    have sum : ∑ n ∈ Finset.range k, y n = 0 := F.inj (by
      rw [map_sum, map_zero, ← mul_zero (i c), ← e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn => (hxy n (Finset.mem_range.mp hn)).symm)
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero N).mp h (Finset.range k) y
      (fun n hn => hy n (Finset.mem_range.mp hn)) sum n (Finset.mem_range.mpr hn)
    exact cancel F hc (by rw [hxy n hn, this, map_zero])
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep ind
  refine Set.infinite_univ (fin.subset fun n _ z => ?_)
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne n)
  have : i x ∈ (N n).map i := Ideal.mem_map_of_mem i hx
  rw [z] at this
  exact x0 (F.inj (((Submodule.mem_bot Q).mp this).trans (map_zero i).symm))

omit F in
/-- Step 7. An ascending chain `l(S_n)` in `R` comes from the ascending chain of the annihilators
in `Q` of the sets `{s ∈ R : l(S_n) s = 0}`. -/
lemma no_chains (inj : Function.Injective i) [IsNoetherianRing Q] (S : ℕ → Set R)
    (h : Monotone fun n => l (S n)) : ∃ n, ∀ m ≥ n, l (S m) = l (S n) := by
  let S₁ : ℕ → Set R := fun n => {s | ∀ r ∈ l (S n), r * s = 0}
  have back (n) : Ideal.comap i (l (i '' S₁ n)) = l (S n) := by
    ext r
    rw [Ideal.mem_comap, mem_l]
    constructor
    · intro hr s hs
      exact inj (by rw [map_mul, map_zero]; exact hr _ ⟨s, fun r hr => hr s hs, rfl⟩)
    · rintro hr _ ⟨s, hs, rfl⟩
      rw [← map_mul, hs r hr, map_zero]
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing Q›
    ⟨fun n => l (i '' S₁ n), monotone_nat_of_le_succ fun n q hq => by
      rintro _ ⟨s, hs, rfl⟩
      exact hq _ ⟨s, fun r hr => hs r (h (Nat.le_succ n) hr), rfl⟩⟩
  exact ⟨n, fun m hm => by rw [← back, ← back]; exact congrArg _ (hn m hm).symm⟩

/-- Step 7. `R` is prime: for `a R b = 0` with `a ≠ 0` the two-sided ideal
`J = {r : r R b = 0}` satisfies `Q J = Q`, so it contains a regular element. -/
lemma prime [IsNoetherianRing Q] [IsSimpleRing Q] : Prime R := by
  intro a b h
  refine or_iff_not_imp_left.mpr fun a0 => ?_
  let J : Ideal R :=
    { carrier := {r | ∀ x, r * x * b = 0}
      zero_mem' := fun x => by rw [zero_mul, zero_mul]
      add_mem' := fun {r s} hr hs x => by rw [add_mul, add_mul, hr x, hs x, add_zero]
      smul_mem' := fun s r hr x => by
        rw [smul_eq_mul, mul_assoc s, mul_assoc s, hr x, mul_zero] }
  have right {r} (hr : r ∈ J) (s) : r * s ∈ J := fun x => by rw [mul_assoc r]; exact hr _
  -- `Q J` is stable under multiplication by `R` on the right.
  have rightR {q} (hq : q ∈ J.map i) (s : R) : q * i s ∈ J.map i := by
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      rw [← map_mul]; exact Ideal.mem_map_of_mem i (right hr s)
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul p x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
  -- The left ideals `Q J c⁻ᵏ` ascend and become constant.
  have rightInv {q} (hq : q ∈ J.map i) {c} (hc : Regular c) :
      q * ↑(F.unit c hc).unit⁻¹ ∈ J.map i := by
    let w : Qˣ := (F.unit c hc).unit
    have wc : (w : Q) = i c := (F.unit c hc).unit_spec
    let A : ℕ → Ideal Q := fun k =>
      { carrier := {p | p * (w : Q) ^ k ∈ J.map i}
        zero_mem' := by rw [Set.mem_ofPred_eq, zero_mul]; exact zero_mem _
        add_mem' := fun {x y} hx hy => by
          rw [Set.mem_ofPred_eq, add_mul]; exact add_mem hx hy
        smul_mem' := fun s x hx => by
          rw [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx }
    obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing Q›
      ⟨A, monotone_nat_of_le_succ fun k p hp => by
        change p * (w : Q) ^ (k + 1) ∈ J.map i
        rw [pow_succ, ← mul_assoc, wc]
        rw [← wc]
        exact wc ▸ rightR hp c⟩
    have mem : q * ↑(w⁻¹) * ↑(w⁻¹ ^ k) ∈ A (k + 1) := by
      change q * ↑(w⁻¹) * ↑(w⁻¹ ^ k) * (w : Q) ^ (k + 1) ∈ J.map i
      have : (↑(w⁻¹) * ↑(w⁻¹ ^ k) * (w : Q) ^ (k + 1)) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← pow_succ', inv_pow,
          inv_mul_cancel, Units.val_one]
      rw [mul_assoc q, mul_assoc q, this, mul_one]
      exact hq
    have := hk (k + 1) (Nat.le_succ k)
    change A k = A (k + 1) at this
    rw [← this] at mem
    change q * ↑(w⁻¹) * ↑(w⁻¹ ^ k) * (w : Q) ^ k ∈ J.map i at mem
    rwa [mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel,
      Units.val_one, mul_one] at mem
  -- So `Q J` is two-sided.
  let T : TwoSidedIdeal Q := TwoSidedIdeal.mk' (J.map i : Set Q) (zero_mem _)
    (fun hx hy => add_mem hx hy) (fun hx => neg_mem hx)
    (fun {x y} hy => Ideal.mul_mem_left _ _ hy) (fun {x y} hx => by
      obtain ⟨r, c, hc, e⟩ := F.frac y
      have : y = ↑(F.unit c hc).unit⁻¹ * i r := by
        rw [← e, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [this, ← mul_assoc]
      exact rightR (rightInv hx hc) r)
  have memT (x) : x ∈ T ↔ x ∈ J.map i := TwoSidedIdeal.mem_mk' ..
  have one : (1 : Q) ∈ J.map i := by
    rw [← memT]
    rcases eq_bot_or_eq_top T with e | e
    · have : i a ∈ T := (memT _).mpr (Ideal.mem_map_of_mem i h)
      rw [e, TwoSidedIdeal.mem_bot] at this
      exact absurd (F.inj (this.trans (map_zero i).symm)) a0
    · rw [e]; trivial
  obtain ⟨c, hc, n, hn, e⟩ := extend F one
  rw [mul_one] at e
  rw [← F.inj e] at hn
  exact hc.2 b (by simpa using hn 1)

end Converse

/-- ring.ore.goldie.proof: a ring has a ring of left fractions that is isomorphic to some
`M_n(D)` exactly if it is prime and left Goldie. The finiteness conditions hold if the left ideals
satisfy the ascending chain condition. -/
theorem goldie (R : Type u) [Ring R] [Nontrivial R] :
    ((∃ (Q : Type u) (_ : Ring Q) (i : R →+* Q), Fractions i ∧
        ∃ n, 1 ≤ n ∧ ∃ (D : Type u) (_ : DivisionRing D),
          Nonempty (Q ≃+* Matrix (Fin n) (Fin n) D)) ↔
      Prime R ∧ Essential.Goldie R) ∧
    (IsNoetherianRing R → Essential.Goldie R) := by
  refine ⟨⟨?_, fun ⟨P, G⟩ => ?_⟩, fun h => ⟨fun N hN => ?_, fun S hS => ?_⟩⟩
  · rintro ⟨Q, _, i, F, n, hn, D, _, ⟨e⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : IsNoetherianRing Q := isNoetherianRing_of_ringEquiv _ e.symm
    have : IsSimpleRing Q := IsSimpleRing.of_ringEquiv e.symm inferInstance
    exact ⟨prime F, no_sums F, no_chains F.inj⟩
  · have F := Essential.fractions P G
    exact ⟨_, inferInstance, rho (ES R), F, one_block (semisimple F P G) (simple F P G)⟩
  · by_contra! ne
    exact Set.infinite_univ ((WellFoundedGT.finite_ne_bot_of_iSupIndep hN).subset
      fun n _ => ne n)
  · obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr h ⟨fun n => l (S n), hS⟩
    exact ⟨n, fun m hm => (hn m hm).symm⟩

end Arche.Lessons.MissingAlgebra.Modules.Goldie
