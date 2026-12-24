import Arche.Lessons.Species.BlockLists
import Mathlib.Logic.Equiv.Fin.Rotate

/-! One cycle of blocks. The permutation `σ` sends the block at the place `j` to the block at the
place `j + 1`, and the last block to the first one. Everything is determined by one block, the
bijections between the blocks and the return map. -/

namespace Arche.Lessons.Species.BlockCycles
open Shared Shared.Joyal Operations CycleProducts FixedPairs BlockLists Equiv PowerSeries
open scoped Fin.NatCast Fin.CommRing
set_option linter.unusedSectionVars false

variable {G : Joyal} {k : ℕ} {U V : Type} [Finite U] [Finite V]
  {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The lists of `k + 1` blocks with a permutation that sends each block to the next one. -/
abbrev Turning (G : Joyal) (k : ℕ) (U : Type) [Finite U] : Type :=
  (fixed (fam G (Fin (k + 1))) (relabel (finRotate (k + 1)))).Str U

/-- The structures of `G` that a permutation fixes. -/
abbrev Return (G : Joyal) (V : Type) [Finite V] : Type := (fixed G (Iso.refl G)).Str V

namespace Turning
variable (z : Turning G k U)

/-- The permutation. -/
abbrev perm : Perm U := z.1.1

/-- The place of the block of a point. -/
abbrev place : U → Fin (k + 1) := z.1.2.1

/-- The structure on a block. -/
abbrev str (i : Fin (k + 1)) : G.Str {x // z.place x = i} := z.1.2.2 i

lemma place_next (x : U) : z.place (z.perm x) = z.place x + 1 := by
  have h := congrFun (congrArg Sigma.fst z.2) (z.perm x)
  have h : finRotate (k + 1) (z.place (z.perm.symm (z.perm x))) = z.place (z.perm x) := h
  rw [← h, Equiv.symm_apply_apply, finRotate_apply]

lemma str_next (i : Fin (k + 1)) :
    Same (fun x => z.perm x.1) Subtype.val (z.str i) (z.str (i + 1)) := by
  refine (fam_map z.perm z.1.2 i).trans ?_
  refine Same.trans ?_ (fam_same z.2 rfl)
  refine Same.trans (fam_same rfl ?_) (relabel_same (finRotate (k + 1)) _ (i + 1))
  rw [Equiv.eq_symm_apply, finRotate_apply]

lemma place_pow (j : ℕ) (x : U) : z.place ((z.perm ^ j) x) = z.place x + (j : Fin (k + 1)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Perm.mul_apply, place_next, ih, Nat.cast_succ, add_assoc]

lemma str_pow (j : ℕ) :
    Same (fun x => (z.perm ^ j) x.1) Subtype.val (z.str 0) (z.str (j : Fin (k + 1))) := by
  induction j with
  | zero => exact fam_same rfl (by simp)
  | succ j ih =>
    refine Same.trans ?_ ((z.str_next j).trans (fam_same rfl (by simp)))
    have := ih.comp z.perm
    simp only [pow_succ', Perm.mul_apply]
    exact this

lemma str_return : Same (fun x => (z.perm ^ (k + 1)) x.1) Subtype.val (z.str 0) (z.str 0) :=
  (z.str_pow (k + 1)).trans (fam_same rfl (by simp))

/-- The points of the first block and their images, `k + 1` for each, are all points. -/
lemma spread (h : V ≃ {x // z.place x = 0}) :
    Function.Bijective fun w : V × Fin (k + 1) => (z.perm ^ (w.2 : ℕ)) (h w.1 : U) := by
  have pl (w : V × Fin (k + 1)) : z.place ((z.perm ^ (w.2 : ℕ)) (h w.1 : U)) = w.2 := by
    rw [place_pow, (h w.1).2, zero_add, Fin.cast_val_eq_self]
  constructor
  · rintro ⟨x, i⟩ ⟨y, j⟩ e
    obtain rfl : i = j := (pl (x, i)).symm.trans ((congrArg z.place e).trans (pl (y, j)))
    exact Prod.ext (h.injective (Subtype.ext ((z.perm ^ (i : ℕ)).injective e))) rfl
  · intro y
    have hx : z.place ((z.perm ^ (z.place y : ℕ)).symm y) = 0 := by
      have := z.place_pow (z.place y) ((z.perm ^ (z.place y : ℕ)).symm y)
      rw [Equiv.apply_symm_apply, Fin.cast_val_eq_self] at this
      exact left_eq_add.mp (this.trans (add_comm _ _))
    refine ⟨(h.symm ⟨_, hx⟩, z.place y), ?_⟩
    simp only [Equiv.apply_symm_apply]

/-- The return map of the first block, seen on `V`. -/
def ret (h : V ≃ {x // z.place x = 0}) : Perm V :=
  (h.trans ((z.perm ^ (k + 1)).subtypeEquiv fun x => by simp [place_pow])).trans h.symm

lemma ret_apply (h : V ≃ {x // z.place x = 0}) (x : V) :
    (h (z.ret h x) : U) = (z.perm ^ (k + 1)) (h x : U) := by
  simp [ret]

/-- The data that determine the list and the permutation: the bijection of all blocks with `V`,
the return map and the structure on the first block. -/
noncomputable def data (h : V ≃ {x // z.place x = 0}) : (V × Fin (k + 1) ≃ U) × Return G V :=
  ⟨Equiv.ofBijective _ (z.spread h), ⟨(z.ret h, G.map h.symm (z.str 0)), by
    have inj : Function.Injective fun x => (h x : U) := Subtype.val_injective.comp h.injective
    have s : Same (fun x => (h x : U)) Subtype.val (G.map h.symm (z.str 0)) (z.str 0) :=
      (same_map h.symm fun x => by simp).symm
    refine Same.eq inj ((same_map (φ := fun x => (z.perm ^ (k + 1)) (h x : U)) (z.ret h)
      fun x => z.ret_apply h x).symm.trans ?_)
    exact (s.comp (z.perm ^ (k + 1))).trans (z.str_return.trans s.symm)⟩⟩

end Turning

/-- The fixed structure on a block of `z`, a point and a number: all determined by the data. -/
lemma data_injective : Function.Injective
    fun p : Σ z : Turning G k U, V ≃ {x // z.place x = 0} => p.1.data p.2 := by
  rintro ⟨z, h⟩ ⟨z', h'⟩ e
  have e₁ (x : V) (j : Fin (k + 1)) : (z.perm ^ (j : ℕ)) (h x : U) = (z'.perm ^ (j : ℕ)) (h' x : U) :=
    Equiv.congr_fun (congrArg Prod.fst e) (x, j)
  have e₂ : z.ret h = z'.ret h' := congrArg (fun d => d.2.1.1) e
  have e₃ : G.map h.symm (z.str 0) = G.map h'.symm (z'.str 0) := congrArg (fun d => d.2.1.2) e
  have e₀ (x : V) : (h x : U) = h' x := e₁ x 0
  have perm : z.perm = z'.perm := by
    ext y
    obtain ⟨⟨x, j⟩, rfl⟩ := (z.spread h).2 y
    change z.perm ((z.perm ^ (j : ℕ)) _) = z'.perm ((z.perm ^ (j : ℕ)) _)
    rw [← Perm.mul_apply, ← pow_succ']
    rw [e₁, ← Perm.mul_apply, ← pow_succ']
    by_cases hj : (j : ℕ) + 1 < k + 1
    · exact e₁ x ⟨j + 1, hj⟩
    · obtain hj : (j : ℕ) + 1 = k + 1 := by omega
      rw [hj, ← z.ret_apply, ← z'.ret_apply, e₂, e₀]
  have place : z.place = z'.place := by
    funext y
    obtain ⟨⟨x, j⟩, rfl⟩ := (z.spread h).2 y
    change z.place ((z.perm ^ (j : ℕ)) _) = z'.place ((z.perm ^ (j : ℕ)) _)
    rw [z.place_pow, e₁, z'.place_pow, (h x).2, (h' x).2]
  have str (j : Fin (k + 1)) : Same Subtype.val Subtype.val (z.str j) (z'.str j) := by
    have s : Same (fun x => (h x : U)) Subtype.val (G.map h.symm (z.str 0)) (z.str 0) :=
      (same_map h.symm fun x => by simp).symm
    have s' : Same (fun x => (h x : U)) Subtype.val (G.map h'.symm (z'.str 0)) (z'.str 0) :=
      (same_map h'.symm fun x => by simp [e₀]).symm
    have t := (s.comp (z.perm ^ (j : ℕ))).trans (z.str_pow j)
    have t' := (s'.comp (z.perm ^ (j : ℕ))).trans (perm ▸ z'.str_pow j)
    rw [← e₃] at t'
    exact (fam_same rfl (Fin.cast_val_eq_self j).symm).trans
      (t.symm.trans (t'.trans (fam_same rfl (Fin.cast_val_eq_self j))))
  obtain rfl : z = z' := Subtype.ext (Prod.ext perm (fam_ext place str))
  exact congrArg _ (Equiv.ext fun x => Subtype.ext (e₀ x))

/-- The step at the place `j`: the return map at the last place. -/
def step (k : ℕ) (τ : Perm V) (j : Fin (k + 1)) : Perm V := if j = Fin.last k then τ else 1

/-- From each block to the next one by the bijections, and from the last to the first by `τ`. -/
def wreath (k : ℕ) (τ : Perm V) : Perm (V × Fin (k + 1)) where
  toFun w := (step k τ w.2 w.1, w.2 + 1)
  invFun w := ((step k τ (w.2 - 1)).symm w.1, w.2 - 1)
  left_inv w := by simp
  right_inv w := by simp

lemma wreath_pow (τ : Perm V) (x : V) (j : ℕ) (hj : j ≤ k) :
    (wreath k τ ^ j) (x, 0) = (x, (j : Fin (k + 1))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ((j : Fin (k + 1))) ≠ Fin.last k := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_cast_of_lt (by omega), Fin.val_last] at this
      omega
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    simp [wreath, step, h]

lemma wreath_return (τ : Perm V) (x : V) : (wreath k τ ^ (k + 1)) (x, 0) = (τ x, 0) := by
  rw [pow_succ', Perm.mul_apply, wreath_pow τ x k le_rfl]
  simp [wreath, step, Fin.natCast_eq_last]

lemma data_surjective : Function.Surjective
    fun p : Σ z : Turning G k U, V ≃ {x // z.place x = 0} => p.1.data p.2 := by
  rintro ⟨e, ⟨⟨τ, b⟩, hb⟩⟩
  have hb : G.map τ b = b := hb
  let block (j : Fin (k + 1)) : V ≃ {y // (e.symm y).2 = j} :=
    ⟨fun x => ⟨e (x, j), by simp⟩, fun y => (e.symm y).1, fun x => by simp, fun y => by
      apply Subtype.ext
      rw [← Equiv.eq_symm_apply]
      exact Prod.ext rfl y.2.symm⟩
  let s : (fam G (Fin (k + 1))).Str U := ⟨fun y => (e.symm y).2, fun j => G.map (block j) b⟩
  let σ : Perm U := e.permCongr (wreath k τ)
  have hσ (w) : σ (e w) = e (wreath k τ w) := by simp [σ, Equiv.permCongr_apply]
  have hσ' (j : ℕ) (w) : (σ ^ j) (e w) = e ((wreath k τ ^ j) w) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, hσ]
  have str (j) : Same (fun x => e (x, j)) Subtype.val b (s.2 j) := same_map (block j) fun _ => rfl
  have fix : relabelFun (finRotate (k + 1)) ((fam G (Fin (k + 1))).map σ s) = s := by
    refine fam_ext (funext fun y => ?_) fun j => ?_
    · obtain ⟨w, rfl⟩ := e.surjective y
      obtain ⟨w, rfl⟩ := (wreath k τ).surjective w
      change finRotate (k + 1) (e.symm (σ.symm (e (wreath k τ w)))).2 = _
      rw [← hσ, Equiv.symm_apply_apply, Equiv.symm_apply_apply, finRotate_apply, hσ]
      simp [s, wreath]
    · refine (relabel_same _ _ j).symm.trans ((fam_map σ s _).symm.trans
        (((str _).comp σ).symm.trans (Same.trans ?_ (str j))))
      rw [finRotate_symm_apply]
      refine ⟨step k τ (j - 1), fun x => ?_, ?_⟩
      · simp [hσ, wreath]
      · unfold step
        split_ifs
        exacts [hb, G.map_id _]
  refine ⟨⟨⟨(σ, s), fix⟩, block 0⟩, Prod.ext (Equiv.ext fun w => ?_)
    (Subtype.ext (Prod.ext (Equiv.ext fun x => ?_) (G.map_symm_map _ _)))⟩
  · change (σ ^ (w.2 : ℕ)) (e (w.1, 0)) = e w
    rw [hσ', wreath_pow τ _ _ (by omega), Fin.cast_val_eq_self]
  · refine (block 0).injective (Subtype.ext ?_)
    refine (Turning.ret_apply (⟨(σ, s), fix⟩ : Turning G k U) (block 0) x).trans ?_
    change (σ ^ (k + 1)) (e (x, 0)) = e (τ x, 0)
    rw [hσ', wreath_return]

/-- The number of cycles of blocks, `k + 1` as a positive number. -/
abbrev size (k : ℕ) : ℕ+ := k.succPNat

/-- `m!` times the sum over the lists with `k + 1` blocks of size `m` that `σ` turns is
`((k + 1) m)!` times the sum over the pairs of a return map `τ` and a fixed structure, where a
cycle of `τ` of length `i` counts with the length `(k + 1) i`. -/
lemma total_turning (g : ℕ+ → R) (m : ℕ) (hU : Nat.card U = (k + 1) * m) :
    (m.factorial : R) *
      total (fixedWeight (fam G (Fin (k + 1))) (relabel (finRotate (k + 1))) g) U =
        ((Nat.card U).factorial : R) *
          total (fixedWeight G (Iso.refl G) fun i => g (size k * i)) (Fin m) := by
  classical
  have size_block (z : Turning G k U) : Nat.card {x // z.place x = 0} = m := by
    have := Nat.card_congr (Equiv.ofBijective _ (z.spread (Equiv.refl _)))
    rw [Nat.card_prod, Nat.card_fin, hU, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) this
  let w := fixedWeight G (Iso.refl G) fun i => g (size k * i)
  have key := finsum_eq_of_bijective (M := R)
    (f := fun p : Σ z : Turning G k U, Fin m ≃ {x // z.place x = 0} => cycleProd g p.1.perm)
    (g := fun d : (Fin m × Fin (k + 1) ≃ U) × Return G (Fin m) => 1 * w.w (Fin m) d.2)
    (fun p => p.1.data p.2) ⟨data_injective, data_surjective⟩ (fun p => by
      rw [one_mul]
      exact cycleProd_return g p.1.perm (p.1.ret p.2) (fun x => p.2 x) (size k)
        (fun x => (p.1.ret_apply p.2 x).symm) (p.1.spread p.2))
  rw [sumProd (fun _ => (1 : R)) (w.w (Fin m)), sumSigma] at key
  have := Fintype.ofFinite U
  have n₁ : ∑ᶠ _e : Fin m × Fin (k + 1) ≃ U, (1 : R) = ((Nat.card U).factorial : R) := by
    have e : Fin m × Fin (k + 1) ≃ U := (Finite.card_eq.mp (by
      rw [hU, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm])).some
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_equiv e,
      nsmul_one, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [n₁] at key
  refine Eq.trans ?_ key
  refine (mul_finsum' _ _ (Set.toFinite _)).trans ?_
  refine finsum_congr fun z : Turning G k U => ?_
  have e : Fin m ≃ {x // z.place x = 0} := 
    (Finite.card_eq.mp (by rw [Nat.card_fin]; exact (size_block z).symm)).some
  rw [finsum_eq_sum_of_fintype]
  change _ = ∑ _y : Fin m ≃ {x // z.place x = 0}, cycleProd g z.perm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv e, nsmul_eq_mul, Fintype.card_fin]
  rfl

/-- The series of `G` with `x` replaced by `x ^ K` and the lengths of the cycles multiplied
by `K`. -/
noncomputable def spreadSeries (G : Joyal) (g : ℕ+ → R) (K : ℕ+) : R⟦X⟧ := mk fun n =>
  if (K : ℕ) ∣ n then coeff (n / K) (fixedSeries G (Iso.refl G) fun i => g (K * i)) else 0

/-- Step 3. One cycle of `k + 1` blocks. -/
theorem blockSeries_rotate (g : ℕ+ → R) :
    blockSeries G (finRotate (k + 1)) g = spreadSeries G g (size k) := by
  refine (eq_series _ _ fun n => ?_).symm
  rw [spreadSeries, coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have t := total_turning (G := G) (k := k) (U := Fin ((k + 1) * m)) g m (by simp)
    have c := fact_coeff (fixedWeight G (Iso.refl G) fun i => g (size k * i)) m
    rw [← c, Nat.card_fin, mul_left_comm] at t
    have cancel (a b : R) (h : (m.factorial : R) * a = m.factorial * b) : a = b := by
      have := congrArg (invFact R m * ·) h
      simpa only [← mul_assoc, mul_comm (invFact R m) (m.factorial : R), fact_mul_invFact,
        one_mul] using this
    rw [Nat.mul_div_cancel_left _ (size k).pos]
    exact (cancel _ _ t).symm
  · have : IsEmpty (Turning G k (Fin n)) := ⟨fun z => h ⟨Nat.card {x // z.place x = 0}, by
      have := Nat.card_congr (Equiv.ofBijective _ (z.spread (Equiv.refl _)))
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm] at this
      exact this.symm⟩⟩
    rw [mul_zero]
    exact (finsum_of_isEmpty _).symm

/-! ### All cycles of blocks -/

/-- A permutation with one cycle is a rotation. -/
lemma blockSeries_transitive {I : Type} [Finite I] [Nonempty I] (ρ : Perm I)
    (h : ∀ x y, ∃ i : ℤ, (ρ ^ i) x = y) (g : ℕ+ → R) (K : ℕ+) (hK : (K : ℕ) = Nat.card I) :
    blockSeries G ρ g = spreadSeries G g K := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨k, rfl⟩ : ∃ k, K = size k := ⟨K.natPred, by simp [size]⟩
  have hk : Fintype.card I = k + 1 := by rw [← Nat.card_eq_fintype_card, ← hK]; rfl
  have cyc : ρ.IsCycleOn (Finset.univ : Finset I) :=
    ⟨by simp, fun x _ y _ => h x y⟩
  let x : I := Classical.arbitrary I
  let e : Fin (k + 1) ≃ I := Equiv.ofBijective (fun j => (ρ ^ (j : ℕ)) x) <|
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun y => by
      obtain ⟨n, hn, h⟩ := cyc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
      exact ⟨⟨n, by rwa [Finset.card_univ, hk] at hn⟩, h⟩, by simp [hk]⟩
  have he : e.permCongr (finRotate (k + 1)) = ρ := by
    ext y
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change (ρ ^ ((finRotate (k + 1) j : Fin (k + 1)) : ℕ)) x = ρ ((ρ ^ (j : ℕ)) x)
    rw [← Perm.mul_apply, ← pow_succ', coe_finRotate]
    split_ifs with hj
    · have := cyc.pow_card_apply (Finset.mem_univ x)
      rw [Finset.card_univ, hk] at this
      rw [hj, Fin.val_last, this]; rfl
    · rfl
  rw [← he, blockSeries_conj, blockSeries_rotate]

/-- Step 4. The series for the different cycles of blocks are multiplied. -/
theorem blockSeries_eq (g : ℕ+ → R) (n : ℕ) : ∀ {I : Type} [Finite I] (ρ : Perm I),
    Nat.card I = n → blockSeries G ρ g = cycleProd (spreadSeries G g) ρ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ ρ hn
  rcases isEmpty_or_nonempty I with _ | ⟨⟨x⟩⟩
  · rw [blockSeries_empty, cycleProd_empty]
  let A : Set I := {y | ∃ i : ℤ, (ρ ^ i) x = y}
  have inv (y : I) : ρ y ∈ A ↔ y ∈ A := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨-1 + i, by rw [zpow_add, Perm.mul_apply, hi]; simp⟩
    · rintro ⟨i, hi⟩
      exact ⟨1 + i, by rw [zpow_add, Perm.mul_apply, hi]; simp⟩
  let α : Perm A := ρ.subtypePerm inv
  let β : Perm (Aᶜ : Set I) := ρ.subtypePerm fun y => not_congr (inv y)
  have hα (y : A) : (α y : I) = ρ y := rfl
  have hβ (y : (Aᶜ : Set I)) : (β y : I) = ρ y := rfl
  have : Nonempty A := ⟨⟨x, 0, rfl⟩⟩
  have trans : ∀ y z : A, ∃ i : ℤ, (α ^ i) y = z := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    refine ⟨j - i, Subtype.ext ?_⟩
    rw [semiconj_zpow (φ := Subtype.val) (σ := ρ) hα]
    change (ρ ^ (j - i)) ((ρ ^ i) x) = (ρ ^ j) x
    rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel]
  have less : Nat.card (Aᶜ : Set I) < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (x := x) fun h => h ⟨0, rfl⟩
  let K : ℕ+ := ⟨Nat.card A, Nat.card_pos⟩
  rw [blockSeries_split A ρ α β hα hβ, cycleProd_split _ ρ A α β hα hβ,
    blockSeries_transitive α trans g K rfl, cycleProd_transitive _ α trans K rfl, ih _ less β rfl]

end Arche.Lessons.Species.BlockCycles
