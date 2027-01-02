import Arche.Lessons.CertFour.AbFinite.Shared

/-! The existence half of the invariant factor theorem, by collecting prime powers
(grp.abelian.invariant-factors.proof-collect-prime-powers), and the size of `G[n]` in a product of
cyclic groups (grp.abelian.size-of-killed-subgroup). Auxiliary for the proofs that cite them. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.InvariantFactors

open Subgroup Shared

universe u

/-- The cyclic group `C_n`, written multiplicatively. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- Split off the last factor. -/
theorem snoc_equiv {r : ℕ} (d : Fin r → ℕ) (D : ℕ) (d' : Fin (r + 1) → ℕ)
    (h : ∀ i, d' (Fin.castSucc i) = d i) (hl : d' (Fin.last r) = D) :
    Nonempty (((∀ i, C (d i)) × C D) ≃* ∀ i, C (d' i)) := by
  obtain rfl : (fun i => d' (Fin.castSucc i)) = d := funext h
  subst hl
  let f : (∀ i, C (d' i)) →* (∀ i : Fin r, C (d' i.castSucc)) × C (d' (Fin.last r)) :=
    { toFun := fun x => (fun i => x i.castSucc, x (Fin.last r))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(MulEquiv.ofBijective f ⟨fun x y e => ?_, fun y => ?_⟩).symm⟩
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd e
    · exact congrFun (congrArg Prod.fst e) j
  · refine ⟨Fin.snoc (α := fun i => C (d' i)) y.1 y.2, Prod.ext (funext fun i => ?_) ?_⟩
    · exact Fin.snoc_castSucc (α := fun i => C (d' i)) _ _ i
    · exact Fin.snoc_last (α := fun i => C (d' i)) _ _

/-- Separate the factors with a property from the others. -/
def split_pi {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι → ℕ) :
    (∀ i, C (n i)) ≃* (∀ i : {i // T i}, C (n i)) × (∀ i : {i // ¬ T i}, C (n i)) :=
  { Equiv.piEquivPiSubtypeProd T (fun i => C (n i)) with map_mul' := fun _ _ => rfl }

/-- Chinese remainder theorem. -/
theorem crt {ι : Type} [Fintype ι] (n : ι → ℕ) (h : Pairwise fun i j => Nat.Coprime (n i) (n j)) :
    Nonempty ((∀ i, C (n i)) ≃* C (∏ i, n i)) :=
  ⟨((AddEquiv.toMultiplicative (ZMod.prodEquivPi n h).toAddEquiv).trans
    (MulEquiv.piMultiplicative _)).symm⟩

/-- Collect the prime powers: the largest power of each prime makes the last factor `D`, and the
remaining ones, fewer in number, make a chain whose members divide `D`. -/
theorem collect (N : ℕ) : ∀ (ι : Type) [Fintype ι] (p e : ι → ℕ), Fintype.card ι = N →
    (∀ i, (p i).Prime) → (∀ i, e i ≠ 0) →
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      (∀ M, (∀ i, p i ^ e i ∣ M) → ∀ j, d j ∣ M) ∧
      Nonempty ((∀ i, C (p i ^ e i)) ≃* ∀ j, C (d j)) := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ι _ p e hN hp he
    rcases isEmpty_or_nonempty ι with emp | ne
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ j => j.elim0, ⟨?_⟩⟩
      exact { toFun := fun _ i => i.elim0, invFun := fun _ i => (emp.false i).elim
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => funext fun i => i.elim0
              map_mul' := fun _ _ => funext fun i => i.elim0 }
    · -- for each prime an index with the largest exponent
      have best (q : ℕ) : ∃ i, (∃ j, p j = q) → p i = q ∧ ∀ j, p j = q → e j ≤ e i := by
        by_cases h : ∃ j, p j = q
        · have : Nonempty {j // p j = q} := ⟨⟨h.choose, h.choose_spec⟩⟩
          obtain ⟨i, hi⟩ := Finite.exists_max fun j : {j // p j = q} => e j
          exact ⟨i, fun _ => ⟨i.2, fun j hj => hi ⟨j, hj⟩⟩⟩
        · exact ⟨Classical.arbitrary ι, fun h' => absurd h' h⟩
      choose g hg using best
      have g1 (i : ι) : p (g (p i)) = p i := (hg _ ⟨i, rfl⟩).1
      have g2 (i : ι) : e i ≤ e (g (p i)) := (hg _ ⟨i, rfl⟩).2 i rfl
      let T : ι → Prop := fun i => g (p i) = i
      have inT (i : ι) : T (g (p i)) := by change g (p (g (p i))) = g (p i); rw [g1]
      let D := ∏ t : {i // T i}, p t ^ e t
      have cop : Pairwise fun s t : {i // T i} => Nat.Coprime (p s ^ e s) (p t ^ e t) := by
        intro s t hst
        refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp _) (hp _)).mpr fun h => hst ?_)
        apply Subtype.ext
        rw [← s.2, ← t.2]
        exact congrArg g h
      have divD (i : ι) : p i ^ e i ∣ D := by
        refine (pow_dvd_pow _ (g2 i)).trans ?_
        have := Finset.dvd_prod_of_mem (fun t : {i // T i} => p t ^ e t)
          (Finset.mem_univ ⟨g (p i), inT i⟩)
        simpa only [g1] using this
      have Dpos : 1 < D := by
        obtain ⟨i⟩ := ne
        have h0 : 0 < D := Finset.prod_pos fun t _ => pow_pos (hp _).pos _
        exact (Nat.one_lt_pow (he i) (hp i).one_lt).trans_le (Nat.le_of_dvd h0 (divD i))
      have fewer : Fintype.card {i // ¬ T i} < N := by
        rw [← hN]
        obtain ⟨i⟩ := ne
        exact Fintype.card_subtype_lt (x := g (p i)) (not_not.mpr (inT i))
      obtain ⟨r, d, d1, chain, common, ⟨iso⟩⟩ := ih _ fewer {i // ¬ T i} (fun i => p i)
        (fun i => e i) rfl (fun i => hp i) (fun i => he i)
      obtain ⟨c⟩ := crt (fun t : {i // T i} => p t ^ e t) cop
      let d' : Fin (r + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) d D
      have dc (i : Fin r) : d' i.castSucc = d i := Fin.snoc_castSucc (α := fun _ => ℕ) _ _ i
      have dl : d' (Fin.last r) = D := Fin.snoc_last (α := fun _ => ℕ) _ _
      obtain ⟨s⟩ := snoc_equiv d D d' dc dl
      refine ⟨r + 1, d', fun i => ?_, fun i j => ?_, fun M hM j => ?_,
        ⟨((split_pi T _).trans (MulEquiv.prodComm)).trans ((iso.prodCongr c).trans s)⟩⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [dl]; exact Dpos
        · rw [dc]; exact d1 j
      · refine Fin.lastCases (fun _ => ?_) (fun j' => ?_) j
        · refine Fin.lastCases dvd_rfl (fun i' => ?_) i
          rw [dl, dc]
          exact common D (fun k => divD k) i'
        · refine Fin.lastCases (fun h => ?_) (fun i' h => ?_) i
          · exact absurd h (not_le.mpr (Fin.castSucc_lt_last j'))
          · rw [dc, dc]; exact chain _ _ (Fin.castSucc_le_castSucc_iff.mp h)
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [dl]
          exact Fintype.prod_dvd_of_isRelPrime
            (fun s t h => Nat.coprime_iff_isRelPrime.mp (cop h)) fun t => hM t
        · rw [dc]; exact common M (fun k => hM k) j'

/-- Existence of invariant factors: `G ≅ C_{d 0} × ⋯ × C_{d (r-1)}` with `1 < d 0 ∣ d 1 ∣ ⋯`. -/
theorem exists_chain (G : Type u) [CommGroup G] [Finite G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃* ∀ i, C (d i)) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  have iso' : G ≃* ∀ i, C (p i ^ e i) :=
    MulEquiv.toAdditive.symm (iso.trans ((DirectSum.addEquivProd _).trans
      (MulEquiv.piMultiplicative _).toAdditiveRight))
  -- drop the factors of order `1`
  let S := split_pi (fun i => e i ≠ 0) (fun i => p i ^ e i)
  have triv : Subsingleton (∀ i : {i // ¬ e i ≠ 0}, C (p i ^ e i)) := by
    refine ⟨fun x y => funext fun i => ?_⟩
    have h : p i ^ e i = 1 := by rw [not_not.mp i.2, pow_zero]
    have : Subsingleton (C (p i ^ e i)) := by
      rw [h]; exact inferInstanceAs (Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  have uniq : Unique (∀ i : {i // ¬ e i ≠ 0}, C (p i ^ e i)) := uniqueOfSubsingleton 1
  obtain ⟨r, d, h1, chain, _, ⟨c⟩⟩ := collect _ {i // e i ≠ 0} (fun i => p i) (fun i => e i) rfl
    (fun i => hp i) (fun i => i.2)
  exact ⟨r, d, h1, chain, ⟨iso'.trans (S.trans (MulEquiv.prodUnique.trans c))⟩⟩

/-- `|C_{n 1} × ⋯ × C_{n s}[k]| = ∏ gcd (n i, k)`. -/
theorem card_killed_pi {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, n i ≠ 0) (k : ℕ) :
    Nat.card (killed (∀ i, C (n i)) k) = ∏ i, (n i).gcd k := by
  have fin (i : Fin r) : Finite (C (n i)) := by
    have : NeZero (n i) := ⟨hn i⟩
    exact inferInstanceAs (Finite (ZMod (n i)))
  let f : killed (∀ i, C (n i)) k ≃ ∀ i, killed (C (n i)) k :=
    { toFun := fun x i => ⟨x.1 i, mem_killed.mpr (congrFun (mem_killed.mp x.2) i)⟩
      invFun := fun y => ⟨fun i => y i, mem_killed.mpr (funext fun i => mem_killed.mp (y i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : Nat.card (killed (C (n i)) k) = (Nat.card (C (n i))).gcd k :=
    IsCyclic.card_powMonoidHom_ker _ k
  rw [h]
  exact congrArg (Nat.gcd · k) (Nat.card_zmod (n i))

end Arche.Lessons.CertFour.AbFinite.InvariantFactors
