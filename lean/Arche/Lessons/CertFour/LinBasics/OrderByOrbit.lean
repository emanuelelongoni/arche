import Arche.Lessons.CertFour.LinBasics.RegularAction

namespace Arche.Lessons.CertFour.LinBasics.OrderByOrbit

open Matrix Module MulAction Shared

variable {F : Type*} [Field F] {n : ℕ}

/-- The non-zero vectors of `F^n`. -/
abbrev Nonzero (F : Type*) [Field F] (n : ℕ) := {v : Fin n → F // v ≠ 0}

/-- `GL_n(F)` acts on the non-zero vectors by `g · v = g v`. -/
instance action : MulAction (GL (Fin n) F) (Nonzero F n) where
  smul g v := ⟨g.val *ᵥ v.1, fun h => v.2 (mulVec_injective g (h.trans (mulVec_zero _).symm))⟩
  one_smul v := Subtype.ext (one_mulVec v.1)
  mul_smul g h v := Subtype.ext (mulVec_mulVec v.1 g.val h.val).symm

/-- The first standard basis vector. -/
def e (F : Type*) [Field F] (n : ℕ) : Nonzero F (n + 1) :=
  ⟨Pi.single 0 1, fun h => one_ne_zero (α := F)
    ((Pi.single_eq_same (M := fun _ : Fin (n + 1) => F) 0 1).symm.trans (congrFun h 0))⟩

/-- The orbit of `e₁` is everything: a non-zero vector is an independent 1-tuple. -/
theorem orbit_e : orbit (GL (Fin (n + 1)) F) (e F n) = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  have tuple (w : Nonzero F (n + 1)) : LinearIndependent F (fun _ : Fin 1 => w.1) :=
    LinearIndependent.of_subsingleton 0 w.2
  obtain ⟨g, hg⟩ := RegularAction.tuples_transitive (by omega)
    (⟨_, tuple (e F n)⟩ : Tuples F (n + 1) 1) ⟨_, tuple v⟩
  exact ⟨g, Subtype.ext (congrFun (congrArg Subtype.val hg) 0)⟩

/-- The block matrix with first row `(1, b)`, and below it a zero column and `A`. -/
def block (b : Fin n → F) (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  of (Fin.cons (Fin.cons 1 b) fun i => Fin.cons 0 (A i))

/-- Expansion along the first column. -/
theorem det_block (b : Fin n → F) (A : Matrix (Fin n) (Fin n) F) : (block b A).det = A.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have zero : ∀ i : Fin n, block b A i.succ 0 = 0 := fun i => rfl
  have first : block b A 0 0 = 1 := rfl
  have minor : (block b A).submatrix (Fin.succAbove 0) Fin.succ = A := by
    ext i j
    rfl
  rw [first, minor]
  simp only [zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  simp

theorem mem_stabilizer (g : GL (Fin (n + 1)) F) :
    g ∈ stabilizer (GL (Fin (n + 1)) F) (e F n) ↔
      g.val 0 0 = 1 ∧ ∀ i : Fin n, g.val i.succ 0 = 0 := by
  have col : g.val *ᵥ Pi.single 0 1 = g.val.col 0 := RegularAction.mulVec_e _ _
  rw [mem_stabilizer_iff]
  constructor
  · intro h
    have h' : g.val.col 0 = Pi.single 0 1 := col.symm.trans (congrArg Subtype.val h)
    exact ⟨(congrFun h' 0).trans (Pi.single_eq_same _ _),
      fun i => (congrFun h' i.succ).trans (Pi.single_eq_of_ne (Fin.succ_ne_zero i) _)⟩
  · rintro ⟨h, h'⟩
    refine Subtype.ext (col.trans (funext fun i => ?_))
    change g.val i 0 = (Pi.single 0 1 : Fin (n + 1) → F) i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h.trans (Pi.single_eq_same (M := fun _ => F) _ _).symm
    · exact (h' i).trans (Pi.single_eq_of_ne (M := fun _ => F) (Fin.succ_ne_zero i) _).symm

/-- A matrix in the stabiliser has the block form. -/
theorem eq_block (g : GL (Fin (n + 1)) F) (h : g ∈ stabilizer (GL (Fin (n + 1)) F) (e F n)) :
    g.val = block (fun j => g.val 0 j.succ) (g.val.submatrix Fin.succ Fin.succ) := by
  obtain ⟨h, h'⟩ := (mem_stabilizer g).mp h
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h
  · rfl
  · exact h' i
  · rfl

/-- The stabiliser: an arbitrary row and a matrix in `GL_n(F)`. -/
noncomputable def stab :
    stabilizer (GL (Fin (n + 1)) F) (e F n) ≃ (Fin n → F) × GL (Fin n) F where
  toFun g := ⟨fun j => g.1.val 0 j.succ,
    GeneralLinearGroup.mkOfDetNeZero (g.1.val.submatrix Fin.succ Fin.succ) (by
      have := g.1.det_ne_zero
      rwa [eq_block g.1 g.2, det_block] at this)⟩
  invFun p := ⟨GeneralLinearGroup.mkOfDetNeZero (block p.1 p.2.val) (by
      rw [det_block]; exact p.2.det_ne_zero), (mem_stabilizer _).mpr ⟨rfl, fun _ => rfl⟩⟩
  left_inv g := Subtype.ext (Units.ext (eq_block g.1 g.2).symm)
  right_inv p := Prod.ext rfl (Units.ext rfl)

/-- Orbit and stabiliser: `|GL_{n+1}| = (q^(n+1) - 1) q^n |GL_n|`. -/
theorem step [Finite F] : Nat.card (GL (Fin (n + 1)) F) =
    (Nat.card F ^ (n + 1) - 1) * (Nat.card F ^ n * Nat.card (GL (Fin n) F)) := by
  have index : (stabilizer (GL (Fin (n + 1)) F) (e F n)).index = Nat.card F ^ (n + 1) - 1 := by
    rw [index_stabilizer, orbit_e, Set.ncard_univ]
    have h := Set.ncard_add_ncard_compl ({0} : Set (Fin (n + 1) → F))
    rw [Set.ncard_singleton, Nat.card_fun, Nat.card_fin] at h
    change (({0} : Set (Fin (n + 1) → F))ᶜ).ncard = _
    omega
  rw [← Subgroup.card_mul_index (stabilizer (GL (Fin (n + 1)) F) (e F n)), index,
    Nat.card_congr stab, Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm]

/-- grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors.

The same statement `OrderOfGL F n`, for `n ≥ 1`, by induction on `n`. -/
theorem order (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 1 ≤ n) : OrderOfGL F n := by
  have second : Nat.card (GL (Fin n) F) =
      Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (Nat.card F ^ i - 1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      -- `GL_1(F) = F^*`
      have det : Function.Bijective (GeneralLinearGroup.det : GL (Fin 1) F → Fˣ) := by
        refine ⟨fun A B h => ?_, GeneralLinearGroup.det_surjective⟩
        have h' : A.val.det = B.val.det := congrArg Units.val h
        rw [det_fin_one, det_fin_one] at h'
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact h'
      rw [Nat.card_congr (Equiv.ofBijective _ det), Nat.card_units]
      simp
    | succ n hn ih =>
      rw [step, ih, Finset.prod_Icc_succ_top (by omega), Nat.triangle_succ, pow_add]
      ring
  exact order_of_first (second.trans (second_form _ n).symm)

end Arche.Lessons.CertFour.LinBasics.OrderByOrbit
