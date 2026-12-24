import Arche.Lessons.First.W2Closure.Models
import Arche.Lessons.First.W2Structures.Clock
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.MinimalAxioms

/-! # The laws of the turns of a square

Atom: `alg.closure.eg-order-four`. Abelian groups are algebras with the symbols `+`, `-`, `0`
(`abAlg`), and the variables are `x₀, x₁, …`. The steps are carried out for `ℤ/n` with a term for
`n x`, and used for `n = 4` and `n = 2`. -/

namespace Arche.Lessons.First.W2Closure.OrderFour
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abSig abAlg AbSym)
open Arche.Lessons.First.W2Structures.Clock (abHom)
open Arche.Lessons.First.W2Laws.Derivation (Derives sound complete)
open Arche.Lessons.First.W2Laws.Preserved (holds_prod holds_image)
open Arche.Lessons.First.W2Closure.Models hiding Mod
universe u

/-! ## Terms and laws -/

abbrev Tm := Term abSig ℕ
def x (i : ℕ) : Tm := .var i
def add (p q : Tm) : Tm := .app .add ![p, q]
def neg (p : Tm) : Tm := .app .neg ![p]
def zero : Tm := .app .zero Fin.elim0

/-- The identities of abelian groups. -/
def abLaws : Set (Tm × Tm) :=
  {(add (add (x 0) (x 1)) (x 2), add (x 0) (add (x 1) (x 2))), (add (x 0) (x 1), add (x 1) (x 0)),
   (add zero (x 0), x 0), (add (neg (x 0)) (x 0), zero)}

/-- The term `x + x + x + x`. -/
def fourX : Tm := add (add (add (x 0) (x 0)) (x 0)) (x 0)
/-- The term `x + x`. -/
def twoX : Tm := add (x 0) (x 0)

/-- The identities of abelian groups and `t ≈ 0`. -/
def laws (t : Tm) : Set (Tm × Tm) := insert (t, zero) abLaws

/-- A group with the operations `+`, `-`, `0`, abelian or not, as an algebra. -/
def grpAlg (G : Type u) [AddGroup G] : Alg.{0,u} abSig where
  carrier := G
  op
    | .zero, _ => (0 : G)
    | .neg, a => -(show G from a (0 : Fin 1))
    | .add, a => (show G from a (0 : Fin 2)) + (show G from a (1 : Fin 2))

/-- The value of a term in an abelian group. -/
def val {G : Type u} [AddCommGroup G] (a : ℕ → G) (t : Tm) : G := value (A := abAlg G) a t

section
variable {G : Type u} [AddCommGroup G] (a : ℕ → G)
lemma val_x (i : ℕ) : val a (x i) = a i := rfl
lemma val_add (p q : Tm) : val a (add p q) = val a p + val a q := rfl
lemma val_neg (p : Tm) : val a (neg p) = -val a p := rfl
lemma val_zero : val a zero = 0 := rfl
end

/-- The term `t` has the meaning `n x`. -/
def Means (t : Tm) (n : ℕ) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (a : ℕ → G), val a t = n • a 0

lemma four_means : Means.{u} fourX 4 := fun G _ a => by
  simp only [fourX, val_add, val_x]; abel
lemma two_means : Means.{u} twoX 2 := fun G _ a => by
  simp only [twoX, val_add, val_x]; abel

/-! ## The models of the laws -/

lemma holds_laws {G : Type u} [AddCommGroup G] {t : Tm} {n : ℕ} (ht : Means.{u} t n)
    (h : ∀ g : G, n • g = 0) : abAlg G ∈ Models.Mod (laws t) := by
  rintro e (rfl | rfl | rfl | rfl | rfl) <;> intro a
  · exact (ht G a).trans (h _)
  · exact add_assoc (G := G) _ _ _
  · exact add_comm (G := G) _ _
  · exact zero_add (M := G) _
  · exact neg_add_cancel (G := G) _

/-- The algebras in which the identities of abelian groups hold are the abelian groups. -/
lemma group_of_laws {A : Alg.{0,u} abSig} (h : A ∈ Models.Mod abLaws) :
    ∃ (G : Type u) (_ : AddCommGroup G), A = abAlg G := by
  let G := A.carrier
  let _ : Add G := ⟨fun p q => A.op .add ![p, q]⟩
  let _ : Neg G := ⟨fun p => A.op .neg ![p]⟩
  let _ : Zero G := ⟨A.op .zero Fin.elim0⟩
  have vadd (a : ℕ → A) (p q : Tm) : value a (add p q) = (value a p : G) + (value a q : G) :=
    congrArg (A.op .add) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  have vneg (a : ℕ → A) (p : Tm) : value a (neg p) = -(value a p : G) :=
    congrArg (A.op .neg) (funext (Fin.forall_fin_one.mpr rfl))
  have vzero (a : ℕ → A) : value a zero = (0 : G) :=
    congrArg (A.op .zero) (funext fun i : Fin 0 => i.elim0)
  simp only [Models.Mod, Set.mem_ofPred_eq, abLaws, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Holds, vadd, vneg, vzero] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  let list (p q r : G) : ℕ → G := fun i => if i = 0 then p else if i = 1 then q else r
  let _ : AddCommGroup G := { AddGroup.ofLeftAxioms (fun p q r : G => h1 (list p q r))
    (fun p => h3 fun _ => p) (fun p => h4 fun _ => p) with
    add_comm := fun p q => h2 (list p q q) }
  refine ⟨G, inferInstance, congrArg (Alg.mk G) (funext fun c => funext fun a => ?_)⟩
  match c with
  | .zero => exact congrArg (A.op .zero) (funext fun i : Fin 0 => i.elim0)
  | .neg => exact congrArg (A.op .neg) (funext (Fin.forall_fin_one.mpr rfl))
  | .add => exact congrArg (A.op .add) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

/-- The models of the laws of abelian groups and `n x ≈ 0`. -/
lemma mem_laws_iff {t : Tm} {n : ℕ} (ht : Means.{u} t n) (A : Alg.{0,u} abSig) :
    A ∈ Models.Mod (laws t) ↔
      ∃ (G : Type u) (_ : AddCommGroup G), A = abAlg G ∧ ∀ g : G, n • g = 0 := by
  constructor
  · intro h
    obtain ⟨G, _, rfl⟩ := group_of_laws fun e he => h e (.inr he)
    exact ⟨G, _, rfl, fun g => (ht G fun _ => g).symm.trans (h (t, zero) (.inl rfl) fun _ => g)⟩
  · rintro ⟨G, _, rfl, h⟩
    exact holds_laws ht h

/-! ## The form `m₁ x₁ + ⋯ + mₙ xₙ` -/

/-- The integers `mᵢ` that belong to a term: its value at the unit vectors. -/
noncomputable def coef (t : Tm) : ℕ →₀ ℤ := val (fun i => Finsupp.single i 1) t

/-- The value of a term is `∑ mᵢ aᵢ`. -/
lemma val_eq {G : Type u} [AddCommGroup G] (a : ℕ → G) (t : Tm) :
    val a t = (coef t).sum fun i m => m • a i := by
  -- the homomorphism that sends the `i`-th unit vector to `aᵢ`
  let f : (ℕ →₀ ℤ) →+ G := Finsupp.liftAddHom fun i => zmultiplesHom G (a i)
  have e : (fun i => f (Finsupp.single i 1)) = a := funext fun i => by
    simp only [f, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  have h : f (coef t) = val (fun i => f (Finsupp.single i 1)) t := (abHom f).map_value _ t
  rw [e] at h
  exact h.symm

/-- The term `n p` for a natural number `n`. -/
def natT (p : Tm) : ℕ → Tm
  | 0 => zero
  | n + 1 => add (natT p n) p

/-- The term `m p` for an integer `m`. -/
def intT (p : Tm) : ℤ → Tm
  | .ofNat n => natT p n
  | .negSucc n => neg (natT p (n + 1))

/-- The term `m₁ x₁ + ⋯ + mₙ xₙ` for a list of pairs `(mᵢ, xᵢ)`. -/
def lin : List (ℤ × ℕ) → Tm
  | [] => zero
  | p :: l => add (intT (x p.2) p.1) (lin l)

lemma val_lin {G : Type u} [AddCommGroup G] (a : ℕ → G) (l : List (ℤ × ℕ)) :
    val a (lin l) = (l.map fun p => p.1 • a p.2).sum := by
  have nat (p : Tm) (n : ℕ) : val a (natT p n) = n • val a p := by
    induction n with
    | zero => rw [zero_smul]; rfl
    | succ n ih => rw [natT, val_add, ih, succ_nsmul]
  have int (p : Tm) (m : ℤ) : val a (intT p m) = m • val a p := by
    cases m with
    | ofNat n => rw [intT, nat, Int.ofNat_eq_natCast, natCast_zsmul]
    | negSucc n => rw [intT, val_neg, nat, negSucc_zsmul]
  induction l with
  | nil => rfl
  | cons p l ih => rw [lin, val_add, int, ih, val_x, List.map_cons, List.sum_cons]

/-- By the identities of abelian groups each term can be brought to the form `m₁ x₁ + ⋯ + mₙ xₙ`
with different variables. -/
lemma normal_form (t : Tm) :
    ∃ l : List (ℤ × ℕ), (l.map Prod.snd).Nodup ∧ Derives abLaws t (lin l) := by
  refine ⟨(coef t).support.toList.map fun i => (coef t i, i), ?_, complete fun A hA => ?_⟩
  · rw [List.map_map]
    exact ((List.map_id _).symm ▸ (coef t).support.nodup_toList :
      ((coef t).support.toList.map id).Nodup)
  · obtain ⟨G, _, rfl⟩ := group_of_laws fun e he => hA e.1 e.2 he
    intro (a : ℕ → G)
    change val a t = val a _
    rw [val_eq, val_lin, List.map_map]
    exact (Finset.sum_map_toList _ _).symm

/-! ## Which laws hold -/

/-- Insert `1` for `xᵢ` and `0` for the other variables: the value is `mᵢ`. -/
lemma val_unit (n : ℕ) (t : Tm) (i : ℕ) : val (Pi.single i (1 : ZMod n)) t = (coef t i : ZMod n) := by
  rw [val_eq, Finsupp.sum, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, zsmul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_smul]

/-- If an identity holds in `ℤ/n`, then `n` divides the coefficients of the difference. -/
lemma dvd_of_holds {n : ℕ} {t t' : Tm} (h : Holds (abAlg (ZMod n)) t t') (i : ℕ) :
    (n : ℤ) ∣ (coef t - coef t') i := by
  have e : val (Pi.single i (1 : ZMod n)) t = val (Pi.single i (1 : ZMod n)) t' := h _
  rw [val_unit, val_unit, ← sub_eq_zero, ← Int.cast_sub] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp e

/-- Then the identity holds in all abelian groups with `n x = 0`. -/
lemma holds_of_dvd {n : ℕ} {t t' : Tm} (h : ∀ i, (n : ℤ) ∣ (coef t - coef t') i) {G : Type u}
    [AddCommGroup G] (hG : ∀ g : G, n • g = 0) : Holds (abAlg G) t t' := by
  intro (a : ℕ → G)
  change val a t = val a t'
  -- everything on one side
  rw [← sub_eq_zero, val_eq, val_eq,
    ← Finsupp.sum_sub_index (h := fun i m => m • a i) fun i m m' => sub_smul m m' (a i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := h i
  change (coef t - coef t') i • a i = 0
  rw [hc, mul_comm, mul_smul, natCast_zsmul, hG, smul_zero]

lemma zmod_mul (n : ℕ) (g : ZMod n) : n • g = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The identities that hold in `ℤ/n` are those that follow from the laws. -/
lemma holds_iff {t : Tm} {n : ℕ} (ht : Means.{0} t n) (p q : Tm) :
    Holds (abAlg (ZMod n)) p q ↔ Derives (laws t) p q := by
  constructor
  · refine fun h => complete fun A hA => ?_
    obtain ⟨G, _, rfl, hG⟩ := (mem_laws_iff ht A).mp fun e he => hA e.1 e.2 he
    exact holds_of_dvd (dvd_of_holds h) hG
  · exact fun h => sound h fun _ _ m => holds_laws ht (zmod_mul n) _ m

/-! ## Which groups satisfy them -/

/-- The class of the algebras in which all identities of `ℤ/n` hold. -/
def Satisfying (n : ℕ) : Set (Alg.{0,u} abSig) := Models.Mod (Ident ℕ {abAlg (ZMod n)})

lemma mem_ident {n : ℕ} {e : Tm × Tm} :
    e ∈ Ident ℕ {abAlg (ZMod n)} ↔ Holds (abAlg (ZMod n)) e.1 e.2 :=
  ⟨fun h => h _ rfl, by rintro h _ rfl; exact h⟩

lemma satisfying_eq {t : Tm} {n : ℕ} (ht : Means.{0} t n) :
    Satisfying.{u} n = Models.Mod (laws t) := by
  refine Set.Subset.antisymm (fun A hA e he => ?_) fun A hA e he => ?_
  · exact hA e (mem_ident.mpr (holds_laws ht (zmod_mul n) e he))
  · exact sound ((holds_iff ht _ _).mp (mem_ident.mp he)) fun p q m => hA (p, q) m

/-- A group, abelian or not, satisfies all identities of `ℤ/n` exactly if it is abelian with
`n x = 0`. -/
lemma group_iff {t : Tm} {n : ℕ} (h0 : Means.{0} t n) (ht : Means.{u} t n) (G : Type u)
    [AddGroup G] : grpAlg G ∈ Satisfying n ↔
      (∀ g h : G, g + h = h + g) ∧ ∀ g : G, n • g = 0 := by
  rw [satisfying_eq h0]
  constructor
  · intro h
    have comm (g k : G) : g + k = k + g :=
      h (add (x 0) (x 1), add (x 1) (x 0)) (.inr (.inr (.inl rfl))) fun i => if i = 0 then g else k
    let _ : AddCommGroup G := { ‹AddGroup G› with add_comm := comm }
    exact ⟨comm, fun g => (ht G fun _ => g).symm.trans (h (t, zero) (.inl rfl) fun _ => g)⟩
  · rintro ⟨comm, h⟩
    let _ : AddCommGroup G := { ‹AddGroup G› with add_comm := comm }
    exact holds_laws ht h

/-- By the description of the models, each abelian group with `n x = 0` is an image of a subgroup of
a power of `ℤ/n`; and only these are. -/
lemma image_power {t : Tm} {n : ℕ} (h0 : Means.{0} t n) (ht : Means.{u} t n) (G : Type u)
    [AddCommGroup G] : (∀ g : G, n • g = 0) ↔
      ∃ (I : Type u) (H : AddSubgroup (I → ZMod n)) (f : H →+ G), Function.Surjective f := by
  constructor
  · intro h
    have mem : abAlg G ∈ Models.Mod (Ident ℕ {up.{0,0,u} (abAlg (ZMod n))}) := by
      have : abAlg G ∈ Satisfying n := satisfying_eq h0 ▸ holds_laws ht h
      exact fun e he => this e (mem_ident.mpr (holds_up.mp (he _ rfl)))
    obtain ⟨I, B, hB, U, f, hf⟩ := image_of_mem_mod.{0,u,0} mem
    obtain rfl : B = fun _ => up (abAlg (ZMod n)) := funext hB
    let lft (v : I → ZMod n) : prod fun _ : I => up.{0,0,u} (abAlg (ZMod n)) := fun i => ⟨v i⟩
    let H : AddSubgroup (I → ZMod n) :=
      { carrier := {v | lft v ∈ U.set}
        zero_mem' := U.closed .zero Fin.elim0 fun i => i.elim0
        add_mem' := fun {v w} hv hw =>
          U.closed .add ![lft v, lft w] (Fin.forall_fin_two.mpr ⟨hv, hw⟩)
        neg_mem' := fun {v} hv => U.closed .neg (fun _ => lft v) fun _ => hv }
    refine ⟨I, H, AddMonoidHom.mk' (fun v => (f ⟨lft v.1, v.2⟩ : G)) fun v w => ?_, fun g => ?_⟩
    · exact f.map_op .add ![⟨lft v.1, v.2⟩, ⟨lft w.1, w.2⟩]
    · obtain ⟨⟨w, hw⟩, rfl⟩ := hf g
      exact ⟨⟨fun i => (w i).down, hw⟩, rfl⟩
  · rintro ⟨I, H, f, hf⟩ g
    obtain ⟨v, rfl⟩ := hf g
    have : n • v = 0 := Subtype.ext (funext fun i => zmod_mul n (v.1 i))
    rw [← map_nsmul, this, map_zero]

/-- `alg.closure.eg-order-four`, all three parts. `E` is `laws fourX`. -/
theorem eg_order_four :
    -- the rotations of a square, among its eight symmetries, form the group `ℤ/4`
    (∃ e : Multiplicative (ZMod 4) ≃* Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)),
      ∀ k : ZMod 4, (e (.ofAdd k) : DihedralGroup 4) = DihedralGroup.r k) ∧
    -- which laws hold
    ((∀ g h : ZMod 4, g + h = h + g) ∧ (∀ g : ZMod 4, g + g + g + g = 0) ∧
      (∀ t : Tm, ∃ l : List (ℤ × ℕ), (l.map Prod.snd).Nodup ∧ Derives abLaws t (lin l)) ∧
      ∀ t t' : Tm, Holds (abAlg (ZMod 4)) t t' ↔ Derives (laws fourX) t t') ∧
    -- which groups satisfy them
    ((∀ A : Alg.{0,u} abSig, A ∈ Satisfying 4 ↔
        ∃ (G : Type u) (_ : AddCommGroup G), A = abAlg G ∧ ∀ g : G, 4 • g = 0) ∧
      (∀ (G : Type u) [AddGroup G], grpAlg G ∈ Satisfying 4 ↔
        (∀ g h : G, g + h = h + g) ∧ ∀ g : G, 4 • g = 0) ∧
      (grpAlg (ZMod 2) ∈ Satisfying 4 ∧ grpAlg (ZMod 4 × ZMod 2) ∈ Satisfying 4 ∧
        ∀ (I : Type u) (G : I → Type u) [∀ i, AddGroup (G i)],
          (∀ i, grpAlg (G i) ∈ Satisfying 4) → grpAlg (∀ i, G i) ∈ Satisfying 4) ∧
      (grpAlg (ZMod 3) ∉ Satisfying 4 ∧ grpAlg (Additive (DihedralGroup 4)) ∉ Satisfying 4 ∧
        ¬ ∀ g h : DihedralGroup 4, g * h = h * g) ∧
      (∀ (G : Type u) [AddCommGroup G], (∀ g : G, 4 • g = 0) ↔
        ∃ (I : Type u) (H : AddSubgroup (I → ZMod 4)) (f : H →+ G), Function.Surjective f) ∧
      ∃ f : ZMod 4 →+ ZMod 2, Function.Surjective f ∧ ∀ k : ℕ, f k = k) ∧
    -- a smaller group with more laws
    (Holds (abAlg (ZMod 2)) twoX zero ∧ ¬ Holds (abAlg (ZMod 4)) twoX zero ∧
      (∀ t t' : Tm, Holds (abAlg (ZMod 2)) t t' ↔ Derives (laws twoX) t t') ∧
      (∀ A : Alg.{0,u} abSig, A ∈ Satisfying 2 ↔
        ∃ (G : Type u) (_ : AddCommGroup G), A = abAlg G ∧ ∀ g : G, 2 • g = 0) ∧
      (∀ (G : Type u) [AddGroup G], grpAlg G ∈ Satisfying 2 ↔
        (∀ g h : G, g + h = h + g) ∧ ∀ g : G, 2 • g = 0) ∧
      Ident ℕ {abAlg (ZMod 4)} ⊂ Ident ℕ {abAlg (ZMod 2)} ∧
      Satisfying.{0} 2 ⊂ Satisfying.{0} 4) := by
  have g4 (G : Type u) [AddGroup G] := group_iff four_means four_means G
  have g4' (G : Type) [AddGroup G] := group_iff four_means four_means G
  have g2 (G : Type) [AddGroup G] := group_iff two_means two_means G
  have noncomm : ¬ ∀ g h : DihedralGroup 4, g * h = h * g := by decide
  have two4 : ¬ Holds (abAlg (ZMod 4)) twoX zero := fun h =>
    absurd (h fun _ => (1 : ZMod 4)) (by decide : (1 : ZMod 4) + 1 ≠ 0)
  have two2 : Holds (abAlg (ZMod 2)) twoX zero := fun a =>
    (by decide : ∀ g : ZMod 2, g + g = 0) (a 0)
  have sub : Satisfying.{0} 2 ⊆ Satisfying.{0} 4 := by
    intro A hA
    rw [satisfying_eq two_means, mem_laws_iff two_means] at hA
    obtain ⟨G, _, rfl, h⟩ := hA
    exact (g4' G).mpr ⟨add_comm, fun g => by rw [show 4 = 2 * 2 from rfl, mul_smul, h]⟩
  refine ⟨?_, ⟨by decide, by decide, normal_form, holds_iff four_means⟩,
    ⟨fun A => by rw [satisfying_eq four_means, mem_laws_iff four_means], fun G _ => g4 G,
      ⟨(g4' _).mpr (by decide), (g4' _).mpr (by decide), fun I G _ h => ?_⟩,
      ⟨fun h => absurd ((g4' _).mp h).2 (by decide), fun h => noncomm ((g4' _).mp h).1, noncomm⟩,
      fun G _ => image_power four_means four_means G,
      (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom,
      ZMod.ringHom_surjective _, fun k => map_natCast (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) k⟩,
    two2, two4, holds_iff two_means,
    fun A => by rw [satisfying_eq two_means, mem_laws_iff two_means],
    fun G _ => group_iff two_means two_means G, ?_, ?_⟩
  · let f : Multiplicative (ZMod 4) →* DihedralGroup 4 :=
      { toFun := fun k => .r k.toAdd
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have inj : Function.Injective f := fun k l h => DihedralGroup.r.inj h
    have range : f.range = Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) := by
      ext g
      rw [Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(k.toAdd.val : ℤ), by
          rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨.ofAdd (k : ZMod 4), (DihedralGroup.r_one_zpow k).symm⟩
    exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr range), fun _ => rfl⟩
  · have h' := fun i => (g4 (G i)).mp (h i)
    exact (g4 _).mpr ⟨fun g k => funext fun i => (h' i).1 _ _, fun g => funext fun i => (h' i).2 _⟩
  · refine ⟨fun e he => mem_ident.mpr ?_, fun h =>
      two4 ((mem_ident (e := (twoX, zero))).mp (h (mem_ident.mpr two2)))⟩
    exact sub ((g2 (ZMod 2)).mpr (by decide)) e he
  · refine ⟨sub, fun h => ?_⟩
    exact absurd ((g2 (ZMod 4)).mp (h ((g4' (ZMod 4)).mpr (by decide)))).2 (by decide)

end Arche.Lessons.First.W2Closure.OrderFour
