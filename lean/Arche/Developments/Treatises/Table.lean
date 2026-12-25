import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Algebra.Group.Action.Sum

/-!
Certificates for the treatise "The same number over every point" (`table`), first part of five.

- `Table`: marks, sets that behave alike, and the thirty subgroups of the group of the cube.
- `Table2`: what holds for every group.
- `Table3`: the eleven rows, the table, and one turn at a time.
- `Table4`: the axes, the pairs of faces, the corners, and the turns of space.
- `Table5`: the statement about representations that the text takes on trust.

The turns of the cube are the orthogonal `3 × 3` matrices of integers with determinant `1`;
`Table4.real_turns` shows that these are all rotations of space that carry the cube to itself. For the
finite checks the 24 matrices are numbered (`t`), and a set of turns is a number with 24 binary digits.
-/

namespace Arche.Developments.Treatises.Table
universe u v
open MulAction Pointwise Matrix

/-- The mark of `K` in `X`: how many things of `X` are left alone by every element of `K`. -/
noncomputable def mark {G : Type*} [Group G] (K : Subgroup G) (X : Type*) [MulAction G X] : ℕ :=
  Nat.card {x : X // ∀ k ∈ K, k • x = x}

section General
variable {G : Type*} [Group G]

/-- Two sets with an action behave alike: a one-to-one correspondence that commutes with every
element of the group. -/
def Alike (G : Type*) [Group G] (X Y : Type*) [MulAction G X] [MulAction G Y] : Prop :=
  ∃ f : X ≃ Y, ∀ (g : G) (x : X), f (g • x) = g • f x

theorem Alike.symm {X Y : Type*} [MulAction G X] [MulAction G Y] (h : Alike G X Y) : Alike G Y X := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun g y => by rw [Equiv.symm_apply_eq, hf, Equiv.apply_symm_apply]⟩

theorem Alike.trans {X Y Z : Type*} [MulAction G X] [MulAction G Y] [MulAction G Z]
    (h : Alike G X Y) (k : Alike G Y Z) : Alike G X Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨f.trans g, fun a x => by simp [hf, hg]⟩

theorem Alike.mark {X Y : Type*} [MulAction G X] [MulAction G Y] (h : Alike G X Y)
    (K : Subgroup G) : mark K X = mark K Y := by
  obtain ⟨f, hf⟩ := h
  refine Nat.card_congr (f.subtypeEquiv fun x => forall₂_congr fun k _ => ?_)
  rw [← hf, f.apply_eq_iff_eq]

/-- The things in a transitive set are the cosets of the stabiliser of one of them. -/
theorem alike_cosets {X : Type*} [MulAction G X] [IsPretransitive G X] (x : X) :
    Alike G X (G ⧸ stabilizer G x) := by
  refine Alike.symm ⟨Equiv.ofBijective (ofQuotientStabilizer G x)
    ⟨injective_ofQuotientStabilizer G x, fun y => ?_⟩, fun g q => ofQuotientStabilizer_smul G x g q⟩
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  exact ⟨(g : G ⧸ _), rfl⟩

/-- The coset `gH` is left alone by `K` exactly when `K` lies in `gHg⁻¹`. -/
theorem coset_alone (K H : Subgroup G) (g : G) :
    (∀ k ∈ K, k • (g : G ⧸ H) = g) ↔ K ≤ MulAut.conj g • H := by
  refine forall₂_congr fun k _ => ?_
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAction.Quotient.smul_coe, eq_comm,
    QuotientGroup.eq]
  simp [mul_assoc]

/-- Conjugate subgroups give rows that behave alike. -/
theorem alike_of_conj (H : Subgroup G) (a : G) :
    Alike G (G ⧸ H) (G ⧸ (MulAut.conj a • H : Subgroup G)) := by
  have e : stabilizer G ((a : G) : G ⧸ H) = MulAut.conj a • H := by
    ext k
    have := coset_alone (Subgroup.zpowers k) H a
    rw [Subgroup.zpowers_le] at this
    rw [← this, mem_stabilizer_iff]
    refine ⟨fun h l hl => ?_, fun h => h k (Subgroup.mem_zpowers k)⟩
    exact (Subgroup.zpowers_le (H := stabilizer G ((a : G) : G ⧸ H))).mpr h hl
  exact e ▸ alike_cosets (G := G) ((a : G) : G ⧸ H)

theorem mark_conj (K : Subgroup G) (g : G) (X : Type*) [MulAction G X] :
    mark (MulAut.conj g • K : Subgroup G) X = mark K X := by
  refine (Nat.card_congr ((toPerm g).subtypeEquiv fun x => ?_)).symm
  constructor
  · intro h k hk
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hk
    have := h _ hk
    simp only [toPerm_apply]
    simpa [mul_smul, inv_smul_eq_iff] using this
  · intro h k hk
    have := h _ (Subgroup.smul_mem_pointwise_smul k (MulAut.conj g) K hk)
    simpa [mul_smul] using this

/-- "If two sets stand side by side, their marks are added." -/
theorem mark_sum (K : Subgroup G) (X Y : Type*) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    mark K (X ⊕ Y) = mark K X + mark K Y := by
  unfold mark
  rw [← Nat.card_sum]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeSum) (Equiv.sumCongr ?_ ?_)) <;>
  · refine Equiv.subtypeEquivRight fun x => ?_
    simp

/-- "If one takes all *pairs* of a thing here and a thing there, their marks are multiplied." -/
theorem mark_prod (K : Subgroup G) (X Y : Type*) [MulAction G X] [MulAction G Y] :
    mark K (X × Y) = mark K X * mark K Y := by
  unfold mark
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun x => ?_) (Equiv.subtypeProdEquivProd))
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
  exact ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩, fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩

/-- A set is made of a part that the group keeps and of the rest. -/
theorem alike_parts {X : Type*} [MulAction G X] (A B : SubMulAction G X)
    (h : ∀ x, x ∈ B ↔ x ∉ A) : Alike G (A ⊕ B) X := by
  classical
  exact ⟨(Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight h)).trans
    (Equiv.sumCompl (· ∈ A)), by rintro g (x | x) <;> rfl⟩

/-- The marks of a set split along a part that the group keeps. -/
theorem mark_split {X : Type*} [MulAction G X] [Finite X] (A B : SubMulAction G X)
    (h : ∀ x, x ∈ B ↔ x ∉ A) (K : Subgroup G) : mark K X = mark K A + mark K B := by
  rw [← mark_sum]
  exact (alike_parts A B h).symm.mark K

theorem alike_split {X Y : Type*} [MulAction G X] [MulAction G Y]
    (A B : SubMulAction G X) (h : ∀ x, x ∈ B ↔ x ∉ A) (C D : SubMulAction G Y)
    (k : ∀ x, x ∈ D ↔ x ∉ C) (p : Alike G A C) (q : Alike G B D) : Alike G X Y := by
  refine (alike_parts A B h).symm.trans (Alike.trans ?_ (alike_parts C D k))
  obtain ⟨f, hf⟩ := p
  obtain ⟨g, hg⟩ := q
  exact ⟨Equiv.sumCongr f g, by rintro a (x | x) <;> simp [hf, hg]⟩

/-- The orbit of `x`, as a part that the group keeps. -/
def orb {X : Type*} [MulAction G X] (x : X) : SubMulAction G X where
  carrier := orbit G x
  smul_mem' g _ h := (mapsTo_smul_orbit g x) h

/-- What is left of the set without the orbit of `x`. -/
def rest {X : Type*} [MulAction G X] (x : X) : SubMulAction G X where
  carrier := (orbit G x)ᶜ
  smul_mem' g y h := fun h' => h ((orbit_eq_iff.mpr h' ▸ orbit_smul g y ▸ mem_orbit_self y :))

theorem alike_orb {X : Type*} [MulAction G X] (x : X) :
    Alike G (orb (G := G) x) (G ⧸ stabilizer G x) :=
  Alike.symm ⟨(orbitEquivQuotientStabilizer G x).symm, fun g q => by
    induction q using QuotientGroup.induction_on with
    | H a => exact Subtype.ext (mul_smul g a x)⟩

/-- If two sets have the same marks, then for each thing `a` in the one there is a thing in the other
that is left alone by at least the elements that leave `a` alone. -/
theorem reach [Finite G] {A : Type*} {B : Type*} [MulAction G A] [MulAction G B] [Finite A]
    (h : ∀ K : Subgroup G, mark K A = mark K B) (a : A) :
    ∃ b : B, stabilizer G a ≤ stabilizer G b := by
  have : 0 < mark (stabilizer G a) A := by
    have : Nonempty {x : A // ∀ k ∈ stabilizer G a, k • x = x} := ⟨⟨a, fun _ h => h⟩⟩
    exact Nat.card_pos
  rw [h] at this
  obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨b, hb⟩

/-- Two finite sets with the same marks behave alike, by induction on the number of things: take away
an orbit with the largest stabiliser from both. -/
theorem marks_aux [Finite G] (n : ℕ) : ∀ (X : Type u) (Y : Type v) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y], Nat.card X = n → (∀ K : Subgroup G, mark K X = mark K Y) →
    Alike G X Y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y _ _ _ _ hn h
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty Y := by
      have := h ⊥
      have hz : mark (⊥ : Subgroup G) X = 0 := by
        unfold mark; exact Nat.card_of_isEmpty
      rw [hz] at this
      unfold mark at this
      rcases Nat.card_eq_zero.mp this.symm with e | e
      · exact ⟨fun y => e.false ⟨y, by simp⟩⟩
      · exact (e.not_finite inferInstance).elim
    exact ⟨Equiv.equivOfIsEmpty _ _, fun _ x => hX.elim x⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : X => Nat.card (stabilizer G x)
  obtain ⟨y, hy⟩ := reach h x
  obtain ⟨x', hx'⟩ := reach (fun K => (h K).symm) y
  have e : stabilizer G x = stabilizer G y :=
    Subgroup.eq_of_le_of_card_ge hy ((Subgroup.card_le_of_le hx').trans (hx x'))
  have o : Alike G (orb (G := G) x) (orb (G := G) y) :=
    (alike_orb x).trans (Alike.symm (e ▸ alike_orb y))
  have lt : Nat.card (rest (G := G) x) < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (x := x) (fun h => h (mem_orbit_self x))
  refine alike_split (orb x) (rest x) (fun _ => Iff.rfl) (orb y) (rest y) (fun _ => Iff.rfl) o
    (ih _ lt _ _ rfl fun K => ?_)
  have h1 := mark_split (orb x) (rest x) (fun _ => Iff.rfl) K
  have h2 := mark_split (orb y) (rest y) (fun _ => Iff.rfl) K
  have h3 := o.mark K
  have h4 := h K
  omega

end General
attribute [local instance] starRingOfComm

/-! ### The turns of the cube -/

section Cube

/-- The turns of the cube: the `3 × 3` matrices `A` of integers with `A Aᵀ = 1` and determinant `1`.
That these are all turns of space that carry the cube to itself is `real_turns`. -/
abbrev Turn : Type := specialOrthogonalGroup (Fin 3) ℤ

/-- The 24 matrices, in a list. -/
def tab : Fin 24 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![1, 0, 0; 0, -1, 0; 0, 0, -1],
  !![-1, 0, 0; 0, 1, 0; 0, 0, -1],
  !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
  !![1, 0, 0; 0, 0, 1; 0, -1, 0],
  !![1, 0, 0; 0, 0, -1; 0, 1, 0],
  !![-1, 0, 0; 0, 0, 1; 0, 1, 0],
  !![-1, 0, 0; 0, 0, -1; 0, -1, 0],
  !![0, 1, 0; 1, 0, 0; 0, 0, -1],
  !![0, 1, 0; -1, 0, 0; 0, 0, 1],
  !![0, -1, 0; 1, 0, 0; 0, 0, 1],
  !![0, -1, 0; -1, 0, 0; 0, 0, -1],
  !![0, 1, 0; 0, 0, 1; 1, 0, 0],
  !![0, 1, 0; 0, 0, -1; -1, 0, 0],
  !![0, -1, 0; 0, 0, 1; -1, 0, 0],
  !![0, -1, 0; 0, 0, -1; 1, 0, 0],
  !![0, 0, 1; 1, 0, 0; 0, 1, 0],
  !![0, 0, 1; -1, 0, 0; 0, -1, 0],
  !![0, 0, -1; 1, 0, 0; 0, -1, 0],
  !![0, 0, -1; -1, 0, 0; 0, 1, 0],
  !![0, 0, 1; 0, 1, 0; -1, 0, 0],
  !![0, 0, 1; 0, -1, 0; 1, 0, 0],
  !![0, 0, -1; 0, 1, 0; 1, 0, 0],
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]]

/-- The table of products, written into one number, five binary digits for each. -/
def prod (a b : ℕ) : ℕ :=
  (0xc415250b3148784e5163dcdb5697088605a12a390a68ca706b9ecbd2b61040342d4921cc5946137358fa5ed5180224a968298e49c2327b1aeadaf4218e5731af10023a5af5429699423329cc47b58e18402aded44ad489c612310a7639ed00861b52b75212b84a71394866bdcc08c40bd6965a50a8ce5042d2a088038ca1321ca6a5eb66b98f4a90b00c2284e3229887ada9763dae52568180419c251314e4b56f47b1cd5a1491046094670390c5bd2d5735ec639af218a7a5ab70082384a334292b6bd8e29c86ade9608c028ce124ad0a731ed310e5b52f51006194271521697b5cc394c4bd6d4184409c6505a54884672ad2d74a14b635ee00462290c78c253a56f64256a6b1cf08043214e694e30bda955a90973dac10c20398859ca11b5eb452d287b98d1880131ca4a56d784653635cf4254b214c700443ad2f68c2726b1ee4a16a290e608062b5e9594e1173d8d52d0931c8510c01bdab49ca307b9ac5a928398a418820 >>> (5 * (24 * a + b))) % 32

/-- The number of the inverse. -/
def back : Fin 24 → Fin 24 := ![0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11, 16, 18, 19, 17, 12, 15, 13, 14, 22, 21, 20, 23]

private theorem fin3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) : ∑ i, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

theorem mem_turn (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A ∈ specialOrthogonalGroup (Fin 3) ℤ ↔ A * Aᵀ = 1 ∧ A.det = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]

theorem tab_mem (i : Fin 24) : tab i ∈ specialOrthogonalGroup (Fin 3) ℤ := by
  rw [mem_turn, Matrix.det_fin_three]
  revert i; decide +kernel

/-- The turn with the number `i`. -/
def t (i : Fin 24) : Turn := ⟨tab i, tab_mem i⟩

/-- The six rows that can occur. -/
def six : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

theorem row_six (r : Fin 3 → ℤ) (h : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 1) : ∃ k, r = six k := by
  have b : ∀ z : ℤ, z * z ≤ 1 → z = -1 ∨ z = 0 ∨ z = 1 := fun z hz => by
    have : z ≤ 1 := by nlinarith
    have : -1 ≤ z := by nlinarith
    omega
  have e : r = ![r 0, r 1, r 2] := by ext i; fin_cases i <;> rfl
  rw [e]
  have h0 := b (r 0) (by nlinarith [mul_self_nonneg (r 1), mul_self_nonneg (r 2)])
  have h1 := b (r 1) (by nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 2)])
  have h2 := b (r 2) (by nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1)])
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rw [h0, h1, h2] at h ⊢ <;> first | (exfalso; revert h; decide) | decide

private theorem rows_tab : ∀ i j k : Fin 6,
    (let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![six i, six j, six k]
     (∑ l, A 0 l * A 1 l = 0) ∧ (∑ l, A 0 l * A 2 l = 0) ∧ (∑ l, A 1 l * A 2 l = 0) ∧
     A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
    + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 = 1) →
    ∃ n, Matrix.of ![six i, six j, six k] = tab n := by decide +kernel

theorem t_surj : Function.Surjective t := by
  rintro ⟨A, hA⟩
  obtain ⟨h1, h2⟩ := (mem_turn A).mp hA
  have e : ∀ i j, ∑ l, A i l * A j l = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.one_apply, ← h1]; rfl
  have r : ∀ i, ∃ k, A i = six k := fun i => row_six _ (by have := e i i; simpa [fin3] using this)
  obtain ⟨i, hi⟩ := r 0
  obtain ⟨j, hj⟩ := r 1
  obtain ⟨k, hk⟩ := r 2
  have hB : A = Matrix.of ![six i, six j, six k] := by
    ext a b
    fin_cases a
    · exact congrFun hi b
    · exact congrFun hj b
    · exact congrFun hk b
  rw [Matrix.det_fin_three] at h2
  obtain ⟨n, hn⟩ := rows_tab i j k (by
    rw [← hB]
    exact ⟨e 0 1, e 0 2, e 1 2, h2⟩)
  exact ⟨n, Subtype.ext (hn ▸ hB).symm⟩

theorem t_inj : Function.Injective t := fun i j h => by
  have key : ∀ i j, tab i = tab j → i = j := by decide +kernel
  exact key i j (congrArg Subtype.val h)

/-- The 24 turns and their numbers. -/
noncomputable def number : Fin 24 ≃ Turn := Equiv.ofBijective t ⟨t_inj, t_surj⟩

noncomputable instance : Fintype Turn := Fintype.ofEquiv _ number

theorem card_turn : Nat.card Turn = 24 := by
  rw [← Nat.card_congr number, Nat.card_fin]

theorem prod_lt : ∀ i j : Fin 24, prod i j < 24 := by decide +kernel

theorem t_mul (i j : Fin 24) : t i * t j = t ⟨prod i j, prod_lt i j⟩ := by
  have key : ∀ i j : Fin 24, tab i * tab j = tab ⟨prod i j, prod_lt i j⟩ := by decide +kernel
  exact Subtype.ext (key i j)

theorem t_zero : t 0 = 1 := Subtype.ext (by change tab 0 = 1; decide +kernel)

theorem t_back (i : Fin 24) : (t i)⁻¹ = t (back i) := by
  have key : ∀ i : Fin 24, prod i (back i) = 0 := by decide +kernel
  rw [inv_eq_iff_mul_eq_one, t_mul, ← t_zero]
  exact congrArg t (Fin.ext (key i))

/-- The thirty subgroups: the binary digits say which of the 24 turns belong. -/
def sets : Fin 30 → ℕ := ![1, 9, 5, 3, 257, 2049, 8388609, 2097153, 65, 129, 69633, 540673, 163841, 270337, 15, 2313, 10485765, 195, 1545, 5242885, 51, 8460417, 2638209, 8552769, 2369601, 3855, 15728655, 255, 1044495, 16777215]

/-- Turns that generate each of them. -/
def by' : Fin 30 → List ℕ := ![[], [3], [2], [1], [8], [11], [23], [21], [6], [7], [12], [14], [15], [13], [1, 2], [3, 8], [2, 21], [1, 6], [9], [20], [4], [7, 11], [7, 8], [6, 8], [6, 11], [1, 8], [1, 20], [2, 4], [1, 12], [4, 8]]

/-- Which of the eleven kinds each of them is, -/
def kind : Fin 30 → Fin 11 := ![0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 10]

/-- and a turn that carries the chosen one of this kind to it. -/
def through : Fin 30 → Fin 24 := ![0, 0, 4, 16, 0, 1, 4, 5, 16, 18, 0, 1, 2, 3, 0, 0, 4, 16, 0, 4, 16, 0, 1, 2, 3, 0, 4, 16, 0, 0]

/-- The places of the eleven chosen ones among the thirty. -/
def place : Fin 11 → Fin 30 := ![0, 1, 4, 10, 14, 15, 18, 21, 25, 28, 29]

/-- Generators of the eleven chosen ones. -/
def gens : Fin 11 → List ℕ := ![[], [3], [8], [16], [3, 1], [3, 8], [10], [16, 11], [10, 1], [16, 3], [10, 16]]

/-! ### The thirty subgroups -/

/-- The turns whose numbers are digits of `s`. -/
def Has (s : ℕ) (H : Subgroup Turn) : Prop := ∀ i : Fin 24, t i ∈ H ↔ s.testBit i = true

/-- All products of the turns in `g`, found one after the other. -/
def grow (g : List ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, s => s
  | _ + 1, [], s => s
  | n + 1, x :: q, s =>
    let r := g.foldl (fun p h => bif p.2.testBit (prod x h) then p
      else (prod x h :: p.1, p.2 ||| (1 <<< prod x h))) (q, s)
    grow g n r.1 r.2

def In (H : Subgroup Turn) (n : ℕ) : Prop := ∃ h : n < 24, t ⟨n, h⟩ ∈ H

theorem grow_in (H : Subgroup Turn) (g : List ℕ) (hg : ∀ x ∈ g, In H x) (n : ℕ) :
    ∀ (q : List ℕ) (s : ℕ), (∀ x ∈ q, In H x) → (∀ i, s.testBit i = true → In H i) →
      ∀ i, (grow g n q s).testBit i = true → In H i := by
  induction n with
  | zero => exact fun q s _ hs => hs
  | succ n ih =>
    rintro (_ | ⟨x, q⟩) s hq hs
    · exact hs
    · have hx := hq x (by simp)
      have hq' : ∀ y ∈ q, In H y := fun y hy => hq y (by simp [hy])
      suffices key : ∀ (g' : List ℕ), (∀ y ∈ g', In H y) → ∀ p : List ℕ × ℕ, (∀ y ∈ p.1, In H y) →
          (∀ i, p.2.testBit i = true → In H i) →
          let r := g'.foldl (fun p h => bif p.2.testBit (prod x h) then p
            else (prod x h :: p.1, p.2 ||| (1 <<< prod x h))) p
          (∀ y ∈ r.1, In H y) ∧ ∀ i, r.2.testBit i = true → In H i from
        have := key g hg (q, s) hq' hs
        ih _ _ this.1 this.2
      intro g'
      induction g' with
      | nil => exact fun _ p h1 h2 => ⟨h1, h2⟩
      | cons h g' ih' =>
        intro hg' p h1 h2
        refine ih' (fun y hy => hg' y (by simp [hy])) _ ?_ ?_
        all_goals
          have hh : In H (prod x h) := by
            obtain ⟨a, ha⟩ := hx
            obtain ⟨b, hb⟩ := hg' h (by simp)
            exact ⟨prod_lt ⟨x, a⟩ ⟨h, b⟩, by have := H.mul_mem ha hb; rwa [t_mul] at this⟩
          cases e : p.2.testBit (prod x h)
        · simpa [e] using ⟨hh, h1⟩
        · simpa [e] using h1
        · intro i hi
          simp only [e, Bool.cond_false, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with hi | hi
          · exact h2 i hi
          · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
            exact (of_decide_eq_true hi) ▸ hh
        · simpa [e] using h2

/-- The subgroup with the number `k`. -/
def sub (k : Fin 30) : Subgroup Turn where
  carrier := {A | ∀ i, t i = A → (sets k).testBit i = true}
  one_mem' := fun i hi => by
    have key : ∀ k, (sets k).testBit 0 = true := by decide +kernel
    rw [t_inj (hi.trans t_zero.symm)]; exact key k
  mul_mem' := by
    intro A B hA hB n hn
    obtain ⟨i, rfl⟩ := t_surj A
    obtain ⟨j, rfl⟩ := t_surj B
    have key : ∀ k, ∀ i j : Fin 24, (sets k).testBit i = true → (sets k).testBit j = true →
      (sets k).testBit (prod i j) = true := by decide +kernel
    rw [t_mul] at hn
    rw [t_inj hn]
    exact key k i j (hA i rfl) (hB j rfl)
  inv_mem' := by
    intro A hA n hn
    obtain ⟨i, rfl⟩ := t_surj A
    have key : ∀ k, ∀ i : Fin 24, (sets k).testBit i = true →
      (sets k).testBit (back i) = true := by decide +kernel
    rw [t_back] at hn
    rw [t_inj hn]
    exact key k i (hA i rfl)

theorem mem_sub (k : Fin 30) (i : Fin 24) : t i ∈ sub k ↔ (sets k).testBit i = true :=
  ⟨fun h => h i rfl, fun h _ hj => (t_inj hj) ▸ h⟩

theorem grow_by : ∀ k, grow (by' k) 30 [0] 1 = sets k := by decide +kernel

/-- One more turn leads from one of the thirty to a larger one of the thirty. -/
theorem grow_more : ∀ k, ∀ i : Fin 24, (sets k).testBit i = false →
    ∃ l, grow (i.1 :: by' k) 30 [0] 1 = sets l ∧ k < l := by decide +kernel

theorem of_grow (H : Subgroup Turn) (g : List ℕ) (hg : ∀ x ∈ g, In H x) (k : Fin 30)
    (h : grow g 30 [0] 1 = sets k) : sub k ≤ H := by
  intro A hA
  obtain ⟨i, rfl⟩ := t_surj A
  rw [mem_sub, ← h] at hA
  have z : In H 0 := ⟨by decide, by change t 0 ∈ H; rw [t_zero]; exact H.one_mem⟩
  obtain ⟨_, h⟩ := grow_in H g hg 30 [0] 1 (by simpa using z) (fun i hi => by
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi; exact hi ▸ z) i hA
  exact h

theorem by_in : ∀ k, ∀ x ∈ by' k, x < 24 ∧ (sets k).testBit x = true := by decide +kernel

theorem sub_surj (H : Subgroup Turn) : ∃ k, H = sub k := by
  have hb : sub 0 ≤ H := of_grow H [] (by simp) 0 (by decide +kernel)
  obtain ⟨k, hk, hmax⟩ : ∃ k, sub k ≤ H ∧ ∀ l, sub l ≤ H → l ≤ k := by
    classical
    have ne : (Finset.univ.filter fun k => sub k ≤ H).Nonempty := ⟨0, by simpa using hb⟩
    refine ⟨Finset.max' _ ne, ?_, fun l hl => Finset.le_max' _ _ (by simpa using hl)⟩
    simpa using Finset.max'_mem _ ne
  refine ⟨k, le_antisymm (fun A hA => ?_) hk⟩
  obtain ⟨i, rfl⟩ := t_surj A
  rw [mem_sub]
  by_contra hi
  obtain ⟨l, hl, hkl⟩ := grow_more k i (by simpa using hi)
  refine absurd (hmax l (of_grow H _ (fun x hx => ?_) l hl)) (not_le.mpr hkl)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨i.2, hA⟩
  · obtain ⟨h1, h2⟩ := by_in k x hx
    exact ⟨h1, hk ((mem_sub k ⟨x, h1⟩).mpr h2)⟩

theorem sub_inj : Function.Injective sub := fun k l h => by
  have key : ∀ k l, (∀ i : Fin 24, (sets k).testBit i = (sets l).testBit i) → k = l := by
    decide +kernel
  refine key k l fun i => ?_
  rw [Bool.eq_iff_iff, ← mem_sub, ← mem_sub, h]

/-- "The cube has 30 of them." -/
theorem thirty : Nat.card (Subgroup Turn) = 30 := by
  rw [← Nat.card_congr (Equiv.ofBijective sub ⟨sub_inj, fun H => (sub_surj H).imp fun _ => Eq.symm⟩),
    Nat.card_fin]

theorem grow_gens : ∀ i, grow (gens i) 30 [0] 1 = sets (place i) := by decide +kernel

theorem gens_in : ∀ i, ∀ x ∈ gens i, x < 24 ∧ (sets (place i)).testBit x = true := by
  decide +kernel
end Cube
end Arche.Developments.Treatises.Table
