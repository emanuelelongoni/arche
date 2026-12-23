import Arche.Lessons.Symbolic.Graph
import Arche.Lessons.Symbolic.Hedlund

/-! Every shift of finite type is conjugate to an edge shift, and finite type is kept by
conjugacies. -/

open Set
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Graph Arche.Lessons.Symbolic.Hedlund
namespace Arche.Lessons.Symbolic.EdgeShifts

variable {A B : Type}

lemma word_part (x : Seq A) (i : ℤ) {n N k : ℕ} (h : k + n ≤ N) :
    word x (i + k) n = ((word x i N).drop k).take n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, word_add, List.drop_left' (length_word _ _ _), word_add,
    List.take_left' (length_word _ _ _)]

/-- Parts of an allowed window are allowed. -/
lemma part_mem {X : Set (Seq A)} {x : Seq A} {i j : ℤ} {n N : ℕ} (h : word x i N ∈ L X)
    (a : i ≤ j) (b : j + n ≤ i + N) : word x j n ∈ L X := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  obtain ⟨y, hy, l, e⟩ := h
  rw [length_word] at e
  have hk : k + n ≤ N := by omega
  rw [word_part x i hk, ← e, ← word_part y l hk]
  exact (word_mem hy _ _).1

/-- Step 1: for large `m'` membership is a condition on the words of length `m'+1`. -/
theorem exists_window {X : Set (Seq A)} (h : IsFiniteType X) :
    ∃ m, 1 ≤ m ∧ ∀ m' ≥ m, ∀ x : Seq A, x ∈ X ↔ ∀ i, word x i (m' + 1) ∈ L X := by
  obtain ⟨F, fin, rfl⟩ := h
  obtain ⟨N, hN⟩ := (fin.image List.length).bddAbove
  refine ⟨N + 1, by omega, fun m' hm x => ⟨fun hx i => (word_mem hx _ _).1, fun hx w hw => ?_⟩⟩
  -- a member of `F` in `x` would occur in one of the allowed words
  rintro ⟨i, e⟩
  have l : w.length ≤ N := hN (mem_image_of_mem _ hw)
  obtain ⟨y, hy, o⟩ := e ▸ part_mem (n := w.length) (hx i) le_rfl (by omega)
  exact hy w hw o

/-- Step 1, the converse: a condition on the words of one length gives finite type. -/
theorem finiteType_of_window [Finite A] {X : Set (Seq A)} (n : ℕ)
    (h : ∀ x : Seq A, (∀ i, word x i n ∈ L X) → x ∈ X) : IsFiniteType X := by
  refine ⟨{w | w.length = n ∧ w ∉ L X}, (finite_length n).subset fun _ h => h.1, ?_⟩
  ext x
  refine ⟨fun hx w hw o => hw.2 ⟨x, hx, o⟩, fun hx => h x fun i => ?_⟩
  by_contra c
  exact hx _ ⟨length_word _ _ _, c⟩ ⟨i, by rw [length_word]⟩

section Overlap
variable (X : Set (Seq A)) (m : ℕ)

/-- The first `m` letters of a word of length `m+1`. -/
def first (u : Ln X (m + 1)) : {w : List A // w.length = m} :=
  ⟨u.1.take m, by rw [List.length_take, u.2.2]; omega⟩

/-- The last `m` letters of a word of length `m+1`. -/
def last (u : Ln X (m + 1)) : {w : List A // w.length = m} :=
  ⟨u.1.drop 1, by rw [List.length_drop, u.2.2]; omega⟩

variable {X}

/-- The sequence of the windows `x_{[k,k+m]}`. -/
def windows (x : X) : Seq (Ln X (m + 1)) := fun k => ⟨word x.1 k (m + 1), word_mem x.2 _ _⟩

lemma windows_mem (x : X) : windows m x ∈ walks (first X m) (last X m) := by
  intro k
  apply Subtype.ext
  change (word x.1 k (m + 1)).drop 1 = (word x.1 (k + 1) (m + 1)).take m
  rw [word_add x.1 (k + 1), List.take_left' (length_word _ _ _), word_succ, List.drop_one,
    List.tail_cons]

/-- The words along a walk are the windows of the sequence of their first letters. -/
lemma walk_eq {e : Seq (Ln X (m + 1))} (he : e ∈ walks (first X m) (last X m)) :
    ∃ x : Seq A, ∀ k, (e k).1 = word x k (m + 1) := by
  have l (k : ℤ) : (e k).1.length = m + 1 := (e k).2.2
  let x : Seq A := fun k => (e k).1[0]'(by rw [l]; omega)
  refine ⟨x, fun k => ?_⟩
  suffices h : ∀ (j : ℕ) (hj : j < m + 1) (k : ℤ),
      (e k).1[j]'(by rw [l]; omega) = (e (k + j)).1[0]'(by rw [l]; omega) from
    List.ext_getElem (by rw [l, length_word]) fun j h1 h2 => by
      rw [getElem_word]
      exact h j (by rwa [l] at h1) k
  intro j
  induction j with
  | zero => intro _ k; simp
  | succ j ih =>
    intro hj k
    have o : (e k).1.drop 1 = (e (k + 1)).1.take m := congrArg Subtype.val (he k)
    have o' := List.getElem_of_eq o (i := j) (by rw [List.length_drop, l]; omega)
    rw [List.getElem_drop, List.getElem_take] at o'
    simp only [add_comm 1 j] at o'
    rw [o', ih (by omega)]
    simp only [show k + 1 + (j : ℤ) = k + (j + 1 : ℕ) by push_cast; ring]

end Overlap

/-- Step 2: the sequence of the windows is a conjugacy onto the walks in the graph of the
overlapping words. -/
theorem overlap [Finite A] {X : Set (Seq A)} (hX : IsSubshift X) (m : ℕ)
    (hm : ∀ x : Seq A, x ∈ X ↔ ∀ i, word x i (m + 1) ∈ L X) :
    Conjugate X (walks (first X m) (last X m)) := by
  have := (finite_Ln X (m + 1)).to_subtype
  let φ : X → walks (first X m) (last X m) := fun x => ⟨windows m x, windows_mem m x⟩
  have cont : Continuous φ := continuous_of_window m fun x y i h =>
    Subtype.ext (word_eq_iff.mpr fun k hk => h _ (by omega) (by omega))
  have comm : Commutes φ := fun x h => funext fun i =>
    Subtype.ext (word_eq_iff.mpr fun k _ => congrArg x.1 (by ring))
  have bij : Function.Bijective φ := by
    constructor
    · intro x y h
      refine Subtype.ext (funext fun k => ?_)
      have e : word x.1 k (m + 1) = word y.1 k (m + 1) :=
        congrArg (fun z => (z.1 k).1) h
      simpa using word_eq_iff.mp e 0 (by omega)
    · rintro ⟨e, he⟩
      obtain ⟨x, hx⟩ := walk_eq m he
      have mem : x ∈ X := (hm x).mpr fun i => hx i ▸ (e i).2.1
      exact ⟨⟨x, mem⟩, Subtype.ext (funext fun k => Subtype.ext (hx k).symm)⟩
  have H := hedlund hX (walks_isSubshift (first X m) (last X m))
  exact ⟨φ, (H.2.2 φ).mpr ⟨bij, (H.1 φ).mpr ⟨cont, comm⟩⟩⟩

/-- Step 2: part (a). -/
theorem toEdgeShift [Finite A] {X : Set (Seq A)} (h : IsFiniteType X) :
    ∃ (I : Type) (_ : Fintype I) (M : Matrix I I ℕ), Conjugate X (edgeShift M) := by
  obtain ⟨m, -, hm⟩ := exists_window h
  have := (finite_Ln X (m + 1)).to_subtype
  have : Finite {w : List A // w.length = m} := (finite_length m).to_subtype
  exact ⟨_, Fintype.ofFinite _, mat (first X m) (last X m),
    (overlap h.isSubshift m (hm m le_rfl)).trans (walks_isSubshift _ _)
      (walks_conjugate (mat_isMatrixOf _ _))⟩

/-- Step 3: part (b). -/
theorem ofConjugate [Finite A] [Finite B] {X : Set (Seq A)} {Y : Set (Seq B)}
    (hX : IsFiniteType X) (hY : IsSubshift Y) (h : Conjugate Y X) : IsFiniteType Y := by
  obtain ⟨m, -, hm⟩ := exists_window hX
  replace hm := hm m le_rfl
  obtain ⟨φ₀, hφ⟩ := h
  let φ : Y ≃ X := Equiv.ofBijective φ₀ hφ.1.bijective
  have H := hedlund hY hX.isSubshift
  have code : IsBlockCode φ := ((H.2.2 φ₀).mp hφ).2
  obtain ⟨s, Ψ, hΨ⟩ := H.2.1 φ code
  obtain ⟨r, Φ, hΦ⟩ := code
  refine finiteType_of_window (m + 1 + 2 * r + 2 * s) fun y hy => ?_
  -- around each place `y` agrees with a member of `Y`
  have near (i : ℤ) : ∃ z : Y, ∀ j, i ≤ j → j < i + (m + 1 + 2 * r + 2 * s : ℕ) →
      z.1 j = y j := by
    obtain ⟨z, hz, e⟩ := exists_word_at hY ⟨hy i, length_word _ _ _⟩ i
    refine ⟨⟨z, hz⟩, fun j a b => ?_⟩
    have := word_eq_iff.mp e (j - i).toNat (by omega)
    rwa [show i + ((j - i).toNat : ℤ) = j by omega] at this
  let x : Seq A := fun i => Φ ⟨word y (i - r) (2 * r + 1),
    part_mem (hy (i - r)) le_rfl (by push_cast; omega), length_word _ _ _⟩
  -- there `x` agrees with the image of this member
  have image {z : Y} {i : ℤ} (h : ∀ j, i - r ≤ j → j ≤ i + r → z.1 j = y j) :
      (φ z).1 i = x i := by
    rw [hΦ]
    exact congrArg Φ (Subtype.ext (word_eq_iff.mpr fun k hk => h _ (by omega) (by omega)))
  have mem : x ∈ X := by
    refine (hm x).mpr fun i => ?_
    obtain ⟨z, hz⟩ := near (i - r)
    have e : word x i (m + 1) = word (φ z).1 i (m + 1) := word_eq_iff.mpr fun k hk =>
      (image fun j a b => hz j (by omega) (by push_cast; omega)).symm
    exact e ▸ (word_mem (φ z).2 _ _).1
  -- the inverse map gives back `y`
  have back : (φ.symm ⟨x, mem⟩).1 = y := by
    funext i
    obtain ⟨z, hz⟩ := near (i - s - r)
    have e : word x (i - s) (2 * s + 1) = word (φ z).1 (i - s) (2 * s + 1) :=
      word_eq_iff.mpr fun k hk =>
        (image fun j a b => hz j (by omega) (by push_cast; omega)).symm
    calc (φ.symm ⟨x, mem⟩).1 i = (φ.symm (φ z)).1 i := by
          rw [hΨ, hΨ]
          exact congrArg Ψ (Subtype.ext e)
      _ = z.1 i := by rw [φ.symm_apply_apply]
      _ = y i := hz i (by omega) (by push_cast; omega)
  exact back ▸ (φ.symm ⟨x, mem⟩).2

/-- top.symbolic.edge-shifts.proof, both parts. -/
theorem edgeShifts [Finite A] :
    (∀ X : Set (Seq A), IsFiniteType X →
      ∃ (I : Type) (_ : Fintype I) (M : Matrix I I ℕ), Conjugate X (edgeShift M)) ∧
    (∀ (B : Type) [Finite B] (X : Set (Seq A)) (Y : Set (Seq B)), IsSubshift Y →
      IsFiniteType X → Conjugate Y X → IsFiniteType Y) :=
  ⟨fun _ h => toEdgeShift h, fun _ _ _ _ hY hX h => ofConjugate hX hY h⟩

end Arche.Lessons.Symbolic.EdgeShifts
