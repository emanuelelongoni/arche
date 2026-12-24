import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-! The notions of the atom `top.symbolic.subshift`: sequences `ℤ → A`, the shift, subshifts, words,
languages, conjugacies and factor maps. A finite alphabet carries the discrete topology and
`ℤ → A` the product topology; it is given by the windows `[-n, n]` (`nhds_basis`). -/

open Set Filter Topology Uniformity
namespace Arche.Lessons.Symbolic.Subshift

/-- The doubly infinite sequences with members in `A`. -/
def Seq (A : Type) := ℤ → A

variable {A B C : Type}

/-- The product of the discrete uniform structures. -/
instance : UniformSpace (Seq A) := @Pi.uniformSpace ℤ (fun _ => A) (fun _ => ⊥)

instance [Finite A] : CompactSpace (Seq A) := by
  let _ : UniformSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact inferInstanceAs (CompactSpace (ℤ → A))

instance : T2Space (Seq A) := by
  let _ : UniformSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact inferInstanceAs (T2Space (ℤ → A))

/-- `x` and `y` agree on the window `[-n, n]`. -/
def Agree (n : ℕ) (x y : Seq A) : Prop := ∀ i : ℤ, -n ≤ i → i ≤ n → x i = y i

lemma Agree.symm {n : ℕ} {x y : Seq A} (h : Agree n x y) : Agree n y x :=
  fun i a b => (h i a b).symm

lemma uniformity_basis :
    (𝓤 (Seq A)).HasBasis (fun _ : ℕ => True) (fun n => {p | Agree n p.1 p.2}) := by
  have e : 𝓤 (Seq A) = ⨅ i : ℤ, 𝓟 {p : Seq A × Seq A | p.1 i = p.2 i} := by
    refine (@Pi.uniformity ℤ (fun _ => A) (fun _ => ⊥)).trans (iInf_congr fun i => ?_)
    change comap _ (𝓟 _) = _
    rw [comap_principal]
    rfl
  constructor
  intro t
  constructor
  · intro ht
    rw [e, mem_iInf] at ht
    obtain ⟨I, fin, V, hV, rfl⟩ := ht
    obtain ⟨N, hN⟩ := (fin.image Int.natAbs).bddAbove
    refine ⟨N, trivial, fun p hp => mem_iInter.mpr fun i => hV i ?_⟩
    have := hN (mem_image_of_mem _ i.2)
    exact hp i (by omega) (by omega)
  · rintro ⟨n, -, h⟩
    refine mem_of_superset ?_ h
    have : (⋂ i ∈ Icc (-n : ℤ) n, {p : Seq A × Seq A | p.1 i = p.2 i}) ∈ 𝓤 (Seq A) :=
      (biInter_mem (finite_Icc _ _)).mpr fun i _ =>
        e ▸ mem_iInf_of_mem i (mem_principal_self _)
    exact mem_of_superset this fun p hp i a b => mem_iInter₂.mp hp i ⟨a, b⟩

lemma nhds_basis (x : Seq A) :
    (𝓝 x).HasBasis (fun _ : ℕ => True) (fun n => {y | Agree n x y}) :=
  nhds_basis_uniformity' uniformity_basis

/-- A point that is approximated on all windows by members of a closed set lies in it. -/
lemma mem_of_agree {X : Set (Seq A)} (h : IsClosed X) {x : Seq A}
    (hx : ∀ n : ℕ, ∃ y ∈ X, Agree n x y) : x ∈ X := by
  rw [← h.closure_eq, mem_closure_iff_nhds_basis (nhds_basis x)]
  intro n _
  obtain ⟨y, a, b⟩ := hx n
  exact ⟨y, a, b⟩

/-- A set is closed if around each point outside a window keeps out of it. -/
lemma isClosed_of {X : Set (Seq A)}
    (h : ∀ x ∉ X, ∃ n : ℕ, ∀ y, Agree n x y → y ∉ X) : IsClosed X := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  exact (nhds_basis x).mem_iff.mpr ⟨n, trivial, hn⟩

/-- Every sequence of points of `ℤ → A` has a point that it approaches again and again. -/
lemma exists_limit [Finite A] (u : ℕ → Seq A) :
    ∃ z : Seq A, ∀ n : ℕ, ∃ m, n ≤ m ∧ Agree n z (u m) := by
  obtain ⟨z, -, hz⟩ := isCompact_univ (X := Seq A) (f := map u atTop) (by simp)
  refine ⟨z, fun n => ?_⟩
  have := (mapClusterPt_iff_frequently.mp hz) _ ((nhds_basis z).mem_of_mem (i := n) trivial)
  obtain ⟨m, a, b⟩ := (frequently_atTop.mp this) n
  exact ⟨m, a, b⟩

/-- Continuity of a map between sets of sequences, in terms of windows. -/
lemma continuous_iff {X : Set (Seq A)} {Y : Set (Seq B)} {φ : X → Y} :
    Continuous φ ↔ ∀ (x : X) (n : ℕ), ∃ m : ℕ, ∀ y : X, Agree m x.1 y.1 →
      Agree n (φ x).1 (φ y).1 := by
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  refine forall_congr' fun x => ?_
  have b : (𝓝 x).HasBasis (fun _ : ℕ => True) (fun n => {y : X | Agree n x.1 y.1}) := by
    rw [nhds_subtype]
    exact (nhds_basis x.1).comap _
  rw [ContinuousAt, b.tendsto_iff (nhds_basis _)]
  simp

/-- The shift `σ`. -/
def shift (x : Seq A) : Seq A := fun i => x (i + 1)

/-- The shift is a homeomorphism. -/
def shiftHomeo : Seq A ≃ₜ Seq A where
  toFun := shift
  invFun x := fun i => x (i - 1)
  left_inv x := funext fun i => congrArg x (sub_add_cancel i 1)
  right_inv x := funext fun i => congrArg x (add_sub_cancel_right i 1)
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x =>
      ((nhds_basis x).tendsto_iff (nhds_basis _)).mpr fun n _ => ⟨n + 1, trivial, ?_⟩
    exact fun y h i a b => h (i + 1) (by omega) (by omega)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun x =>
      ((nhds_basis x).tendsto_iff (nhds_basis _)).mpr fun n _ => ⟨n + 1, trivial, ?_⟩
    exact fun y h i a b => h (i - 1) (by omega) (by omega)

lemma shift_iterate (x : Seq A) (n : ℕ) (i : ℤ) : (shift^[n] x) i = x (i + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    exact congrArg x (by push_cast; ring)

/-- The translate of `x` by `a` places. -/
def translate (a : ℤ) (x : Seq A) : Seq A := fun i => x (i + a)

/-- A subshift: a closed set `X` with `σ(X) = X`. -/
def IsSubshift (X : Set (Seq A)) : Prop := IsClosed X ∧ shift '' X = X

lemma shift_mem {X : Set (Seq A)} (h : IsSubshift X) {x : Seq A} (hx : x ∈ X) : shift x ∈ X :=
  h.2 ▸ mem_image_of_mem _ hx

lemma mem_of_shift {X : Set (Seq A)} (h : IsSubshift X) {x : Seq A} (hx : shift x ∈ X) :
    x ∈ X := by
  rw [← h.2] at hx
  obtain ⟨y, hy, e⟩ := hx
  exact shiftHomeo.injective e ▸ hy

lemma isSubshift_iff {X : Set (Seq A)} :
    IsSubshift X ↔ IsClosed X ∧ ∀ x, shift x ∈ X ↔ x ∈ X := by
  refine ⟨fun h => ⟨h.1, fun x => ⟨mem_of_shift h, shift_mem h⟩⟩, fun h => ⟨h.1, ?_⟩⟩
  ext x
  refine ⟨?_, fun hx => ⟨shiftHomeo.symm x, ?_, shiftHomeo.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (h.2 y).mpr hy
  · have e : shift (shiftHomeo.symm x) = x := shiftHomeo.apply_symm_apply x
    exact (h.2 _).mp (by rwa [e])

lemma translate_mem {X : Set (Seq A)} (h : IsSubshift X) {x : Seq A} (hx : x ∈ X) (a : ℤ) :
    translate a x ∈ X := by
  induction a with
  | zero =>
    have : translate 0 x = x := funext fun i => congrArg x (add_zero i)
    rwa [this]
  | succ n ih =>
    have : translate (n + 1) x = shift (translate n x) :=
      funext fun i => congrArg x (by ring)
    exact this ▸ shift_mem h ih
  | pred n ih =>
    refine mem_of_shift h ?_
    have : shift (translate (-n - 1) x) = translate (-n) x :=
      funext fun i => congrArg x (by ring)
    exact this ▸ ih

/-! ### Words -/

/-- The word `x_i x_{i+1} ⋯ x_{i+n-1}`. -/
def word (x : Seq A) (i : ℤ) (n : ℕ) : List A := List.ofFn fun k : Fin n => x (i + k)

@[simp] lemma length_word (x : Seq A) (i : ℤ) (n : ℕ) : (word x i n).length = n :=
  List.length_ofFn

@[simp] lemma getElem_word (x : Seq A) (i : ℤ) (n k : ℕ) (h : k < (word x i n).length) :
    (word x i n)[k] = x (i + k) := List.getElem_ofFn h

lemma word_eq_iff {x y : Seq A} {i j : ℤ} {n : ℕ} :
    word x i n = word y j n ↔ ∀ k : ℕ, k < n → x (i + k) = y (j + k) := by
  rw [word, word, List.ofFn_inj]
  exact ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k k.2⟩

@[simp] lemma word_zero (x : Seq A) (i : ℤ) : word x i 0 = [] := rfl

lemma word_succ (x : Seq A) (i : ℤ) (n : ℕ) : word x i (n + 1) = x i :: word x (i + 1) n := by
  rw [word, List.ofFn_succ]
  congr 1
  · simp
  · refine congrArg List.ofFn (funext fun k => congrArg x ?_)
    simp only [Fin.val_succ]
    push_cast
    ring

lemma word_add (x : Seq A) (i : ℤ) (m n : ℕ) :
    word x i (m + n) = word x i m ++ word x (i + m) n := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by ring, word_succ, word_succ, ih, List.cons_append]
    push_cast
    rw [add_assoc i 1, add_comm (1 : ℤ)]

lemma word_translate (x : Seq A) (a i : ℤ) (n : ℕ) :
    word (translate a x) i n = word x (i + a) n :=
  word_eq_iff.mpr fun k _ => congrArg x (by ring)

lemma agree_iff_word {x y : Seq A} {n : ℕ} :
    Agree n x y ↔ word x (-n) (2 * n + 1) = word y (-n) (2 * n + 1) := by
  rw [word_eq_iff]
  constructor
  · exact fun h k hk => h _ (by omega) (by omega)
  · intro h i a b
    have := h (i + n).toNat (by omega)
    rwa [show (-n : ℤ) + ((i + n).toNat : ℤ) = i by omega] at this

/-- The word `w` occurs in `x`. -/
def Occurs (w : List A) (x : Seq A) : Prop := ∃ i, word x i w.length = w

/-- The language `L(X)`. -/
def L (X : Set (Seq A)) : Set (List A) := {w | ∃ x ∈ X, Occurs w x}

/-- The set `L_n(X)` of the words of length `n` in the language. -/
def Ln (X : Set (Seq A)) (n : ℕ) : Set (List A) := {w | w ∈ L X ∧ w.length = n}

lemma mem_Ln {X : Set (Seq A)} {n : ℕ} {w : List A} :
    w ∈ Ln X n ↔ ∃ x ∈ X, ∃ i, word x i n = w := by
  constructor
  · rintro ⟨⟨x, hx, i, h⟩, rfl⟩
    exact ⟨x, hx, i, h⟩
  · rintro ⟨x, hx, i, rfl⟩
    exact ⟨⟨x, hx, i, by rw [length_word]⟩, length_word _ _ _⟩

lemma word_mem {X : Set (Seq A)} {x : Seq A} (hx : x ∈ X) (i : ℤ) (n : ℕ) :
    word x i n ∈ Ln X n := mem_Ln.mpr ⟨x, hx, i, rfl⟩

lemma L_eq_iUnion (X : Set (Seq A)) : L X = ⋃ n, Ln X n := by
  ext w
  simp [Ln]

/-- In a subshift every allowed word stands at every place of some member. -/
lemma exists_word_at {X : Set (Seq A)} (h : IsSubshift X) {n : ℕ} {w : List A}
    (hw : w ∈ Ln X n) (i : ℤ) : ∃ x ∈ X, word x i n = w := by
  obtain ⟨x, hx, j, rfl⟩ := mem_Ln.mp hw
  exact ⟨translate (j - i) x, translate_mem h hx _, by rw [word_translate, add_sub_cancel]⟩

/-- Parts of allowed words are allowed. -/
lemma L_of_append {X : Set (Seq A)} {u v w : List A} (h : u ++ v ++ w ∈ L X) : v ∈ L X := by
  obtain ⟨x, hx, i, e⟩ := h
  rw [List.length_append, List.length_append, word_add, word_add] at e
  have e1 := (List.append_inj e (by simp)).1
  exact ⟨x, hx, _, (List.append_inj e1 (by simp)).2⟩

lemma finite_length [Finite A] (n : ℕ) : {w : List A | w.length = n}.Finite :=
  List.finite_length_eq A n

lemma finite_Ln [Finite A] (X : Set (Seq A)) (n : ℕ) : (Ln X n).Finite :=
  (finite_length n).subset fun _ h => h.2

/-- The set `X_F` of the sequences in which no member of `F` occurs. -/
def avoid (F : Set (List A)) : Set (Seq A) := {x | ∀ w ∈ F, ¬ Occurs w x}

/-! ### Maps -/

/-- `φ ∘ σ = σ ∘ φ`. For a subshift `X` the hypothesis `h` always holds. -/
def Commutes {X : Set (Seq A)} {Y : Set (Seq B)} (φ : X → Y) : Prop :=
  ∀ (x : X) (h : shift x.1 ∈ X), (φ ⟨shift x.1, h⟩).1 = shift (φ x).1

/-- A conjugacy: a homeomorphism that commutes with the shift. -/
def IsConjugacy {X : Set (Seq A)} {Y : Set (Seq B)} (φ : X → Y) : Prop :=
  IsHomeomorph φ ∧ Commutes φ

def Conjugate (X : Set (Seq A)) (Y : Set (Seq B)) : Prop := ∃ φ : X → Y, IsConjugacy φ

/-- A factor map: continuous, surjective, commuting with the shift. -/
def IsFactorMap {X : Set (Seq A)} {Y : Set (Seq B)} (φ : X → Y) : Prop :=
  Continuous φ ∧ Function.Surjective φ ∧ Commutes φ

/-- `Y` is a factor of `X`. -/
def IsFactor (Y : Set (Seq B)) (X : Set (Seq A)) : Prop := ∃ φ : X → Y, IsFactorMap φ

lemma Commutes.comp {X : Set (Seq A)} {Y : Set (Seq B)} {Z : Set (Seq C)} (hY : IsSubshift Y)
    {φ : X → Y} {ψ : Y → Z} (g : Commutes ψ) (f : Commutes φ) : Commutes (ψ ∘ φ) := by
  intro x h
  have := g (φ x) (shift_mem hY (φ x).2)
  rw [Function.comp_apply, Function.comp_apply, ← this]
  exact congrArg (fun y => (ψ y).1) (Subtype.ext (f x h))

lemma Conjugate.refl (X : Set (Seq A)) : Conjugate X X :=
  ⟨id, (Homeomorph.refl X).isHomeomorph, fun _ _ => rfl⟩

lemma Conjugate.trans {X : Set (Seq A)} {Y : Set (Seq B)} {Z : Set (Seq C)} (hY : IsSubshift Y)
    (f : Conjugate X Y) (g : Conjugate Y Z) : Conjugate X Z := by
  obtain ⟨φ, a, b⟩ := f
  obtain ⟨ψ, c, d⟩ := g
  exact ⟨ψ ∘ φ, c.comp a, d.comp hY b⟩

/-- The inverse of a conjugacy is a conjugacy. -/
lemma Conjugate.symm {X : Set (Seq A)} {Y : Set (Seq B)} (hX : IsSubshift X)
    (f : Conjugate X Y) : Conjugate Y X := by
  obtain ⟨φ, a, b⟩ := f
  refine ⟨a.homeomorph.symm, a.homeomorph.symm.isHomeomorph, fun y h => ?_⟩
  obtain ⟨x, rfl⟩ := a.surjective y
  have e : (⟨shift (φ x).1, h⟩ : Y) = φ ⟨shift x.1, shift_mem hX x.2⟩ :=
    Subtype.ext (b x _).symm
  have s (z : X) : a.homeomorph.symm (φ z) = z := a.homeomorph.symm_apply_apply z
  rw [e, s, s]

/-- A factor of a factor is a factor. -/
lemma IsFactor.trans {X : Set (Seq A)} {Y : Set (Seq B)} {Z : Set (Seq C)} (hY : IsSubshift Y)
    (g : IsFactor Z Y) (f : IsFactor Y X) : IsFactor Z X := by
  obtain ⟨φ, a, b, c⟩ := f
  obtain ⟨ψ, d, e, k⟩ := g
  exact ⟨ψ ∘ φ, d.comp a, e.comp b, k.comp hY c⟩

lemma Conjugate.isFactor {X : Set (Seq A)} {Y : Set (Seq B)} (f : Conjugate X Y) :
    IsFactor Y X := by
  obtain ⟨φ, a, b⟩ := f
  exact ⟨φ, a.continuous, a.surjective, b⟩

end Arche.Lessons.Symbolic.Subshift
