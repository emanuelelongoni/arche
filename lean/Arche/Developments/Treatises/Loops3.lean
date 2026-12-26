import Arche.Lessons.Coverings.FigureEight
import TauCeti.GroupTheory.FreeGroup.Schreier
import Arche.Developments.Treatises.Loops

/-!
Certificates for the treatise "Loops and coverings", third part: all storeys at once. How many
connected coverings and how many subgroups there are, and what a subgroup of finite index looks like.

The free group is `FreeGroup (Fin 2)`. A covering with `n` storeys is given by two permutations of the
storeys, one for each line, that is, by a homomorphism from the free group to the permutations.
Mathlib composes permutations from the right, so in `act` the last letter of a word is followed first.
This renames coverings and subgroups, but neither changes what is counted nor what is said of indices.
-/

namespace Arche.Developments.Treatises.Loops3

open Equiv

/-- The free group on two letters. -/
abbrev F := FreeGroup (Fin 2)

/-! ### Subgroups are connected coverings with a marked point -/

/-- The two permutations `σ` of `n` storeys, as an action of the free group. -/
def act {n : ℕ} (σ : Fin 2 → Perm (Fin n)) : F →* Perm (Fin n) := FreeGroup.lift σ

/-- One can walk from every storey to every other. -/
def Connected {n : ℕ} (σ : Fin 2 → Perm (Fin n)) : Prop := ∀ x y, ∃ w, act σ w x = y

/-- The elements of the free group that lead the storey `0` back to itself. -/
def closing {n : ℕ} [NeZero n] (σ : Fin 2 → Perm (Fin n)) : Subgroup F where
  carrier := {w | act σ w 0 = 0}
  one_mem' := by simp
  mul_mem' := fun {u v} hu hv => by
    change act σ (u * v) 0 = 0
    rw [map_mul, Perm.mul_apply, hv, hu]
  inv_mem' := fun {u} hu => by
    change act σ u⁻¹ 0 = 0
    rw [map_inv, Perm.inv_eq_iff_eq]
    exact hu.symm

theorem mem_closing {n : ℕ} [NeZero n] {σ : Fin 2 → Perm (Fin n)} {w : F} :
    w ∈ closing σ ↔ act σ w 0 = 0 := Iff.rfl

theorem closing_eq {n : ℕ} [NeZero n] (σ : Fin 2 → Perm (Fin n)) (u v : F) :
    act σ u 0 = act σ v 0 ↔ v⁻¹ * u ∈ closing σ := by
  rw [mem_closing, map_mul, map_inv, Perm.mul_apply, Perm.inv_eq_iff_eq]

/-- `r` renames the storeys of `σ` into those of `τ`. -/
def Renames {n : ℕ} (r : Perm (Fin n)) (σ τ : Fin 2 → Perm (Fin n)) : Prop :=
  ∀ i x, r (σ i x) = τ i (r x)

instance {n : ℕ} (r : Perm (Fin n)) (σ τ : Fin 2 → Perm (Fin n)) : Decidable (Renames r σ τ) :=
  inferInstanceAs (Decidable (∀ _ _, _))

theorem renames_act {n : ℕ} {r : Perm (Fin n)} {σ τ : Fin 2 → Perm (Fin n)} (h : Renames r σ τ)
    (w : F) (x : Fin n) : r (act σ w x) = act τ w (r x) := by
  have : (MulAut.conj r).toMonoidHom.comp (act σ) = act τ := by
    refine FreeGroup.ext_hom _ _ fun i => Equiv.ext fun y => ?_
    simp only [act, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    change r (σ i (r⁻¹ y)) = _
    rw [h]
    exact congrArg _ (r.apply_symm_apply y)
  rw [← this]
  change _ = r (act σ w (r.symm (r x)))
  rw [r.symm_apply_apply]

/-- The index of the subgroup is the number of storeys. -/
theorem closing_index {n : ℕ} [NeZero n] {σ : Fin 2 → Perm (Fin n)} (h : Connected σ) :
    (closing σ).index = n := by
  have : Function.Bijective (Quotient.lift (s := QuotientGroup.leftRel (closing σ))
      (fun w : F => act σ w 0) fun u v e => by
        rw [eq_comm, closing_eq]; exact QuotientGroup.leftRel_apply.mp e) := by
    constructor
    · rintro ⟨u⟩ ⟨v⟩ e
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      exact (closing_eq σ v u).mp (Eq.symm e)
    · intro y
      obtain ⟨w, hw⟩ := h 0 y
      exact ⟨Quotient.mk _ w, hw⟩
  change Nat.card (Quotient (QuotientGroup.leftRel (closing σ))) = n
  rw [Nat.card_congr (Equiv.ofBijective _ this), Nat.card_fin]

/-- Two connected coverings give the same subgroup exactly when one is the other with its storeys
renamed, the marked storey `0` keeping its name. -/
theorem closing_inj {n : ℕ} [NeZero n] {σ τ : Fin 2 → Perm (Fin n)}
    (hσ : Connected σ) : closing σ = closing τ ↔ ∃ r : Perm (Fin n), r 0 = 0 ∧ Renames r σ τ := by
  constructor
  · intro e
    have same (u v : F) : act σ u 0 = act σ v 0 ↔ act τ u 0 = act τ v 0 := by
      rw [closing_eq, closing_eq, e]
    choose w hw using hσ 0
    let f (x : Fin n) := act τ (w x) 0
    have key (u : F) : f (act σ u 0) = act τ u 0 := (same _ _).mp (hw _)
    have bij : Function.Bijective f := by
      refine Finite.injective_iff_bijective.mp fun a b h => ?_
      exact (hw a).symm.trans (((same _ _).mpr h).trans (hw b))
    refine ⟨.ofBijective f bij, by simpa using key 1, fun i x => ?_⟩
    change f (σ i x) = τ i (f x)
    have a : ∀ x, σ i x = act σ (.of i) x := fun x => by simp [act]
    have b : ∀ x, τ i x = act τ (.of i) x := fun x => by simp [act]
    rw [a, b, ← hw x, ← Perm.mul_apply, ← map_mul, key, key, map_mul, Perm.mul_apply]
  · rintro ⟨r, r0, h⟩
    ext u
    rw [mem_closing, mem_closing]
    have := renames_act h u 0
    rw [r0] at this
    constructor
    · intro e
      rw [← this, e, r0]
    · intro e
      exact r.injective (by rw [this, e, r0])

/-- Every subgroup of index `n` comes from a connected covering with `n` storeys. -/
theorem closing_surjective {n : ℕ} [NeZero n] (H : Subgroup F) (h : H.index = n) :
    ∃ σ : Fin 2 → Perm (Fin n), Connected σ ∧ closing σ = H := by
  have hc : Nat.card (F ⧸ H) = n := h
  have hn : Nat.card (F ⧸ H) ≠ 0 := by rw [hc]; exact NeZero.ne n
  let e' : (F ⧸ H) ≃ Fin n := (Nat.equivFinOfCardPos hn).trans (finCongr hc)
  let e : (F ⧸ H) ≃ Fin n := e'.trans (swap (e' ↑(1 : F)) 0)
  have e0 : e ↑(1 : F) = 0 := by simp [e]
  let σ (i : Fin 2) : Perm (Fin n) := e.permCongrHom (MulAction.toPermHom F (F ⧸ H) (.of i))
  have hσ : act σ = e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom F (F ⧸ H)) :=
    FreeGroup.ext_hom _ _ fun i => by simp [act, σ]
  have eq (w : F) (z : F ⧸ H) : act σ w (e z) = e (w • z) := by
    rw [hσ]
    change e (w • e.symm (e z)) = _
    rw [e.symm_apply_apply]
  refine ⟨σ, fun x y => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    obtain ⟨w, hw⟩ := MulAction.exists_smul_eq F a b
    exact ⟨w, (eq w a).trans (congrArg e hw)⟩
  · refine Eq.trans ?_ (MulAction.stabilizer_quotient H)
    ext w
    rw [mem_closing, ← e0, eq, e.injective.eq_iff]
    rfl

/-! ### The storeys are the cosets, in the order of the text -/

open Loops in
/-- "The storeys are its cosets: two loops end at the same point above exactly when one is the other
with an element of `H` put before it." Here a word is followed from its first letter on, and the
element of `H` is a word that leads the marked storey `x` back to itself. -/
theorem cosets {S : Type*} (σ : Fin 2 → Perm S) (x : S) (u v : Word (Fin 2)) :
    walk σ u x = walk σ v x ↔
      ∃ h : Word (Fin 2), walk σ h x = x ∧ FreeGroup.mk u = FreeGroup.mk (h ++ v) := by
  have back (w : Word (Fin 2)) : Cancels (w ++ bar w) := by
    rw [cancels_iff_mk, bar_eq, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]
  constructor
  · intro e
    refine ⟨u ++ bar v, ?_, ?_⟩
    · rw [walk_append, e, ← walk_append, walk_cancels σ (back v)]
    · simp only [← FreeGroup.mul_mk, bar_eq, ← FreeGroup.inv_mk, inv_mul_cancel_right]
  · rintro ⟨h, hh, e⟩
    have c : Cancels (u ++ bar (h ++ v)) := by
      rw [cancels_iff_mk, bar_eq, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, e, mul_inv_cancel]
    have d : Cancels (bar (h ++ v) ++ (h ++ v)) := by
      rw [cancels_iff_mk, bar_eq, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel]
    have := walk_cancels σ d (walk σ u x)
    rw [walk_append, ← walk_append σ u, walk_cancels σ c] at this
    rw [← this, walk_append, hh]

/-- "To mark another point is to pass to a conjugate subgroup": the elements that lead the storey
`act σ g 0` back to itself are the conjugates by `g` of those that lead `0` back to itself. -/
theorem another_point {n : ℕ} [NeZero n] (σ : Fin 2 → Perm (Fin n)) (g w : F) :
    act σ w (act σ g 0) = act σ g 0 ↔ g⁻¹ * w * g ∈ closing σ := by
  rw [← Perm.mul_apply, ← map_mul, closing_eq, mul_assoc]

/-! ### Two and three storeys -/

/-- A test for being connected: no proper set of storeys is kept by both permutations. -/
def Whole {n : ℕ} (σ : Fin 2 → Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), (∀ i, ∀ x ∈ S, σ i x ∈ S) → S = ∅ ∨ S = Finset.univ

instance {n : ℕ} (σ : Fin 2 → Perm (Fin n)) : Decidable (Whole σ) :=
  inferInstanceAs (Decidable (∀ _ : Finset _, _))

theorem connected_iff {n : ℕ} (σ : Fin 2 → Perm (Fin n)) : Connected σ ↔ Whole σ := by
  classical
  constructor
  · intro h S hS
    rcases S.eq_empty_or_nonempty with e | ⟨x, hx⟩
    · exact .inl e
    refine .inr (Finset.eq_univ_iff_forall.mpr fun y => ?_)
    have keep (i) : S.map (σ i).toEmbedding = S :=
      Finset.eq_of_subset_of_card_le (fun z hz => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
        exact hS i t ht) (by simp)
    have all (w : F) : ∀ z, z ∈ S ↔ act σ w z ∈ S := by
      induction w using FreeGroup.induction_on with
      | one => simp
      | of i =>
        intro z
        have : act σ (.of i) z = σ i z := by simp [act]
        rw [this]
        refine ⟨hS i z, fun hz => ?_⟩
        rw [← keep i] at hz
        simpa using hz
      | inv_of i ih =>
        intro z
        rw [ih (act σ (.of i)⁻¹ z), ← Perm.mul_apply, ← map_mul]
        simp
      | mul u v hu hv => intro z; rw [map_mul, Perm.mul_apply, ← hu, ← hv]
    obtain ⟨w, rfl⟩ := h x y
    exact (all w x).mp hx
  · intro h x y
    let S : Finset (Fin n) := Finset.univ.filter fun y => ∃ w, act σ w x = y
    have : S = ∅ ∨ S = Finset.univ := h S fun i z hz => by
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .of i * w, by
        rw [map_mul, Perm.mul_apply, hw]; simp [act]⟩
    rcases this with e | e
    · have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by simp⟩
      simp [e] at this
    · exact (Finset.mem_filter.mp (e ▸ Finset.mem_univ y : y ∈ S)).2

/-- The pairs of a list are, up to renaming with `0` marked, all the connected coverings. -/
theorem count_marked {n : ℕ} [NeZero n] {k : ℕ} (rep : Fin k → Fin 2 → Perm (Fin n))
    (conn : ∀ i, Whole (rep i))
    (diff : ∀ i j, (∃ r : Perm (Fin n), r 0 = 0 ∧ Renames r (rep i) (rep j)) → i = j)
    (all : ∀ s t : Perm (Fin n), Whole ![s, t] →
      ∃ i, ∃ r : Perm (Fin n), r 0 = 0 ∧ Renames r (rep i) ![s, t]) :
    Nat.card {H : Subgroup F // H.index = n} = k := by
  let f (i : Fin k) : {H : Subgroup F // H.index = n} :=
    ⟨closing (rep i), closing_index ((connected_iff _).mpr (conn i))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact diff i j ((closing_inj ((connected_iff _).mpr (conn i))).mp (congrArg Subtype.val h))
    · rintro ⟨H, h⟩
      obtain ⟨σ, hσ, e⟩ := closing_surjective H h
      have pair : σ = ![σ 0, σ 1] := by ext i : 1; fin_cases i <;> rfl
      rw [pair] at hσ e
      obtain ⟨i, r⟩ := all _ _ ((connected_iff _).mp hσ)
      exact ⟨i, Subtype.ext (((closing_inj ((connected_iff _).mpr (conn i))).mpr r).trans e)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- The connected coverings with two storeys. -/
def two : Fin 3 → Fin 2 → Perm (Fin 2) :=
  ![![1, swap 0 1], ![swap 0 1, 1], ![swap 0 1, swap 0 1]]

/-- The connected coverings with three storeys, one for each up to renaming. -/
def three : Fin 7 → Fin 2 → Perm (Fin 3) :=
  ![![1, finRotate 3], ![swap 1 2, swap 0 1], ![swap 1 2, finRotate 3], ![finRotate 3, 1],
    ![finRotate 3, swap 1 2], ![finRotate 3, finRotate 3], ![finRotate 3, (finRotate 3)⁻¹]]

/-- The connected coverings with three storeys of which one is marked. -/
def marked : Fin 13 → Fin 2 → Perm (Fin 3) :=
  ![![1, finRotate 3], ![swap 1 2, swap 0 1], ![swap 1 2, finRotate 3], ![swap 0 1, swap 1 2],
    ![swap 0 1, finRotate 3], ![swap 0 1, (finRotate 3)⁻¹], ![swap 0 1, swap 0 2],
    ![finRotate 3, 1], ![finRotate 3, swap 1 2], ![finRotate 3, swap 0 1],
    ![finRotate 3, finRotate 3], ![finRotate 3, (finRotate 3)⁻¹], ![finRotate 3, swap 0 2]]

/-- `rep` lists all connected coverings with `n` storeys, each once up to renaming the storeys. -/
def ListsAll {n k : ℕ} (rep : Fin k → Fin 2 → Perm (Fin n)) : Prop :=
  (∀ i, Connected (rep i)) ∧ (∀ i j, (∃ r, Renames r (rep i) (rep j)) → i = j) ∧
    ∀ σ : Fin 2 → Perm (Fin n), Connected σ → ∃ i r, Renames r (rep i) σ

theorem listsAll {n k : ℕ} (rep : Fin k → Fin 2 → Perm (Fin n)) (conn : ∀ i, Whole (rep i))
    (diff : ∀ i j, (∃ r, Renames r (rep i) (rep j)) → i = j)
    (all : ∀ s t : Perm (Fin n), Whole ![s, t] → ∃ i r, Renames r (rep i) ![s, t]) :
    ListsAll rep := by
  refine ⟨fun i => (connected_iff _).mpr (conn i), diff, fun σ hσ => ?_⟩
  have pair : σ = ![σ 0, σ 1] := by ext i : 1; fin_cases i <;> rfl
  rw [pair] at hσ ⊢
  exact all _ _ ((connected_iff _).mp hσ)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- "With two storeys there are 3 connected coverings, with three storeys there are 7, or 13 if one
point is marked. So the free group on two letters has 13 subgroups of index 3. {thirteen}"

The lists `two`, `three` hold every connected covering with two and three storeys once, up to
renaming the storeys; the free group has 3 subgroups of index 2 and 13 of index 3. -/
theorem thirteen :
    ListsAll two ∧ ListsAll three ∧ Nat.card {H : Subgroup F // H.index = 2} = 3 ∧
      Nat.card {H : Subgroup F // H.index = 3} = 13 := by
  refine ⟨listsAll _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    listsAll _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    count_marked two (by decide +kernel) (by decide +kernel) (by decide +kernel),
    count_marked marked (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

open Arche.Lessons.Coverings in
/-- The same count for the coverings as spaces. There are seven path connected coverings of the figure
of eight with three storeys, no two of them the same over the figure of eight, and every other one is
the same as one of these. -/
theorem seven_spaces :
    ∃ (E : Fin 7 → Type) (_ : ∀ k, TopologicalSpace (E k)) (p : ∀ k, E k → FigureEightSpace.X),
      (∀ k, PathConnectedSpace (E k) ∧ IsCoveringMap (p k) ∧ ∀ x, Nat.card (p k ⁻¹' {x}) = 3) ∧
      (∀ i j, (∃ Φ : E i ≃ₜ E j, p j ∘ Φ = p i) → i = j) ∧
      ∀ (D : Type) [TopologicalSpace D] (r : D → FigureEightSpace.X), PathConnectedSpace D →
        IsCoveringMap r → (∀ x, Nat.card (r ⁻¹' {x}) = 3) → ∃ k, ∃ Φ : D ≃ₜ E k, p k ∘ Φ = r := by
  obtain ⟨E, top, p, h, diff, all, -⟩ := FigureEight.answer.{0}
  exact ⟨E, top, p, fun k => ⟨(h k).conn, (h k).cov, (h k).three⟩, diff,
    fun D _ r c v t => all D r ⟨c, v, t⟩⟩

/-- "Conversely every subgroup of `F` comes from a covering, unique up to renaming", and "the storeys
are its cosets", for coverings with `n` storeys: a connected covering has the loops that close as a
subgroup of index `n`, every subgroup of index `n` arises, and two coverings give the same subgroup
exactly when one is the other renamed, with the marked storey kept. -/
theorem same_thing (n : ℕ) [NeZero n] :
    (∀ σ : Fin 2 → Perm (Fin n), Connected σ → (closing σ).index = n) ∧
      (∀ H : Subgroup F, H.index = n → ∃ σ : Fin 2 → Perm (Fin n), Connected σ ∧ closing σ = H) ∧
      ∀ σ τ : Fin 2 → Perm (Fin n), Connected σ → Connected τ →
        (closing σ = closing τ ↔ ∃ r : Perm (Fin n), r 0 = 0 ∧ Renames r σ τ) :=
  ⟨fun _ h => closing_index h, closing_surjective, fun _ _ h _ => closing_inj h⟩

/-- "*So a subgroup of index `n` in the free group on two letters is itself free, on `n + 1`
letters.* {schreier}" -/
theorem schreier (n : ℕ) (hn : n ≠ 0) (H : Subgroup F) (h : H.index = n) :
    Nonempty (H ≃* FreeGroup (Fin (n + 1))) := by
  have : H.FiniteIndex := ⟨h ▸ hn⟩
  have rank := H.rank_add_index_eq_index_mul_natCard_add_one
  rw [Nat.card_fin, h] at rank
  let b := IsFreeGroup.basis H
  have := b.finite_of_fg
  have card : Nat.card (IsFreeGroup.Generators H) = n + 1 := by
    have : Nat.card (IsFreeGroup.Generators H) + n = n * 2 + 1 := by
      rw [← b.rank_eq_nat_card]
      exact rank
    omega
  exact ⟨b.repr.trans (FreeGroup.freeGroupCongr (Nat.equivFinOfCardPos (by omega) |>.trans
    (finCongr card)))⟩

end Arche.Developments.Treatises.Loops3
