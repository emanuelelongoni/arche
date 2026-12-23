import Arche.Lessons.Species.Virtual
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
Molecular species: orbits of the symmetric groups, subgroups up to conjugation, and the
decomposition of a species.
-/

namespace Arche.Lessons.Species.Molecular
open Shared Shared.Joyal Virtual Operations

variable {F G M N : Joyal} {U V : Type} [Finite U] [Finite V]

/-- The species has no structures. -/
def Empty' (F : Joyal) : Prop := ∀ (U : Type) [Finite U], IsEmpty (F.Str U)

/-- `M ≠ 0`, and `M ≅ F + G` implies `F = 0` or `G = 0`. -/
def IsMolecular (M : Joyal) : Prop :=
  ¬ Empty' M ∧ ∀ F G : Joyal, Nonempty (Iso M (add F G)) → Empty' F ∨ Empty' G

/-- All structures arise from the structure `a` on `{1, …, n}` by transport. -/
def OneOrbit (M : Joyal) (n : ℕ) (a : M.Str (Fin n)) : Prop :=
  ∀ (U : Type) [Finite U] (b : M.Str U), ∃ σ : Fin n ≃ U, M.map σ a = b

/-! ### Step 1: species and orbits -/

/-- The part of a species given by a property that the transports preserve. -/
def part (F : Joyal) (P : (U : Type) → [Finite U] → F.Str U → Prop)
    (hP : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.Str U), P U a → P V (F.map σ a)) :
    Joyal where
  Str U _ := {a : F.Str U // P U a}
  map σ a := ⟨F.map σ a.1, hP σ a.1 a.2⟩
  fin _ _ := inferInstance
  map_id a := Subtype.ext (F.map_id a.1)
  map_comp σ τ a := Subtype.ext (F.map_comp σ τ a.1)

/-- The orbits of the groups `S_n` on the sets `F[{1, …, n}]`, for all `n`. -/
abbrev Orbits (F : Joyal) :=
  Σ n : ℕ, MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (F.Str (Fin n))

/-- The orbit to which a structure belongs. -/
noncomputable def orbitOf (b : F.Str U) : Orbits F :=
  ⟨Nat.card U, Quotient.mk _ (F.map (Finite.equivFin U) b)⟩

/-- `b = F[σ](a)` with `a` in the orbit `O`. -/
lemma orbitOf_eq {n : ℕ} (a : F.Str (Fin n)) (σ : Fin n ≃ U) :
    orbitOf (F.map σ a) = ⟨n, Quotient.mk _ a⟩ := by
  obtain rfl : n = Nat.card U := by simpa using Nat.card_congr σ
  refine Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨σ.trans (Finite.equivFin U), ?_⟩))
  exact F.map_comp _ _ _

lemma orbitOf_map (σ : U ≃ V) (b : F.Str U) : orbitOf (F.map σ b) = orbitOf b := by
  have h : F.map ((Finite.equivFin U).symm.trans σ) (F.map (Finite.equivFin U) b) = F.map σ b := by
    rw [← F.map_comp]; exact F.map_eq_map (fun x => by simp) b
  rw [← h, orbitOf_eq]; rfl

/-- The subspecies `F_O`. -/
noncomputable def orbitPart (F : Joyal) (O : Orbits F) : Joyal :=
  part F (fun _ _ b => orbitOf b = O) fun σ a h => (orbitOf_map σ a).trans h

/-- `F_O[U]` is the set of all `F[σ](a)` with `a` in `O`. -/
lemma mem_orbitPart (O : Orbits F) (b : F.Str U) :
    orbitOf b = O ↔ ∃ (a : F.Str (Fin O.1)) (σ : Fin O.1 ≃ U), Quotient.mk _ a = O.2 ∧ F.map σ a = b := by
  constructor
  · rintro rfl
    exact ⟨_, (Finite.equivFin U).symm, rfl, F.map_symm_map _ b⟩
  · rintro ⟨a, σ, h, rfl⟩
    rw [orbitOf_eq, h]

/-- The sum of a family of species, finitely many of which have structures on each set. -/
def sum {I : Type} (M : I → Joyal) (h : ∀ n, Finite {i // Nonempty ((M i).Str (Fin n))}) : Joyal where
  Str U _ := Σ i, (M i).Str U
  map σ s := ⟨s.1, (M s.1).map σ s.2⟩
  fin U _ := by
    have := h (Nat.card U)
    let f : (Σ i, (M i).Str U) →
        Σ i : {i // Nonempty ((M i).Str (Fin (Nat.card U)))}, (M i).Str U :=
      fun s => ⟨⟨s.1, ⟨(M s.1).map (Finite.equivFin U) s.2⟩⟩, s.2⟩
    refine Finite.of_injective f ?_
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    exact congrArg (fun s : Σ i : {i // Nonempty ((M i).Str (Fin (Nat.card U)))}, (M i).Str U =>
      (⟨s.1, s.2⟩ : Σ i, (M i).Str U)) h
  map_id := by rintro U _ ⟨k, a⟩; exact Sigma.ext rfl (heq_of_eq (map_id _ a))
  map_comp := by rintro U V W _ _ _ σ τ ⟨k, a⟩; exact Sigma.ext rfl (heq_of_eq (map_comp _ σ τ a))

lemma orbits_finite (F : Joyal) (n : ℕ) : Finite {O // Nonempty ((orbitPart F O).Str (Fin n))} := by
  refine Finite.of_surjective (fun a : F.Str (Fin n) => ⟨orbitOf a, ⟨⟨a, rfl⟩⟩⟩) ?_
  rintro ⟨O, ⟨⟨a, rfl⟩⟩⟩
  exact ⟨a, rfl⟩

/-- A species is the sum of the subspecies that belong to its orbits. -/
noncomputable def decompose (F : Joyal) : Iso (sum (orbitPart F) (orbits_finite F)) F :=
  ⟨fun _ _ => ⟨fun s => s.2.1, fun b => ⟨orbitOf b, b, rfl⟩, by rintro ⟨_, b, rfl⟩; rfl,
    fun _ => rfl⟩, fun _ _ => rfl⟩

lemma orbitPart_oneOrbit (n : ℕ) (a : F.Str (Fin n)) :
    OneOrbit (orbitPart F ⟨n, Quotient.mk _ a⟩) n
      ⟨a, by have := orbitOf_eq a (Equiv.refl _); rwa [F.map_id] at this⟩ := by
  rintro U _ ⟨b, hb⟩
  obtain ⟨a', σ, h, rfl⟩ := (mem_orbitPart _ b).mp hb
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hg : F.map g a = a' := hg
  exact ⟨g.trans σ, Subtype.ext ((F.map_comp g σ a).trans (by rw [hg]))⟩

/-- A species with a single orbit is molecular. -/
lemma OneOrbit.isMolecular {n : ℕ} {a : M.Str (Fin n)} (h : OneOrbit M n a) : IsMolecular M := by
  refine ⟨fun e => (e (Fin n)).false a, ?_⟩
  rintro F G ⟨e⟩
  have key {U : Type} [Finite U] (y : (add F G).Str U) : ∃ σ, (add F G).map σ (e.app _ a) = y := by
    obtain ⟨σ, hσ⟩ := h U ((e.app U).symm y)
    exact ⟨σ, by rw [← e.nat, hσ, Equiv.apply_symm_apply]⟩
  rcases ha : e.app _ a with x | x
  · refine .inr fun U _ => ⟨fun y => ?_⟩
    obtain ⟨σ, hσ⟩ := key (Sum.inr y : F.Str U ⊕ G.Str U)
    rw [ha] at hσ
    exact Sum.inl_ne_inr hσ
  · refine .inl fun U _ => ⟨fun y => ?_⟩
    obtain ⟨σ, hσ⟩ := key (Sum.inl y : F.Str U ⊕ G.Str U)
    rw [ha] at hσ
    exact Sum.inr_ne_inl hσ

open Classical in
/-- A molecular species has a single orbit, as it is the sum of an orbit and the rest. -/
lemma IsMolecular.oneOrbit (h : IsMolecular M) : ∃ n a, OneOrbit M n a := by
  obtain ⟨U, _, ⟨b⟩⟩ : ∃ (U : Type) (_ : Finite U), Nonempty (M.Str U) := by
    by_contra! k
    exact h.1 fun U _ => k U inferInstance
  let a := M.map (Finite.equivFin U) b
  let O : Orbits M := ⟨_, Quotient.mk _ a⟩
  let R := part M (fun _ _ b => orbitOf b ≠ O) fun σ a h h' => h ((orbitOf_map σ a).symm.trans h')
  have e : Iso (add (orbitPart M O) R) M :=
    ⟨fun U _ => Equiv.sumCompl fun b : M.Str U => orbitOf b = O, by
      rintro U V _ _ σ (a | a) <;> rfl⟩
  refine ⟨_, a, fun V _ c => ?_⟩
  have hR := (h.2 _ _ ⟨e.symm⟩).resolve_left fun h' => (h' U).false ⟨b, rfl⟩
  have hc : orbitOf c = O := by
    by_contra hc
    exact (hR V).false ⟨c, hc⟩
  obtain ⟨σ, hσ⟩ := orbitPart_oneOrbit _ a V ⟨c, hc⟩
  exact ⟨σ, congrArg Subtype.val hσ⟩

/-- Part (b), existence. -/
theorem exists_sum (F : Joyal) : ∃ (I : Type) (M : I → Joyal)
    (h : ∀ n, Finite {i // Nonempty ((M i).Str (Fin n))}),
    (∀ i, IsMolecular (M i)) ∧ Nonempty (Iso F (sum M h)) := by
  refine ⟨Orbits F, orbitPart F, orbits_finite F, ?_, ⟨(decompose F).symm⟩⟩
  rintro ⟨n, a⟩
  induction a using Quotient.inductionOn
  exact (orbitPart_oneOrbit n _).isMolecular

section Unique
variable {I J : Type} {M : I → Joyal} {N : J → Joyal}
  {hM : ∀ n, Finite {i // Nonempty ((M i).Str (Fin n))}}
  {hN : ∀ n, Finite {i // Nonempty ((N i).Str (Fin n))}}

/-- An isomorphism of sums carries the single orbit of a summand into one summand. -/
lemma summand (m : ∀ i, IsMolecular (M i)) (e : Iso (sum M hM) (sum N hN)) (i : I) :
    ∃ j, ∀ (U : Type) [Finite U] (c : (M i).Str U), (e.app U ⟨i, c⟩).1 = j := by
  obtain ⟨n, a, h⟩ := (m i).oneOrbit
  refine ⟨(e.app _ ⟨i, a⟩).1, fun U _ c => ?_⟩
  obtain ⟨σ, rfl⟩ := h U c
  exact congrArg Sigma.fst (e.nat σ ⟨i, a⟩)

/-- Part (b), uniqueness: the summands are determined up to order and isomorphism. -/
theorem unique_sum (m : ∀ i, IsMolecular (M i)) (m' : ∀ j, IsMolecular (N j))
    (e : Iso (sum M hM) (sum N hN)) : ∃ f : I ≃ J, ∀ i, Nonempty (Iso (M i) (N (f i))) := by
  choose f hf using summand m e
  choose g hg using summand m' e.symm
  have ne (i) : ∃ (U : Type) (_ : Finite U), Nonempty ((M i).Str U) := by
    obtain ⟨n, a, _⟩ := (m i).oneOrbit; exact ⟨_, inferInstance, ⟨a⟩⟩
  have ne' (i) : ∃ (U : Type) (_ : Finite U), Nonempty ((N i).Str U) := by
    obtain ⟨n, a, _⟩ := (m' i).oneOrbit; exact ⟨_, inferInstance, ⟨a⟩⟩
  have gf (i) : g (f i) = i := by
    obtain ⟨U, _, ⟨c⟩⟩ := ne i
    have h : e.symm.app U (e.app U ⟨i, c⟩) = ⟨i, c⟩ := (e.app U).symm_apply_apply _
    have k := hg _ U (e.app U ⟨i, c⟩).2
    rw [← hf i U c, ← k]
    exact congrArg Sigma.fst h
  have fg (j) : f (g j) = j := by
    obtain ⟨U, _, ⟨c⟩⟩ := ne' j
    have h : e.app U (e.symm.app U ⟨j, c⟩) = ⟨j, c⟩ := (e.app U).apply_symm_apply _
    have k := hf _ U (e.symm.app U ⟨j, c⟩).2
    rw [← hg j U c, ← k]
    exact congrArg Sigma.fst h
  refine ⟨⟨f, g, gf, fg⟩, fun i => ⟨.ofBijective
    (fun U _ c => Equiv.sigmaSubtype (f i) ⟨e.app U ⟨i, c⟩, hf i U c⟩) ?_ ?_⟩⟩
  · intro U V _ _ σ c
    have key : ∀ (x : (sum N hN).Str U) (y : (sum N hN).Str V) (hx : x.1 = f i) (hy : y.1 = f i),
        y = (sum N hN).map σ x →
        Equiv.sigmaSubtype (f i) ⟨y, hy⟩ = (N (f i)).map σ (Equiv.sigmaSubtype (f i) ⟨x, hx⟩) := by
      rintro ⟨j, x⟩ _ hx hy rfl
      obtain rfl : j = f i := hx
      rfl
    exact key _ _ _ _ (e.nat σ ⟨i, c⟩)
  · intro U _
    refine (Equiv.sigmaSubtype (f i)).bijective.comp ⟨fun c d h => ?_, ?_⟩
    · have := (e.app U).injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj this).2
    · rintro ⟨x, hx⟩
      have h := (e.app U).apply_symm_apply x
      rcases hy : (e.app U).symm x with ⟨i', c⟩
      rw [hy] at h
      obtain rfl : i' = i := by
        rw [← gf i', ← gf i, ← hx, ← h, hf i' U c]
      exact ⟨c, Subtype.ext h⟩

end Unique

/-! ### Step 2: classification -/

/-- `λ` and `λ h` are in the same class for `h ∈ H`. -/
def classes (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (U : Type) : Setoid (Fin n ≃ U) where
  r l m := ∃ h ∈ H, m = h.trans l
  iseqv := ⟨fun l => ⟨1, H.one_mem, rfl⟩, by
    rintro l _ ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, by ext x; simp⟩, by
    rintro l _ _ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨h * k, H.mul_mem hh hk, rfl⟩⟩

/-- The species `M_H`. -/
def mol (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Joyal where
  Str U _ := Quotient (classes n H U)
  map {U V} _ _ σ := Quotient.map (sa := classes n H U) (sb := classes n H V) (fun l => l.trans σ) (by
    rintro l _ ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩)
  fin U _ := inferInstance
  map_id := by rintro U _ ⟨l⟩; rfl
  map_comp := by rintro U V W _ _ _ σ τ ⟨l⟩; rfl

/-- The class of the identity. -/
def base (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : (mol n H).Str (Fin n) :=
  Quotient.mk _ (Equiv.refl _)

lemma mol_oneOrbit (n : ℕ) (H) : OneOrbit (mol n H) n (base n H) := by
  rintro U _ ⟨l⟩
  exact ⟨l, rfl⟩

/-- `M_H` has no structures on sets with a number of elements other than `n`. -/
lemma mol_empty {n : ℕ} (H) (h : Nat.card U ≠ n) : IsEmpty ((mol n H).Str U) :=
  ⟨fun a => by obtain ⟨σ, _⟩ := mol_oneOrbit n H U a; exact h (by simpa using (Nat.card_congr σ).symm)⟩

lemma mem_stabilizer {n : ℕ} (a : M.Str (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) a ↔ M.map σ a = a := Iff.rfl

/-- The stabiliser of the class of the identity is `H`. -/
lemma stabilizer_base (n : ℕ) (H) : MulAction.stabilizer (Equiv.Perm (Fin n)) (base n H) = H := by
  ext σ
  rw [mem_stabilizer]
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := Quotient.exact (s := classes n H (Fin n)) h
    have e : σ * k = 1 := e.symm
    rw [eq_inv_of_mul_eq_one_left e]; exact H.inv_mem hk
  · intro h
    exact Quotient.sound (s := classes n H (Fin n)) ⟨σ⁻¹, H.inv_mem h, by ext x; simp⟩

/-- The class of `λ` is sent to `M[λ](a)`: an isomorphism `M_H ≅ M`, for the stabiliser `H`. -/
noncomputable def classify {n : ℕ} {a : M.Str (Fin n)} (h : OneOrbit M n a) :
    Iso (mol n (MulAction.stabilizer (Equiv.Perm (Fin n)) a)) M :=
  .ofBijective (fun U _ => Quotient.lift (s := classes n _ U) (fun l => M.map l a) (by
      rintro l _ ⟨k, hk, rfl⟩
      exact ((M.map_comp k l a).trans (congrArg _ hk)).symm))
    (by rintro U V _ _ σ ⟨l⟩; exact M.map_comp _ _ _)
    (by
      intro U _
      refine ⟨?_, fun b => ?_⟩
      · rintro ⟨l⟩ ⟨m⟩ e
        have e : M.map l a = M.map m a := e
        refine Quotient.sound (s := classes n _ U) ⟨m.trans l.symm, ?_, by ext x; simp⟩
        rw [mem_stabilizer, M.map_comp, ← e, M.map_symm_map]
      · obtain ⟨σ, hσ⟩ := h U b
        exact ⟨Quotient.mk _ σ, hσ⟩)

lemma OneOrbit.move {n : ℕ} {a : M.Str (Fin n)} (h : OneOrbit M n a) (g : Equiv.Perm (Fin n)) :
    OneOrbit M n (g • a) := fun U _ b => by
  obtain ⟨σ, hσ⟩ := h U b
  refine ⟨g.symm.trans σ, ?_⟩
  rw [M.map_comp, smul_def, M.map_symm_map, hσ]

/-- `M_H ≅ M_K` holds exactly if `H` and `K` are conjugate. -/
theorem mol_iso {n : ℕ} {H K : Subgroup (Equiv.Perm (Fin n))} :
    Nonempty (Iso (mol n H) (mol n K)) ↔
      ∃ g : Equiv.Perm (Fin n), K = H.map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨e⟩
    -- the stabilisers of the points of one orbit are conjugate
    obtain ⟨g, hg⟩ := mol_oneOrbit n K _ (e.app _ (base n H))
    have hg : g • base n K = e.app _ (base n H) := hg
    have s : MulAction.stabilizer (Equiv.Perm (Fin n)) (e.app _ (base n H)) = H := by
      refine Eq.trans ?_ (stabilizer_base n H)
      ext σ
      rw [mem_stabilizer, mem_stabilizer, ← e.nat, Equiv.apply_eq_iff_eq]
    refine ⟨g⁻¹, ?_⟩
    rw [← s, ← hg, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul, stabilizer_base]
  · rintro ⟨g, rfl⟩
    have e := classify ((mol_oneOrbit n H).move g)
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, stabilizer_base] at e
    exact ⟨e.symm⟩

/-- Part (a): the `M_H` are the molecular species. -/
theorem molecular_iff : IsMolecular M ↔ ∃ n H, Nonempty (Iso (mol n H) M) := by
  constructor
  · intro h
    obtain ⟨n, a, ha⟩ := h.oneOrbit
    exact ⟨n, _, ⟨classify ha⟩⟩
  · rintro ⟨n, H, ⟨e⟩⟩
    refine OneOrbit.isMolecular (n := n) (a := e.app _ (base n H)) fun U _ b => ?_
    obtain ⟨σ, hσ⟩ := mol_oneOrbit n H U ((e.app U).symm b)
    exact ⟨σ, by rw [← e.nat, hσ, Equiv.apply_symm_apply]⟩

/-! ### Three points -/

/-- `X^3`, as lists of three blocks with one element each. -/
lemma lists_point : ∃ a : (lists point 3).Str (Fin 3), OneOrbit (lists point 3) 3 a ∧
    MulAction.stabilizer (Equiv.Perm (Fin 3)) a = ⊥ := by
  have c (i : Fin 3) : Nat.card {x : Fin 3 // id x = i} = 1 := by simp
  refine ⟨⟨id, fun i => ⟨c i⟩⟩, ?_, ?_⟩
  · rintro U _ ⟨f, b⟩
    have hf : Function.Bijective f := by
      rw [Function.bijective_iff_existsUnique]
      intro i
      obtain ⟨h₁, h₂⟩ := Nat.card_eq_one_iff_unique.mp (b i).1
      obtain ⟨x, hx⟩ := h₂
      exact ⟨x, hx, fun y hy => congrArg Subtype.val (h₁.elim ⟨y, hy⟩ ⟨x, hx⟩)⟩
    exact ⟨(Equiv.ofBijective f hf).symm, lists_ext rfl fun i => rfl⟩
  · rw [eq_bot_iff]
    intro σ h
    have h : (id ∘ σ.symm : Fin 3 → Fin 3) = id := congrArg Sigma.fst h
    have h' : σ.symm = 1 := Equiv.ext fun x => congrFun h x
    exact inv_eq_one.mp h'

/-- `E_2`, with one structure on sets with two elements only. -/
def pairs : Joyal := ⟨fun U _ => PLift (Nat.card U = 2),
  fun σ a => ⟨(Nat.card_congr σ.symm).trans a.1⟩,
  fun _ _ => inferInstance, fun _ => rfl, fun _ _ _ => rfl⟩

/-- `E_3`. -/
def triples : Joyal := ⟨fun U _ => PLift (Nat.card U = 3),
  fun σ a => ⟨(Nat.card_congr σ.symm).trans a.1⟩,
  fun _ _ => inferInstance, fun _ => rfl, fun _ _ _ => rfl⟩

/-- `C_3`: the cyclic orders of three elements, given by the map to the next element. -/
def cyclic : Joyal where
  Str U _ := {π : Equiv.Perm U // (∀ x y, π.SameCycle x y) ∧ Nat.card U = 3}
  map σ π := ⟨(σ.symm.trans π.1).trans σ, by
    refine ⟨fun x y => ?_, (Nat.card_congr σ.symm).trans π.2.2⟩
    obtain ⟨k, hk⟩ := π.2.1 (σ.symm x) (σ.symm y)
    refine ⟨k, ?_⟩
    have e : (σ.symm.trans π.1).trans σ = σ.permCongrHom π.1 := rfl
    rw [e, ← map_zpow]
    change σ ((π.1 ^ k) (σ.symm x)) = y
    rw [hk, Equiv.apply_symm_apply]⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

lemma numbering (h : Nat.card U = 3) : Nonempty (Fin 3 ≃ U) :=
  ⟨(Finite.equivFinOfCardEq h).symm⟩

lemma triples_orbit : ∃ a : triples.Str (Fin 3), OneOrbit triples 3 a ∧
    MulAction.stabilizer (Equiv.Perm (Fin 3)) a = ⊤ := by
  refine ⟨⟨by simp⟩, fun U _ b => ?_, eq_top_iff.mpr fun _ _ => rfl⟩
  exact ⟨(numbering b.1).some, rfl⟩

lemma cyclic_orbit : ∃ a : cyclic.Str (Fin 3), OneOrbit cyclic 3 a ∧
    MulAction.stabilizer (Equiv.Perm (Fin 3)) a = alternatingGroup (Fin 3) := by
  have h₀ : ∀ x y : Fin 3, (finRotate 3).SameCycle x y := by
    have : ∀ x y : Fin 3, ∃ k : Fin 3, ((finRotate 3) ^ (k : ℕ)) x = y := by decide
    intro x y
    obtain ⟨k, hk⟩ := this x y
    exact ⟨(k : ℕ), by rw [zpow_natCast]; exact hk⟩
  let a : cyclic.Str (Fin 3) := ⟨finRotate 3, h₀, by simp⟩
  have tr : ∀ π : Equiv.Perm (Fin 3), (∀ x, π x ≠ x) →
      ∃ σ : Equiv.Perm (Fin 3), (σ.symm.trans (finRotate 3)).trans σ = π := by decide
  refine ⟨a, fun U _ b => ?_, ?_⟩
  · obtain ⟨τ⟩ := numbering b.2.2
    let c := cyclic.map τ.symm b
    have hc : ∀ x, c.1 x ≠ x := by
      intro x hx
      obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨k, hk⟩ := c.2.1 x y
      exact hy (hk.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx k))
    obtain ⟨σ, hσ⟩ := tr c.1 hc
    refine ⟨σ.trans τ, ?_⟩
    have : cyclic.map σ a = c := Subtype.ext hσ
    rw [cyclic.map_comp, this]
    exact cyclic.map_map_symm τ b
  · ext σ
    have h : ∀ σ : Equiv.Perm (Fin 3),
        (σ.symm.trans (finRotate 3)).trans σ = finRotate 3 ↔ Equiv.Perm.sign σ = 1 := by decide
    rw [mem_stabilizer, Equiv.Perm.mem_alternatingGroup, ← h]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

lemma pairs_orbit : ∃ a : (mul point pairs).Str (Fin 3), OneOrbit (mul point pairs) 3 a ∧
    MulAction.stabilizer (Equiv.Perm (Fin 3)) a = Subgroup.zpowers (Equiv.swap 0 1) := by
  have h₂ : Nat.card (({2} : Set (Fin 3))ᶜ : Set (Fin 3)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl]; simp
  let a : (mul point pairs).Str (Fin 3) := ⟨{2}, ⟨by simp⟩, ⟨h₂⟩⟩
  refine ⟨a, ?_, ?_⟩
  · rintro U _ ⟨A, ⟨a⟩, ⟨b⟩⟩
    have a' : A.ncard = 1 := a
    have b' : (Aᶜ : Set U).ncard = 2 := b
    obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp a'
    have h : Nat.card U = 3 := by
      rw [← Set.ncard_add_ncard_compl ({u} : Set U), a', b']
    obtain ⟨τ⟩ := numbering h
    refine ⟨(Equiv.swap 2 (τ.symm u)).trans τ, mul_ext ?_ rfl rfl⟩
    ext x
    change ((Equiv.swap 2 (τ.symm u)).trans τ).symm x = 2 ↔ x = u
    rw [Equiv.symm_apply_eq]
    simp
  · ext σ
    have k : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rw [mem_stabilizer]
    trans σ 2 = 2
    · constructor
      · intro h
        have h : (σ.symm ⁻¹' {2} : Set (Fin 3)) = {2} := congrArg Sigma.fst h
        have : (2 : Fin 3) ∈ (σ.symm ⁻¹' {2} : Set (Fin 3)) := by rw [h]; rfl
        exact ((Equiv.symm_apply_eq σ).mp this).symm
      · intro h
        refine mul_ext ?_ rfl rfl
        ext x
        change σ.symm x = 2 ↔ x = 2
        rw [Equiv.symm_apply_eq, h]
    · rw [k]
      constructor
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      · rintro ⟨m, rfl⟩
        have h2 : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
        · left; simp only [zpow_mul, h2, one_zpow]
        · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

/-- The subgroups of `S_3` up to conjugation. -/
lemma subgroups_three (H : Subgroup (Equiv.Perm (Fin 3))) :
    H = ⊥ ∨ (∃ g : Equiv.Perm (Fin 3), H = (Subgroup.zpowers (Equiv.swap 0 1)).map
      (MulAut.conj g).toMonoidHom) ∨ H = alternatingGroup (Fin 3) ∨ H = ⊤ := by
  classical
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have hd : Nat.card H ∣ 6 := c6 ▸ H.card_subgroup_dvd_card
  have : Nat.card H ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have h6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h6] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h
  · exact .inl (Subgroup.card_eq_one.mp h)
  · right; left
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h])
    have k : ∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 → x ≠ 1 →
        ∃ g : Equiv.Perm (Fin 3), g * Equiv.swap 0 1 * g⁻¹ = x := by decide
    have hx' : orderOf (x : Equiv.Perm (Fin 3)) = 2 := by rw [Subgroup.orderOf_coe, hx]
    obtain ⟨g, hg⟩ := k x (by rw [← hx', pow_orderOf_eq_one]) (by
      intro h1; rw [h1, orderOf_one] at hx'; omega)
    refine ⟨g, ?_⟩
    rw [MonoidHom.map_zpowers]
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]
      change g * Equiv.swap 0 1 * g⁻¹ ∈ H
      rw [hg]; exact x.2
    · rw [h, Nat.card_zpowers]
      change 2 ≤ orderOf (g * Equiv.swap 0 1 * g⁻¹)
      rw [hg, hx']
  · right; right; left
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      have k : ∀ x : Equiv.Perm (Fin 3), x ^ 3 = 1 → Equiv.Perm.sign x = 1 := by decide
      have : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
      rw [h] at this
      exact Equiv.Perm.mem_alternatingGroup.mpr (k x (congrArg Subtype.val this))
    · rw [h, Nat.card_eq_fintype_card]; decide
  · right; right; right
    exact Subgroup.eq_top_of_card_eq _ (h.trans c6.symm)

/-- For `n = 3` the molecular species are `X^3`, `X E_2`, `C_3` and `E_3`. -/
theorem three (M : Joyal) : (IsMolecular M ∧ Nonempty (M.Str (Fin 3))) ↔
    Nonempty (Iso M (pow point 3)) ∨ Nonempty (Iso M (mul point pairs)) ∨
      Nonempty (Iso M cyclic) ∨ Nonempty (Iso M triples) := by
  obtain ⟨a₁, o₁, s₁⟩ := lists_point
  obtain ⟨a₂, o₂, s₂⟩ := pairs_orbit
  obtain ⟨a₃, o₃, s₃⟩ := cyclic_orbit
  obtain ⟨a₄, o₄, s₄⟩ := triples_orbit
  have e₁ := (classify o₁).trans (powLists point 3).symm
  have e₂ := classify o₂
  have e₃ := classify o₃
  have e₄ := classify o₄
  rw [s₁] at e₁
  rw [s₂] at e₂
  rw [s₃] at e₃
  rw [s₄] at e₄
  constructor
  · rintro ⟨h, ⟨b⟩⟩
    obtain ⟨n, H, ⟨e⟩⟩ := molecular_iff.mp h
    obtain rfl : n = 3 := by
      by_contra hn
      exact (mol_empty H (U := Fin 3) (by simpa using Ne.symm hn)).false ((e.app _).symm b)
    rcases subgroups_three H with rfl | hg | rfl | rfl
    · exact .inl ⟨e.symm.trans e₁⟩
    · obtain ⟨f⟩ := mol_iso.mpr hg
      exact .inr (.inl ⟨(f.trans e).symm.trans e₂⟩)
    · exact .inr (.inr (.inl ⟨e.symm.trans e₃⟩))
    · exact .inr (.inr (.inr ⟨e.symm.trans e₄⟩))
  · have key (H : Subgroup (Equiv.Perm (Fin 3))) (N : Joyal) (e : Iso (mol 3 H) N) (f : Iso M N) :
        IsMolecular M ∧ Nonempty (M.Str (Fin 3)) :=
      ⟨molecular_iff.mpr ⟨3, H, ⟨e.trans f.symm⟩⟩, ⟨(e.trans f.symm).app _ (base 3 H)⟩⟩
    rintro (⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩)
    exacts [key _ _ e₁ f, key _ _ e₂ f, key _ _ e₃ f, key _ _ e₄ f]

/-- The four species are different: they have `6`, `3`, `2` and `1` structures on three points. -/
theorem three_counts : (pow point 3).count 3 = 6 ∧ (mul point pairs).count 3 = 3 ∧
    cyclic.count 3 = 2 ∧ triples.count 3 = 1 := by
  -- the size of an orbit is the index of the stabiliser
  have key (M : Joyal) (a : M.Str (Fin 3)) (h : OneOrbit M 3 a) :
      M.count 3 * Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 3)) a) = 6 := by
    have o : MulAction.orbit (Equiv.Perm (Fin 3)) a = Set.univ :=
      Set.eq_univ_of_forall fun b => h _ b
    have := MulAction.index_stabilizer (Equiv.Perm (Fin 3)) a
    rw [o, Set.ncard_univ] at this
    have c := (MulAction.stabilizer (Equiv.Perm (Fin 3)) a).index_mul_card
    rw [this, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)), Fintype.card_perm] at c
    exact c
  obtain ⟨a₁, o₁, s₁⟩ := lists_point
  obtain ⟨a₂, o₂, s₂⟩ := pairs_orbit
  obtain ⟨a₃, o₃, s₃⟩ := cyclic_orbit
  obtain ⟨a₄, o₄, s₄⟩ := triples_orbit
  have k₁ := key _ a₁ o₁
  have k₂ := key _ a₂ o₂
  have k₃ := key _ a₃ o₃
  have k₄ := key _ a₄ o₄
  rw [s₁, Subgroup.card_bot, ← (powLists point 3).count_eq] at k₁
  rw [s₂, Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩] at k₂
  have c₃ : Nat.card (alternatingGroup (Fin 3)) = 3 := by rw [Nat.card_eq_fintype_card]; decide
  rw [s₃, c₃] at k₃
  rw [s₄, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm] at k₄
  have f : Nat.factorial (Fintype.card (Fin 3)) = 6 := rfl
  rw [f] at k₄
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- `comb.species.molecular.proof`: (a) the `M_H` are the molecular species, and `M_H ≅ M_K`
exactly for conjugate subgroups; (b) existence and uniqueness of the decomposition; and the four
molecular species for `n = 3`. -/
theorem molecular :
    (∀ M : Joyal, IsMolecular M ↔ ∃ n H, Nonempty (Iso (mol n H) M)) ∧
    (∀ (n m : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (K : Subgroup (Equiv.Perm (Fin m))),
      Nonempty (Iso (mol n H) (mol m K)) → n = m) ∧
    (∀ (n : ℕ) (H K : Subgroup (Equiv.Perm (Fin n))), Nonempty (Iso (mol n H) (mol n K)) ↔
      ∃ g : Equiv.Perm (Fin n), K = H.map (MulAut.conj g).toMonoidHom) ∧
    (∀ F : Joyal, ∃ (I : Type) (M : I → Joyal) (h : ∀ n, Finite {i // Nonempty ((M i).Str (Fin n))}),
      (∀ i, IsMolecular (M i)) ∧ Nonempty (Iso F (sum M h))) ∧
    (∀ (I J : Type) (M : I → Joyal) (N : J → Joyal) (hM hN), (∀ i, IsMolecular (M i)) →
      (∀ j, IsMolecular (N j)) → Nonempty (Iso (sum M hM) (sum N hN)) →
      ∃ f : I ≃ J, ∀ i, Nonempty (Iso (M i) (N (f i)))) ∧
    (∀ M : Joyal, (IsMolecular M ∧ Nonempty (M.Str (Fin 3))) ↔
      Nonempty (Iso M (pow point 3)) ∨ Nonempty (Iso M (mul point pairs)) ∨
      Nonempty (Iso M cyclic) ∨ Nonempty (Iso M triples)) ∧
    ((pow point 3).count 3 = 6 ∧ (mul point pairs).count 3 = 3 ∧
      cyclic.count 3 = 2 ∧ triples.count 3 = 1) := by
  refine ⟨fun M => molecular_iff, ?_, fun n H K => mol_iso, exists_sum,
    fun I J M N hM hN m m' ⟨e⟩ => unique_sum m m' e, three, three_counts⟩
  rintro n m H K ⟨e⟩
  by_contra h
  exact (mol_empty K (U := Fin n) (by simpa using h)).false (e.app _ (base n H))

end Arche.Lessons.Species.Molecular
