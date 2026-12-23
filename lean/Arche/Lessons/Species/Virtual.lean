import Arche.Lessons.Species.Connected
import Arche.Lessons.Species.SumProduct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
Virtual species: cancellation, the ring, and the inverse of a species with one structure on `∅`.
-/

namespace Arche.Lessons.Species.Virtual
open Shared Shared.Joyal Operations SumProduct

variable {F G H K : Joyal} {U V : Type} [Finite U] [Finite V]

/-! ### Step 1: a species is a list of finite sets with actions of the symmetric groups -/

/-- `S_n` acts on the structures on `{1, …, n}`. -/
instance action (F : Joyal) (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (F.Str (Fin n)) where
  smul σ a := F.map σ a
  one_smul a := F.map_id a
  mul_smul σ τ a := F.map_comp τ σ a

lemma smul_def (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : F.Str (Fin n)) : σ • a = F.map σ a := rfl

/-- The bijection `α_U = G[σ] α_n F[σ]⁻¹`. -/
def carry {n : ℕ} (α : F.Str (Fin n) ≃ G.Str (Fin n)) (σ : Fin n ≃ U) : F.Str U ≃ G.Str U :=
  ((F.mapEquiv σ).symm.trans α).trans (G.mapEquiv σ)

/-- It does not depend on `σ`. -/
lemma carry_eq {n : ℕ} (α : F.Str (Fin n) ≃ G.Str (Fin n))
    (h : ∀ (σ : Equiv.Perm (Fin n)) a, α (σ • a) = σ • α a) (σ τ : Fin n ≃ U) (a : F.Str U) :
    carry α σ a = carry α τ a := by
  change G.map σ (α (F.map σ.symm a)) = G.map τ (α (F.map τ.symm a))
  have e : F.map τ.symm a = (σ.trans τ.symm : Equiv.Perm (Fin n)) • F.map σ.symm a :=
    ((F.map_eq_map (fun x => by simp) a).trans (F.map_comp σ.symm (σ.trans τ.symm) a))
  rw [e, h, smul_def, ← G.map_comp]
  exact G.map_eq_map (fun x => by simp) _

/-- Two species are isomorphic exactly if for each `n` their structures on `{1, …, n}` are
isomorphic as sets with an action of `S_n`. -/
theorem iso_iff : Nonempty (Iso F G) ↔ ∀ n, ∃ α : F.Str (Fin n) ≃ G.Str (Fin n),
    ∀ (σ : Equiv.Perm (Fin n)) a, α (σ • a) = σ • α a := by
  constructor
  · rintro ⟨e⟩ n
    exact ⟨e.app (Fin n), fun σ a => e.nat σ a⟩
  · intro h
    choose α hα using h
    refine ⟨⟨fun U _ => carry (α (Nat.card U)) (Finite.equivFin U).symm, ?_⟩⟩
    intro U V _ _ σ a
    have key : ∀ (n : ℕ) (hn : n = Nat.card V) (ρ : Fin n ≃ U),
        carry (α (Nat.card V)) (Finite.equivFin V).symm (F.map σ a) =
          G.map σ (carry (α n) ρ a) := by
      rintro _ rfl ρ
      rw [carry_eq _ (hα _) _ (ρ.trans σ)]
      change G.map (ρ.trans σ) (α _ (F.map (ρ.trans σ).symm (F.map σ a))) =
        G.map σ (G.map ρ (α _ (F.map ρ.symm a)))
      rw [G.map_comp, ← F.map_comp]
      congr 3
      exact F.map_eq_map (fun x => by simp) a
    exact key _ (Nat.card_congr σ) _

/-! ### Finite sets with an action are determined by the numbers of orbits of each type -/

section Actions
variable {S X Y Z : Type} [Group S] [MulAction S X] [MulAction S Y] [MulAction S Z]

/-- Subgroups up to conjugation: the types of orbits. -/
def conj (S : Type) [Group S] : Setoid (Subgroup S) where
  r A B := ∃ g : S, B = A.map (MulAut.conj g).toMonoidHom
  iseqv := ⟨fun A => ⟨1, by ext; simp⟩, by
      rintro A _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [Subgroup.map_map]; ext; simp [Subgroup.mem_map, mul_assoc]⟩, by
      rintro A _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by rw [Subgroup.map_map]; ext; simp [Subgroup.mem_map, mul_assoc]⟩⟩

/-- The type of an orbit: the stabilisers of its points. -/
def orbitType (ω : MulAction.orbitRel.Quotient S X) : Quotient (conj S) :=
  Quotient.lift (fun x : X => Quotient.mk (conj S) (MulAction.stabilizer S x)) (by
    rintro _ y ⟨g, rfl⟩
    exact Quotient.sound ⟨g⁻¹, by
      rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]; simp⟩) ω

/-- The orbits of type `t`. -/
abbrev OfType (S X : Type) [Group S] [MulAction S X] (t : Quotient (conj S)) :=
  {ω : MulAction.orbitRel.Quotient S X // orbitType ω = t}

lemma stabilizer_inl (x : X) : MulAction.stabilizer S (Sum.inl x : X ⊕ Z) = MulAction.stabilizer S x := by
  ext g; simp [MulAction.mem_stabilizer_iff, Sum.smul_inl]

lemma stabilizer_inr (x : Z) : MulAction.stabilizer S (Sum.inr x : X ⊕ Z) = MulAction.stabilizer S x := by
  ext g; simp [MulAction.mem_stabilizer_iff, Sum.smul_inr]

/-- The orbits of a disjoint union. -/
def orbitsSum : MulAction.orbitRel.Quotient S (X ⊕ Z) ≃
    MulAction.orbitRel.Quotient S X ⊕ MulAction.orbitRel.Quotient S Z where
  toFun := Quotient.lift (Sum.map (Quotient.mk _) (Quotient.mk _)) (by
    rintro _ (y | y) ⟨g, rfl⟩
    · exact congrArg Sum.inl (Quotient.sound ⟨g, rfl⟩)
    · exact congrArg Sum.inr (Quotient.sound ⟨g, rfl⟩))
  invFun := Sum.elim (Quotient.map Sum.inl (by rintro _ y ⟨g, rfl⟩; exact ⟨g, rfl⟩))
    (Quotient.map Sum.inr (by rintro _ y ⟨g, rfl⟩; exact ⟨g, rfl⟩))
  left_inv := by rintro ⟨x | x⟩ <;> rfl
  right_inv := by rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl

lemma orbitType_sum (ω : MulAction.orbitRel.Quotient S (X ⊕ Z)) :
    orbitType ω = Sum.elim orbitType orbitType (orbitsSum ω) := by
  obtain ⟨x | x⟩ := ω
  · exact congrArg (Quotient.mk _) (stabilizer_inl x)
  · exact congrArg (Quotient.mk _) (stabilizer_inr x)

/-- The numbers of orbits of each type are added in a sum. -/
lemma card_sum [Finite X] [Finite Z] (t : Quotient (conj S)) :
    Nat.card (OfType S (X ⊕ Z) t) = Nat.card (OfType S X t) + Nat.card (OfType S Z t) := by
  rw [← Nat.card_sum]
  refine Nat.card_congr ((orbitsSum.subtypeEquiv
    (q := fun s => Sum.elim orbitType orbitType s = t) fun ω => by rw [orbitType_sum]).trans
    Equiv.subtypeSum)

/-- An isomorphism does not change the numbers of orbits. -/
lemma card_iso (e : X ≃ Y) (h : ∀ (g : S) x, e (g • x) = g • e x) (t : Quotient (conj S)) :
    Nat.card (OfType S X t) = Nat.card (OfType S Y t) := by
  have h' (g : S) (y : Y) : e.symm (g • y) = g • e.symm y := by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  let f : MulAction.orbitRel.Quotient S X ≃ MulAction.orbitRel.Quotient S Y :=
    ⟨Quotient.map e (by rintro _ y ⟨g, rfl⟩; exact ⟨g, (h g y).symm⟩),
      Quotient.map e.symm (by rintro _ y ⟨g, rfl⟩; exact ⟨g, (h' g y).symm⟩),
      by rintro ⟨x⟩; exact congrArg (Quotient.mk _) (e.symm_apply_apply x),
      by rintro ⟨x⟩; exact congrArg (Quotient.mk _) (e.apply_symm_apply x)⟩
  refine Nat.card_congr (f.subtypeEquiv fun ω => ?_)
  obtain ⟨x⟩ := ω
  have : MulAction.stabilizer S (e x) = MulAction.stabilizer S x := by
    ext g; rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← h, e.apply_eq_iff_eq]
  change Quotient.mk _ (MulAction.stabilizer S x) = t ↔ Quotient.mk _ (MulAction.stabilizer S (e x)) = t
  rw [this]

/-- The numbers of orbits of each type determine a finite set with an action. -/
lemma determined [Finite X] [Finite Y]
    (h : ∀ t, Nat.card (OfType S X t) = Nat.card (OfType S Y t)) :
    ∃ e : X ≃ Y, ∀ (g : S) x, e (g • x) = g • e x := by
  classical
  -- match the orbits of the same type
  have m (t) : Nonempty (OfType S X t ≃ OfType S Y t) := (Finite.card_eq).mp (h t)
  let φ : MulAction.orbitRel.Quotient S X ≃ MulAction.orbitRel.Quotient S Y :=
    ((Equiv.sigmaFiberEquiv orbitType).symm.trans
      (Equiv.sigmaCongrRight fun t => (m t).some)).trans (Equiv.sigmaFiberEquiv orbitType)
  have hφ (ω) : orbitType (φ ω) = orbitType ω := ((m (orbitType ω)).some ⟨ω, rfl⟩).2
  -- in matching orbits choose points with the same stabiliser
  have c (ω : MulAction.orbitRel.Quotient S X) : ∃ y : Y, Quotient.mk _ y = φ ω ∧
      MulAction.stabilizer S y = MulAction.stabilizer S ω.out := by
    obtain ⟨y, hy⟩ := (φ ω).exists_rep
    have t : orbitType (Quotient.mk (MulAction.orbitRel S Y) y) =
        orbitType (Quotient.mk (MulAction.orbitRel S X) ω.out) :=
      ((congrArg _ hy).trans (hφ ω)).trans (congrArg _ ω.out_eq.symm)
    obtain ⟨g, hg⟩ := Quotient.exact t
    refine ⟨g • y, ?_, ?_⟩
    · rw [← hy]; exact Quotient.sound ⟨g, rfl⟩
    · rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hg]
  choose y hy hs using c
  have r (x : X) : ∃ g : S, g • (Quotient.mk (MulAction.orbitRel S X) x).out = x := by
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.mk (MulAction.orbitRel S X) x).out_eq
    exact ⟨g⁻¹, by rw [← hg]; simp⟩
  choose g hg using r
  have move (a b : S) (ω) : a • ω.out = b • ω.out ↔ a • y ω = b • y ω := by
    have s (Q : Type) [MulAction S Q] (q : Q) : a • q = b • q ↔ b⁻¹ * a ∈ MulAction.stabilizer S q := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    rw [s, s, hs]
  let f (x : X) : Y := g x • y (Quotient.mk _ x)
  have orb (x : X) : (Quotient.mk _ (f x) : MulAction.orbitRel.Quotient S Y) = φ (Quotient.mk _ x) := by
    rw [← hy]; exact Quotient.sound ⟨g x, rfl⟩
  have equi (a : S) (x : X) : f (a • x) = a • f x := by
    have e : (Quotient.mk (MulAction.orbitRel S X) (a • x)) = Quotient.mk _ x :=
      Quotient.sound ⟨a, rfl⟩
    have k := hg (a • x)
    simp only [f]
    rw [e] at k ⊢
    rw [← mul_smul, ← move, mul_smul, hg, k]
  refine ⟨Equiv.ofBijective f ⟨fun x x' h => ?_, fun z => ?_⟩, equi⟩
  · have e : Quotient.mk (MulAction.orbitRel S X) x = Quotient.mk _ x' :=
      φ.injective ((orb x).symm.trans ((congrArg _ h).trans (orb x')))
    simp only [f] at h
    rw [← hg x, ← hg x', ← e]
    rw [← e] at h
    exact (move _ _ _).mpr h
  · obtain ⟨ω, hω⟩ := φ.surjective (Quotient.mk _ z)
    obtain ⟨a, ha⟩ := Quotient.exact ((hy ω).trans hω).symm
    have k : f ω.out = y ω := by
      have := (move (g ω.out) 1 ω).mp (by have := hg ω.out; rw [ω.out_eq] at this; rw [this, one_smul])
      simp only [f]
      rw [ω.out_eq, this, one_smul]
    exact ⟨a • ω.out, by rw [equi, k]; exact ha⟩

/-- Finite sets with an action can be cancelled. -/
lemma cancel [Finite X] [Finite Y] [Finite Z] (e : X ⊕ Z ≃ Y ⊕ Z)
    (h : ∀ (g : S) x, e (g • x) = g • e x) : ∃ e : X ≃ Y, ∀ (g : S) x, e (g • x) = g • e x := by
  refine determined fun t => ?_
  have := card_iso e h t
  rw [card_sum, card_sum] at this
  exact Nat.add_right_cancel this

end Actions

/-- Part (a): a summand can be cancelled. -/
theorem cancellation (h : Nonempty (Iso (add F K) (add G K))) : Nonempty (Iso F G) := by
  rw [iso_iff] at h ⊢
  intro n
  obtain ⟨α, hα⟩ := h n
  refine cancel (S := Equiv.Perm (Fin n)) (Z := K.Str (Fin n)) α fun σ x => ?_
  have e (H : Joyal) (x : H.Str (Fin n) ⊕ K.Str (Fin n)) :
      σ • x = (show H.Str (Fin n) ⊕ K.Str (Fin n) from (add H K).map σ x) := by
    rcases x with x | x <;> rfl
  rw [e, e]
  exact hα σ x

instance : IsRightCancelAdd Class := ⟨by
  rintro ⟨K⟩ ⟨F⟩ ⟨G⟩ h
  exact Quotient.sound (cancellation (K := K) (Quotient.exact h))⟩

instance : IsCancelAdd Class := AddCommMagma.IsRightCancelAdd.toIsCancelAdd Class

/-- `F - G = H - K` means that `F + K ≅ H + G`. By the cancellation this is an equivalence. -/
instance difference : Setoid (Joyal × Joyal) where
  r p q := Nonempty (Iso (add p.1 q.2) (add q.1 p.2))
  iseqv := by
    have e (F G H K : Joyal) : Nonempty (Iso (add F K) (add H G)) ↔ cls F + cls K = cls H + cls G :=
      cls_eq.symm
    refine ⟨fun p => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, ?_⟩
    rintro ⟨F, G⟩ ⟨H, K⟩ ⟨P, Q⟩ h₁ h₂
    simp only [e] at h₁ h₂ ⊢
    -- `F + K + Q = H + G + Q = P + K + G`; cancel `K`
    refine add_right_cancel (b := cls K) ?_
    calc cls F + cls Q + cls K = (cls F + cls K) + cls Q := by ring
      _ = (cls H + cls Q) + cls G := by rw [h₁]; ring
      _ = cls P + cls G + cls K := by rw [h₂]; ring

/-- The virtual species. -/
def VirtualSpecies : Type 1 := Quotient difference

/-- The virtual species `F - G`. -/
def diff (F G : Joyal) : VirtualSpecies := Quotient.mk _ (F, G)

lemma diff_eq : diff F G = diff H K ↔ cls F + cls K = cls H + cls G :=
  (Quotient.eq (r := difference)).trans cls_eq.symm

/-- Species are contained in the virtual species. -/
theorem diff_injective (F G : Joyal) : diff F zero = diff G zero ↔ Nonempty (Iso F G) := by
  rw [diff_eq, cls_zero, add_zero, add_zero, cls_eq]

instance : Zero VirtualSpecies := ⟨diff zero zero⟩
instance : One VirtualSpecies := ⟨diff one zero⟩
instance : Neg VirtualSpecies := ⟨Quotient.map (fun p => (p.2, p.1)) fun p q h => by
  have h := cls_eq.mpr h
  refine cls_eq.mp ?_
  rw [cls_add, cls_add] at h ⊢
  rw [add_comm, ← h, add_comm]⟩
instance : Add VirtualSpecies := ⟨Quotient.map₂ (fun p q => (add p.1 q.1, add p.2 q.2)) fun p q h r s k => by
  have h := cls_eq.mpr h
  have k := cls_eq.mpr k
  refine cls_eq.mp ?_
  simp only [cls_add] at h k ⊢
  calc _ = (cls p.1 + cls q.2) + (cls r.1 + cls s.2) := by ring
    _ = _ := by rw [h, k]; ring⟩

/-- The product respects the relation because it distributes over the sum. -/
instance : Mul VirtualSpecies := ⟨Quotient.map₂ (fun p q => (add (mul p.1 q.1) (mul p.2 q.2),
    add (mul p.1 q.2) (mul p.2 q.1))) fun p q h r s k => by
  have h := cls_eq.mpr h
  have k := cls_eq.mpr k
  refine cls_eq.mp ?_
  simp only [cls_add, cls_mul] at h k ⊢
  refine add_right_cancel (b := cls q.1 * cls r.2 + cls q.2 * cls r.1) ?_
  calc _ = (cls p.1 + cls q.2) * cls r.1 + (cls q.1 + cls p.2) * cls r.2 +
        (cls q.1 * cls s.2 + cls q.2 * cls s.1) := by ring
    _ = (cls q.1 + cls p.2) * cls r.1 + (cls p.1 + cls q.2) * cls r.2 +
        (cls q.1 * cls s.2 + cls q.2 * cls s.1) := by rw [h]
    _ = cls q.1 * (cls r.1 + cls s.2) + cls q.2 * (cls s.1 + cls r.2) +
        (cls p.2 * cls r.1 + cls p.1 * cls r.2) := by ring
    _ = cls q.1 * (cls s.1 + cls r.2) + cls q.2 * (cls r.1 + cls s.2) +
        (cls p.2 * cls r.1 + cls p.1 * cls r.2) := by rw [k]
    _ = _ := by ring⟩

lemma diff_add : diff F G + diff H K = diff (add F H) (add G K) := rfl
lemma diff_mul : diff F G * diff H K = diff (add (mul F H) (mul G K)) (add (mul F K) (mul G H)) := rfl
lemma neg_diff : - diff F G = diff G F := rfl

/-- Part (a): the virtual species form a commutative ring. -/
instance : CommRing VirtualSpecies where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; refine diff_eq.mpr ?_; simp only [cls_add]; ring
  add_comm := by rintro ⟨a⟩ ⟨b⟩; refine diff_eq.mpr ?_; simp only [cls_add]; ring
  zero_add := by rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_zero]; ring
  add_zero := by rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_zero]; ring
  neg_add_cancel := by rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_zero]; ring
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul]; ring
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul]; ring
  one_mul := by
    rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul, cls_zero, cls_one]; ring
  mul_one := by
    rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul, cls_zero, cls_one]; ring
  zero_mul := by rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul, cls_zero]; ring
  mul_zero := by rintro ⟨a⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul, cls_zero]; ring
  left_distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul]; ring
  right_distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; refine diff_eq.mpr ?_; simp only [cls_add, cls_mul]; ring

/-! ### Step 2: the inverse -/

/-- On a set with fewer than `k` elements there is no list of `k` nonempty parts. -/
lemma pow_card (F : Joyal) (k : ℕ) : ∀ (U : Type) [Finite U], (pow (plus F) k).Str U → k ≤ Nat.card U := by
  induction k with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ k ih =>
    rintro U _ ⟨A, a, b⟩
    have h₁ : 0 < Nat.card A := Finite.card_pos_iff.mpr a.2
    have h₂ := ih _ b
    have h₃ : Nat.card A + Nat.card (Aᶜ : Set U) = Nat.card U := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
    omega

/-- The sum over `k` of the powers `(F₊)^{φ k}`, a species as only finitely many `k` contribute
on each set. -/
def sumPow (F : Joyal) (φ : ℕ → ℕ) (hφ : ∀ k, k ≤ φ k) : Joyal where
  Str U _ := Σ k, (pow (plus F) (φ k)).Str U
  map σ s := ⟨s.1, (pow (plus F) (φ s.1)).map σ s.2⟩
  fin U _ := by
    let f : (Σ k, (pow (plus F) (φ k)).Str U) →
        Σ k : Fin (Nat.card U + 1), (pow (plus F) (φ k)).Str U :=
      fun s => ⟨⟨s.1, Nat.lt_succ_of_le ((hφ _).trans (pow_card F _ U s.2))⟩, s.2⟩
    refine Finite.of_injective f ?_
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    exact congrArg (fun s : Σ k : Fin (Nat.card U + 1), (pow (plus F) (φ k)).Str U =>
      (⟨s.1, s.2⟩ : Σ k, (pow (plus F) (φ k)).Str U)) h
  map_id := by rintro U _ ⟨k, a⟩; exact Sigma.ext rfl (heq_of_eq (map_id _ a))
  map_comp := by rintro U V W _ _ _ σ τ ⟨k, a⟩; exact Sigma.ext rfl (heq_of_eq (map_comp _ σ τ a))

/-- The sum over the even `k` and the sum over the odd `k`. -/
def even (F : Joyal) : Joyal := sumPow F (fun k => 2 * k) (by intro k; omega)
def odd (F : Joyal) : Joyal := sumPow F (fun k => 2 * k + 1) (by intro k; omega)

/-- `F₊ ∑_k (F₊)^{φ k} = ∑_k (F₊)^{φ k + 1}`. -/
def shift (F : Joyal) (φ : ℕ → ℕ) (hφ : ∀ k, k ≤ φ k) :
    Iso (mul (plus F) (sumPow F φ hφ)) (sumPow F (fun k => φ k + 1) fun k => (hφ k).trans (Nat.le_succ _)) :=
  ⟨fun _ _ => ⟨fun s => ⟨s.2.2.1, s.1, s.2.1, s.2.2.2⟩, fun s => ⟨s.2.1, s.2.2.1, s.1, s.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- The even sum begins with `(F₊)^0 = 1`. -/
def evenFirst (F : Joyal) :
    Iso (even F) (add one (sumPow F (fun k => 2 * k + 1 + 1) (by intro k; omega))) :=
  ⟨fun _ _ => ⟨fun s => match s with
        | ⟨0, a⟩ => .inl a
        | ⟨k + 1, a⟩ => .inr ⟨k, a⟩,
      Sum.elim (fun a => ⟨0, a⟩) (fun s => ⟨s.1 + 1, s.2⟩),
      by rintro ⟨_ | k, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩,
    by rintro U V _ _ σ ⟨_ | k, a⟩ <;> rfl⟩

/-- `F = 1 + F₊`, as `F` has exactly one structure on the empty set. -/
noncomputable def onePlus (F : Joyal) (h : Nat.card (F.Str Empty) = 1) : Iso (add one (plus F)) F :=
  have hu := Nat.card_eq_one_iff_unique.mp h
  have one (U : Type) [Finite U] (hU : IsEmpty U) : Subsingleton (F.Str U) :=
    have := hu.1; (F.mapEquiv (Equiv.equivEmpty U)).subsingleton
  .ofBijective (fun U _ => Sum.elim
      (fun e => have := e.1; F.map (Equiv.equivEmpty U).symm hu.2.some) (fun a => a.1))
    (by
      rintro U V _ _ σ (a | a)
      · have := one V (σ.symm.isEmpty_congr.mpr a.1)
        exact Subsingleton.elim _ _
      · rfl)
    (by
      intro U _
      by_cases h' : IsEmpty U
      · have := one U h'
        refine ⟨?_, fun a => ⟨.inl ⟨h'⟩, Subsingleton.elim _ _⟩⟩
        rintro (a | a) (b | b) _
        · exact congrArg Sum.inl (Subsingleton.elim (α := PLift _) a b)
        · exact (not_isEmpty_iff.mpr b.2 h').elim
        · exact (not_isEmpty_iff.mpr a.2 h').elim
        · exact (not_isEmpty_iff.mpr a.2 h').elim
      · refine ⟨?_, fun a => ⟨.inr ⟨a, not_isEmpty_iff.mp h'⟩, rfl⟩⟩
        rintro (a | a) (b | b) e
        · exact (h' a.1).elim
        · exact (h' a.1).elim
        · exact (h' b.1).elim
        · exact congrArg Sum.inr (Subtype.ext e))

/-- The inverse `∑ (-1)^k (F₊)^k`. -/
def inverse (F : Joyal) : VirtualSpecies := diff (even F) (odd F)

/-- Part (b): in `(1 + F₊) ∑ (-1)^k (F₊)^k` all terms except `1` cancel. -/
theorem mul_inverse (F : Joyal) (h : Nat.card (F.Str Empty) = 1) : diff F zero * inverse F = 1 := by
  have e₁ : cls F = 1 + cls (plus F) := (cls_eq.mpr ⟨onePlus F h⟩).symm
  have e₂ : cls (plus F) * cls (even F) = cls (odd F) := cls_eq.mpr ⟨shift F _ _⟩
  have e₃ : cls (even F) = 1 + cls (plus F) * cls (odd F) :=
    (cls_eq.mpr ⟨evenFirst F⟩).trans (congrArg (1 + ·) (cls_eq.mpr ⟨shift F _ _⟩).symm)
  refine (diff_mul (G := zero)).trans (diff_eq.mpr ?_)
  simp only [cls_add, cls_mul, cls_zero, cls_one, zero_mul, add_zero]
  rw [e₁, add_mul, add_mul, one_mul, one_mul, e₂]
  nth_rw 1 [e₃]
  ring

/-! ### The species of sets -/

/-- The ordered partitions of `U` into `k` blocks: maps onto the set of the places. -/
def ordered (k : ℕ) : Joyal where
  Str U _ := {f : U → Fin k // Function.Surjective f}
  map σ f := ⟨f.1 ∘ σ.symm, f.2.comp σ.symm.surjective⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `(E₊)^k` consists of the lists of `k` nonempty blocks. -/
noncomputable def powLists (G : Joyal) : ∀ k, Iso (pow G k) (lists G k)
  | 0 => .ofBijective (fun _ _ a => ⟨fun x => a.1.elim x, fun i => i.elim0⟩)
      (fun σ a => lists_ext (funext fun x => (a.1.elim (σ.symm x))) fun i => i.elim0)
      (fun _ _ => ⟨fun _ _ _ => Subsingleton.elim (α := PLift _) _ _, fun s => ⟨⟨⟨fun x => (s.1 x).elim0⟩⟩,
        lists_ext (funext fun x => (s.1 x).elim0) fun i => i.elim0⟩⟩)
  | k + 1 => (mulCongr (.refl G) (powLists G k)).trans (listsSucc G k).symm

noncomputable def listsOrdered (k : ℕ) : Iso (lists (plus sets) k) (ordered k) :=
  ⟨fun _ _ => ⟨fun s => ⟨s.1, fun i => (s.2 i).2.elim fun x => ⟨x, x.2⟩⟩,
    fun f => ⟨f.1, fun i => ⟨(), (f.2 i).elim fun x hx => ⟨⟨x, hx⟩⟩⟩⟩,
    fun _ => lists_ext rfl fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- The exponential series of a virtual species. -/
noncomputable def series : VirtualSpecies →+* PowerSeries ℚ where
  toFun := Quotient.lift (fun p => egf p.1 - egf p.2) fun p q ⟨e⟩ => by
    have h := egf_iso e
    rw [egf_add, egf_add] at h
    linear_combination h
  map_one' := by
    change egf one - egf zero = 1
    ext n
    have z : zero.count n = 0 := Nat.card_of_isEmpty (α := Empty)
    rcases n with _ | n
    · have : one.count 0 = 1 := by
        have : Unique (one.Str (Fin 0)) := ⟨⟨⟨inferInstance⟩⟩, fun _ => rfl⟩
        exact Nat.card_unique
      simp [egf, z, this]
    · have : one.count (n + 1) = 0 := by
        have : IsEmpty (one.Str (Fin (n + 1))) := ⟨fun a => a.1.elim 0⟩
        exact Nat.card_of_isEmpty
      simp [egf, z, this, PowerSeries.coeff_one]
  map_zero' := sub_self _
  map_add' := by
    rintro ⟨p⟩ ⟨q⟩
    change egf (add _ _) - egf (add _ _) = (egf _ - egf _) + (egf _ - egf _)
    rw [egf_add, egf_add]; ring
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    change egf (add (mul _ _) (mul _ _)) - egf (add (mul _ _) (mul _ _)) =
      (egf _ - egf _) * (egf _ - egf _)
    simp only [egf_add, egf_mul]; ring

/-- `E⁻¹` has the series `e^{-x}`. -/
theorem series_sets : series (inverse sets) = PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  have h := congrArg series (mul_inverse sets (Nat.card_unique (α := Unit)))
  have z : egf zero = 0 := by
    ext n; have z : zero.count n = 0 := Nat.card_of_isEmpty (α := Empty)
    simp [egf, z]
  have e : series (diff sets zero) = PowerSeries.exp ℚ := by
    change egf sets - egf zero = _
    rw [z, sub_zero, Connected.egf_sets]
  rw [map_mul, map_one, e] at h
  have k := PowerSeries.exp_mul_exp_neg_eq_one (A := ℚ)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans k.symm)

/-- `comb.species.virtual.proof`: cancellation (a), with the commutative ring `VirtualSpecies` that
contains the species, and the inverse (b), with the case of the species of sets. -/
theorem virtualSpecies :
    (∀ F G K : Joyal, Nonempty (Iso (add F K) (add G K)) → Nonempty (Iso F G)) ∧
    (∀ F G H K : Joyal, diff F G = diff H K ↔ Nonempty (Iso (add F K) (add H G))) ∧
    (∀ F G : Joyal, diff F zero = diff G zero ↔ Nonempty (Iso F G)) ∧
    (∀ F G : Joyal, diff (add F G) zero = diff F zero + diff G zero ∧
      diff (mul F G) zero = diff F zero * diff G zero ∧ diff F G = diff F zero - diff G zero) ∧
    (∀ F : Joyal, Nat.card (F.Str Empty) = 1 → diff F zero * inverse F = 1) ∧
    (∀ k, Nonempty (Iso (pow (plus sets) k) (ordered k))) ∧
    series (inverse sets) = PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  refine ⟨fun F G K => cancellation, fun F G H K => Quotient.eq (r := difference), diff_injective,
    fun F G => ⟨?_, ?_, ?_⟩, mul_inverse, fun k => ⟨(powLists _ k).trans (listsOrdered k)⟩, series_sets⟩
  · rw [diff_add, diff_eq]; simp only [cls_add, cls_zero]; ring
  · rw [diff_mul, diff_eq]; simp only [cls_add, cls_mul, cls_zero]; ring
  · rw [sub_eq_add_neg, neg_diff, diff_add, diff_eq]; simp only [cls_add, cls_zero]; ring

end Arche.Lessons.Species.Virtual
