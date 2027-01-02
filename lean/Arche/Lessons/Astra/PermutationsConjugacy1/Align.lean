import Arche.Lessons.Products.CentraliserAsWreath

namespace Arche.Lessons.Astra.PermutationsConjugacy1.Align
open Equiv Function Subgroup Arche.Lessons.Products.CentraliserAsWreath
noncomputable section

variable {α M : Type} {l c : M → ℕ} (τ : Perm α)
abbrev Z := Subgroup.centralizer ({τ} : Set (Perm α))
abbrev Spins (l c : M → ℕ) := ∀ a, Fin (c a) → ZMod (l a)
abbrev Shuffles (c : M → ℕ) := ∀ a, Perm (Fin (c a))

/-- Offsets are indexed at the destination, so the shuffle acts first. -/
def pack (f : Spins l c) (p : Shuffles c) : Data l c := fun a => ⟨f a,p a⟩

lemma pack_eq {f g : Spins l c} {p q : Shuffles c} :
    pack f p = pack g q ↔ f = g ∧ p = q := by
  constructor
  · intro h
    exact ⟨congrArg (fun d : Data l c => fun a => (d a).f) h,
      congrArg (fun d : Data l c => fun a => (d a).π) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma split (f : Spins l c) (p : Shuffles c) :
    pack f 1 * pack 0 p = pack f p := by
  funext a
  refine Wreath.ext ?_ (one_mul _)
  funext i
  exact add_zero _

variable {τ} (Φ : Data l c ≃* Z τ)

def shuffle : Shuffles c →* Perm α where
  toFun p := (Φ (pack 0 p)).val
  map_one' := by
    change (Φ 1).val = _
    rw [map_one]
    rfl
  map_mul' p q := by
    have eq : pack (0 : Spins l c) (p*q) = pack 0 p * pack 0 q := by
      funext a
      refine Wreath.ext ?_ rfl
      funext i
      exact (zero_add _).symm
    rw [eq,map_mul]
    rfl

lemma shuffle_inj : Injective (shuffle Φ) := by
  intro p q h
  exact (pack_eq.mp (Φ.injective (Subtype.ext h : Φ (pack 0 p) = Φ (pack 0 q)))).2

variable [Fintype M] [∀ a, NeZero (l a)] [DecidableEq α] [Fintype α]

def rotationsAt (τ : Perm α) (e : α ≃ Point l c) :=
  Subgroup.closure (Set.range fun x : Label c => τ.cycleOf (basePoint e x.1 x.2))

def Describes (τ : Perm α) (e : α ≃ Point l c) : Prop :=
  let R := rotationsAt τ e
  ∃ W : Subgroup (Perm α),
    (∀ σ : Perm α, σ ∈ W ↔ ∃ p : Shuffles c, ∀ a i (t : ℤ),
      σ ((τ ^ t) (basePoint e a i)) = (τ ^ t) (basePoint e a (p a i))) ∧
    R ≤ Z τ ∧ W ≤ Z τ ∧
    Nat.card R = (∏ x : Label c, l x.1) ∧ Nat.card R = (∏ a, l a ^ c a) ∧
    Nat.card W = (∏ a, (c a).factorial) ∧
    Nat.card (Z τ) = (∏ a, l a ^ c a * (c a).factorial) ∧
    (∀ σ ∈ Z τ, ∃! pair : R × W, (pair.1 : Perm α) * pair.2.val = σ) ∧
    R ⊔ W = Z τ

/-- The two independent choices for any written and numbered cycle decomposition. -/
theorem written (e : α ≃ Point l c)
    (step : ∀ x, e (τ x) = tau l c (e x))
    (read : ∀ a i (t : ℤ), e.symm ⟨a,i,t⟩ = (τ ^ t) (basePoint e a i))
    (distinct : Injective l) : Describes τ e := by
  classical
  obtain ⟨φ,action,_,groups⟩ := transport τ e step read distinct
  let R := rotationsAt τ e
  let W := (shuffle φ).range
  let spin (f : Spins l c) : Perm α := (φ (pack f 1)).val
  have rot (f : Spins l c) : spin f ∈ R := (groups (pack f 1)).1.mp (fun _ => rfl)
  have rots : ∀ σ ∈ R, ∃ f, spin f = σ := by
    intro σ hs
    have rsub : R ≤ Z τ := by
      unfold R rotationsAt
      rw [Subgroup.closure_le]
      rintro _ ⟨x,rfl⟩
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply Perm.ext
      intro y
      simp only [Perm.mul_apply,Perm.cycleOf_apply,Perm.sameCycle_apply_right,apply_ite τ]
    obtain ⟨g,hg⟩ := φ.surjective ⟨σ,rsub hs⟩
    have hg' := congrArg Subtype.val hg
    have hπ := (groups g).1.mpr (by rw [hg']; exact hs)
    refine ⟨fun a => (g a).f, ?_⟩
    have eq : pack (l := l) (c := c) (fun a => (g a).f) 1 = g := by
      funext a
      exact Wreath.ext rfl (hπ a).symm
    unfold spin
    rw [eq]
    exact hg'
  have rsub : R ≤ Z τ := by
    intro σ hs
    obtain ⟨f,rfl⟩ := rots σ hs
    exact (φ (pack f 1)).property
  have wsub : W ≤ Z τ := by
    rintro _ ⟨p,rfl⟩
    exact (φ (pack 0 p)).property
  have rcard : Nat.card R = ∏ a, l a ^ c a := by
    let rot' : Spins l c → R := fun f => ⟨spin f,rot f⟩
    have bij : Bijective rot' := by
      refine ⟨?_,?_⟩
      · intro f g h
        have h' : φ (pack f 1) = φ (pack g 1) := Subtype.ext (congrArg (fun u : R => u.val) h)
        exact (pack_eq.mp (φ.injective h')).1
      · intro u
        obtain ⟨f,h⟩ := rots _ u.property
        exact ⟨f,Subtype.ext h⟩
    rw [← Nat.card_congr (Equiv.ofBijective rot' bij),Nat.card_pi]
    simp [Nat.card_eq_fintype_card,ZMod.card]
  have wcard : Nat.card W = ∏ a, (c a).factorial := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (shuffle_inj φ)).toEquiv,Nat.card_pi]
    simp [Nat.card_eq_fintype_card,Fintype.card_perm]
  have product (f : Spins l c) (p : Shuffles c) :
      spin f * shuffle φ p = (φ (pack f p)).val := by
    rw [← split f p,map_mul]
    rfl
  have unique (σ : Perm α) (hs : σ ∈ Z τ) :
      ∃! pair : R × W, pair.1.val * pair.2.val = σ := by
    obtain ⟨g,hg⟩ := φ.surjective ⟨σ,hs⟩
    let f : Spins l c := fun a => (g a).f
    let p : Shuffles c := fun a => (g a).π
    have eq : spin f * shuffle φ p = σ :=
      (product f p).trans (congrArg Subtype.val hg)
    refine ⟨(⟨spin f,rot f⟩,⟨shuffle φ p,p,rfl⟩),eq,?_⟩
    rintro ⟨⟨u,hu⟩,⟨w,q,rfl⟩⟩ h
    obtain ⟨v,rfl⟩ := rots u hu
    change spin v * shuffle φ q = σ at h
    have he := h.trans eq.symm
    rw [product,product] at he
    obtain ⟨rfl,rfl⟩ := pack_eq.mp (φ.injective (Subtype.ext he))
    rfl
  -- Count by the two independent choices.
  let combine : R × W → Z τ := fun z =>
    ⟨z.1.val * z.2.val, (Z τ).mul_mem (rsub z.1.property) (wsub z.2.property)⟩
  have bij : Bijective combine := by
    constructor
    · intro a b hab
      exact (unique _ (combine b).property).unique (congrArg Subtype.val hab) rfl
    · intro y
      obtain ⟨pair,hpair,_⟩ := unique _ y.property
      exact ⟨pair,Subtype.ext hpair⟩
  have card : Nat.card (Z τ) = ∏ a, l a ^ c a * (c a).factorial := by
    rw [← Nat.card_congr (Equiv.ofBijective combine bij), Nat.card_prod, rcard, wcard,
      Finset.prod_mul_distrib]
  refine ⟨W,?_,rsub,wsub,?_,rcard,wcard,card,unique,le_antisymm (sup_le rsub wsub) ?_⟩
  · intro σ
    constructor
    · rintro ⟨p,rfl⟩
      exact (groups (pack 0 p)).2.mp (fun _ => rfl)
    · rintro ⟨p,hp⟩
      refine ⟨p,Perm.ext fun x => ?_⟩
      obtain ⟨⟨a,i,t⟩,rfl⟩ := e.symm.surjective x
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective t
      rw [read,hp]
      change (φ (pack 0 p)).val _ = _
      rw [action]
      simp [pack]
  · rw [rcard]
    simp [Label,Fintype.prod_sigma]
  · intro σ hs
    obtain ⟨⟨u,w⟩,eq,_⟩ := unique σ hs
    rw [← eq]
    exact (R ⊔ W).mul_mem
      ((show R ≤ R ⊔ W from le_sup_left) u.property)
      ((show W ≤ R ⊔ W from le_sup_right) w.property)

/- Zero multiplicity for lengths absent from the written decomposition. -/
open Classical in
def counts (τ : Perm α) (i : ℕ) :=
  if h : i ∈ Lengths τ then multiplicity τ ⟨i,h⟩ else 0

/-- Count by matching cycles of equal size and choosing the position of each
image of the first letter. The one-element cycles are included throughout.
The pointwise description and both subgroups work for every numbering
and choice of starting letters, by 'written' above. -/
theorem certificate (τ : Perm α) :
    letI : Fintype (Lengths τ) := Fintype.ofFinite _
    (∀ a : Lengths τ, 0 < a.val ∧ 0 < multiplicity τ a ∧
      multiplicity τ a = if a.val = 1 then Nat.card (fixedPoints τ)
        else τ.cycleType.count a.val) ∧
    (∑ a : Lengths τ, a.val * multiplicity τ a) = Fintype.card α ∧
    Nat.card (Z τ) = (∏ i ∈ Finset.Icc 1 (Fintype.card α), i ^ counts τ i * (counts τ i).factorial) ∧
    (∀ e : α ≃ Point (M := Lengths τ) Subtype.val (multiplicity τ),
      (∀ x, e (τ x) = tau _ _ (e x)) →
      (∀ a i (t : ℤ), e.symm ⟨a,i,t⟩ = (τ ^ t) (basePoint e a i)) →
      GeneralConclusions τ e ∧ Describes τ e) ∧
    ∃ e : α ≃ Point (M := Lengths τ) Subtype.val (multiplicity τ),
      (∀ x, e (τ x) = tau _ _ (e x)) ∧
      (∀ a i (t : ℤ), e.symm ⟨a,i,t⟩ = (τ ^ t) (basePoint e a i)) ∧
      GeneralConclusions τ e ∧ Describes τ e := by
  classical
  let : Fintype (Lengths τ) := Fintype.ofFinite _
  obtain ⟨info,sum,e,step,read,aligned⟩ := permuteCyclesAndRotateThemGeneral τ
  refine ⟨info,sum,?_,fun d hd rd => ⟨transport τ d hd rd Subtype.val_injective,
    written d hd rd Subtype.val_injective⟩,e,step,read,aligned,written e step read Subtype.val_injective⟩
  obtain ⟨_,_,_,_,_,_,_,card,_⟩ := written e step read Subtype.val_injective
  refine card.trans (Finset.prod_of_injOn Subtype.val Subtype.val_injective.injOn ?_ ?_ ?_)
  · intro a _
    have h := Finset.single_le_sum (f := fun b : Lengths τ => b.val * multiplicity τ b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [sum] at h
    exact Finset.mem_Icc.mpr ⟨(info a).1,(Nat.le_mul_of_pos_right _ (info a).2.1).trans h⟩
  · intro i _ hi
    have h : i ∉ Lengths τ := fun h' => hi ⟨⟨i,h'⟩,Finset.mem_univ _,rfl⟩
    simp [counts,h]
  · intro a _
    simp [counts,a.property]

end
end Arche.Lessons.Astra.PermutationsConjugacy1.Align
