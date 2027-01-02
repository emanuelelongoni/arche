import Arche.Lessons.Astra.LinearGlAndSl1.Shared
import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
namespace Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Flag
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1 Shared Powers
open Matrix Subgroup Multiplicative
open scoped commutatorElement
variable {n : ℕ} {F : Type*} [Field F]
local notation "E" => (Fin n → F)
local notation "W" => Arche.Lessons.Astra.LinearGlAndSl1.Shared.V n F

lemma flag (g : U F n) (k : ℕ) : g ∈ level F n k ↔
    ∀ m : ℕ, ∀ v ∈ W m, (V g)*ᵥv - v ∈ W (m-k) := by
  rw [level_mem]
  constructor
  · intro h m v hv i hi
    have eq : (V g)*ᵥv - v = (V g - 1)*ᵥv := by rw [sub_mulVec,one_mulVec]
    rw [eq,mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : m ≤ j.val
    · rw [hv j e,mul_zero]
    · rw [h i j (by omega),zero_mul]
  · intro h i j hji
    have he := h (j.val+1) _ (Arche.Lessons.Astra.LinearGlAndSl1.Shared.basis_mem j)
      i (by omega)
    simpa [Matrix.sub_apply,mulVec_single_one,Pi.single_apply,Matrix.one_apply] using he

def action : U F n →* MulAut (Multiplicative E) :=
  MonoidHom.mk' (fun g =>
    (GeneralLinearGroup.toLin g.val).toLinearEquiv.toAddEquiv.toMultiplicative) (by
      intro g h
      apply MulEquiv.ext
      intro v
      apply toAdd.injective
      change V (g*h) *ᵥ v.toAdd = V g *ᵥ (V h *ᵥ v.toAdd)
      rw [Vmul,mulVec_mulVec])

abbrev Big (K : Type*) [Field K] (m : ℕ) :=
  Multiplicative (Fin m → K) ⋊[action] U K m

def a : U F n →* Big F n := SemidirectProduct.inr

def t (v : E) : Big F n := SemidirectProduct.inl (ofAdd v)

lemma a_inj : Function.Injective (a : U F n →* Big F n) :=
  SemidirectProduct.inr_injective

lemma t_inj : Function.Injective (t : E → Big F n) :=
  SemidirectProduct.inl_injective.comp ofAdd.injective

lemma t_add (u v : E) : t (u+v) = t u*t v :=
  map_mul SemidirectProduct.inl (ofAdd u) (ofAdd v)
lemma t_neg (v : E) : t (-v) = (t v)⁻¹ :=
  map_inv SemidirectProduct.inl (ofAdd v)

lemma conj (g : U F n) (v : E) : a g*t v*(a g)⁻¹ = t (V g *ᵥ v) := by
  rw [← map_inv]
  exact (SemidirectProduct.inl_aut (φ := action) g (ofAdd v)).symm

lemma sub (g : U F n) (v : E) : ⁅a g,t v⁆ = t (V g *ᵥ v - v) := by
  rw [commutatorElement_def,conj,sub_eq_add_neg,t_add,t_neg]

lemma block (g : Big F n) : g = t g.left.toAdd * a g.right := by
  apply SemidirectProduct.ext <;> simp [t,a]

lemma move (g : Big F n) (v : E) : g * t v * g⁻¹ = t (V g.right *ᵥ v) := by
  calc
    _ = t g.left.toAdd * (a g.right*t v*(a g.right)⁻¹) * (t g.left.toAdd)⁻¹ := by
      rw [← mul_assoc,← mul_assoc,← block]
      conv => lhs; arg 2; rw [block g,_root_.mul_inv_rev]
      group
    _ = _ := by rw [conj,← t_neg,← t_add,← t_add]; congr 1; abel

def A (K : Type*) [Field K] (m k : ℕ) : Subgroup (Big K m) :=
  (level K m k).map a

def T (K : Type*) [Field K] (m k : ℕ) : Subgroup (Big K m) where
  carrier := {x | ∃ v ∈ Arche.Lessons.Astra.LinearGlAndSl1.Shared.V m K k, t v = x}
  one_mem' := ⟨0,Submodule.zero_mem _,map_one SemidirectProduct.inl⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,Submodule.add_mem _ hu hv,t_add u v⟩
  inv_mem' := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,Submodule.neg_mem _ hv,t_neg v⟩

lemma t_iff (v : E) (m : ℕ) : t v ∈ T F n m ↔ v ∈ W m := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact t_inj h ▸ hw
  · intro h; exact ⟨_,h,rfl⟩

instance trNormal (m : ℕ) : (T F n m).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨v,hv,rfl⟩ g
  rw [move,t_iff]
  exact (Arche.Lessons.Astra.LinearGlAndSl1.Shared.upper _).mp g.right.property.1 _ _ hv

lemma falls (k m : ℕ) : ⁅A F n k,T F n m⁆ ≤ T F n (m-k) := by
  apply commutator_le.mpr
  rintro _ ⟨g,hg,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [sub,t_iff]
  exact (flag g k).mp hg m v hv

lemma three {G : Type*} [Group G] (H K L N : Subgroup G) [N.Normal]
    (h₁ : ⁅⁅K,L⁆,H⁆ ≤ N) (h₂ : ⁅⁅L,H⁆,K⁆ ≤ N) : ⁅⁅H,K⁆,L⁆ ≤ N := by
  have iff (B C D : Subgroup G) : ⁅⁅B,C⁆,D⁆ ≤ N ↔
      ⁅⁅B.map (QuotientGroup.mk' N),C.map (QuotientGroup.mk' N)⁆,
        D.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    rw [← Subgroup.map_commutator,← Subgroup.map_commutator,Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  exact (iff H K L).mpr (commutator_commutator_eq_bot_of_rotate ((iff K L H).mp h₁)
    ((iff L H K).mp h₂))

lemma joint (i j m : ℕ) : ⁅⁅A F n i,A F n j⁆,T F n m⁆ ≤ T F n (m-(i+j)) := by
  apply three
  · rw [commutator_comm _ (A F n i),show m-(i+j) = m-j-i by omega]
    exact (commutator_mono le_rfl (falls j m)).trans (falls i _)
  · rw [commutator_comm (T F n m),commutator_comm _ (A F n j),
      show m-(i+j) = m-i-j by omega]
    exact (commutator_mono le_rfl (falls i m)).trans (falls j _)

lemma lower_level (i j : ℕ) : ⁅level F n i,level F n j⁆ ≤ level F n (i+j) := by
  intro g hg
  have ha : a g ∈ ⁅A F n i,A F n j⁆ := by
    unfold A
    rw [← Subgroup.map_commutator]
    exact ⟨g,hg,rfl⟩
  apply (flag g _).mpr
  intro m v hv
  have h := joint i j m (commutator_mem_commutator ha ((t_iff _ _).mpr hv))
  rwa [sub,t_iff] at h


lemma lower_bound (k : ℕ) :
    lowerCentralSeries (⊤ : Subgroup (U F n)) k ≤ level F n (k+1) := by
  induction k with
  | zero => rw [Powers.first]; exact le_top
  | succ k ih =>
    rw [lowerCentralSeries_succ]
    exact (commutator_mono ih (Powers.first F n).ge).trans (lower_level _ _)

lemma upper_bound (k : ℕ) (hk : k < n) :
    level F n (n-k) ≤ upperCentralSeries (U F n) k := by
  induction k with
  | zero =>
    rw [Nat.sub_zero,Powers.last F le_rfl]
    exact bot_le
  | succ k ih =>
    intro x hx
    apply mem_upperCentralSeries_succ_iff.mpr
    intro g
    have h := lower_level (n-(k+1)) 1
      (commutator_mem_commutator hx ((Powers.first F n).ge (mem_top g)))
    rw [show n-(k+1)+1 = n-k by omega] at h
    exact ih (by omega) h

lemma step {i j k : Fin n} (hi : i < j) (hj : j < k) :
    ⁅X hi (1 : F),X hj (1 : F)⁆ = X (hi.trans hj) (1 : F) := by
  have invX {s t : Fin n} (h : s < t) : (X h (-1 : F))⁻¹ = X h (1 : F) := by
    apply extV
    change transvection s t (-(-1 : F)) = transvection s t 1
    rw [neg_neg]
  simpa only [invX,neg_mul_neg,one_mul] using Xcomm hi hj (-1 : F) (-1 : F)

lemma chain (k : ℕ) {i j : Fin n} (h : i.val + (k+1) = j.val) :
    X (show i < j by omega) (1 : F) ∈ lowerCentralSeries (⊤ : Subgroup (U F n)) k := by
  induction k generalizing i with
  | zero => exact mem_top _
  | succ k ih =>
    let l : Fin n := ⟨i.val+1,by omega⟩
    have hl : l.val = i.val+1 := rfl
    have hil : i < l := by omega
    have hlj : l < j := by omega
    rw [lowerCentralSeries_succ,commutator_comm,← step hil hlj]
    exact commutator_mem_commutator (mem_top _) (ih (i := l) (by omega))

lemma sharp (hn : 2 ≤ n) : lowerCentralSeries (⊤ : Subgroup (U F n)) (n-2) ≠ ⊥ := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have hi : i.val = 0 := rfl
  have hj : j.val = n-1 := rfl
  have h := chain (F := F) (n-2) (i := i) (j := j) (by omega)
  intro hz
  rw [hz,mem_bot] at h
  have e := congrArg (fun g : U F n => V g i j) h
  change (1 + single i j (1 : F) : M F n) i j = (1 : M F n) i j at e
  simp at e

theorem certificate (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (∀ i ≥ 1, ∀ j ≥ 1, ⁅level F n i,level F n j⁆ ≤ level F n (i+j)) ∧
    (∀ k ≥ 1, lowerCentralSeries (⊤ : Subgroup (U F n)) (k-1) ≤ level F n k) ∧
    (∀ k ≤ n-1, level F n (n-k) ≤ upperCentralSeries (U F n) k) ∧
    Group.IsNilpotent (U F n) ∧ Group.nilpotencyClass (U F n) = n-1 := by
  have bot : lowerCentralSeries (⊤ : Subgroup (U F n)) (n-1) = ⊥ := by
    have h := lower_bound (F := F) (n := n) (n-1)
    rw [Nat.sub_add_cancel hn,Powers.last F le_rfl] at h
    exact eq_bot_iff.mpr h
  have nil : Group.IsNilpotent (U F n) := nilpotent_iff_lowerCentralSeries.mpr ⟨_,bot⟩
  refine ⟨fun i _ j _ => lower_level i j,?_,fun k hk => upper_bound k (by omega),
    nil,le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp bot) ?_⟩
  · intro k hk
    simpa only [Nat.sub_add_cancel hk] using lower_bound (F := F) (n := n) (k-1)
  · by_contra! small
    exact sharp (F := F) (n := n) (by omega)
      (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega))

end Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Flag

