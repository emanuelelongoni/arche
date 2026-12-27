import Arche.Lessons.Astra.LinearBorelAndBruhat1.BN
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Cells

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Parabolic
open Arche.Lessons.Astra.LinearBorelAndBruhat1
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.CertFour.PermSign.Shared
open Arche.Lessons.CertFour.PermSign.AdjacentLength
open Matrix Equiv Bruhat

-- Write the dimension as n+1, so the possible cuts are indexed by Fin n.
variable {F : Type*} [Field F] {n : ℕ}
local notation "G" => GL (Fin (n+1)) F
local notation "S" => Perm (Fin (n+1))

abbrev s (i : Fin n) : S := swap i.castSucc i.succ
abbrev V (F : Type*) [Field F] (i : Fin n) := stdSpace F (n+1) (i.val+1)

def par (F : Type*) [Field F] (J : Set (Fin n)) : Subgroup (GL (Fin (n+1)) F) where
  carrier := {g | ∀ i ∉ J, (V F i).map (mulVecLin g.val) = V F i}
  one_mem' := fun i _ => by rw [Units.val_one, mulVecLin_one, Submodule.map_id]
  mul_mem' := fun {a b} ha hb i hi => by
    rw [Units.val_mul, mulVecLin_mul, Submodule.map_comp, hb i hi, ha i hi]
  inv_mem' := fun {g} hg i hi => by
    calc
      _ = ((V F i).map (mulVecLin g.val)).map (mulVecLin (g⁻¹).val) := by rw [hg i hi]
      _ = _ := by rw [← Submodule.map_comp, ← mulVecLin_mul, Units.inv_mul, mulVecLin_one,
        Submodule.map_id]

def W (J : Set (Fin n)) : Subgroup S := Subgroup.closure (s '' J)
def indices (H : Subgroup G) : Set (Fin n) := {i | P F (s i) ∈ H}

lemma cut (g : G) (i : Fin n) : (V F i).map (mulVecLin g.val) = V F i ↔
    ∀ r c : Fin (n+1), c.val ≤ i.val → i.val < r.val → g.val r c = 0 := by
  constructor
  · intro e r c hc hr
    have h : g.val *ᵥ Pi.single c 1 ∈ V F i := by
      rw [← e]
      exact ⟨_, single_mem_stdSpace (by omega : c.val < i.val+1), rfl⟩
    have := mem_stdSpace.mp h r hr
    rwa [mulVec_single_one] at this
  intro e
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (Submodule.equivMapOfInjective _ (mulVecLin_injective g) _).finrank_eq.symm
  rintro _ ⟨v,hv,rfl⟩
  apply mem_stdSpace.mpr
  intro r hr
  change ∑ k, g.val r k * v k = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt k.val i.val with h|h
  · rw [e r k h hr, zero_mul]
  · rw [mem_stdSpace.mp hv k h, mul_zero]

lemma contains (J : Set (Fin n)) : B F (n+1) ≤ par F J :=
  fun g hg i _ => (cut g i).mpr fun r c hc hr => hg r c (by omega)

lemma empty : par F (∅ : Set (Fin n)) = B F (n+1) := by
  refine le_antisymm (fun g hg r c h => ?_) (contains _)
  let i : Fin n := ⟨c.val, by omega⟩
  exact (cut g i).mp (hg i (by simp)) r c le_rfl h

lemma full : par F (Set.univ : Set (Fin n)) = ⊤ :=
  top_unique fun _ _ i hi => (hi (Set.mem_univ i)).elim

lemma reflection (J : Set (Fin n)) (i : Fin n) : P F (s i) ∈ par F J ↔ i ∈ J := by
  constructor
  · intro h
    by_contra hi
    have := (cut _ _).mp (h i hi) i.succ i.castSucc le_rfl (by simp)
    simp [P_apply, s] at this
  intro hi j hj
  apply (cut _ _).mpr
  intro r c hc hr
  rw [P_apply, ite_eq_right]
  intro e
  subst r
  have ne : i ≠ j := fun h => hj (h ▸ hi)
  simp only [s, swap_apply_def] at hr
  have q : i.castSucc.val = i.val := rfl
  have p : i.succ.val = i.val + 1 := rfl
  split_ifs at hr <;> omega

lemma index_par (J : Set (Fin n)) : indices (par F J) = J :=
  Set.ext fun i => reflection J i

variable {H : Subgroup (GL (Fin (n+1)) F)}

lemma cell_subset (hb : B F (n+1) ≤ H) {w : S} (hw : P F w ∈ H) :
    cell F w ⊆ H := by
  rintro _ ⟨a,ha,b,hb',rfl⟩
  exact H.mul_mem (H.mul_mem (hb ha) hw) (hb hb')

lemma union_cells (hb : B F (n+1) ≤ H) :
    (H : Set G) = ⋃ w : S, ⋃ (_ : w ∈ H.comap (P F)), cell F w := by
  ext g
  simp only [Set.mem_iUnion, Subgroup.mem_comap]
  constructor
  · intro hg
    obtain ⟨w,hw,_⟩ := Bruhat.partition g
    refine ⟨w, ?_, hw⟩
    obtain ⟨a,ha,b,hb',rfl⟩ := hw
    simpa using H.mul_mem (H.inv_mem (hb ha)) (H.mul_mem hg (H.inv_mem (hb hb')))
  · rintro ⟨w,hw,e⟩
    exact cell_subset hb hw e

lemma shortens (hb : B F (n+1) ≤ H) {w : S} (hw : P F w ∈ H)
    (i : Fin n) (down : w⁻¹ i.succ < w⁻¹ i.castSucc) : i ∈ indices H := by
  have h := cell_subset hb hw (BN.downX (i := i.castSucc) (j := i.succ) rfl down (one_ne_zero (α := F)))
  have lt : i.castSucc < i.succ := by simp
  change P F (swap i.castSucc i.succ) ∈ H
  simpa using H.mul_mem (H.mul_mem h (H.inv_mem hw)) (H.inv_mem (hb (BN.upper lt 1)))

lemma generated (hb : B F (n+1) ≤ H) : H.comap (P F) = W (indices H) := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro w hw
    change P F w ∈ H at hw
    induction w using (measure inv).wf.induction with
    | h w ih =>
      by_cases e : w = 1
      · exact e.symm ▸ (W _).one_mem
      obtain ⟨a,b,he,d⟩ := exists_descent (inv_ne_one.mpr e)
      let i : Fin n := ⟨a.val, by omega⟩
      have h1 : a = i.castSucc := rfl
      have h2 : b = i.succ := Fin.ext he
      rw [h1,h2] at d
      have m := shortens hb hw i d
      have small : inv (s i * w) < inv w := by
        have t := (Shared.step w (i := i.castSucc) (j := i.succ) rfl).2 d
        exact t ▸ Nat.lt_succ_self _
      have hs : s i ∈ W (indices H) := Subgroup.subset_closure ⟨i,m,rfl⟩
      have hw' := ih (s i * w) small (by rw [P_mul]; exact H.mul_mem m hw)
      simpa [s, ← mul_assoc] using (W (indices H)).mul_mem hs hw'
  · rintro _ ⟨i,hi,rfl⟩
    exact hi

lemma cells (J : Set (Fin n)) :
    (par F J : Set G) = ⋃ w : S, ⋃ (_ : w ∈ W J), cell F w := by
  rw [union_cells (contains _), generated (contains _), index_par]

lemma classify (hb : B F (n+1) ≤ H) : par F (indices H) = H := by
  apply SetLike.coe_injective
  rw [cells, union_cells hb, generated hb]

lemma unique (hb : B F (n+1) ≤ H) : ∃! J, par F J = H := by
  refine ⟨indices H, classify hb, ?_⟩
  rintro J rfl
  exact (index_par _).symm

lemma inclusion (J K : Set (Fin n)) : par F J ≤ par F K ↔ J ⊆ K := by
  constructor
  · intro h i hi
    exact (reflection _ _).mp (h ((reflection _ _).mpr hi))
  exact fun h _ hg i hi => hg i (fun e => hi (h e))

def lattice (F : Type*) [Field F] (n : ℕ) :
    Set (Fin n) ≃o Set.Ici (B F (n+1)) where
  toFun J := ⟨par F J, contains J⟩
  invFun H := indices H.val
  left_inv := index_par
  right_inv H := Subtype.ext (classify H.property)
  map_rel_iff' := inclusion _ _

lemma number (F : Type*) [Field F] (n : ℕ) : Nat.card (Set.Ici (B F (n+1))) = 2 ^ n := by
  rw [← Nat.card_congr (lattice F n).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_fin]

lemma max_iff (J : Set (Fin n)) : IsCoatom (par F J) ↔ ∃ i : Fin n, J = {i}ᶜ := by
  have co : IsCoatom (par F J) ↔ IsCoatom J := by
    constructor
    · intro h
      refine ⟨fun e => h.1 (e ▸ full), fun K k => ?_⟩
      have l : par F J < par F K := by
        rw [lt_iff_le_not_ge, inclusion, inclusion]
        exact k
      have e := h.2 _ l
      rw [← index_par (F := F) K, e, ← full, index_par]; rfl
    · intro h
      refine ⟨fun e => h.1 ?_, fun K k => ?_⟩
      · rw [← index_par (F := F) J, e, ← full, index_par]; rfl
      have hb := (contains J).trans k.le
      rw [← classify hb] at k ⊢
      rw [lt_iff_le_not_ge, inclusion, inclusion] at k
      rw [h.2 _ k]
      exact full
  rw [co, Set.isCoatom_iff]
