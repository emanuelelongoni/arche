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

lemma borel_max : IsCoatom (B F (n+1)) ↔ n+1 = 2 := by
  rw [← empty, max_iff]
  constructor
  · rintro ⟨i,e⟩
    have a : (Set.univ : Set (Fin n)) = {i} := by
      simpa using congrArg (fun t : Set (Fin n) => tᶜ) e
    have u := congrArg Set.ncard a
    simp at u
    omega
  intro h
  obtain rfl : n = 1 := by omega
  exact ⟨0, by ext i; fin_cases i; simp⟩

lemma stabilizer (i : Fin n) (g : G) :
    g ∈ par F {i}ᶜ ↔ (V F i).map (mulVecLin g.val) = V F i := by
  change (∀ j ∉ ({i}ᶜ : Set (Fin n)), _) ↔ _
  simp

def maximals (F : Type*) [Field F] (n : ℕ) :
    Fin n ≃ {H : Subgroup (GL (Fin (n+1)) F) // B F (n+1) ≤ H ∧ IsCoatom H} :=
  Equiv.ofBijective
    (fun i => ⟨par F {i}ᶜ, contains _, (max_iff _).mpr ⟨i,rfl⟩⟩) (by
      constructor
      · intro i j h
        have e : par F {i}ᶜ = par F {j}ᶜ := congrArg Subtype.val h
        have := congrArg indices e
        simpa [index_par] using this
      · rintro ⟨H,hb,hm⟩
        rw [← classify hb] at hm
        obtain ⟨i,h⟩ := (max_iff _).mp hm
        exact ⟨i, Subtype.ext ((congrArg (par F) h).symm.trans (classify hb))⟩)

open scoped Classical in
lemma order_by_cells [Finite F] (J : Set (Fin n)) :
    Nat.card (par F J) = Nat.card (B F (n+1)) * ∑ w : W J, Nat.card F ^ inv w.val := by
  have aux (w : W J) : cell F w.val ⊆ par F J := by
    rw [cells]
    exact Set.subset_iUnion_of_subset w.val (Set.subset_iUnion_of_subset w.property Set.Subset.rfl)
  let f : (Σ w : W J, ↥(cell F w.val)) → par F J :=
    fun p => ⟨p.2.val, aux p.1 p.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨w,hw⟩,⟨g,hg⟩⟩ ⟨⟨v,hv⟩,⟨k,hk⟩⟩ h
      obtain rfl : g = k := congrArg Subtype.val h
      obtain rfl := (Bruhat.partition g).unique hg hk
      rfl
    · rintro ⟨g,hg⟩
      change g ∈ (par F J : Set G) at hg
      rw [cells] at hg
      obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp hg
      exact ⟨⟨⟨w,hw⟩,g,h⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => Cells.size w.val

open scoped Classical
def cuts (J : Set (Fin n)) : Finset (Fin n) := Finset.univ.filter (· ∉ J)
abbrev Labels (J : Set (Fin n)) := Fin ((cuts J).card+1)
def block (J : Set (Fin n)) (i : Fin (n+1)) : Labels J :=
  ⟨((cuts J).filter (fun k => k.val < i.val)).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

lemma between (J : Set (Fin n)) (i j : Fin (n+1)) :
    block J i < block J j ↔ ∃ k ∉ J, i.val ≤ k.val ∧ k.val < j.val := by
  rw [Fin.lt_def]
  simp only [block]
  constructor
  · intro h
    by_contra! e
    apply not_le.mpr h
    apply Finset.card_le_card
    intro k hk
    simp [cuts] at hk ⊢
    exact ⟨hk.1, by by_contra! t; exact (e k hk.1 t).not_gt hk.2⟩
  rintro ⟨k,hk,a,b⟩
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp [cuts] at hx ⊢
    exact ⟨hx.1, by omega⟩
  intro h
  have u := h (show k ∈ (cuts J).filter (fun l => l.val < j.val) by simp [cuts,hk,b])
  simp [a.not_gt] at u

lemma triangular (J : Set (Fin n)) (g : G) :
    g ∈ par F J ↔ g.val.BlockTriangular (block J) := by
  constructor
  · intro h i j e
    obtain ⟨k,hk,a,b⟩ := (between J j i).mp e
    exact (cut g k).mp (h k hk) i j a b
  exact fun h k hk => (cut g k).mpr fun i j a b => h ((between J j i).mpr ⟨k,hk,a,b⟩)


abbrev Fiber (J : Set (Fin n)) (a : Labels J) := {i // block J i = a}
abbrev Upper (J : Set (Fin n)) := {p : Fin (n+1) × Fin (n+1) // block J p.1 < block J p.2}
abbrev Pairs (J : Set (Fin n)) := {p : Labels J × Labels J // p.1 < p.2}
abbrev m (J : Set (Fin n)) (a : Labels J) := Nat.card (Fiber J a)

lemma upper_places (J : Set (Fin n)) :
    Nat.card (Upper J) = ∑ p : Pairs J, m J p.val.1 * m J p.val.2 := by
  let e : Upper J ≃ Σ p : Pairs J, Fiber J p.val.1 × Fiber J p.val.2 :=
    { toFun := fun p => ⟨⟨(block J p.val.1,block J p.val.2),p.property⟩,
        ⟨p.val.1,rfl⟩, ⟨p.val.2,rfl⟩⟩
      invFun := fun p => ⟨(p.2.1.val,p.2.2.val), by
        rw [p.2.1.property,p.2.2.property]
        exact p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨a,b⟩,h⟩,⟨i,hi⟩,⟨j,hj⟩⟩
        change block J i = a at hi
        change block J j = b at hj
        subst a b
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Nat.card_prod _ _

abbrev Diags (F : Type*) [Field F] (J : Set (Fin n)) := ∀ a : Labels J, GL (Fiber J a) F

def assemble {J : Set (Fin n)} (u : Upper J → F) (d : Diags F J) :
    Matrix (Fin (n+1)) (Fin (n+1)) F := Matrix.of fun i j =>
  if h : block J i < block J j then u ⟨(i,j), h⟩
  else if e : block J j = block J i then (d (block J i)).val ⟨i,rfl⟩ ⟨j,e⟩ else 0

variable {J : Set (Fin n)}

lemma on_diag (u : Upper J → F) (d : Diags F J) (a : Labels J) :
    (assemble u d).toSquareBlock (block J) a = (d a).val := by
  ext ⟨i,hi⟩ ⟨j,hj⟩
  subst a
  change assemble u d i j = _
  simp only [assemble, Matrix.of_apply, dite_eq_right (not_lt.mpr hj.le), dite_eq_left hj]

lemma on_upper (u : Upper J → F) (d : Diags F J) (p : Upper J) :
    assemble u d p.val.1 p.val.2 = u p := dite_eq_left p.property

lemma below (u : Upper J → F) (d : Diags F J) : (assemble u d).BlockTriangular (block J) := by
  intro i j h
  simp [assemble, h.not_gt, h.ne]

lemma invertible_iff (M : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (h : M.BlockTriangular (block J)) :
    IsUnit M ↔ ∀ a : Labels J, (M.toSquareBlock (block J) a).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, h.det_fintype, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

def pack (p : (Upper J → F) × Diags F J) : par F J := by
  have hu := (invertible_iff _ (below p.1 p.2)).mpr fun a => by
    rw [on_diag]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (p.2 a).isUnit).ne_zero
  exact ⟨hu.unit, (triangular J _).mpr (below p.1 p.2)⟩

lemma bijective (F : Type*) [Field F] (J : Set (Fin n)) :
    Function.Bijective (pack (F := F) (J := J)) := by
  constructor
  · rintro ⟨u,d⟩ ⟨v,e⟩ h
    have a : assemble u d = assemble v e :=
      congrArg (fun g : par F J => g.val.val) h
    apply Prod.ext
    · exact funext fun p => by
        change u p = v p
        rw [← on_upper u d p, a, on_upper v e p]
    · exact funext fun k => Units.ext (by rw [← on_diag u d k, a, on_diag])
  intro g
  have b := (triangular J _).mp g.property
  have h := (invertible_iff _ b).mp g.val.isUnit
  let d : Diags F J := fun k => GeneralLinearGroup.mkOfDetNeZero _ (h k)
  let u : Upper J → F := fun p => g.val.val p.val.1 p.val.2
  refine ⟨(u,d), Subtype.ext (Units.ext ?_)⟩
  change assemble u d = g.val.val
  ext i j
  rcases lt_trichotomy (block J i) (block J j) with a|a|a
  · exact on_upper u d ⟨(i,j),a⟩
  · exact congrArg (fun M : Matrix (Fiber J (block J i)) _ F => M ⟨i,rfl⟩ ⟨j,a.symm⟩)
      (on_diag u d (block J i))
  · rw [below u d a, b a]

lemma order_by_blocks [Finite F] (J : Set (Fin n)) :
    Nat.card (par F J) = Nat.card F ^ (∑ p : Pairs J, m J p.val.1 * m J p.val.2) *
      ∏ a : Labels J, Nat.card (GL (Fin (m J a)) F) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective F J)), Nat.card_prod,
    Nat.card_fun, upper_places]
  congr 1
  unfold Diags
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun a _ =>
    Nat.card_congr (GeneralLinearGroup.reindex F (Finite.equivFin (Fiber J a))).toEquiv

-- The two endpoints of each block are the consecutive cuts, padded by 0 and n+1.
def leftEnd (J : Set (Fin n)) (a : Labels J) :=
  (Finset.univ.filter (fun i => block J i < a)).card

def rightEnd (J : Set (Fin n)) (a : Labels J) :=
  (Finset.univ.filter (fun i => block J i ≤ a)).card

lemma width (J : Set (Fin n)) (a : Labels J) : m J a = rightEnd J a - leftEnd J a := by
  unfold m rightEnd leftEnd Fiber
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e : Finset.univ.filter (fun i => block J i ≤ a) =
      Finset.univ.filter (fun i => block J i = a) ∪ Finset.univ.filter (fun i => block J i < a) := by
    ext; simp [le_iff_eq_or_lt]
  rw [e, Finset.card_union_of_disjoint, Nat.add_sub_cancel]
  exact Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_filter.mp k).2.ne (Finset.mem_filter.mp h).2

lemma end_cuts (J : Set (Fin n)) :
    leftEnd J 0 = 0 ∧ rightEnd J (Fin.last _) = n+1 ∧
    (∀ i : Fin (cuts J).card, rightEnd J i.castSucc = leftEnd J i.succ) ∧
    Set.range (fun i : Fin (cuts J).card => rightEnd J i.castSucc) =
      (fun i : Fin n => i.val + 1) '' Jᶜ := by
  refine ⟨by simp [leftEnd], by simp [rightEnd, Fin.le_last], ?_, ?_⟩
  · intro i
    unfold rightEnd leftEnd
    congr 1
  have e (k : Fin n) (hk : k ∉ J) :
      rightEnd J (block J k.castSucc) = k.val + 1 := by
    have r : Finset.univ.filter (fun i => block J i ≤ block J k.castSucc) =
        Finset.Iic k.castSucc := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, ← not_lt,
        between]
      have : k.castSucc.val = k.val := rfl
      exact not_congr ⟨by rintro ⟨l,_,a,b⟩; omega, fun h => ⟨k,hk,by omega,h⟩⟩
    rw [rightEnd, r, Fin.card_Iic]; rfl
  have lt (k : Fin n) (hk : k ∉ J) : (block J k.castSucc).val < (cuts J).card :=
    Finset.card_lt_card ⟨Finset.filter_subset (fun l : Fin n => l.val < k.val) (cuts J), fun h => by
      have a := h (show k ∈ cuts J by simp [cuts,hk])
      simp at a⟩
  let r : ↥(cuts J) → Fin (cuts J).card := fun k =>
    ⟨(block J k.val.castSucc).val, lt k.val (Finset.mem_filter.mp k.property).2⟩
  have h : Function.Injective r := by
    intro k l hr
    have a : block J k.val.castSucc = block J l.val.castSucc := Fin.ext (congrArg (fun i : Fin (cuts J).card => i.val) hr)
    have t := congrArg (rightEnd J) a
    rw [e k.val (Finset.mem_filter.mp k.property).2, e l.val (Finset.mem_filter.mp l.property).2] at t
    exact Subtype.ext (Fin.ext (Nat.succ.inj t))
  have bj := h.bijective_of_nat_card_le (by simp)
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := bj.2 i
    have hk := (Finset.mem_filter.mp k.property).2
    exact ⟨k.val,hk,(e k.val hk).symm⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨_,lt k hk⟩, e k hk⟩

lemma increasing (J : Set (Fin n)) :
    StrictMono (fun i : Fin (cuts J).card => rightEnd J i.castSucc) := by
  let f := fun i : Fin (cuts J).card => rightEnd J i.castSucc
  have h : Monotone f := fun _ _ h => Finset.card_le_card
    (Finset.monotone_filter_right _ (fun _ _ he => he.trans (Fin.castSucc_le_castSucc_iff.mpr h)))
  have c : (Set.range f).ncard = Nat.card (Fin (cuts J).card) := by
    rw [(end_cuts J).2.2.2, Set.ncard_image_of_injective _ (by
      intro a b e; exact Fin.ext (Nat.succ.inj e))]
    rw [Set.ncard_eq_toFinset_card', Nat.card_fin]
    congr 1
    ext; simp [cuts]
  apply h.strictMono_of_injective
  rw [← Set.image_univ, ← Set.ncard_univ] at c
  exact Set.injOn_univ.mp ((Set.ncard_image_iff).mp c)

variable (F n) in
theorem certificate (J : Set (Fin n)) :
    B F (n+1) ≤ par F J ∧ par F (∅ : Set (Fin n)) = B F (n+1) ∧
    par F (Set.univ : Set (Fin n)) = ⊤ ∧
    (∀ i, P F (s i) ∈ par F J ↔ i ∈ J) ∧
    (par F J : Set G) = (⋃ w : S, ⋃ (_ : w ∈ W J), cell F w) ∧
    (∀ H : Subgroup G, B F (n+1) ≤ H → par F (indices H) = H ∧ ∃! K, par F K = H) ∧
    Nat.card (Set.Ici (B F (n+1))) = 2 ^ n ∧
    (∀ K, par F J ≤ par F K ↔ J ⊆ K) ∧
    (IsCoatom (B F (n+1)) ↔ n+1 = 2) ∧
    (IsCoatom (par F J) ↔ ∃ i : Fin n, J = {i}ᶜ) ∧
    Nat.card {H : Subgroup G // B F (n+1) ≤ H ∧ IsCoatom H} = n ∧
    (∀ i : Fin n, ∀ g : G, g ∈ par F {i}ᶜ ↔ (V F i).map (mulVecLin g.val) = V F i) ∧
    (∀ g : G, g ∈ par F J ↔ g.val.BlockTriangular (block J)) ∧
    leftEnd J 0 = 0 ∧ rightEnd J (Fin.last _) = n+1 ∧
    (∀ i : Fin (cuts J).card, rightEnd J i.castSucc = leftEnd J i.succ) ∧
    Set.range (fun i : Fin (cuts J).card => rightEnd J i.castSucc) =
      (fun i : Fin n => i.val + 1) '' Jᶜ ∧
    StrictMono (fun i : Fin (cuts J).card => rightEnd J i.castSucc) ∧
    (∀ a, m J a = rightEnd J a - leftEnd J a) ∧
    (Finite F →
      Nat.card (par F J) = Nat.card F ^ (∑ p : Pairs J, m J p.val.1 * m J p.val.2) *
        (∏ a : Labels J, Nat.card (GL (Fin (m J a)) F)) ∧
      Nat.card (par F J) = Nat.card (B F (n+1)) * ∑ w : W J, Nat.card F ^ inv w.val) := by
  obtain ⟨a,b,c,d⟩ := end_cuts J
  refine ⟨contains J, empty, full, reflection J, cells J, fun H h => ⟨classify h,unique h⟩,
    number F n, inclusion J, borel_max, max_iff J, ?_, stabilizer, triangular J, a,b,c,d,
    increasing J, width J, fun _ => ⟨order_by_blocks J,order_by_cells J⟩⟩
  rw [← Nat.card_congr (maximals F n), Nat.card_fin]

end Arche.Lessons.Astra.LinearBorelAndBruhat2.Parabolic
