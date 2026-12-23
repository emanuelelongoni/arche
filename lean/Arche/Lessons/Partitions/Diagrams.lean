import Mathlib
import Arche.Lessons.Partitions.Basic

namespace Arche.Lessons.Partitions.Diagrams
noncomputable section

open Finset YoungDiagram
abbrev Y := YoungDiagram

/-- comb.partitions.diagrams.proof (a). -/
def reflect (n k : ℕ) :
    {u : Y // u.card = n ∧ u.colLen 0 = k} ≃ {u : Y // u.card = n ∧ u.rowLen 0 = k} where
  toFun u := ⟨u.val.transpose,by simpa using u.property⟩
  invFun u := ⟨u.val.transpose,by simpa using u.property⟩
  left_inv u := Subtype.ext (transpose_transpose _)
  right_inv u := Subtype.ext (transpose_transpose _)

abbrev Side (k : ℕ) := {u : Y // u.rowLen 0 ≤ k}

def below (u : Y) (k : ℕ) : Y where
  cells := (u.cells.filter (fun p => k ≤ p.1)).image (fun p => (p.1-k,p.2))
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h g
    change a ≤ i ∧ b ≤ j at h
    simp only [Finset.mem_coe,mem_image,mem_filter,Prod.exists,Prod.mk.injEq] at *
    obtain ⟨s,t,⟨hs,l⟩,rfl,rfl⟩ := g
    exact ⟨k+a,b,⟨u.up_left_mem (by omega) h.2 hs,by omega⟩,by omega,rfl⟩

@[simp] lemma below_mem (u : Y) (k i j : ℕ) :
    (i,j) ∈ below u k ↔ (k+i,j) ∈ u := by
  rw [← mem_cells]
  simp only [below,mem_image,Prod.exists,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨s,t,⟨g,l⟩,rfl,rfl⟩
    rwa [Nat.add_sub_of_le l]
  · intro g
    exact ⟨k+i,j,⟨g,by omega⟩,by omega,rfl⟩

def Fits (u : Y) (k : ℕ) := (∀ i j : ℕ, i < k → j < k → (i,j) ∈ u) ∧ (k,k) ∉ u

lemma square (u : Y) : ∃! k, Fits u k := by
  have ex : ∃ k : ℕ, (k,k) ∉ u := ⟨u.rowLen 0,fun h =>
    (lt_irrefl _ (mem_iff_lt_rowLen.mp (u.up_left_mem (Nat.zero_le _) le_rfl h)))⟩
  classical
  let k := Nat.find ex
  have no : (k,k) ∉ u := Nat.find_spec ex
  have yes : ∀ i j : ℕ, i < k → j < k → (i,j) ∈ u := by
    intro i j hi hj
    exact u.up_left_mem (le_max_left _ _) (le_max_right _ _)
      (by_contra fun g => (Nat.find_min ex (max_lt hi hj)) g)
  refine ⟨k,⟨yes,no⟩,fun l hl => le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun g => no (hl.1 _ _ g g)
  · exact le_of_not_gt fun g => hl.2 (yes _ _ g g)

lemma narrow {u : Y} {k : ℕ} (h : Fits u k) : (below u k).rowLen 0 ≤ k := by
  apply le_of_not_gt
  intro g
  exact h.2 (by simpa using (mem_iff_lt_rowLen.mpr g : (0,k) ∈ below u k))

lemma flip {u : Y} {k : ℕ} (h : Fits u k) : Fits u.transpose k :=
  ⟨fun _ _ hi hj => mem_transpose.mpr (h.1 _ _ hj hi),fun g => h.2 (mem_transpose.mp g)⟩

lemma width {k : ℕ} (a : Side k) {i j : ℕ} (g : (i,j) ∈ a.val) : j < k :=
  (mem_iff_lt_rowLen.mp g).trans_le ((a.val.rowLen_anti 0 i (Nat.zero_le _)).trans a.property)

def base (k : ℕ) (a b : Side k) :=
  ((range k ×ˢ range k) ∪ a.val.cells.image (fun p => (k+p.1,p.2))) ∪
    b.val.cells.image (fun p => (p.2,k+p.1))

lemma region {k : ℕ} (a b : Side k) (i j : ℕ) :
    (i,j) ∈ base k a b ↔ (i < k ∧ j < k) ∨ (k ≤ i ∧ (i-k,j) ∈ a.val) ∨
      (k ≤ j ∧ (j-k,i) ∈ b.val) := by
  simp only [base,mem_union,mem_product,mem_range,mem_image,mem_cells,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ((g | ⟨s,t,h,rfl,rfl⟩) | ⟨s,t,h,rfl,rfl⟩)
    · exact .inl g
    · exact .inr (.inl ⟨by omega,by simpa⟩)
    · exact .inr (.inr ⟨by omega,by simpa⟩)
  · rintro (g | ⟨l,h⟩ | ⟨l,h⟩)
    · exact .inl (.inl g)
    · exact .inl (.inr ⟨_,_,h,by omega,rfl⟩)
    · exact .inr ⟨_,_,h,rfl,by omega⟩

def paste {k : ℕ} (a b : Side k) : Y where
  cells := base k a b
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ le g
    change x ≤ i ∧ y ≤ j at le
    apply (region a b x y).mpr
    rcases (region a b i j).mp g with r | ⟨l,h⟩ | ⟨l,h⟩
    · exact .inl (by omega)
    · have := width a h
      by_cases e : x < k
      · exact .inl (by omega)
      exact .inr (.inl ⟨by omega,a.val.up_left_mem (by omega) le.2 h⟩)
    · have := width b h
      by_cases e : y < k
      · exact .inl (by omega)
      exact .inr (.inr ⟨by omega,b.val.up_left_mem (by omega) le.1 h⟩)

variable {k : ℕ}
lemma pasted (a b : Side k) : Fits (paste a b) k := by
  refine ⟨fun i j hi hj => (region a b i j).mpr (.inl ⟨hi,hj⟩),fun g => ?_⟩
  rcases (region a b k k).mp g with r | r | r
  · omega
  · exact (width a r.2).false
  · exact (width b r.2).false

lemma swap (a b : Side k) : (paste a b).transpose = paste b a := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_transpose]
  change (j,i) ∈ base k a b ↔ (i,j) ∈ base k b a
  rw [region,region]
  tauto

lemma cutPaste (a b : Side k) : below (paste a b) k = a.val := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [below_mem,show (k+i,j) ∈ paste a b ↔ _ from region a b _ _]
  have no : (j-k,k+i) ∉ b.val := fun h => by have := width b h; omega
  simp [no]

lemma recover {u : Y} (h : Fits u k) :
    paste ⟨below u k,narrow h⟩ ⟨below u.transpose k,narrow (flip h)⟩ = u := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [show (i,j) ∈ paste _ _ ↔ _ from region _ _ _ _]
  simp only [below_mem,mem_transpose,Prod.swap_prod_mk]
  constructor
  · rintro (r|⟨l,g⟩|⟨l,g⟩)
    · exact h.1 _ _ r.1 r.2
    · rwa [Nat.add_sub_of_le l] at g
    · rwa [Nat.add_sub_of_le l] at g
  · intro g
    by_cases l : k ≤ i
    · exact .inr (.inl ⟨l,by rwa [Nat.add_sub_of_le l]⟩)
    by_cases m : k ≤ j
    · exact .inr (.inr ⟨m,by rwa [Nat.add_sub_of_le m]⟩)
    exact .inl (by omega)

abbrev Data := Σ k, Side k × Side k

def join (d : Data) := paste d.2.1 d.2.2
lemma unique (d e : Data) (eq : join d = join e) : d=e := by
  obtain ⟨k,a,b⟩ := d
  obtain ⟨l,c,f⟩ := e
  change paste a b = paste c f at eq
  have kl := (square (paste a b)).unique (pasted a b)
    (show Fits (paste a b) l by rw [eq]; exact pasted c f)
  subst l
  have ac : a=c := Subtype.ext (by rw [← cutPaste a b,eq,cutPaste])
  have bf : b=f := Subtype.ext (by rw [← cutPaste b a,← swap,eq,swap,cutPaste])
  rw [ac,bf]

def split : Data ≃ Y := Equiv.ofBijective join ⟨fun _ _ => unique _ _,by
  intro u
  obtain ⟨k,h,_⟩ := square u
  exact ⟨⟨k,⟨below u k,narrow h⟩,⟨below u.transpose k,narrow (flip h)⟩⟩,recover h⟩⟩

lemma area (a b : Side k) : (paste a b).card = k^2 + a.val.card + b.val.card := by
  change #(base k a b) = _
  unfold base
  rw [card_union_of_disjoint,card_union_of_disjoint,card_product,card_range,
    card_image_of_injective _ (by rintro ⟨i,j⟩ ⟨s,t⟩; simp),
    card_image_of_injective _ (by rintro ⟨i,j⟩ ⟨s,t⟩; simp; tauto),sq]
  · rw [disjoint_left]
    rintro ⟨i,j⟩ h g
    simp at h
    obtain ⟨⟨s,t⟩,_,e⟩ := mem_image.mp g
    simp at e
    omega
  · rw [disjoint_left]
    rintro ⟨i,j⟩ h g
    obtain ⟨⟨s,t⟩,ht,e⟩ := mem_image.mp g
    have := width b ht
    simp at e
    rcases mem_union.mp h with r | r
    · simp at r; omega
    · obtain ⟨⟨u,v⟩,_,f⟩ := mem_image.mp r
      simp at f
      omega

open PowerSeries PowerSeries.WithPiTopology
abbrev S := PowerSeries ℤ

lemma limit_iff (u : Y) (k : ℕ) :
    u.rowLen 0 ≤ k ↔ ∀ i ∈ u.rowLens, i ≤ k := by
  constructor
  · intro l i g
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp g
    rw [get_rowLens]
    exact (u.rowLen_anti 0 j (Nat.zero_le _)).trans l
  · intro g
    by_cases h : 0 < u.rowLens.length
    · simpa only [get_rowLens] using g _ (List.getElem_mem h)
    · rw [length_rowLens] at h
      by_contra! e
      exact h (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < u.rowLen 0)))

def weight (u : Y) : S := X^u.card

lemma generating (P : ℕ → Prop) [DecidablePred P] :
    HasSum (fun u : {u : Y // ∀ i ∈ u.rowLens, P i} => weight u.val)
      (mk fun n => ((Nat.Partition.restricted n P).card : ℤ)) := by
  classical
  rw [hasSum_iff_hasSum_coeff]
  intro n
  let A := {u : Y // ∀ i ∈ u.rowLens, P i}
  let T := Nat.Partition.restricted n P
  let f : T → A := fun p => ⟨ofPartition p.val,by
    simpa [Nat.Partition.restricted] using (mem_filter.mp p.property).2⟩
  have inj : Function.Injective f := by
    intro p q eq
    have e : ofPartition p.val = ofPartition q.val := congrArg Subtype.val eq
    have g := congrArg (fun u : Y => (u.rowLens : Multiset ℕ)) e
    apply Subtype.ext
    apply Nat.Partition.ext
    simpa using g
  rw [coeff_mk]
  simp only [weight,coeff_X_pow]

  have total : (∑ u ∈ univ.image f, if n = u.val.card then (1:ℤ) else 0) =
      ((Nat.Partition.restricted n P).card : ℤ) := by
    rw [sum_image inj.injOn]
    simp [f,T]
  rw [← total]
  apply hasSum_sum_of_ne_finset_zero
  intro u hu
  split
  · next e =>
      let p := u.val.toPartition e.symm
      have hp : p ∈ T := mem_filter.mpr ⟨mem_univ _,by simpa [p,toPartition] using u.property⟩
      exact False.elim (hu (mem_image.mpr ⟨⟨p,hp⟩,mem_univ _,Subtype.ext (ofPartition_toPartition e.symm)⟩))
  · rfl

def geometric (i : ℕ) : S := ∑' j : ℕ, X^((i+1)*j)

lemma sides (k : ℕ) :
    HasSum (fun a : Side k => weight a.val) (∏ i ∈ range k, geometric i) := by
  have g := generating (· ≤ k)
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (· ≤ k),
    tprod_eq_prod (s := range k) (by intro i hi; simp [show ¬ i+1 ≤ k by simp at hi; omega])] at g
  let e : Side k ≃ {u : Y // ∀ i ∈ u.rowLens, i ≤ k} :=
    Equiv.subtypeEquivRight (fun u => limit_iff u k)
  have g' := e.hasSum_iff.mpr g
  convert g' using 1
  · rfl
  apply prod_congr rfl
  intro i hi
  simp [geometric,show i+1 ≤ k from mem_range.mp hi]

/-- comb.partitions.diagrams.proof (c), splitting off the largest square. -/
theorem durfee :
    HasSum (fun k : ℕ => (X:S)^(k^2)*(∏ i ∈ range k, geometric i)^2)
      (∏' i : ℕ, geometric i) := by
  let e := Equiv.subtypeUnivEquiv (p := fun u : Y => ∀ _i ∈ u.rowLens, True)
    (by simp)
  have g := generating (fun _ => True)
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)] at g
  have all : HasSum weight (∏' i : ℕ, geometric i) := by
    apply e.hasSum_iff.mp
    simp only [ite_true] at g
    exact g
  have H := split.hasSum_iff.mpr all
  rw [← H.tsum_eq,H.summable.tsum_sigma]
  convert H.summable.sigma.hasSum using 1
  funext k
  rw [(H.summable.sigma_factor k).tsum_prod]
  have val (a b : Side k) : (weight ∘ split) ⟨k,a,b⟩ =
      (X:S)^(k^2)*weight a.val*weight b.val := by
    change (X:S)^(paste a b).card = _
    rw [area,pow_add,pow_add]
    rfl
  simp_rw [val,(sides k).summable.tsum_mul_left,(sides k).tsum_eq, mul_assoc]
  rw [((sides k).summable.mul_right _).tsum_mul_left,(sides k).summable.tsum_mul_right,(sides k).tsum_eq,sq,sq]

-- A strict sequence of arm lengths represents the distinct odd parts 2r+1.
abbrev Arms (k : ℕ) := {r : Fin k → ℕ // StrictAnti r}
def arm (a : Side k) : Arms k :=
  ⟨fun i => a.val.colLen i.val + (k-1-i.val),by
    intro i j h
    have := a.val.colLen_anti i.val j.val h.le
    change i.val < j.val at h
    dsimp
    omega⟩

lemma arm_sum (a : Side k) :
    ∑ i, (2*(arm a).val i+1) = (paste a a).card := by
  have maps : Set.MapsTo (Prod.snd : ℕ × ℕ → ℕ) ↑a.val.cells ↑(range k) := by
    rintro ⟨i,j⟩ h
    exact mem_range.mpr (width a h)
  have size : a.val.card = ∑ j ∈ range k, a.val.colLen j := by
    simp_rw [colLen_eq_card]
    exact card_eq_sum_card_fiberwise maps
  rw [area,size]
  unfold arm
  dsimp
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*(a.val.colLen j+(k-1-j))+1),
    sum_add_distrib,← mul_sum,sum_add_distrib,sum_range_reflect (fun j => j)]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  cases k with
  | zero => simp
  | succ k =>
    have e := sum_range_id_mul_two (k+1)
    rw [Nat.add_sub_cancel] at e
    nlinarith

lemma tall (r : Arms k) {i j : Fin k} (h : i ≤ j) :
    r.val j + j.val ≤ r.val i + i.val := by
  obtain ⟨j,hj⟩ := j
  change i.val ≤ j at h
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have e := r.property (show (⟨j,by omega⟩ : Fin k) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)
    specialize ih (by omega)
    simp only at *
    omega

lemma arm_bij : Function.Bijective (arm (k := k)) := by
  constructor
  · intro a b e
    apply Subtype.ext
    apply SetLike.ext
    rintro ⟨i,j⟩
    by_cases hj : j < k
    · have eq := congrFun (congrArg Subtype.val e) ⟨j,hj⟩
      simp only [arm,Nat.add_right_cancel_iff] at eq
      rw [mem_iff_lt_colLen,mem_iff_lt_colLen,eq]
    · exact iff_of_false (fun g => hj (width a g)) (fun g => hj (width b g))
  · intro r
    let H (j : Fin k) := r.val j + j.val + 1 - k
    let C := (univ : Finset (Fin k)).biUnion fun j => range (H j) ×ˢ ({j.val} : Finset ℕ)
    have mem (i j : ℕ) : (i,j) ∈ C ↔ ∃ h : j < k, i < H ⟨j,h⟩ := by
      simp [C]
      constructor
      · rintro ⟨⟨s,h⟩,l,rfl⟩
        exact ⟨h,l⟩
      · rintro ⟨h,l⟩
        exact ⟨⟨_,h⟩,l,rfl⟩
    let u : Y := ⟨C,by
      rintro ⟨i,j⟩ ⟨x,y⟩ le g
      change x ≤ i ∧ y ≤ j at le
      obtain ⟨hj,l⟩ := (mem i j).mp g
      have hy : y < k := by omega
      have b := tall r (show (⟨y,hy⟩ : Fin k) ≤ ⟨j,hj⟩ from le.2)
      refine (mem x y).mpr ⟨hy,?_⟩
      unfold H at *
      dsimp at *
      omega⟩
    have w : u.rowLen 0 ≤ k := by
      by_contra! h
      exact (lt_irrefl k) ((mem 0 k).mp (mem_iff_lt_rowLen.mpr h)).choose
    refine ⟨⟨u,w⟩,Subtype.ext (funext fun j => ?_)⟩
    have len : u.colLen j.val = H j := by
      apply eq_of_forall_lt_iff
      intro i
      rw [← mem_iff_lt_colLen,show (i,j.val) ∈ u ↔ _ from mem i j.val]
      exact ⟨fun ⟨_,l⟩ => l,fun l => ⟨j.isLt,l⟩⟩
    change u.colLen j.val + (k-1-j.val) = r.val j
    rw [len]
    have hj := j.isLt
    have b := tall r (show j ≤ (⟨k-1,by omega⟩ : Fin k) from
      (show j.val ≤ k-1 by omega))
    unfold H
    dsimp at b
    omega

def diagonal (d : Σ k, Side k) : {u : Y // u.transpose = u} :=
  ⟨paste d.2 d.2,swap _ _⟩

lemma diagBij : Function.Bijective diagonal := by
  constructor
  · rintro ⟨k,a⟩ ⟨l,b⟩ e
    have eq := unique ⟨k,a,a⟩ ⟨l,b,b⟩ (congrArg Subtype.val e)
    exact congrArg (fun d : Data => (⟨d.1,d.2.1⟩ : Σ k, Side k)) eq
  · rintro ⟨u,hu⟩
    obtain ⟨k,h,_⟩ := square u
    refine ⟨⟨k,⟨below u k,narrow h⟩⟩,Subtype.ext ?_⟩
    have same : (⟨below u.transpose k,narrow (flip h)⟩ : Side k) =
        ⟨below u k,narrow h⟩ := Subtype.ext (congrArg (fun v => below v k) hu)
    have e := recover h
    rw [same] at e
    exact e

/-- comb.partitions.diagrams.proof (b), odd parts specified by their half-lengths. -/
def hooks (n : ℕ) :
    {u : {v : Y // v.transpose = v} // u.val.card = n} ≃
      {r : Σ k, Arms k // ∑ i, (2*r.2.val i+1) = n} := by
  let e := Equiv.ofBijective diagonal diagBij
  let f : (Σ k, Side k) ≃ (Σ k, Arms k) :=
    Equiv.sigmaCongrRight fun _ => Equiv.ofBijective arm arm_bij
  apply (e.symm.trans f).subtypeEquiv
  intro u
  obtain ⟨⟨k,a⟩,rfl⟩ := e.surjective u
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (arm_sum a).symm.congr_left

/-- comb.partitions.diagrams.proof, all three identities including the empty diagram. -/
theorem diagrams (n : ℕ) :
    (∀ m : ℕ, 1 ≤ m → Nat.card {u : Y // u.card = n ∧ u.colLen 0 = m} =
      Nat.card {u : Y // u.card = n ∧ u.rowLen 0 = m}) ∧
    Nat.card {u : {v : Y // v.transpose = v} // u.val.card = n} =
      Nat.card {r : Σ m, Arms m // ∑ i, (2*r.2.val i+1) = n} ∧
    HasSum (fun m : ℕ => (X:S)^(m^2)*(∏ i ∈ range m, geometric i)^2)
      (∏' i : ℕ, geometric i) :=
  ⟨fun m _ => Nat.card_congr (reflect n m),Nat.card_congr (hooks n),durfee⟩
