import Mathlib
namespace Arche.Lessons.Astra.LinearPslSimple1.Classes
open Subgroup Matrix
open scoped MatrixGroups
variable {G : Type*} [Group G] [Finite G]

noncomputable def size (x : G) := (conjugatesOf x).ncard

omit [Finite G] in
lemma distinct {a b : G} (h : size a ≠ size b) : ¬ IsConj a b :=
  fun e => h (congrArg Set.ncard (isConj_iff_conjugatesOf_eq.mp e))

lemma simple {n : ℕ} (v : Fin n → G) (m : Fin n → ℕ)
    (length : ∀ i, size (v i) = m i)
    (sep : ∀ i j, i ≠ j → ¬IsConj (v i) (v j))
    (card : (∑ i, m i) = Nat.card G) (big : 1 < Nat.card G)
    (test : ∀ s : Finset (Fin n), (∑ i ∈ s, m i) ∣ (∑ i, m i) →
       (∑ i ∈ s, m i) = 1 ∨ (∑ i ∈ s, m i) = ∑ i, m i ∨
       (∀ i ∈ s, m i ≠ 1)) (one : ∃ i, v i = 1 ∧ m i = 1) : IsSimpleGroup G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp big
  let c (i) := (conjugatesOf (v i)).toFinset
  have mem (i) (x : G) : x ∈ c i ↔ IsConj (v i) x := by unfold c; rw [Set.mem_toFinset];rfl
  have count (s : Finset (Fin n)) : (s.biUnion c).card = ∑ i ∈ s, m i := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      simpa [c,size,Set.ncard_eq_toFinset_card'] using length i
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun x hi hj => sep i j ne (((mem i x).mp hi).trans ((mem j x).mp hj).symm)
  have all : Finset.univ.biUnion c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [count,card,Nat.card_eq_fintype_card])
  refine { eq_bot_or_eq_top_of_normal := fun H hn => ?_ }
  let s := Finset.univ.filter fun i => v i ∈ H
  have eq : s.biUnion c = Finset.univ.filter fun x => x ∈ H := by
    ext x
    have cls (i) (e : IsConj (v i) x) : v i ∈ H ↔ x ∈ H := by
      obtain ⟨y,rfl⟩ := isConj_iff.mp e
      exact ⟨fun h => hn.conj_mem _ h _, fun h => by simpa [mul_assoc] using hn.conj_mem _ h y⁻¹⟩
    simp only [s,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,mem]
    constructor
    · rintro ⟨i,hi,e⟩; exact (cls i e).mp hi
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (show x ∈ Finset.univ.biUnion c by simp [all])
      exact ⟨i,(cls i ((mem i x).mp hi)).mpr hx,(mem i x).mp hi⟩
  have sum : Nat.card H = ∑ i ∈ s, m i := by rw [← count,eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have d := card_subgroup_dvd_card H
  rw [sum, ← card] at d
  rcases test s d with h|h|h
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H (sum.trans h))
  · exact Or.inr (Subgroup.eq_top_of_card_eq H ((sum.trans h).trans card))
  obtain ⟨i,hi,mi⟩ := one
  exact (h i (by simp [s,hi]) mi).elim

variable {p : ℕ} [Fact p.Prime]
abbrev SL (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
abbrev P (p : ℕ) := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
def proj (p : ℕ) : SL p →* P p := QuotientGroup.mk' (center _)
lemma onto (p : ℕ) : Function.Surjective (proj p) := QuotientGroup.mk'_surjective _
lemma scalar {A : SL p} : A ∈ center (SL p) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl|rfl
    · left; ext i j; rw [← e]; simp
    · right; ext i j; rw [← e]; fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact Subgroup.mem_center_iff.mpr fun B => by simp

lemma peq (A B : SL p) : proj p A = proj p B ↔ A = B ∨ A = -B := by
  change (↑A : P p) = ↑B ↔ _
  rw [QuotientGroup.eq, scalar, inv_mul_eq_one, inv_mul_eq_iff_eq_mul]
  simp only [mul_neg, mul_one]
  exact or_congr Iff.rfl ⟨fun e => by rw [e,neg_neg], fun e => by rw [e,neg_neg]⟩

lemma groupOrder (ne : (1 : SL p) ≠ -1) : Nat.card (P p)*2 = Nat.card (SL p) := by
  have c : Nat.card (center (SL p)) = 2 := by
    rw [Nat.subtype_card ({1,-1} : Finset (SL p)) (fun A => by rw [scalar];simp),Finset.card_pair ne]
  rw [← c]; exact (center (SL p)).index_mul_card

abbrev Q (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p
def ent (A : SL p) : Q p := (A 0 0,A 0 1,A 1 0,A 1 1)
def det (x : Q p) := x.1*x.2.2.2 - x.2.1*x.2.2.1
def mul (x y : Q p) : Q p := (x.1*y.1+x.2.1*y.2.2.1,x.1*y.2.1+x.2.1*y.2.2.2,
  x.2.2.1*y.1+x.2.2.2*y.2.2.1,x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
lemma prod (A B : SL p) : ent (A*B) = mul (ent A) (ent B) := by
  simp [ent,mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
omit [Fact p.Prime] in
lemma inj : Function.Injective (ent (p:=p)) := by
  intro A B h
  simp only [ent,Prod.mk.injEq] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]
lemma det1 (A : SL p) : det (ent A) = 1 := by
  have h := A.det_coe
  rw [det_fin_two] at h
  exact h
def same (x y : Q p) : Prop := x = y ∨ x = -y
instance (x y : Q p) : Decidable (same x y) := by unfold same; infer_instance
lemma mul_eq (A B C D : SL p) :
    proj p A * proj p B = proj p C * proj p D ↔ same (mul (ent A) (ent B)) (mul (ent C) (ent D)) := by
  rw [← map_mul,← map_mul,peq,← prod,← prod,same,← inj.eq_iff (a := A*B) (b := C*D),
      ← inj.eq_iff (a := A*B) (b := -(C*D))]
  rfl
def how (x : Q p) := (Finset.univ.filter fun y : Q p =>
  det y = 1 ∧ same (mul y x) (mul x y)).card
lemma count (A : SL p) : size (proj p A) * how (ent A) = Nat.card (SL p) := by
  classical
  let H := (centralizer {proj p A}).comap (proj p)
  let U := Finset.univ.filter fun y : Q p => det y = 1 ∧ same (mul y (ent A)) (mul (ent A) y)
  have mem (B : SL p) : B ∈ H ↔ ent B ∈ U := by
    rw [Subgroup.mem_comap,mem_centralizer_singleton_iff,Commute,SemiconjBy,mul_eq]
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,det1]
  have bij : Function.Bijective (fun b : H => (⟨ent b,(mem _).mp b.property⟩ : U)) := by
    refine ⟨fun b c e => Subtype.ext (inj (congrArg Subtype.val e)), ?_⟩
    rintro ⟨⟨a,b,c,d⟩,hu⟩
    let B : SL p := ⟨!![a,b;c,d], by rw [Matrix.det_fin_two]; exact (Finset.mem_filter.mp hu).2.1⟩
    exact ⟨⟨B,(mem _).mpr hu⟩,rfl⟩
  have card : Nat.card H = how (ent A) := by
    rw [Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card,Fintype.card_coe]
    rfl
  have h := H.index_mul_card
  rw [card] at h
  unfold H at h
  rw [index_comap_of_surjective _ (onto p),index_centralizer_eq_ncard] at h
  exact h

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
lemma separate (A B : SL p) (no : ∀ z : Q p, det z = 1 →
    ¬same (mul z (ent A)) (mul (ent B) z)) : ¬IsConj (proj p A) (proj p B) := by
  intro e
  obtain ⟨g,hg⟩ := isConj_iff.mp e
  obtain ⟨z,rfl⟩ := onto p g
  rw [mul_inv_eq_iff_eq_mul,mul_eq] at hg
  exact no _ (det1 z) hg

omit [Fact p.Prime] in
lemma id_size : size (1 : P p) = 1 := by
  have e : conjugatesOf (1 : P p) = {1} := by ext; simp [conjugatesOf]
  rw [size,e,Set.ncard_singleton]

omit [Finite G] in
lemma sep_by_length {n : ℕ} {v : Fin n → G} {m : Fin n → ℕ}
    (length : ∀ i, size (v i) = m i) (a b : Fin n)
    (h : ∀ i j, i ≠ j → m i = m j → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (ne : ¬IsConj (v a) (v b)) : ∀ i j, i ≠ j → ¬IsConj (v i) (v j) := by
  intro i j hij e
  have eq : m i = m j := by rw [← length,← length]; exact congrArg Set.ncard (isConj_iff_conjugatesOf_eq.mp e)
  rcases h i j hij eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne e
  · exact ne e.symm

def W : SL 7 := ⟨!![0,-1;1,0], by rw [det_fin_two]; decide⟩
def D : SL 7 := ⟨!![2,0;0,4], by rw [det_fin_two]; decide⟩
def U : SL 7 := ⟨!![0,-1;1,3], by rw [det_fin_two]; decide⟩
def T (b : ZMod p) : SL p := ⟨!![1,b;0,1],by simp [det_fin_two]⟩

abbrev F := ZMod 5
abbrev L := Option F
def fixed (a : Q 5) : L → Prop
  | none => a.2.2.1 = 0
  | some z => a.2.2.1*z*z + (a.2.2.2-a.1)*z - a.2.1 = 0
instance (a : Q 5) (z : L) : Decidable (fixed a z) := by cases z <;> unfold fixed <;> infer_instance
def tr (a : Q 5) : F := a.1 + a.2.2.2
def E : Q 5 := (1,0,0,1)
def X : SL 5 := ⟨!![0,-1;1,1],by rw [det_fin_two]; decide⟩
def V : SL 5 := ⟨!![2,0;0,3],by rw [det_fin_two]; decide⟩
lemma sl5 : Nat.card (SL 5) = 120 := by rw [Matrix.card_SL_field];simp [Fin.prod_univ_two]
lemma card5 : Nat.card (P 5) = 60 := by
  have h := groupOrder (p := 5) (by decide)
  rw [sl5] at h
  omega

lemma projective_one (A : SL 5) : proj 5 A = 1 ↔ same (ent A) E := by
  rw [← map_one (proj 5), peq, ← inj.eq_iff (a:=A) (b:=1), ← inj.eq_iff (a:=A) (b:= -1)]
  rfl

-- The fixed-point equation is cz² + (d−a)z − b = 0; infinity is fixed iff c = 0.
lemma trace_case (A : SL 5) (free : ∀ z, ¬fixed (ent A) z) :
    tr (ent A)^2 = 1 ∧ orderOf (proj 5 A) = 3 := by
  have disc : ∀ a : Q 5, det a = 1 → (∀ z, ¬fixed a z) →
      (∀ s : F, s^2 ≠ tr a^2 - 4) := by decide +kernel
  have step : ∀ t : F, (∀ s : F, s^2 ≠ t^2 - 4) → t^2 = 1 := by decide +kernel
  have h := step _ (disc _ (det1 A) free)
  have cube : ∀ a : Q 5, det a = 1 → tr a ^ 2 = 1 →
      mul (mul a a) a = (-tr a,0,0,-tr a) := by decide +kernel
  have scalar3 : ∀ t : F, t ^ 2 = 1 → same (-t,0,0,-t) E := by decide +kernel
  refine ⟨h,orderOf_eq_prime ?_ ?_⟩
  · rw [← map_pow,projective_one,pow_succ,sq,prod,prod,cube _ (det1 A) h]
    exact scalar3 _ h
  · rw [Ne,projective_one]
    intro bad
    exact free none ((show ∀ a : Q 5, same a E → fixed a none by decide +kernel) _ bad)

def rot : L → L
  | none => some 0
  | some z => if z+1 = 0 then none else some (-1/(z+1))
lemma Xorder : orderOf (proj 5 X) = 3 :=
  (trace_case X (by decide +kernel)).2

lemma central_order (Y : SL 5) (comm : Commute (proj 5 Y) (proj 5 X))
    (ne : proj 5 Y ≠ 1) : orderOf (proj 5 Y) = 3 := by
  have preserve : ∀ a : Q 5, det a = 1 → same (mul a (ent X)) (mul (ent X) a) →
      ∀ z : L, fixed a z → fixed a (rot z) := by decide +kernel
  have three : ∀ a : Q 5, det a = 1 → ∀ z : L, fixed a z → fixed a (rot z) →
      fixed a (rot (rot z)) → same a E := by decide +kernel
  have move := preserve _ (det1 Y) ((mul_eq Y X X Y).mp comm.eq)
  refine (trace_case Y (fun z hz => ne ((projective_one Y).mpr ?_))).2
  exact three _ (det1 Y) z hz (move z hz) (move _ (move z hz))

lemma class_free : size (proj 5 X) = 20 := by
  let C := centralizer ({proj 5 X} : Set (P 5))
  have div := card_subgroup_dvd_card C
  rw [card5] at div
  have three : 3 ∣ Nat.card C := by
    let x : C := ⟨proj 5 X,mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩
    rw [← Xorder]
    simpa [x] using orderOf_dvd_natCard x
  have excl (p : ℕ) [Fact p.Prime] (ne : p ≠ 3) : ¬p ∣ Nat.card C := by
    intro dvd
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p dvd
    have ord : orderOf (y : P 5) = p := by simpa using hy
    have comm := mem_centralizer_singleton_iff.mp y.property
    obtain ⟨Y,hY⟩ := onto 5 y
    rw [← hY] at ord comm
    have ny : proj 5 Y ≠ 1 := by
      intro e
      rw [e,orderOf_one] at ord
      exact (Fact.out : Nat.Prime p).ne_one ord.symm
    exact ne (ord.symm.trans (central_order Y comm ny))
  have bound := Nat.le_of_dvd (by decide : 0 < 60) div
  have chk : ∀ a : Fin 61, a.val ∣ 60 → 3 ∣ a.val → ¬2 ∣ a.val → ¬5 ∣ a.val → a.val = 3 := by decide +kernel
  have c3 := chk ⟨Nat.card C,by omega⟩ div three (excl 2 (by decide)) (excl 5 (by decide))
  change Nat.card C = 3 at c3
  have eq := C.index_mul_card
  rw [c3,card5] at eq
  rw [size,← index_centralizer_eq_ncard]
  change C.index = 20
  omega

-- Each projective transformation has two determinant-one lifts. The
-- stabiliser of infinity consists of the affine maps with slope a/d.
def translations (y : Q 5) := fixed y none ∧ y.1 = y.2.2.2
instance (y : Q 5) : Decidable (translations y) := by unfold translations; infer_instance

lemma affine (y : Q 5) (h : det y = 1) (inf : fixed y none) :
    (y.1 / y.2.2.2 = 1 ∨ y.1 / y.2.2.2 = 4) ∧
    ((∀ z : F, ¬fixed y (some z)) ↔ translations y ∧ ¬same y E) ∧
    ((translations y ∧ ¬same y E) ↔ ∃ b : F, b ≠ 0 ∧ same y (ent (T b))) := by
  revert y
  decide +kernel

lemma translation_size (b : F) (hb : b ≠ 0) : size (proj 5 (T b)) = 12 := by
  have aff : ∀ y : Q 5, det y = 1 →
      same (mul y (ent (T b))) (mul (ent (T b)) y) → fixed y none := by
    revert b; decide +kernel
  have slope : ∀ y : Q 5, det y = 1 → fixed y none →
      (same (mul y (ent (T b))) (mul (ent (T b)) y) ↔ y.1 = y.2.2.2) := by
    revert b; decide +kernel
  have e : how (ent (T b)) = (Finset.univ.filter fun y : Q 5 => det y = 1 ∧ translations y).card := by
    unfold how
    congr 1
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨d,c⟩ => ⟨d,aff y d c,(slope y d (aff y d c)).mp c⟩,
      fun ⟨d,i,t⟩ => ⟨d,(slope y d i).mpr t⟩⟩
  have ten : (Finset.univ.filter fun y : Q 5 => det y = 1 ∧ translations y).card = 10 := by decide +kernel
  have eq := count (T b)
  rw [e,ten,sl5] at eq
  omega

def point (a c : F) : L := if c = 0 then none else some (a/c)
def pair (y : Q 5) := (point y.1 y.2.2.1,point y.2.1 y.2.2.2)
def preserves (y : Q 5) := pair y = (none,some 0) ∨ pair y = (some 0,none)
instance (y : Q 5) : Decidable (preserves y) := by unfold preserves; infer_instance

-- The images of infinity and zero range over all ordered distinct pairs.
-- An ordered pair has four lifts, i.e. two projective stabiliser elements.
lemma pairs : ∀ x y : L, x ≠ y →
    (Finset.univ.filter fun a : Q 5 => det a = 1 ∧ pair a = (x,y)).card = 4 := by
  decide +kernel

lemma two_size : size (proj 5 V) = 15 := by
  have unique : ∀ a : Q 5, det a = 1 → fixed a none → fixed a (some 0) →
      ¬same a E → same a (ent V) := by decide +kernel
  have perm : ∀ a : Q 5, det a = 1 →
      (same (mul a (ent V)) (mul (ent V) a) ↔ preserves a) := by decide +kernel
  let B := fun x y : L => Finset.univ.filter fun a : Q 5 => det a = 1 ∧ pair a = (x,y)
  have e : how (ent V) = (B none (some 0) ∪ B (some 0) none).card := by
    unfold how
    congr 1
    ext a
    simp only [B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases d : det a = 1
    · simp only [d,true_and,perm a d,preserves]
    · simp [d]
  have dis : Disjoint (B none (some 0)) (B (some 0) none) := by
    rw [Finset.disjoint_left]
    simp [B]; grind
  have eq := count V
  rw [sl5,e,Finset.card_union_of_disjoint dis,pairs _ _ (by decide),pairs _ _ (by decide)] at eq
  omega

def five : Fin 5 → P 5 := ![1,proj 5 V,proj 5 X,proj 5 (T 1),proj 5 (T 2)]
def m5 : Fin 5 → ℕ := ![1,15,20,12,12]
lemma fiveSizes (i : Fin 5) : size (five i) = m5 i := by
  fin_cases i
  · exact id_size
  · exact two_size
  · exact class_free
  · exact translation_size 1 (by decide)
  · exact translation_size 2 (by decide)

theorem five_simple : IsSimpleGroup (P 5) := by
  refine simple five m5 fiveSizes (sep_by_length fiveSizes 3 4 (by decide +kernel) ?_)
    (by rw [card5]; decide +kernel) (by rw [card5];decide) (by decide +kernel) ⟨0,rfl,rfl⟩
  exact separate (T (1 : ZMod 5)) (T 2) (by decide +kernel)
def seven : Fin 6 → P 7 := ![1,proj 7 W,proj 7 D,proj 7 U,proj 7 (T 1),proj 7 (T 3)]
def m7 : Fin 6 → ℕ := ![1,21,56,42,24,24]
lemma sl7 : Nat.card (SL 7) = 336 := by rw [Matrix.card_SL_field];simp [Fin.prod_univ_two]
lemma sevenSizes (i : Fin 6) : size (seven i) = m7 i := by
  fin_cases i
  · exact id_size
  · have h := count W
    rw [sl7,show how (ent W) = 16 by decide +kernel] at h
    change size (proj 7 W) = 21
    omega
  · have h := count D
    rw [sl7,show how (ent D) = 6 by decide +kernel] at h
    change size (proj 7 D) = 56
    omega
  · have h := count U
    rw [sl7,show how (ent U) = 8 by decide +kernel] at h
    change size (proj 7 U) = 42
    omega
  · have h := count (T (1 : ZMod 7))
    rw [sl7,show how (ent (T (1 : ZMod 7))) = 14 by decide +kernel] at h
    change size (proj 7 (T 1)) = 24
    omega
  · have h := count (T (3 : ZMod 7))
    rw [sl7,show how (ent (T (3 : ZMod 7))) = 14 by decide +kernel] at h
    change size (proj 7 (T 3)) = 24
    omega

theorem seven_simple : IsSimpleGroup (P 7) := by
  have c : Nat.card (P 7) = 168 := by
    have h := groupOrder (p := 7) (by decide)
    rw [sl7] at h
    omega
  refine simple seven m7 sevenSizes (sep_by_length sevenSizes 4 5 (by decide +kernel) ?_)
    (by rw [c]; decide +kernel) (by omega) (by decide +kernel) ⟨0,rfl,rfl⟩
  exact separate (T (1 : ZMod 7)) (T 3) (by decide +kernel)

theorem classes : IsSimpleGroup (P 5) ∧ IsSimpleGroup (P 7) :=
  ⟨five_simple, seven_simple⟩

end Arche.Lessons.Astra.LinearPslSimple1.Classes
