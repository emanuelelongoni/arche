import Mathlib
import Arche.Lessons.Singular.Barycentric

/-! The chains of the simplices that contain a fixed simplex `s`: up to a sign they are the reduced
chains of the link of `s`, shifted (top.cohomology.duality-all-dimensions.proof, Step 1). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Link
open Pairs Theta Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]

lemma word_app (l m : List V) : word R (l ++ m) = word R l * word R m := by
  induction l with
  | nil => simp [word]
  | cons a l ih => rw [List.cons_append,word,ih,word,mul_assoc]

lemma ordered_nodup (s : Finset V) : (ordered s).Nodup :=
  List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective
lemma ordered_length (s : Finset V) : (ordered s).length = s.card := by simp [ordered]

local notation "SC" => Arche.Lessons.Simplicial.Chains.C

/-- The product of two disjoint simplices is their union, up to a sign. -/
lemma basis_mul {s t : Finset V} (h : Disjoint s t) :
    ∃ ε : R, ε * ε = 1 ∧ basis R s * basis R t = ε • basis R (s ∪ t) := by
  have n : (ordered s ++ ordered t).Nodup := List.Nodup.append (ordered_nodup s) (ordered_nodup t)
    fun a ha hb => by
      rw [← List.mem_toFinset,ordered_set] at ha hb
      exact Finset.disjoint_left.mp h ha hb
  have e := oriented R n
  rw [word_app,← canonical,← canonical,List.toFinset_append,ordered_set,ordered_set] at e
  rcases e with e|e
  · exact ⟨1,one_mul 1,by rw [e,one_smul]⟩
  · exact ⟨-1,by ring,by rw [e,neg_one_smul]⟩
lemma basis_mul_zero {s t : Finset V} (h : ¬ Disjoint s t) : basis R s * basis R t = 0 := by
  rw [canonical,canonical,← word_app]
  refine word_zero R fun n => h (Finset.disjoint_left.mpr fun a ha hb => ?_)
  exact (List.nodup_append.mp n).2.2 a (by rwa [← List.mem_toFinset,ordered_set]) a
    (by rwa [← List.mem_toFinset,ordered_set]) rfl

lemma d_word_mul (l : List V) (y : E R V) :
    d R (word R l * y) = d R (word R l) * y + (-1 : R)^l.length • (word R l * d R y) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [word,mul_assoc,d_join,ih,d_join,List.length_cons,pow_succ,sub_mul,mul_add,
      Algebra.mul_smul_comm]
    simp only [mul_assoc,mul_neg,mul_one,neg_smul]
    abel
lemma d_mul (s : Finset V) (y : E R V) :
    d R (basis R s * y) = d R (basis R s) * y + (-1 : R)^s.card • (basis R s * d R y) := by
  rw [canonical,d_word_mul,ordered_length]

/-- In reduced homology the cycles are the chains with the boundary `0`. -/
lemma cycle_zero {K : Complex V} {k : ℕ} {z : E R V} (hz : z ∈ Z (sc R K) (none _) k) :
    d R z = 0 := by
  cases k with
  | zero =>
    refine sc_eq (f := d R) (g := 0) (fun t _ hk => ?_) z hz
    rw [Finset.card_eq_zero.mp hk,basis_empty,d_one]; rfl
  | succ k => exact (Submodule.mem_bot R).mp hz.2
lemma zero_cycle {K : Complex V} {k : ℕ} {z : E R V} (hz : z ∈ (sc R K).S k) (h : d R z = 0) :
    z ∈ Z (sc R K) (none _) k := by
  cases k with
  | zero => exact hz
  | succ k => exact ⟨hz,(Submodule.mem_bot R).mpr h⟩

lemma sgn_ex {s t : Finset V} (h : s ⊆ t) :
    ∃ ε : R, ε * ε = 1 ∧ basis R s * basis R (t \ s) = ε • basis R t := by
  have := basis_mul (R := R) (s := s) (t := t \ s) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset h] at this
/-- The sign of `t` against the product of `s` and `t ∖ s`. -/
def sgn (R : Type) [CommRing R] (s t : Finset V) : R :=
  if h : s ⊆ t then (sgn_ex (R := R) h).choose else 1
lemma sgn_spec {s t : Finset V} (h : s ⊆ t) :
    sgn R s t * sgn R s t = 1 ∧ basis R s * basis R (t \ s) = sgn R s t • basis R t := by
  rw [sgn,dite_eq_left h]
  exact (sgn_ex (R := R) h).choose_spec

/-- Take the simplex `s` out of a simplex that contains it. -/
def cut (R : Type) [CommRing R] (s : Finset V) : E R V →ₗ[R] E R V :=
  (basis R).constr R fun t => if s ⊆ t then sgn R s t • basis R (t \ s) else 0
lemma cut_in {s t : Finset V} (h : s ⊆ t) : cut R s (basis R t) = sgn R s t • basis R (t \ s) := by
  rw [cut,Module.Basis.constr_basis,ite_eq_left h]
lemma cut_out {s t : Finset V} (h : ¬ s ⊆ t) : cut R s (basis R t) = 0 := by
  rw [cut,Module.Basis.constr_basis,ite_eq_right h]

lemma memB {K : Complex V} {Q : Sub (Amb R V)} {i : ℕ} {z : E R V} : z ∈ B (sc R K) Q i ↔
    ∃ y : E R V, y ∈ SC R K (i+1) ∧ ∃ q : E R V, q ∈ Q.S i ∧ d R y + q = z := mem_B
lemma repE {P Q : Sub (Amb R V)} {i : ℕ} (x : H P Q i) :
    ∃ (z : E R V) (h : z ∈ Z P Q i), x = cls (C := Amb R V) h := rep x

section link
variable {K T L : Complex V} {s : Finset V} (hT : ∀ t, t ∈ T.faces ↔ t ∈ K.faces ∧ ¬ s ⊆ t)
  (hL : ∀ t, t ∈ L.faces ↔ Disjoint s t ∧ s ∪ t ∈ K.faces)
include hL

lemma cut_mul {i : ℕ} : ∀ y ∈ SC R L i, cut R s (basis R s * y) = y := by
  refine sc_eq (f := cut R s ∘ₗ LinearMap.mulLeft R (basis R s)) (g := LinearMap.id) fun t ht _ => ?_
  have h := ((hL t).mp ht).1
  have e : (s ∪ t) \ s = t := by rw [Finset.union_sdiff_left]; exact h.symm.sdiff_eq_left
  obtain ⟨u,g⟩ := sgn_spec (R := R) (s := s) (t := s ∪ t) Finset.subset_union_left
  rw [e] at g
  change cut R s (basis R s * basis R t) = basis R t
  rw [g,map_smul,cut_in Finset.subset_union_left,e,smul_smul,u,one_smul]

lemma mul_in {i : ℕ} : ∀ y ∈ SC R L i, basis R s * y ∈ SC R K (i+s.card) := by
  refine sc_into (f := LinearMap.mulLeft R (basis R s)) fun t ht hk => ?_
  obtain ⟨h,g⟩ := (hL t).mp ht
  obtain ⟨ε,_,e⟩ := basis_mul (R := R) h
  change basis R s * basis R t ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (basis_sc g (by rw [Finset.card_union_of_disjoint h]; omega))

include hT in
lemma cut_zero {i : ℕ} : ∀ x ∈ SC R T i, cut R s x = 0 :=
  sc_eq (g := 0) fun t ht _ => cut_out ((hT t).mp ht).2

include hT in
lemma split {i : ℕ} : ∀ x ∈ SC R K (i+s.card), cut R s x ∈ SC R L i ∧
    x - basis R s * cut R s x ∈ SC R T (i+s.card) := by
  intro x hx
  constructor
  · refine sc_into (f := cut R s) (fun t ht hk => ?_) x hx
    by_cases h : s ⊆ t
    · rw [cut_in h]
      refine Submodule.smul_mem _ _ (basis_sc ((hL _).mpr ⟨Finset.disjoint_sdiff,?_⟩) ?_)
      · rwa [Finset.union_sdiff_of_subset h]
      · rw [Finset.card_sdiff_of_subset h]; omega
    · rw [cut_out h]; exact Submodule.zero_mem _
  · refine sc_into (f := LinearMap.id - LinearMap.mulLeft R (basis R s) ∘ₗ cut R s)
      (fun t ht hk => ?_) x hx
    change basis R t - basis R s * cut R s (basis R t) ∈ _
    by_cases h : s ⊆ t
    · obtain ⟨u,g⟩ := sgn_spec (R := R) h
      rw [cut_in h,Algebra.mul_smul_comm,g,smul_smul,u,one_smul,sub_self]
      exact Submodule.zero_mem _
    · rw [cut_out h,mul_zero,sub_zero]
      exact basis_sc ((hT t).mpr ⟨ht,h⟩) hk

include hT in
/-- The terms without a vertex of `s` vanish in the quotient. -/
lemma rest {k i : ℕ} (hk : s.card = k+1) :
    ∀ y ∈ SC R L i, d R (basis R s) * y ∈ SC R T (i+k) := by
  intro y hy
  refine sc_into (K := simplex s) (k := k) (f := LinearMap.mulRight R y) (fun u hu hk' => ?_) _
    (d_basis hk)
  refine sc_into (f := LinearMap.mulLeft R (basis R u)) (fun t ht hi => ?_) y hy
  obtain ⟨h,g⟩ := (hL t).mp ht
  have h' : Disjoint u t := Finset.disjoint_of_subset_left hu h
  obtain ⟨ε,_,e⟩ := basis_mul (R := R) h'
  change basis R u * basis R t ∈ _
  rw [e]
  refine Submodule.smul_mem _ _ (basis_sc ((hT _).mpr
    ⟨K.down g (Finset.union_subset_union_left hu),fun q => ?_⟩)
    (by rw [Finset.card_union_of_disjoint h']; omega))
  have : s ⊆ u := fun v hv => (Finset.mem_union.mp (q hv)).resolve_right
    (Finset.disjoint_left.mp h hv)
  have := Finset.card_le_card this
  omega

include hT in
/-- `H̃(lk s) ≅ H(K,T)`, shifted by the number of vertices of `s`, by the product with `s`. -/
theorem link_iso {k : ℕ} (hk : s.card = k+1) (i : ℕ) :
    ∃ e : H (sc R L) (none _) i ≃ₗ[R] H (sc R K) (sc R T) (i+k+1),
      ∀ (z : E R V) (hz : z ∈ Z (C := Amb R V) (sc R L) (none _) i), ∃ hz' : (basis R s * z : E R V) ∈ Z (sc R K) (sc R T) (i+k+1),
        e (cls (C := Amb R V) hz) = cls (C := Amb R V) hz' := by
  have low : ∀ {j}, ∀ x ∈ SC R T (j+1), d R x ∈ SC R T j := fun {j} x hx => (sc R T).cl j x hx
  have bd : ∀ {j}, ∀ y ∈ SC R L j, d R (basis R s * y) - (-1:R)^s.card • (basis R s * d R y) ∈
      (sc R T).S (j+k) := fun y hy => by
    rw [d_mul,add_sub_cancel_right]; exact rest hT hL hk y hy
  have hZ : ∀ z : E R V, z ∈ Z (sc R L) (none _) i → (basis R s * z : E R V) ∈ Z (sc R K) (sc R T) (i+k+1) := by
    intro z hz
    refine ⟨?_,?_⟩
    · have := mul_in hL z (Z_le hz); rwa [hk] at this
    · have := bd z (Z_le hz)
      rwa [cycle_zero hz,mul_zero,smul_zero,sub_zero] at this
  have cutd : ∀ {j}, ∀ y ∈ SC R L (j+1),
      cut R s (d R (basis R s * y)) = (-1:R)^s.card • d R y := by
    intro j y hy
    have := cut_zero hT hL _ (bd y hy)
    rw [map_sub,map_smul,sub_eq_zero] at this
    exact this.trans (congrArg _ (cut_mul hL _ ((sc R L).cl j y hy)))
  have sq : ((-1:R)^s.card) * (-1)^s.card = 1 := by rw [← mul_pow]; simp
  have hB : ∀ z : E R V, z ∈ B (sc R L) (none _) i →
      (basis R s * z : E R V) ∈ B (sc R K) (sc R T) (i+k+1) := by
    intro z hz
    obtain ⟨y,hy,q,hq,e⟩ := memB.mp hz
    obtain rfl : q = 0 := (Submodule.mem_bot R).mp hq
    rw [add_zero] at e
    refine memB.mpr ⟨(-1:R)^s.card • (basis R s * y),?_,
      basis R s * z - d R ((-1:R)^s.card • (basis R s * y)),?_,add_sub_cancel _ _⟩
    · have := mul_in hL y hy
      rw [hk] at this
      refine Submodule.smul_mem _ _ ?_
      convert this using 2; omega
    · have h := bd y hy
      have : basis R s * z - d R ((-1:R)^s.card • (basis R s * y)) = (-(-1:R)^s.card) •
          (d R (basis R s * y) - (-1:R)^s.card • (basis R s * d R y)) := by
        rw [smul_sub,smul_smul,neg_mul,sq,e,map_smul,neg_one_smul,neg_smul]; abel
      rw [this,show i+k+1 = i+1+k by omega]
      exact Submodule.smul_mem _ _ h
  let f : H (sc R L) (none _) i →ₗ[R] H (sc R K) (sc R T) (i+k+1) :=
    Submodule.mapQ _ _ ((LinearMap.mulLeft R (basis R s)).restrict hZ) (fun z hz => hB z.1 hz)
  have hf : ∀ (z : E R V) (hz : z ∈ Z (C := Amb R V) (sc R L) (none _) i), f (cls (C := Amb R V) hz) =
      cls (C := Amb R V) (hZ z hz) := fun _ _ => rfl
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩,fun z hz => ⟨hZ z hz,hf z hz⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z,hz,rfl⟩ := repE x
    rw [hf] at hx
    obtain ⟨x,hx,q,hq,e⟩ := memB.mp ((cls_zero _).mp hx)
    have hx' : x ∈ SC R K (i+1+s.card) := by
      rw [hk,show i+1+(k+1) = i+k+1+1 by omega]; exact hx
    obtain ⟨h₁,h₂⟩ := split hT hL (i := i+1) x hx'
    rw [hk,show i+1+(k+1) = i+k+1+1 by omega] at h₂
    have a := cut_zero hT hL _ (low _ h₂)
    rw [map_sub (d R),map_sub (cut R s),cutd _ h₁,sub_eq_zero] at a
    have b := congrArg (cut R s) e
    rw [map_add,a,cut_zero hT hL _ hq,add_zero,cut_mul hL _ (Z_le hz)] at b
    refine (cls_zero _).mpr (memB.mpr ⟨(-1:R)^s.card • cut R s x,Submodule.smul_mem _ _ h₁,0,
      Submodule.zero_mem _,?_⟩)
    rw [map_smul,b,add_zero]
  · intro x
    obtain ⟨x,hx,rfl⟩ := repE x
    obtain ⟨h₁,h₂⟩ := split hT hL (i := i) x (by rw [hk]; exact hx.1)
    rw [hk] at h₂
    have h₂' := low (j := i+k) _ h₂
    have hz : cut R s x ∈ Z (sc R L) (none _) i := by
      cases i with
      | zero => exact h₁
      | succ i =>
        refine zero_cycle h₁ ?_
        have a := cut_zero hT hL _ h₂'
        rw [map_sub (d R),map_sub (cut R s),cut_zero hT hL (d R x) hx.2,cutd _ h₁,zero_sub,
          neg_eq_zero] at a
        rw [← one_smul R (d R _),← sq,← smul_smul,a,smul_zero]
    refine ⟨cls (C := Amb R V) hz,?_⟩
    rw [hf]
    refine (cls_eq _ _).mpr (memB.mpr ⟨0,Submodule.zero_mem _,basis R s * cut R s x - x,?_,?_⟩)
    · have := Submodule.neg_mem _ h₂
      rwa [neg_sub] at this
    · rw [map_zero,zero_add]; rfl
end link
end Arche.Lessons.Singular.Link
