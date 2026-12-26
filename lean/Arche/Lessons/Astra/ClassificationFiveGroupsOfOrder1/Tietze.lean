import Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Shared

namespace Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Tietze

open Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Shared
open Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic
open Function
noncomputable section
set_option maxHeartbeats 800000

variable {G : Type*} [Group G]

/-- Add the defining generator, then add its implied square relation. -/
lemma add_generator (u v w : G) :
    (second u v ∧ w = u^2*v^2) ↔ (second u v ∧ w = u^2*v^2 ∧ u = w^2) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,rfl,(return₂ h).symm⟩
  · exact fun h => ⟨h.1,h.2.1⟩

def intermediate (w v : G) :=
  w^6 = 1 ∧ v^4 = 1 ∧ v*w^2*v⁻¹ = w^4 ∧ v^2 = w^3

/-- Eliminate the old generator u by substituting w², simplifying w = w⁴v². -/
lemma eliminate (w v : G) :
    (second (w^2) v ∧ w = (w^2)^2*v^2) ↔ intermediate w v := by
  unfold second intermediate
  rw [← pow_mul, ← pow_mul]
  change (w^6 = 1 ∧ v^4 = 1 ∧ v*w^2*v⁻¹ = w^4) ∧ w = w^4*v^2 ↔ _
  constructor
  · rintro ⟨⟨h,j,k⟩,l⟩
    refine ⟨h,j,k,mul_left_cancel (a := w^4) ?_⟩
    rw [← l,← pow_add,show 4+3=6+1 by decide,pow_succ,h,one_mul]
  · rintro ⟨h,j,k,l⟩
    refine ⟨⟨h,j,k⟩,?_⟩
    rw [l,← pow_add,show 4+3=6+1 by decide,pow_succ,h,one_mul]

lemma simplify (w v : G) : intermediate w v ↔ first w v := by
  constructor
  · rintro ⟨h,_,k,l⟩
    refine ⟨h,l,?_⟩
    have fix : v*w^3*v⁻¹ = w^3 := by rw [← l]; group
    calc
      v*w*v⁻¹ = (v*w^3*v⁻¹)*(v*w^2*v⁻¹)⁻¹ := by group
      _ = w⁻¹ := by rw [fix,k]; group
  · rintro ⟨h,l,k⟩
    refine ⟨h,?_,?_,l⟩
    · rw [show 4=2*2 by decide,pow_mul,l,← pow_mul]; exact h
    · rw [← conj_pow,k,inv_pow,inv_eq_iff_mul_eq_one,← pow_add]; exact h

lemma presentation : ∃ e : G₂ ≃* G₁, Substitution e := by
  apply identify
  · exact ((eliminate a b).mpr ((simplify a b).mpr ab)).1
  · obtain ⟨h,j,k⟩ := (add_generator x y _).mp ⟨xy,rfl⟩
    exact (simplify _ _).mp ((eliminate _ _).mp ⟨k ▸ h,by rw [return₂ xy]⟩)

def X : Equiv.Perm I where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv := by unfold LeftInverse; decide +kernel
  right_inv := by unfold RightInverse LeftInverse; decide +kernel

def Y : Equiv.Perm I where
  toFun p := (2*p.1,p.2+1)
  invFun p := (2*p.1,p.2-1)
  left_inv := by unfold LeftInverse; decide +kernel
  right_inv := by unfold RightInverse LeftInverse; decide +kernel

lemma twist : 2^4 ≡ 1 [MOD 3] := by decide

lemma action : second X Y := by
  refine ⟨?_,?_,?_⟩
  · apply Equiv.ext; decide +kernel
  · have full : ∀ p : I, (Y^4) p = ((⟨(2^4)%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) * p.1,p.2) := by
      decide +kernel
    apply Equiv.ext
    intro p
    rw [full,show (⟨(2^4)%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 from Fin.ext twist]
    simp
  · apply Equiv.ext; decide +kernel

lemma different : Injective normal := by
  obtain ⟨f,hx,hy⟩ := lift₂ action
  have eval : ∀ p : I, (X^p.1.val * Y^p.2.val) (0,0) = p := by decide +kernel
  have image (p : I) : f (normal p) (0,0) = p := by
    rw [normal,map_mul,map_pow,map_pow,hx,hy,eval]
  intro p q hpq
  exact (image p).symm.trans (by rw [hpq,image])

def law (p q : I) : I :=
  (⟨(p.1.val + 2^p.2.val*q.1.val)%3, Nat.mod_lt _ (by decide)⟩,
   ⟨(p.2.val + q.2.val)%4,Nat.mod_lt _ (by decide)⟩)

lemma move (j : ℕ) : y^j*x*(y^j)⁻¹ = x^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' y,mul_inv_rev]
    calc
      _ = y*(y^j*x*(y^j)⁻¹)*y⁻¹ := by group
      _ = _ := by rw [ih,← conj_pow,xy.2.2,← pow_mul,← pow_succ']

lemma multiply (p q : I) : normal p * normal q = normal (law p q) := by
  have h : y^p.2.val*x^q.1.val = x^(2^p.2.val*q.1.val)*y^p.2.val := by
    rw [← mul_inv_eq_iff_eq_mul,← conj_pow,move,← pow_mul]
  unfold normal law
  simp only
  rw [← mul_assoc,mul_assoc _ (y^_),h,← mul_assoc,mul_assoc _ (y^_),← pow_add,← pow_add,
    ← reduce xy.1,← reduce xy.2.1]

lemma identity : normal (0,0) = 1 := by simp [normal]

lemma forms₂ : Bijective normal := by
  refine ⟨different,?_⟩
  intro g
  have all : g ∈ Subgroup.closure (Set.range (Arche.Lessons.GroupProofs.FreePresentations2.Shared.gen R)) := by
    rw [show Subgroup.closure (Set.range (Arche.Lessons.GroupProofs.FreePresentations2.Shared.gen R)) = ⊤
      from PresentedGroup.closure_range_of _]
    exact Subgroup.mem_top _
  induction all using Subgroup.closure_induction with
  | one => exact ⟨(0,0),identity⟩
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    fin_cases i
    · exact ⟨(1,0),by change normal _ = x; simp [normal]⟩
    · exact ⟨(0,1),by change normal _ = y; simp [normal]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := hv
    exact ⟨law i j,(multiply _ _).symm⟩
  | inv u _ hu =>
    obtain ⟨i,rfl⟩ := hu
    have inv : ∀ p : I, ∃ q : I, law q p = (0,0) := by decide +kernel
    obtain ⟨j,hj⟩ := inv i
    exact ⟨j,mul_eq_one_iff_eq_inv.mp (by rw [multiply,hj,identity])⟩

def convertIndex (p : I) : Fin (2*3) × Fin 2 :=
  (⟨(2*p.1.val+3*(p.2.val/2))%6,Nat.mod_lt _ (by decide)⟩,
   ⟨p.2.val%2,Nat.mod_lt _ (by decide)⟩)

lemma changeIndex {e : G₂ ≃* G₁} (he : Substitution e) (p : I) :
    e (normal p) = form 3 (convertIndex p) := by
  rw [normal,map_mul,map_pow,map_pow,he.1,he.2.1,← pow_mul]
  have hj : b^p.2.val = a^(3*(p.2.val/2))*b^(p.2.val%2) := by
    rw [pow_mul,← ab.2.1,← pow_mul,← pow_add,Nat.div_add_mod]
  rw [hj,← mul_assoc,← pow_add,reduce ab.1]
  rfl

lemma forms₁ {e : G₂ ≃* G₁} (he : Substitution e) : Bijective (form 3) := by
  have perm : Bijective convertIndex := by
    unfold Bijective Injective Surjective
    decide +kernel
  have comp : Bijective (form 3 ∘ convertIndex) := by
    rw [show form 3 ∘ convertIndex = e ∘ normal from funext fun p => (changeIndex he p).symm]
    exact e.bijective.comp forms₂
  exact ⟨fun i j h => by
    obtain ⟨p,rfl⟩ := perm.2 i
    obtain ⟨q,rfl⟩ := perm.2 j
    exact congrArg _ (comp.1 h),fun g => by
      obtain ⟨p,h⟩ := comp.2 g
      exact ⟨_,h⟩⟩

lemma features {e : G₂ ≃* G₁} (he : Substitution e) : Features (a^3) := by
  have az : (e ∘ normal) (0,2) = a^3 := by
    simp [normal,he.2.1,ab.2.1]
  rw [← az]
  refine tabulate (e ∘ normal) (e.bijective.comp forms₂) law ?_ (0,0) (0,2) ?_
    ⟨(0,1),(1,0),by decide⟩ ?_ ?_
  · intro p q
    simp only [comp_apply,← map_mul,multiply]
  · simp only [comp_apply,identity,map_one]
  · decide +kernel
  · decide +kernel

theorem certificate : Claim := by
  obtain ⟨e,he⟩ := presentation
  exact conclude he (forms₁ he) forms₂ (features he)

end
end Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Tietze
