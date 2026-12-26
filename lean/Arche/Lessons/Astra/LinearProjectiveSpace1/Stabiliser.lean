import Mathlib
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Stabiliser
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}
local notation "J" => (Unit ⊕ Fin n)
local notation "V" => (J → F)
local notation "G" => GL J F
local notation "D" => Fˣ × GL (Fin n) F
local notation "R" => (Fin n → F)

def e : V := Pi.single (.inl ()) 1
lemma ne : (e : V) ≠ 0 := by
  intro h
  simpa [e] using congrFun h (.inl ())

def x : ℙ F V := Projectivization.mk F e ne
abbrev P (F : Type*) [Field F] (n : ℕ) := stabilizer (GL (Unit ⊕ Fin n) F) (x (F := F) (n := n))
def block (a : F) (u : R) (A : Matrix (Fin n) (Fin n) F) : Matrix J J F :=
  fromBlocks (of fun _ _ : Unit => a) (of fun _ : Unit => u) 0 A

lemma determinant (a : F) (u : R) (A : Matrix (Fin n) (Fin n) F) :
    (block a u A).det = a * A.det := by
  rw [block, det_fromBlocks_zero₂₁, det_unique]; rfl

lemma product (a b : F) (u v : R) (A B : Matrix (Fin n) (Fin n) F) :
    block a u A * block b v B = block (a*b) (a • v + u ᵥ* B) (A*B) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_sum_type,block,vecMul,dotProduct]

lemma column (g : G) : g ∈ P F n ↔ ∃ a : F, a • (e : V) = g.val *ᵥ e := by
  rw [P, mem_stabilizer_iff, x, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  rfl

def make (a : Fˣ) (u : R) (A : GL (Fin n) F) : P F n :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (block a u A.val)
    (by rw [determinant]; exact mul_ne_zero a.ne_zero A.det_ne_zero),
   (column _).mpr ⟨a, by
     change (a : F) • e = block (a : F) u A.val *ᵥ e
     rw [e,mulVec_single_one]
     funext i
     cases i <;> simp [block]⟩⟩

lemma form (g : P F n) : ∃ (a : Fˣ) (u : R) (A : GL (Fin n) F), g = make a u A := by
  obtain ⟨b,h⟩ := (column _).mp g.property
  rw [e,mulVec_single_one] at h
  let u : R := fun i => g.val.val (.inl ()) (.inr i)
  let B := of fun i j : Fin n => g.val.val (.inr i) (.inr j)
  have hg : g.val.val = block b u B := by
    ext i j
    cases j with
    | inl j =>
      cases j
      have hh := congrFun h i
      cases i <;> simpa [block,Pi.single_apply] using hh.symm
    | inr j => cases i <;> rfl
  have hd := g.val.det_ne_zero
  rw [hg,determinant] at hd
  exact ⟨Units.mk0 b (left_ne_zero_of_mul hd),u,
    GeneralLinearGroup.mkOfDetNeZero B (right_ne_zero_of_mul hd),
    Subtype.ext (Units.ext hg)⟩

lemma mul (a b : Fˣ) (u v : R) (A B : GL (Fin n) F) :
    make a u A * make b v B = make (a*b) ((a : F) • v + u ᵥ* B.val) (A*B) :=
  Subtype.ext (Units.ext (product _ _ _ _ _ _))

lemma ident : make (1 : Fˣ) (0 : R) 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change block 1 (0 : R) 1 = 1
  ext i j
  cases i <;> cases j <;> simp [block,Matrix.one_apply]

lemma unique {a b : Fˣ} {u v : R} {A B : GL (Fin n) F} (h : make a u A = make b v B) :
    a = b ∧ u = v ∧ A = B := by
  have hh := congrArg (fun g : P F n => g.val.val) h
  exact ⟨Units.ext (congrArg (fun m : Matrix J J F => m (.inl ()) (.inl ())) hh),
    funext fun i => congrArg (fun m : Matrix J J F => m (.inl ()) (.inr i)) hh,
    Units.ext (Matrix.ext fun i j => congrArg (fun m : Matrix J J F => m (.inr i) (.inr j)) hh)⟩

def coords (g : P F n) : D :=
  ((form g).choose,(form g).choose_spec.choose_spec.choose)

@[simp] lemma coords_make (a : Fˣ) (u : R) (A : GL (Fin n) F) :
    coords (make a u A) = (a,A) := by
  have h := unique (form (make a u A)).choose_spec.choose_spec.choose_spec
  exact Prod.ext h.1.symm h.2.2.symm

def diag : P F n →* D where
  toFun := coords
  map_one' := by rw [← ident,coords_make]; rfl
  map_mul' g h := by
    obtain ⟨a,u,A,rfl⟩ := form g
    obtain ⟨b,v,B,rfl⟩ := form h
    rw [mul,coords_make,coords_make,coords_make]; rfl

@[simp] lemma diag_make (a : Fˣ) (u : R) (A : GL (Fin n) F) :
    diag (make a u A) = (a,A) := coords_make _ _ _

def split : D →* P F n where
  toFun d := make d.1 0 d.2
  map_one' := ident
  map_mul' d d' := by rw [mul]; simp

lemma onto : Function.Surjective (diag : P F n →* D) :=
  fun d => ⟨split d,diag_make _ _ _⟩

abbrev Q := (diag : P F n →* D).ker

def q : Multiplicative R →* P F n where
  toFun u := make 1 u.toAdd 1
  map_one' := ident
  map_mul' u v := by
    rw [mul]
    simp [add_comm]

lemma ker_eq : (Q : Subgroup (P F n)) = q.range := by
  ext g
  constructor
  · obtain ⟨a,u,A,rfl⟩ := form g
    rw [MonoidHom.mem_ker,diag_make]
    intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,A) = (1,1) from h)
    exact ⟨Multiplicative.ofAdd u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact diag_make 1 u.toAdd 1

def rows : Multiplicative R ≃* Q (F := F) (n := n) :=
  (MonoidHom.ofInjective (f := q) (fun _ _ h => Multiplicative.toAdd.injective
    (unique h).2.1)).trans (MulEquiv.subgroupCongr ker_eq.symm)

lemma quotient : Nonempty (P F n ⧸ Q ≃* D) :=
  ⟨QuotientGroup.quotientKerEquivOfSurjective diag onto⟩

lemma factor (a : Fˣ) (u : R) (A : GL (Fin n) F) :
    make 1 (u ᵥ* (A⁻¹).val) 1 * make a 0 A = make a u A := by
  rw [mul,vecMul_vecMul]
  simp

lemma complement : (Q : Subgroup (P F n)).IsComplement' split.range := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply Subgroup.disjoint_def.mpr
    rintro g hg ⟨d,rfl⟩
    have hd : d = 1 := (diag_make d.1 0 d.2).symm.trans (MonoidHom.mem_ker.mp hg)
    rw [hd,map_one]
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨a,u,A,rfl⟩ := form g
    exact ⟨_,diag_make 1 (u ᵥ* (A⁻¹).val) 1,_,⟨(a,A),rfl⟩,factor a u A⟩

lemma inverse (a : Fˣ) (u : R) (A : GL (Fin n) F) :
    (make a u A)⁻¹ = make a⁻¹ (-(↑a⁻¹ : F) • (u ᵥ* (A⁻¹).val)) A⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul,smul_smul]
  simp [ident]

lemma conjugate (a : Fˣ) (u w : R) (A : GL (Fin n) F) :
    make a u A * make 1 w 1 * (make a u A)⁻¹ =
      make 1 (((a : F) • w) ᵥ* (A⁻¹).val) 1 := by
  rw [inverse,mul,mul,smul_smul]
  simp [add_vecMul,add_comm,add_assoc]

lemma sizes [Finite F] :
    Nat.card (Q (F := F) (n := n)) = Nat.card F ^ n ∧
    Nat.card (P F n) = Nat.card F ^ n * (Nat.card F - 1) * Nat.card (GL (Fin n) F) := by
  have h := Nat.card_congr (rows (F := F) (n := n)).symm.toEquiv
  change Nat.card (Q (F := F) (n := n)) = Nat.card R at h
  rw [Nat.card_fun,Nat.card_fin] at h
  refine ⟨h,?_⟩
  rw [← Subgroup.card_ker_mul_card_of_surjective onto, h, Nat.card_prod,Nat.card_units,mul_assoc]


def ambient : Subgroup G := Q.map (P F n).subtype

lemma ambient_iff (t : G) : t ∈ ambient ↔ ∃ u : R, t = (make 1 u 1).val := by
  rw [ambient,ker_eq]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u.toAdd,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨Multiplicative.ofAdd u,rfl⟩,rfl⟩

lemma special (t : G) (ht : t ∈ ambient) : t.val.det = 1 := by
  obtain ⟨u,rfl⟩ := (ambient_iff _).mp ht
  change (block 1 u 1).det = 1
  rw [determinant,det_one,mul_one]

def along (w : V) (t : G) : Prop :=
  ∃ f : V →ₗ[F] F, f w = 0 ∧ ∀ v : V, t • v = v + f v • w

def row (u : R) : V →ₗ[F] F :=
  ∑ i, u i • LinearMap.proj (.inr i)

lemma action (u : R) (v : V) :
    (make 1 u 1).val • v = v + row u v • e := by
  change block 1 u 1 *ᵥ v = _
  funext i
  cases i <;> simp [block,mulVec,dotProduct,Fintype.sum_sum_type,row,
    LinearMap.sum_apply,Matrix.one_apply,e]

lemma basis_characterisation (t : G) : t ∈ ambient ↔ along e t := by
  rw [ambient_iff]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨row u, by simp [row,e,LinearMap.sum_apply], action u⟩
  · rintro ⟨f,hf,h⟩
    refine ⟨fun i => f (Pi.single (.inr i) 1),Units.ext ?_⟩
    change t.val = block 1 (fun i => f (Pi.single (.inr i) 1)) 1
    ext i j
    have hh := h (Pi.single j 1)
    change t.val *ᵥ Pi.single j 1 = _ at hh
    rw [mulVec_single_one] at hh
    have he := congrFun hh i
    rw [e] at hf
    cases i <;> cases j <;> simpa [block,e,hf,Matrix.one_apply,Pi.single_apply,eq_comm] using he

lemma carry (w : V) (t g : G) (h : along w t) :
    along (g • w) (g*t*g⁻¹) := by
  obtain ⟨f,hf,h⟩ := h
  let l : V →ₗ[F] V := (g⁻¹).val.mulVecLin
  have hl (v : V) : l v = g⁻¹ • v := rfl
  refine ⟨f.comp l,by simp [hl,hf],fun v => ?_⟩
  rw [mul_smul,mul_smul,h,smul_add,smul_comm g (f _),smul_inv_smul]
  rfl

lemma scale (w : V) (t : G) (c : Fˣ) (ht : along w t) : along (c • w) t := by
  obtain ⟨f,hf,h⟩ := ht
  refine ⟨(↑c⁻¹ : F) • f,?_,fun v => ?_⟩
  · simp [Units.smul_def,hf]
  · rw [h,Units.smul_def,LinearMap.smul_apply,smul_eq_mul,smul_smul]
    simp [mul_comm]


def Qx (g : G) := ambient.map (MulAut.conj g).toMonoidHom

lemma transport (g t : G) : t ∈ Qx g ↔ along (g • e) t := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact carry _ _ g ((basis_characterisation _).mp hs)
  · intro h
    refine ⟨g⁻¹*t*g,(basis_characterisation _).mpr ?_,?_⟩
    · simpa using carry _ _ g⁻¹ h
    · change g * (g⁻¹*t*g) * g⁻¹ = t
      group

lemma independent (g h : G) (he : g • (x : ℙ F V) = h • x) : Qx g = Qx h := by
  rw [x,Projectivization.smul_mk,Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff] at he
  obtain ⟨c,hc⟩ := he
  ext t
  rw [transport,transport,← hc]
  exact ⟨fun ht => by simpa using scale _ _ c⁻¹ ht,scale _ _ c⟩

lemma moving (g k t : G) (ht : t ∈ Qx g) (hk : k ∈ stabilizer G (g • (x : ℙ F V))) :
    k*t*k⁻¹ ∈ Qx g := by
  rw [← independent (k*g) g (by rw [mul_smul]; exact hk),transport,mul_smul]
  exact carry _ _ _ ((transport _ _).mp ht)

lemma normal (g : G) : ((Qx g).subgroupOf (stabilizer G (g • (x : ℙ F V)))).Normal := by
  apply Subgroup.normal_subgroupOf_of_le_normalizer
  intro k hk
  apply Subgroup.mem_normalizer_iff.mpr
  intro t
  exact ⟨fun h => moving g k t h hk,fun h => by
    simpa [mul_assoc] using moving g k⁻¹ _ h (Subgroup.inv_mem _ hk)⟩

lemma abelian (g : G) : IsMulCommutative (Qx g) := by
  refine ⟨⟨fun s t => ?_⟩⟩
  apply Subtype.ext
  change s.val * t.val = t.val * s.val
  obtain ⟨s,hs⟩ := s
  obtain ⟨t,ht⟩ := t
  obtain ⟨a,ha,rfl⟩ := hs
  obtain ⟨b,hb,rfl⟩ := ht
  obtain ⟨u,rfl⟩ := (ambient_iff _).mp ha
  obtain ⟨v,rfl⟩ := (ambient_iff _).mp hb
  have h : make 1 u 1 * make 1 v 1 = make 1 v 1 * make 1 u 1 := by
    rw [mul,mul]; simp [add_comm]
  simpa only [Subgroup.coe_mul,map_mul] using congrArg (MulAut.conj g).toMonoidHom (congrArg (fun w : P F n => w.val) h)

def transvection (w : V) (t : G) : Prop :=
  ∃ f : V →ₗ[F] F, f ≠ 0 ∧ f w = 0 ∧ ∀ v : V, t • v = v + f v • w

lemma nonidentity (w : V) (hw : w ≠ 0) (t : G) :
    along w t ∧ t ≠ 1 ↔ transvection w t := by
  constructor
  · rintro ⟨⟨f,hf,h⟩,hne⟩
    refine ⟨f,?_,hf,h⟩
    rintro rfl
    apply hne
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change t • (Pi.single i 1 : V) = (1 : G) • (Pi.single i 1 : V)
    simp [h]
  · rintro ⟨f,hne,hf,h⟩
    refine ⟨⟨f,hf,h⟩,?_⟩
    rintro rfl
    apply hne
    apply LinearMap.ext; intro v
    simpa [hw] using (h v).symm

lemma moved_ne (g : G) : g • (e : V) ≠ 0 := by
  intro h
  apply ne (F := F) (n := n)
  simpa using congrArg (fun v : V => g⁻¹ • v) h

lemma points (g : G) :
    stabilizer G (g • (x : ℙ F V)) = (P F n).map (MulAut.conj g).toMonoidHom ∧
    Qx g ≤ stabilizer G (g • (x : ℙ F V)) ∧
    IsMulCommutative (Qx g) ∧
    ((Qx g).subgroupOf (stabilizer G (g • (x : ℙ F V)))).Normal ∧
    (∀ t : G, t ∈ Qx g ∧ t ≠ 1 ↔ transvection (g • e) t) ∧
    (∀ h : G, g • (x : ℙ F V) = h • x → Qx g = Qx h) := by
  refine ⟨stabilizer_smul_eq_stabilizer_map_conj _ _,?_,abelian g,normal g,
    fun t => ?_,independent g⟩
  · rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono (Subgroup.map_subtype_le _)
  · rw [transport,nonidentity _ (moved_ne g)]


lemma comm : IsMulCommutative (Q (F := F) (n := n)) := by
  refine ⟨⟨fun u v => ?_⟩⟩
  obtain ⟨a,rfl⟩ := rows.surjective u
  obtain ⟨b,rfl⟩ := rows.surjective v
  rw [← map_mul,← map_mul,mul_comm]

theorem certificate :
    (∀ g : G, g ∈ P F n ↔ ∃ (a : Fˣ) (u : R) (A : GL (Fin n) F),
      g = (make a u A).val) ∧
    (∀ (a : Fˣ) (u : R) (A : GL (Fin n) F), diag (make a u A) = (a,A)) ∧
    Function.Surjective (diag : P F n →* D) ∧
    (Q : Subgroup (P F n)) = q.range ∧
    Nonempty (Multiplicative R ≃* (Q : Subgroup (P F n))) ∧
    IsMulCommutative (Q : Subgroup (P F n)) ∧
    (Q : Subgroup (P F n)).Normal ∧
    Nonempty (P F n ⧸ Q ≃* D) ∧
    (Q : Subgroup (P F n)).IsComplement' split.range ∧
    (∀ (a : Fˣ) (u w : R) (A : GL (Fin n) F),
      make a u A * make 1 w 1 * (make a u A)⁻¹ =
        make 1 (((a : F) • w) ᵥ* (A⁻¹).val) 1) ∧
    (∀ t : G, t ∈ ambient ∧ t ≠ 1 ↔ transvection e t) ∧
    (∀ t : G, t ∈ ambient → t.val.det = 1) ∧
    (∀ g : G, stabilizer G (g • (x : ℙ F V)) = (P F n).map (MulAut.conj g).toMonoidHom ∧
      Qx g ≤ stabilizer G (g • (x : ℙ F V)) ∧
      IsMulCommutative (Qx g) ∧
      ((Qx g).subgroupOf (stabilizer G (g • (x : ℙ F V)))).Normal ∧
      (∀ t : G, t ∈ Qx g ∧ t ≠ 1 ↔ transvection (g • e) t) ∧
      (∀ h : G, g • (x : ℙ F V) = h • x → Qx g = Qx h)) ∧
    (Finite F → Nat.card (Q : Subgroup (P F n)) = Nat.card F ^ n ∧
      Nat.card (P F n) = Nat.card F ^ n * (Nat.card F - 1) * Nat.card (GL (Fin n) F)) := by
  refine ⟨?_,diag_make,onto,ker_eq,⟨rows⟩,comm,inferInstance,quotient,complement,
    conjugate,?_,special,points,fun _ => sizes⟩
  · intro g
    constructor
    · intro hg
      obtain ⟨a,u,A,h⟩ := form ⟨g,hg⟩
      exact ⟨a,u,A,congrArg Subtype.val h⟩
    · rintro ⟨a,u,A,rfl⟩; exact (make a u A).property
  · intro t
    rw [basis_characterisation, nonidentity _ ne]

end
end Arche.Lessons.Astra.LinearProjectiveSpace1.Stabiliser

