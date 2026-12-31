import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Partition
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Exceptional

noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Bridge
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1 Poles MatrixGroup
open Arche.Lessons.Linear SU2CoversSO3
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Arche.Lessons.Invariants.Invariant (fixed parts)
open MvPolynomial
open scoped Classical
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000
open OrbitForms (points orbitForm act)
abbrev Form := MvPolynomial (Fin 2) ℂ
variable {L : Subgroup SL} [Finite L] {M k : ℕ}

def scaled (L : Subgroup SL) [Finite L] (u : ℂ) (p : Pt) := C u * orbitForm L p

lemma nz {u : ℂ} (hu : u ≠ 0) (p : Pt) : scaled L u p ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hu) (Arche.Lessons.Invariants.KleinForms.product_ne _)

lemma phase (D : OrbitForms.Poles L M) (p q : Pt) (hp : 2 ≤ D.n p)
    (hq : 2 ≤ (points L q).card) (u : ℂ) :
    (act L).act (D.gen p) (scaled L u q) =
      C (Exceptional.phase (D.n p) ((points L q).card - if p ∈ points L q then 2 else 0)) *
      scaled L u q := by
  obtain ⟨χ,hχ⟩ := OrbitForms.character L q
  rw [scaled,map_mul,show (act L).act (D.gen p) (C u) = C u from
    ((act L).act (D.gen p)).commutes u,hχ]
  dsimp only
  rw [OrbitForms.char_at D q p hp χ hχ]
  unfold Exceptional.phase OrbitForms.angle
  split_ifs <;> simp [Nat.cast_sub hq] <;> ring

lemma test (D : OrbitForms.Poles L M) (p : Pt) (hp : 2 ≤ D.n p)
    (x y z : Pt) (hx : 2 ≤ (points L x).card) (hy : 2 ≤ (points L y).card)
    (hz : 2 ≤ (points L z).card) {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (a b c : ℕ) :
    let F := scaled L u x ^ a * scaled L v y ^ b * scaled L w z ^ c
    (act L).act (D.gen p) F = F ↔ Exceptional.test (D.n p)
      ((points L x).card - if p ∈ points L x then 2 else 0)
      ((points L y).card - if p ∈ points L y then 2 else 0)
      ((points L z).card - if p ∈ points L z then 2 else 0) a b c := by
  intro F
  have h : F ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero a (nz hu x))
    (pow_ne_zero b (nz hv y))) (pow_ne_zero c (nz hw z))
  unfold Exceptional.test
  rw [← (C_injective (Fin 2) ℂ).eq_iff,map_one ]
  conv_rhs => rw [← mul_left_inj' h,one_mul]
  dsimp only [F]
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,phase D p x hp hx,phase D p y hp hy,phase D p z hp hz]
  simp only [map_mul,map_pow,mul_pow]
  ring_nf

lemma byPowers (D : OrbitForms.Poles L M) (F : Form) :
    F ∈ fixed (act L) ↔ ∀ p, 2 ≤ D.n p → (act L).act (D.gen p) F = F := by
  refine ⟨fun hf p _ => hf _,fun h g => ?_⟩
  obtain ⟨p,hp,m,rfl⟩ := D.powers g
  induction m with
  | zero => rw [pow_zero,map_one];rfl
  | succ m ih => rw [pow_succ,map_mul,AlgHom.mul_apply,h p hp,ih]


structure Triple (D : OrbitForms.Poles L M) (x y z : Pt) (k : ℕ) : Prop where
  dx : D.n x = 2
  dy : D.n y = 3
  dz : D.n z = k
  hk : 2 ≤ k
  xy : x ∉ points L y
  xz : x ∉ points L z
  yz : y ∉ points L z
  big : 2 ≤ M/2 ∧ 2 ≤ M/3 ∧ 2 ≤ M/k
  all : ∀ p, 2 ≤ D.n p →
    (p ∈ points L x ∧ D.n p = 2) ∨ (p ∈ points L y ∧ D.n p = 3) ∨ (p ∈ points L z ∧ D.n p = k)

lemma avoid {p q r : Pt} (h : p ∈ points L q) (e : q ∉ points L r) : p ∉ points L r := by
  rw [OrbitForms.mem_points] at *
  intro f
  apply e
  rw [← MulAction.orbit_eq_iff.mpr f,MulAction.orbit_eq_iff.mpr h]
  exact MulAction.mem_orbit_self q

lemma away {p q : Pt} (e : q ∉ points L p) : p ∉ points L q := by
  intro f
  rw [OrbitForms.mem_points] at *
  exact e (by rw [MulAction.orbit_eq_iff.mpr f];exact MulAction.mem_orbit_self _)

variable {D : OrbitForms.Poles L M} {x y z : Pt} {u v w : ℂ}
lemma deg (D : OrbitForms.Poles L M) (p : Pt) {d : ℕ} (h : D.n p = d) :
    (points L p).card = M/d := by
  subst d
  exact Nat.eq_div_of_mul_eq_left (OrbitForms.npos D p).ne' (D.size p)

lemma check (T : Triple D x y z k) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (a b c : ℕ) : scaled L u x ^ a * scaled L v y ^ b * scaled L w z ^ c ∈ fixed (act L) ↔
      Exceptional.passes M k a b c := by
  have ex := deg D x T.dx
  have ey := deg D y T.dy
  have ez := deg D z T.dz
  have eq (p : Pt) (hp : 2 ≤ D.n p) :=
    test D p hp x y z (ex.symm ▸ T.big.1) (ey.symm ▸ T.big.2.1) (ez.symm ▸ T.big.2.2) hu hv hw a b c
  simp only [ex,ey,ez] at eq
  rw [byPowers D]
  constructor
  · intro h
    have hx := (eq x (by rw [T.dx])).mp (h x (by rw [T.dx]))
    have hy := (eq y (by rw [T.dy];decide)).mp (h y (by rw [T.dy];decide))
    have hz := (eq z (by rw [T.dz];exact T.hk)).mp (h z (by rw [T.dz];exact T.hk))
    simp only [T.dx,T.dy,T.dz,OrbitForms.self_mem,T.xy,T.xz,T.yz,away T.xy,away T.xz,
      away T.yz,ite_true,ite_false,tsub_zero] at hx hy hz
    exact ⟨hx,hy,hz⟩
  · intro h p hp
    apply (eq p hp).mpr
    rcases T.all p hp with ⟨f,e⟩|⟨f,e⟩|⟨f,e⟩
    · simpa only [f,e,avoid f T.xy,avoid f T.xz,ite_true,ite_false,tsub_zero] using h.1
    · simpa only [f,e,avoid f (away T.xy),avoid f T.yz,ite_true,ite_false,tsub_zero] using h.2.1
    · simpa only [f,e,avoid f (away T.xz),avoid f (away T.yz),ite_true,ite_false,tsub_zero] using h.2.2


lemma collect (T : Triple D x y z k) {P : Form} (h : OrbitForms.Mono D P) :
    ∃ a b c : ℕ, P = orbitForm L x ^ a * orbitForm L y ^ b * orbitForm L z ^ c := by
  obtain ⟨s,hs,rfl⟩ := h
  induction s with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons p s ih =>
    obtain ⟨a,b,c,e⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    rw [List.map_cons,List.prod_cons,e]
    have eq {q : Pt} (hp : p ∈ points L q) : orbitForm L p = orbitForm L q :=
      OrbitForms.orbitForm_eq L ((OrbitForms.mem_points L).mp hp)
    rcases T.all p (hs p (by simp)) with h|h|h
    · exact ⟨a+1,b,c,by rw [eq h.1];ring⟩
    · exact ⟨a,b+1,c,by rw [eq h.1];ring⟩
    · exact ⟨a,b,c+1,by rw [eq h.1];ring⟩

lemma data (T : Triple D x y z k) :
    ∃ u v w : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      Exceptional.Data M k (fixed (act L)) (scaled L u x) (scaled L v y) (scaled L w z) := by
  obtain ⟨_,_,_,_,_,rel,_,gen⟩ := OrbitForms.certificate D x y T.xy
    (by rw [T.dx]) (by rw [T.dy];decide)
  obtain ⟨u,v,w,hu,hv,hw,e⟩ := rel z (away T.xz) (away T.yz)
  rw [T.dx,T.dy,T.dz] at e
  have hg (p : Pt) (t : ℂ) : (scaled L t p).IsHomogeneous ((points L p).card) :=
    (Arche.Lessons.Invariants.KleinForms.product_homogeneous _).C_mul _
  refine ⟨u,v,w,hu,hv,hw, (deg D x T.dx) ▸ hg x u, (deg D y T.dy) ▸ hg y v,
    (deg D z T.dz) ▸ hg z w,e,check T hu hv hw,?_⟩
  let V := Submodule.span ℂ {p : Form | p ∈ fixed (act L) ∧
    ∃ a b c : ℕ, p = scaled L u x ^ a * scaled L v y ^ b * scaled L w z ^ c}
  have sub : Submodule.span ℂ {p : Form | OrbitForms.Mono D p ∧
      ∀ g, (act L).act g p = p} ≤ V := by
    apply Submodule.span_le.mpr
    rintro p ⟨hm,hp⟩
    obtain ⟨a,b,c,rfl⟩ := collect T hm
    let t := u^a * v^b * w^c
    have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero a hu) (pow_ne_zero b hv))
      (pow_ne_zero c hw)
    have inV : t • (orbitForm L x ^ a * orbitForm L y ^ b * orbitForm L z ^ c) ∈ V := by
      refine Submodule.subset_span ⟨(fixed (act L)).toSubmodule.smul_mem t hp,a,b,c,?_⟩
      rw [← C_mul']
      simp only [scaled,t,map_mul,map_pow,mul_pow]
      ring
    simpa only [inv_smul_smul₀ ht] using! V.smul_mem t⁻¹ inV
  intro P hp
  apply sub
  rw [← sum_homogeneousComponent P]
  apply Submodule.sum_mem
  intro i _
  by_cases h : homogeneousComponent i P = 0
  · rw [h];exact Submodule.zero_mem _
  exact gen _ i (homogeneousComponent_isHomogeneous i P) h (parts _ hp i)

def ringOf (G : Subgroup Q) : Subalgebra ℂ Form := fixed (act (group G))
def IsOrbitForm (G : Subgroup Q) [Finite G] (d : ℕ) (F : Form) :=
  ∃ p : Pt, n G (dir p) = d ∧ ∃ u : ℂ, u ≠ 0 ∧ F = scaled (group G) u p

structure Forms (G : Subgroup Q) [Finite G] (k : ℕ) (A B C : Form) : Prop where
  first : IsOrbitForm G 2 A
  second : IsOrbitForm G 3 B
  third : IsOrbitForm G k C
  nonzero : A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0
  atFirst : ∃ p, eval p A = 0 ∧ eval p B ≠ 0 ∧ eval p C ≠ 0
  atSecond : ∃ p, eval p B = 0 ∧ eval p C ≠ 0
  atThird : ∃ p, eval p C = 0 ∧ eval p B ≠ 0
  result : Exceptional.Data (N G) k (ringOf G) A B C

theorem obtainForms {G : Subgroup Q} [Finite G] (minus : (-1:Q) ∈ G)
    (row : ordered G = [2,3,k]) (hk : 2 ≤ k)
    (big : 2 ≤ N G / 2 ∧ 2 ≤ N G / 3 ∧ 2 ≤ N G / k) :
    ∃ A B C, Forms G k A B C := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,all⟩ := Partition.indices row
  let D := MatrixGroup.poles G minus (by omega)
  have dr (i : Orbs G) : n G (dir (Partition.rep i)) = depth G i := by
    rw [Partition.rep,dir.apply_symm_apply]
  have T : Triple D (Partition.rep a) (Partition.rep b) (Partition.rep c) k := by
    refine ⟨(dr _).trans ha,(dr _).trans hb,(dr _).trans hc,hk,Partition.sep ab,
      Partition.sep ac,Partition.sep bc,big,?_⟩
    intro p hp
    obtain ⟨i,hi,e⟩ := Partition.locate (G := G) p hp
    rcases all i with rfl|rfl|rfl
    · exact .inl ⟨hi,e.trans ha⟩
    · exact .inr (.inl ⟨hi,e.trans hb⟩)
    · exact .inr (.inr ⟨hi,e.trans hc⟩)
  obtain ⟨u,v,w,hu,hv,hw,res⟩ := data T
  have zero (p : Pt) (s : ℂ) : eval p.rep (scaled (group G) s p) = 0 := by
    rw [scaled,map_mul,(OrbitForms.eval_zero _ _ _).mpr (OrbitForms.self_mem p),mul_zero]
  have ne {p q : Pt} (pq : p ∉ points (group G) q) {s : ℂ} (hs : s ≠ 0) :
      eval p.rep (scaled (group G) s q) ≠ 0 := by
    rw [scaled,map_mul,eval_C]
    exact mul_ne_zero hs (mt (OrbitForms.eval_zero _ _ _).mp pq)
  exact ⟨_,_,_,⟨_,T.dx,u,hu,rfl⟩,⟨_,T.dy,v,hv,rfl⟩,⟨_,T.dz,w,hw,rfl⟩,
    ⟨nz hu _,nz hv _,nz hw _⟩,⟨_,zero _ _,ne T.xy hv,ne T.xz hw⟩,
    ⟨_,zero _ _,ne T.yz hw⟩,⟨_,zero _ _,ne (away T.yz) hv⟩,res⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Bridge
