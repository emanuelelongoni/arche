import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lines

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLNormal

open Matrix SpecialLinearGroup
open Special Lines
open Arche.Lessons.CertFour.PermSmall
open Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
open scoped MatrixGroups commutatorElement

abbrev D := (toGL : G →* L).range
abbrev δ := (GeneralLinearGroup.det : L →* Fˣ)

lemma card_D : Nat.card D = 24 :=
  (Nat.card_congr (MonoidHom.ofInjective toGL_injective).symm.toEquiv).trans card

lemma symmetric : commutator S = Shared.A 4 := by
  let x := Equiv.swap (0 : Fin 4) 1
  let y := Equiv.swap (1 : Fin 4) 2
  have hc : ⁅x,y⁆ ∈ commutator S :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have notV : ⁅x,y⁆ ∉ Shared.V := by
    rw [Shared.mem_V]
    unfold x y
    decide +kernel
  rcases (NormalS4.byClassSizes.1 _).mp (inferInstance : (commutator S).Normal) with e|e|e|e
  · rw [e] at hc; exact (notV ((bot_le : (⊥ : Subgroup S) ≤ Shared.V) hc)).elim
  · rw [e] at hc; contradiction
  · exact e
  · have le : commutator S ≤ Shared.A 4 := alternatingGroup.commutator_perm_le
    rw [e] at le
    exact (NormalS4.chainS.2.2.not_ge le).elim

lemma derived : commutator L = D := by
  have le : commutator L ≤ D := by
    rw [D,range_toGL_eq_ker_det]
    exact Group.Abelianization.commutator_le_ker δ
  have dvd := (commutator L).card_map_dvd π
  rw [map_commutator_of_surjective onto,symmetric,Shared.card_A4] at dvd
  have upper := Subgroup.card_le_of_le le
  rw [card_D] at upper
  have lower : Nat.card (commutator L) ≠ 12 := by
    let H := (commutator L).comap (toGL : G →* L)
    have eq : H.map toGL = commutator L := by
      unfold H
      rw [Subgroup.map_comap_eq,inf_eq_right.mpr le]
    have h := Quotient.no_twelve H
    rw [← Subgroup.card_map_of_injective (f := (toGL : G →* L)) toGL_injective,eq] at h
    exact h
  apply Subgroup.eq_of_le_of_card_ge le
  rw [card_D]
  have pos := Nat.card_pos (α := commutator L)
  omega

lemma contains_kernel (H : Subgroup L) (h : (-1:L) ∈ H) : π.ker ≤ H := by
  intro g hg
  rcases (kernel g).mp hg with rfl|rfl
  · exact H.one_mem
  · exact h

lemma preimages (Q : Subgroup G) (hq : Nat.card Q = 8) (hQ : ∀ x : G, x ∈ Q ↔ orderOf x ∣ 4) :
    (Shared.A 4).comap π = D ∧ Shared.V.comap π = Q.map toGL := by
  obtain ⟨ha,hv⟩ := two_images Q hq hQ
  have hk : π.ker ≤ Q.map toGL := by
    apply contains_kernel
    refine ⟨-1,(hQ _).mpr ?_,Units.ext rfl⟩
    rw [(orderTwoOdd (by decide : (2:F) ≠ 0) _).mpr rfl]
    decide
  change D.map π = Shared.A 4 at ha
  rw [← ha,← hv]
  exact ⟨Subgroup.comap_map_eq_self (hk.trans (Subgroup.map_le_range _ _)),
    Subgroup.comap_map_eq_self hk⟩

lemma square (x : L) (hx : π x ∈ Shared.V) (hne : π x ≠ 1) : x ^ 2 = -1 := by
  obtain ⟨Q,_,hq,hQ⟩ := quaternion
  have h : x ∈ Q.map toGL := (preimages Q hq hQ).2 ▸
    (show x ∈ Shared.V.comap π from hx)
  obtain ⟨g,hg,rfl⟩ := h
  have bad : ¬ (toGL g = 1 ∨ toGL g = -1) :=
    fun e => hne (MonoidHom.mem_ker.mp ((kernel _).mpr e))
  have ho : orderOf g = 4 := by
    have div := (hQ g).mp hg
    rcases orderCases g with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
    · exact (bad (.inl (map_one _))).elim
    · exact (bad (.inr (Units.ext rfl))).elim
    · exact e
    · rw [e] at div; omega
    · rw [e] at div; omega
  have eq : g ^ 2 = -1 := by
    rw [← orderTwoOdd (by decide : (2:F) ≠ 0),orderOf_pow' _ (by decide : 2 ≠ 0),ho]
    decide
  rw [← map_pow,eq]
  exact Units.ext rfl

lemma avoids (H : Subgroup L) (h : (-1:L) ∉ H) : Disjoint (H.map π) Shared.V := by
  rw [Subgroup.disjoint_def]
  rintro _ ⟨x,hx,rfl⟩ hv
  by_contra he
  exact h ((square x hv he) ▸ H.pow_mem hx 2)

lemma classify (Q : Subgroup G) (hq : Nat.card Q = 8) (hQ : ∀ x : G, x ∈ Q ↔ orderOf x ∣ 4)
    (H : Subgroup L) :
    H.Normal ↔ H = ⊥ ∨ H = π.ker ∨ H = Q.map toGL ∨ H = D ∨ H = ⊤ := by
  obtain ⟨ha,hv⟩ := preimages Q hq hQ
  constructor
  · intro hn
    have him := (NormalS4.byClassSizes.1 _).mp (hn.map π onto)
    by_cases h : (-1:L) ∈ H
    · have eq := (Subgroup.comap_map_eq_self (contains_kernel H h)).symm
      rcases him with he|he|he|he
      · rw [he] at eq
        exact .inr (.inl eq)
      · rw [he,hv] at eq
        exact .inr (.inr (.inl eq))
      · rw [he,ha] at eq
        exact .inr (.inr (.inr (.inl eq)))
      · rw [he,Subgroup.comap_top] at eq
        exact .inr (.inr (.inr (.inr eq)))
    have hd := avoids H h
    have no : ¬Shared.V ≤ H.map π := by
      intro le
      exact NormalS4.chainS.1.not_ge ((le_inf le (le_refl _)).trans hd.le_bot)
    have trivial : H.map π = ⊥ := by
      rcases him with e|e|e|e
      · exact e
      · exact (no e.ge).elim
      · exact (no (Shared.V_le.trans e.ge)).elim
      · exact (no (le_top.trans e.ge)).elim
    left
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have xk : π x ∈ H.map π := ⟨x,hx,rfl⟩
    rw [trivial,Subgroup.mem_bot] at xk
    exact ((kernel x).mp (MonoidHom.mem_ker.mpr xk)).resolve_right fun e => h (e ▸ hx)
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · infer_instance
    · infer_instance
    · exact image Q hQ
    · rw [D,range_toGL_eq_ker_det]; infer_instance
    · infer_instance

lemma five : Nat.card {H : Subgroup L // H.Normal} = 5 := by
  obtain ⟨Q,_,hq,hQ⟩ := quaternion
  have normals : {H : Subgroup L | H.Normal} = {⊥,π.ker,Q.map toGL,D,⊤} :=
    Set.ext (classify Q hq hQ)
  have size : Nat.card (Q.map toGL) = 8 :=
    (Subgroup.card_map_of_injective toGL_injective).trans hq
  have all : Nat.card (⊤ : Subgroup L) = 48 := by
    rw [Subgroup.card_top,Matrix.card_GL_field]; decide
  have different (H K : Subgroup L) (h : Nat.card H ≠ Nat.card K) : H ≠ K :=
    fun e => h (e ▸ rfl)
  have hd : D ≠ ⊤ := different _ _ (by rw [all,card_D]; decide)
  have h8 : Q.map toGL ∉ ({D,⊤} : Set (Subgroup L)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    constructor <;> apply different <;> simp only [size,card_D,all] <;> decide
  have h2 : π.ker ∉ ({Q.map toGL,D,⊤} : Set (Subgroup L)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    refine ⟨?_,?_,?_⟩ <;> apply different <;> simp only [size,kcard,card_D,all] <;> decide
  have h1 : (⊥ : Subgroup L) ∉ ({π.ker,Q.map toGL,D,⊤} : Set (Subgroup L)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    refine ⟨?_,?_,?_,?_⟩ <;> apply different <;> simp only [Subgroup.card_bot,size,kcard,card_D,all] <;> decide
  change {H : Subgroup L | H.Normal}.ncard = 5
  rw [normals,Set.ncard_insert_of_notMem h1,Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h8,Set.ncard_pair hd]

def Claim : Prop :=
  commutator L = D ∧ D = δ.ker ∧
  (∃ e : (L ⧸ δ.ker) ≃* Fˣ, ∀ g : L, e (QuotientGroup.mk g) = δ g) ∧
  (∀ t : Fˣ, t = 1 ∨ t = -1) ∧
  (∀ g : L, g ∈ π.ker ↔ g = 1 ∨ g = -1) ∧
  (∀ H : Subgroup L, (-1:L) ∉ H → Disjoint (H.map π) Shared.V) ∧
  Nat.card {H : Subgroup L // H.Normal} = 5 ∧
  ∃ Q : Subgroup G, (Q : Set G) = {1,-1,a,-a,b,-b,c,-c} ∧
    ∀ H : Subgroup L, H.Normal ↔
      H = ⊥ ∨ H = π.ker ∨ H = Q.map toGL ∨ H = D ∨ H = ⊤

theorem certificate : Claim := by
  obtain ⟨Q,hs,hq,hQ⟩ := quaternion
  refine ⟨derived,range_toGL_eq_ker_det,
    ⟨QuotientGroup.quotientKerEquivOfSurjective δ GeneralLinearGroup.det_surjective,?_⟩,
    ?_,kernel,avoids,five,Q,?_,classify Q hq hQ⟩
  · intro g
    simp [QuotientGroup.quotientKerEquivOfSurjective]
  · decide
  · rw [hs,signed,show a*b = c by decide]

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLNormal
