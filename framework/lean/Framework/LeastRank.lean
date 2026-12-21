import Framework.Saturated
import Framework.Groupoid

/-! A minimum positive rank reached by an idempotent in the scalar
cone. The only input from closed orbits is nondegeneracy of trace
on the ordinary span. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Rows
open Matrix Submodule Holant.Interpolation
variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : Submonoid (Matrix D D ℂ)} {A E : Matrix D D ℂ}

theorem in_span (h : A ∈ total S) :
    A ∈ span ℂ (S : Set (Matrix D D ℂ)) := by
  let L : ((Fin 1 → D × D) → ℂ) →ₗ[ℂ] Matrix D D ℂ :=
    { toFun := fun v => Matrix.of fun i j => v (fun _ => (i,j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have val (M : Matrix D D ℂ) : L (power 1 (tab M)) = M := by
    ext i j
    change (∏ _ : Fin 1, M i j) = M i j
    simp
  have sub : layer (tab '' (S : Set (Matrix D D ℂ))) 1 ≤
      (span ℂ (S : Set (Matrix D D ℂ))).comap L := by
    apply span_le.mpr
    rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
    rw [SetLike.mem_coe,mem_comap,val]
    exact subset_span hB
  exact val A ▸ mem_comap.mp (sub (power_mem_layer h 1))

def Nondegenerate (S : Submonoid (Matrix D D ℂ)) : Prop :=
  Visible.radical (span ℂ (S : Set (Matrix D D ℂ))) = ⊥

def Detected (S : Submonoid (Matrix D D ℂ)) : Prop :=
  ∀ M ∈ S, M ≠ 0 → ∃ B ∈ S, trace (M*B) ≠ 0

theorem Nondegenerate.detect (h : Nondegenerate S) (a : A ∈ total S) (ne : A ≠ 0) :
    ∃ B ∈ S, trace (A*B) ≠ 0 := by
  by_contra! hz
  apply ne
  rw [← Submodule.mem_bot ℂ,← h]
  refine ⟨in_span a,?_⟩
  obtain ⟨T,sub,t⟩ := trace_sample (S : Set (Matrix D D ℂ))
  intro B hb
  simpa only [zero_mul,trace_zero] using t A 0 (fun C hc => by
    rw [hz C (sub hc),zero_mul,trace_zero]) B hb

theorem Nondegenerate.total_detected (h : Nondegenerate S) : Detected (total S) := by
  intro M m ne
  obtain ⟨B,b,e⟩ := h.detect m ne
  exact ⟨B,sub_total S b,e⟩

structure Minimum (S : Submonoid (Matrix D D ℂ)) (E : Matrix D D ℂ) : Prop where
  mem : E ∈ S
  idempotent : E*E=E
  pos : 0 < E.rank
  least : ∀ W ∈ S, W ≠ 0 → E.rank ≤ W.rank

theorem make_projector (sat : Saturated S) (det : Detected S) (a : A ∈ S) (ne : A ≠ 0) :
    ∃ P ∈ S, P*P=P ∧ 0 < P.rank ∧ P.rank ≤ A.rank := by
  obtain ⟨B,b,tr⟩ := det A a ne
  obtain ⟨n,U,h⟩ := Chain.exists_stable (A*B)
  refine ⟨U*(A*B),?_,h.idempotent,h.positive tr,
    (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)⟩
  exact sat.chains (S.mul_mem a b) (I := Set.Ici 1) (by simpa using h.available 1 1)

theorem minimum [Nonempty D] (sat : Saturated S) (det : Detected S) :
    ∃ E, Minimum S E := by
  classical
  have h : ∃ r : ℕ, ∃ A ∈ S, A ≠ 0 ∧ A.rank = r := ⟨_,1,S.one_mem,one_ne_zero,rfl⟩
  obtain ⟨A,a,ne,e⟩ := Nat.find_spec h
  obtain ⟨P,p,i,k,le⟩ := make_projector sat det a ne
  exact ⟨P,p,i,k,fun W w n => le.trans (e.le.trans (Nat.find_min' h ⟨W,w,n,rfl⟩))⟩

theorem full_rank {K : Type} [Field K] {A : Matrix D D K} (h : Fintype.card D ≤ A.rank) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective A.mulVecLin
  rw [LinearMap.injective_iff_surjective,← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_pi]
    exact le_antisymm (rank_le_card_width A) h)

end Holant.Framework.Rows
