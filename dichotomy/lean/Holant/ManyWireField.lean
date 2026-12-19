import Holant.ManyWireRankStrata

/-! Field automorphisms act on the physical four-port cones and transport
their algebraic rank criterion. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Channel Pauli Matrix Interpolation

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {B A : Cook.Directed.Bundle C}

def mapGates (σ : ℂ ≃+* ℂ) (S : Set (Gate A D)) : Set (Gate A D) :=
  (fun M => M.map σ) '' S

private theorem shape_map (σ : ℂ ≃+* ℂ) {S : Set (Gate A D)} {M : Gate B D}
    (h : Shape S B M) : Shape (mapGates σ S) B (M.map σ) := by
  obtain ⟨W,hW,E,J,hJ,rfl⟩ := h
  let L : Block A B E W (Gate A D) := ⟨fun w => (J.label w).map σ,J.entry,J.exit⟩
  refine ⟨W,hW,E,L,fun _ => ⟨_,hJ _,rfl⟩,?_⟩
  ext x y
  simp only [Matrix.map_apply, Block.value, Matrix.of_apply, map_sum, map_prod, id_eq]
  rfl

omit [Fintype C] [DecidableEq C] [Fintype D] in
private theorem mapGates_cancel (σ : ℂ ≃+* ℂ) (S : Set (Gate A D)) :
    mapGates σ.symm (mapGates σ S) = S := by
  ext M
  constructor
  · rintro ⟨_,⟨N,hN,rfl⟩,rfl⟩
    have h : (N.map σ).map σ.symm = N := by ext; simp
    change (N.map σ).map σ.symm ∈ S
    rwa [h]
  · intro hM
    refine ⟨M.map σ, ⟨M,hM,rfl⟩, ?_⟩
    ext
    simp

theorem openCone_map (σ : ℂ ≃+* ℂ) {S : Set (Gate A D)} {M : Gate B D}
    (h : OpenCone S B M) : OpenCone (mapGates σ S) B (M.map σ) := by
  let L := (tab '' {N | Shape S B N})
  have hset : (fun x => σ ∘ x) '' L ⊆ tab '' {N | Shape (mapGates σ S) B N} := by
    rintro _ ⟨_,⟨N,hN,rfl⟩,rfl⟩
    exact ⟨N.map σ,shape_map σ hN,rfl⟩
  change tab (M.map σ) ∈ cone (tab '' {N | Shape (mapGates σ S) B N})
  apply cone_mono (hset.trans (subset_cone _))
  rw [cone_map_equiv]
  exact ⟨tab M,h,rfl⟩

theorem openCone_map_iff (σ : ℂ ≃+* ℂ) {S : Set (Gate A D)} {M : Gate B D} :
    OpenCone (mapGates σ S) B (M.map σ) ↔ OpenCone S B M := by
  refine ⟨fun h => ?_, openCone_map σ⟩
  have hh := openCone_map σ.symm h
  have he : (M.map σ).map σ.symm = M := by ext; simp
  rwa [mapGates_cancel,he] at hh

theorem allows_map_iff {X : Type} (P : Placement C D X) (σ : ℂ ≃+* ℂ)
    {S : Set (Gate A D)} {M : Channel.Op X} :
    P.Allows (mapGates σ S) (M.map σ) ↔ P.Allows S M :=
  openCone_map_iff σ

theorem singleWireOutputs_map (σ : ℂ ≃+* ℂ) (S : Set (Gate A D)) (i : C × Bool) :
    singleWireOutputs (mapGates σ S) i = (fun T => σ ∘ T) '' singleWireOutputs S i := by
  ext T
  constructor
  · rintro ⟨M,hM,rfl⟩
    let N := M.map σ.symm
    have hMN : N.map σ = M := by ext; simp [N]
    have hN : ((spot D i).pair (spot D i)).Allows S N := by
      apply (allows_map_iff ((spot D i).pair (spot D i)) σ).mp
      rwa [hMN]
    exact ⟨fourOfGate N,⟨N,hN,rfl⟩,by rw [← hMN]; rfl⟩
  · rintro ⟨_,⟨M,hM,rfl⟩,rfl⟩
    exact ⟨M.map σ,(allows_map_iff ((spot D i).pair (spot D i)) σ).mpr hM,rfl⟩

theorem noWireRankLoss_map (σ : ℂ ≃+* ℂ) (S : Set (Gate A D)) :
    (∀ i, NoFourPortRankLoss (singleWireOutputs (mapGates σ S) i)) ↔
      ∀ i, NoFourPortRankLoss (singleWireOutputs S i) := by
  simp only [singleWireOutputs_map, noFourPortRankLoss_map]

omit [Fintype D] [DecidableEq C] in
theorem start_map [DecidableEq D] (σ : ℂ ≃+* ℂ) (T : Op C D) :
    start (T.map σ) = mapGates σ (start T) := by
  have h (b : Bool) : padded (T.map σ) b = (padded T b).map σ := by
    cases b
    · change _ = (1 : Gate (root C) D).map σ
      rw [Matrix.map_one _ (map_zero σ) (map_one σ)]
      rfl
    · rfl
  ext M
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨padded T b,⟨b,rfl⟩,(h b).symm⟩
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,h b⟩

end Holant.Many
