import Holant.ResidueTransportCorner
import Holant.ResidueCenterExtension
import Holant.MachinePiecesMap

/-! Matrix units found on a compressed active space give the same trace
projection when expanded in the full physical alphabet. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Chart
open Matrix
open scoped Classical

variable {X K : Type} [Field K] [Fintype X] [DecidableEq X]

theorem idempotent_frame (P : Matrix X X K) (h : P * P = P) :
    ∃ (U : Matrix X (Fin P.rank) K) (V : Matrix (Fin P.rank) X K),
      U * V = P ∧ V * U = 1 := by
  let g := P.mulVecLin
  let e : g.range ≃ₗ[K] (Fin P.rank → K) := (Module.finBasis K g.range).equivFun
  let u := g.range.subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp g.rangeRestrict
  let U := LinearMap.toMatrix' u
  let V := LinearMap.toMatrix' v
  have hu : U.mulVecLin = u := by
    rw [← Matrix.toLin'_apply']
    exact Matrix.toLin'_toMatrix' u
  have hv : V.mulVecLin = v := by
    rw [← Matrix.toLin'_apply']
    exact Matrix.toLin'_toMatrix' v
  have hh : g.comp g = g := by rw [← Matrix.mulVecLin_mul,h]
  have hg (x : g.range) : g.rangeRestrict (x : X → K) = x := by
    obtain ⟨y,hy⟩ := x.property
    apply Subtype.ext
    change g (x : X → K) = (x : X → K)
    rw [← hy]
    exact DFunLike.congr_fun hh y
  refine ⟨U,V,?_,?_⟩
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_apply']
    rw [Matrix.mulVecLin_mul,hu,hv]
    exact LinearMap.ext fun x => congrArg Subtype.val (e.symm_apply_apply (g.rangeRestrict x))
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_apply']
    rw [Matrix.mulVecLin_mul,hu,hv,Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro x
    change e (g.rangeRestrict ((e.symm x : g.range) : X → K)) = x
    rw [hg,e.apply_symm_apply]

namespace Pieces

variable {I A : Type} {B : I → Type} [Fintype A]
  {D : ∀ i, B i → B i → Matrix A A K}

omit [Fintype X] [DecidableEq X] in
theorem mem_relocate_of_mem (U : Matrix X A K) (V : Matrix A X K) {N : Matrix A A K}
    (h : N ∈ Space (entries D)) : U * N * V ∈ Space (entries (relocate D U V)) := by
  unfold Space at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact marked (P := entries (relocate D U V)) i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact Submodule.smul_mem _ _ hx

end Pieces

namespace Transfer
open scoped Kronecker

variable {A Y Z L : Type} [Fintype A] [DecidableEq A] [Fintype Y] [Fintype Z] [DecidableEq Y]
  [Fintype K] [Field L] [Fintype L] [Algebra K L]
  {F : Matrix (X × Y) Z K} {G : Matrix Z (X × Y) K}
  {P T : Matrix X X K} {Q : Matrix (X × X) (X × X) K}

theorem Record.trace_pieces_on_corner (h : Record F G T P Q)
    (hP : P * P = P) (hF : (P ⊗ₖ (1 : Matrix Y Y K)) * F = F) {m : ℕ}
    (hm : Fintype.card X ^ 2 ≤ m) (hdeg : m.factorial ∣ Module.finrank K L)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : L) ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (J : ∀ i, Fin (d i) → Fin (d i) → Matrix X X L) (b : Fin n → ℕ),
      (∀ i, NeZero (d i)) ∧ Pieces J b ∧ Pieces.normalized J b = Q.map (algebraMap K L) := by
  obtain ⟨U,V,hUV,hVU⟩ := idempotent_frame P hP
  let S := Fin P.rank
  have hd : Fintype.card S ≤ Fintype.card X := by
    rw [Fintype.card_fin]
    exact Matrix.rank_le_card_width P
  let θ := algebraMap K L
  have hproj := h.compress_projection U V hUV hVU hF
  have hm' : Fintype.card S ^ 2 ≤ m := (Nat.pow_le_pow_left hd _).trans hm
  obtain ⟨n,d,J,b,hn,hJ,hSpan,_⟩ := trace_pieces_of_projection hproj hm' hdeg
    (fun n hn hsize => hchar n hn (hsize.trans hd))
  let U' := U.map θ
  let V' := V.map θ
  let P' := P.map θ
  let F' := F.map θ
  have he : V' * U' = 1 := by
    dsimp only [V',U']
    rw [← Matrix.map_mul,hVU,Matrix.map_one θ (map_zero θ) (map_one θ)]
  have hp' : U' * V' = P' := by
    dsimp only [U',V',P']
    rw [← Matrix.map_mul,hUV]
  have hf' : (P' ⊗ₖ (1 : Matrix Y Y L)) * F' = F' := by
    dsimp only [P',F']
    rw [← Matrix.map_one θ (map_zero θ) (map_one θ),← pair_map,← Matrix.map_mul,hF]
  have hfc : (compressKet V F).map θ = compressKet V' F' := by
    dsimp only [compressKet,V',F']
    rw [Matrix.map_mul,pair_map,Matrix.map_one θ (map_zero θ) (map_one θ)]
  rw [hfc] at hSpan
  let J' := Pieces.relocate J U' V'
  have hspan : ∀ N : Matrix X X L, N ∈ Space (Pieces.entries J') ↔ Supported F' P' N := by
    intro N
    constructor
    · apply Submodule.span_induction
      · rintro _ ⟨⟨i,a,c⟩,rfl⟩
        have hm : J i a c ∈ Space (Pieces.entries J) := marked (P := Pieces.entries J) ⟨i,a,c⟩
        rw [hSpan] at hm
        exact lift_supported U' V' hp' he hf' hm
      · exact supported_zero
      · exact fun _ _ _ _ => supported_add
      · exact fun t _ _ h => supported_smul h t
    · intro hN
      have hc : Supported (compressKet V' F') 1 (V' * N * U') :=
        compress_supported U' V' hp' hN
      have hm : V' * N * U' ∈ Space (Pieces.entries J) := hSpan ▸ hc
      have hJ' := Pieces.mem_relocate_of_mem U' V' hm
      have hh : P' * N = N := (h.map_corner θ).left_support hf' hN
      rwa [← Matrix.mul_assoc,← Matrix.mul_assoc U',hp',hh,Matrix.mul_assoc,hp',hN.1] at hJ'
  have hJ' := hJ.move he
  have hs : Projection (Supported F' P') (Pieces.normalized J' b) := by
    intro M N
    have heq : Fits (Supported F' P') M N ↔ Fits (fun W => W ∈ Space (Pieces.entries J')) M N := by
      simp only [Fits,hspan]
    exact heq.trans (hJ'.projected M N)
  exact ⟨n,d,J',b,hn,hJ',Projection.unique hs (h.map_corner θ).projected⟩

end Transfer
end Holant.Oracle.Chart
