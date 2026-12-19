import Holant.ClassicalTriangleGate
import Holant.ChannelCompressed

/-!
# The register of the matched decomposition

Use the same atomic chart both to reconstruct the matched density
and to recover its sector equality gate. In singular ambient supports
the gate acts on the entire physical wire by the original isometric
inclusion.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace MatchedSpace

open Corners

variable {X Y Z U K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype K]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U]
  {L : Labels} {V : K → Matrix X Y ℂ} {W : K → Matrix Z U ℂ}
  {A : Matrix X Z ℂ} {B : Matrix Y U ℂ}

omit [DecidableEq X] [DecidableEq Y] in
theorem block_shared (M : Blocks X Y) (i : Fin M.n) :
    block M i = ∑ a : M.A i, M.shared i a a := by
  rw [block,Frame.diagonal,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [Fintype.sum_prod_type,↓reduceIte,one_smul,Blocks.shared]
  · intro j _ hj
    simp [hj]
  exact fun he => (he (Finset.mem_univ _)).elim

theorem block_assembled (h : Supported V)
    (C : Chart (fixed h.adjoint) (sigma (adj V)) L)
    (p : C.Distribution) (F : (Chart.forward h C).Fibers) (G : C.Fibers) (i : L.Index) :
    block (Corners.assemble h C p F G) i = (Chart.forward h C).central i := by
  rw [block_shared]
  change (∑ a : L.Row i, (Corners.assemble h C p F G).shared i a a) = _
  simp only [assembled_shared,Chart.unit_self,Chart.central]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U] in
theorem block_relocated (M : Blocks Z U) (ha : M.L.IsometricOn A) (hb : M.R.bar.IsometricOn B)
    (i : Fin M.n) :
    block (M.relocate A B ha hb) i = expand A (block M i) := by
  simp only [block,Frame.diagonal,expand_sum,expand_scalar]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Frame.transport,Frame.unit,expand,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.star_mulVec]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U] [Fintype X] in
theorem control_expand {I : Type} [Fintype I] (F : I → Op Z) :
    Register.control (fun i => expand A (F i)) (fun i => expand A (F i)) =
      expand (A ⊗ₖ A) (Register.control F F) := by
  simp only [Register.control,expand_sum,expand_pair]

omit [DecidableEq X] in
theorem relocate (c : Compression V W A B) (M : Blocks Z U) (he : M.rho = choi W) :
    ∃ N : Blocks X Y, N.rho = choi V ∧
      Register.control (block N) (block N) = expand (A ⊗ₖ A)
        (Register.control (block M) (block M)) := by
  have ha : M.L.IsometricOn A := by intro i j; rw [c.first,Matrix.one_mul]
  have hb : M.R.bar.IsometricOn B := by intro i j; rw [c.second,Matrix.one_mul]
  refine ⟨M.relocate A B ha hb,?_,?_⟩
  · rw [Blocks.rho,M.kraus_relocate,embed_congr A B he,c.restore]
  have hp : block (M.relocate A B ha hb) = (fun i => expand A (block M i)) :=
    funext (block_relocated M ha hb)
  rw [hp,control_expand]

open Cook.Directed

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {base : Bundle C} {S : Set (Gate base D)} {P : Placement C D X} {Q : Placement C D Y}

theorem compressed (c : Compression V W A B) (ha : ∀ T ∈ S, OpenCone S base Tᴴ)
    (hv : (P.pair Q).Allows S (choi V)) (hm : Matched (choi V))
    (ht : trace (choi V) = 1) :
    ∃ N : Blocks X Y, N.rho = choi V ∧ (P.pair P).Allows S
      (Register.control (block N) (block N)) := by
  let h := c.active
  have hs := (c.criterion ht).mp hm
  obtain ⟨s,hs'⟩ := fixed_atomic h.adjoint
  obtain ⟨J,⟨C'⟩⟩ := chart_of_atomic hs'
  let p := C'.distribution h.source ((sigma_adjoint_trace W).trans (c.trace.trans ht))
  let F := (Chart.forward h C').chooseFibers h.target
  let G := C'.chooseFibers h.source
  let M := Corners.assemble h C' p F G
  have he : M.rho = choi W := choi_ext (assembled_transfer h C' p F G hs)
  obtain ⟨N,hN,hg⟩ := relocate c M he
  refine ⟨N,hN,?_⟩
  have hb : block M = (Chart.forward h C').central := funext (block_assembled h C' p F G)
  rw [hg,hb]
  exact ((Register.activeLoop c ha hv).register (Chart.forward h C')).equality

theorem controlled (ha : ∀ T ∈ S, OpenCone S base Tᴴ)
    {R : Op (X × Y)} (hv : (P.pair Q).Allows S R) (hm : Matched R) :
    ∃ N : Blocks X Y, N.rho = R ∧ (P.pair P).Allows S
      (Register.control (block N) (block N)) := by
  obtain ⟨M,rfl⟩ := hm
  obtain ⟨m,n,A,B,W,c⟩ := compression_exists M.kraus M.rho_trace
  exact compressed c ha hv ⟨M,rfl⟩ M.rho_trace


end MatchedSpace

end Holant.Pauli

