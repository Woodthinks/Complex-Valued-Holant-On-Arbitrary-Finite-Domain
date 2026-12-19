import Holant.ClassicalSwap

/-!
# Physical sector swaps on a singular support

The matched decomposition selected by the compression chart supplies
both gates at once. The equal-label projection and the unweighted
partial swap use the same sector labels and the same shared factor.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Channel.Corners Interpolation Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open MatchedSpace

variable {X Y Z U K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype K]
  {L : Labels} {V : K → Matrix X Y ℂ} {W : K → Matrix Z U ℂ}
  {A : Matrix X Z ℂ} {B : Matrix Y U ℂ}

def partialSwap (M : Blocks X Y) (j : Fin M.n) :=
  ∑ a : M.A j, ∑ d : M.A j, M.shared j a d ⊗ₖ M.shared j d a

def exchangeGate (M : Blocks X Y) := ∑ j, partialSwap M j

theorem shared_relocated (M : Blocks Z U) (ha : M.L.IsometricOn A)
    (hb : M.R.bar.IsometricOn B) (j : Fin M.n) (a d : M.A j) :
    (M.relocate A B ha hb).shared j a d = expand A (M.shared j a d) := by
  simp only [Blocks.shared,expand_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Frame.transport,Frame.unit,Channel.expand,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.star_mulVec]

theorem shift_exchange (M : Blocks Z U) (ha : M.L.IsometricOn A)
    (hb : M.R.bar.IsometricOn B) :
    exchangeGate (M.relocate A B ha hb) = expand (A ⊗ₖ A) (exchangeGate M) := by
  simp only [exchangeGate,partialSwap,shared_relocated,expand_sum,expand_pair]

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U]

theorem exchange_assembled (h : Supported V)
    (C : Chart (fixed h.adjoint) (sigma (adj V)) L)
    (p : C.Distribution) (F : (Chart.forward h C).Fibers) (G : C.Fibers) :
    exchangeGate (Corners.assemble h C p F G) = ∑ i, (Chart.forward h C).swap i := by
  simp only [exchangeGate,partialSwap,assembled_shared,Chart.swap]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {base : Bundle C} {S : Set (Gate base D)} {P : Placement C D X} {Q : Placement C D Y}

set_option maxHeartbeats 1000000 in
theorem exchanged (c : Compression V W A B) (ha : ∀ T ∈ S, OpenCone S base Tᴴ)
    (hv : (P.pair Q).Allows S (choi V)) (hm : Matched (choi V))
    (ht : trace (choi V) = 1) :
    ∃ N : Blocks X Y, N.rho = choi V ∧ (P.pair P).Allows S
      (Register.control (block N) (block N)) ∧ (P.pair P).Allows S (exchangeGate N) := by
  let h := c.active
  have hs := (c.criterion ht).mp hm
  obtain ⟨s,hs'⟩ := fixed_atomic h.adjoint
  obtain ⟨J,⟨C'⟩⟩ := chart_of_atomic hs'
  let p := C'.distribution h.source ((sigma_adjoint_trace W).trans (c.trace.trans ht))
  let F := (Chart.forward h C').chooseFibers h.target
  let G := C'.chooseFibers h.source
  let M := Corners.assemble h C' p F G
  have he : M.rho = choi W := choi_ext (assembled_transfer h C' p F G hs)
  have hi : M.L.IsometricOn A := by intro i j; rw [c.first,Matrix.one_mul]
  have hj : M.R.bar.IsometricOn B := by intro i j; rw [c.second,Matrix.one_mul]
  refine ⟨M.relocate A B hi hj,?_,?_,?_⟩
  · rw [Blocks.rho,M.kraus_relocate,embed_congr A B he,c.restore]
  · have hp : block (M.relocate A B hi hj) = (fun i => expand A (block M i)) :=
      funext (block_relocated M hi hj)
    have hb : block M = (Chart.forward h C').central := funext (block_assembled h C' p F G)
    rw [hp,control_expand,hb]
    exact ((Register.activeLoop c ha hv).register (Chart.forward h C')).equality
  rw [shift_exchange,exchange_assembled]
  exact exchange (Register.activeLoop c ha hv) (Chart.forward h C')

theorem realized (ha : ∀ T ∈ S, OpenCone S base Tᴴ)
    {R : Op (X × Y)} (hv : (P.pair Q).Allows S R) (hm : Matched R) :
    ∃ N : Blocks X Y, N.rho = R ∧ (P.pair P).Allows S
      (Register.control (block N) (block N)) ∧ (P.pair P).Allows S (exchangeGate N) := by
  obtain ⟨M,rfl⟩ := hm
  obtain ⟨m,n,A,B,W,c⟩ := compression_exists M.kraus M.rho_trace
  exact exchanged c ha hv ⟨M,rfl⟩ M.rho_trace

end Center

end Holant.Pauli

