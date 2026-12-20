import Holant.MachineRegisteredCenterArithmetic
import Holant.MachineScanCoefficient

/-! The Gram used at each prefix fusion is read by the same finite
ring program on the actual integral input and adjoint matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical Kronecker

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K] {ν : Place K}

theorem along_pair {A B : Type} {M : Matrix A A ℂ} {N : Matrix B B ℂ}
    {P : Matrix A A K} {Q : Matrix B B K} (h : Along ν M P) (g : Along ν N Q) :
    Along ν (M ⊗ₖ N) (P ⊗ₖ Q) := by
  obtain ⟨U,hU,hP⟩ := h
  obtain ⟨V,hV,hQ⟩ := g
  refine ⟨U ⊗ₖ V,?_,?_⟩
  · ext a b
    exact congrArg₂ (· * ·) (congrFun (congrFun hU a.1) b.1) (congrFun (congrFun hV a.2) b.2)
  · ext a b
    change ν.reduce (U a.1 b.1 * V a.2 b.2) = P a.1 b.1 * Q a.2 b.2
    rw [map_mul]
    exact congrArg₂ (· * ·) (congrFun (congrFun hP a.1) b.1) (congrFun (congrFun hQ a.2) b.2)

theorem fuse_adjoint (M : Channel.Op ((D × D) × (D × D))) :
    Pauli.Link.fuse Mᴴ = (Pauli.Link.fuse M)ᴴ := by
  ext a b
  simp only [Pauli.Link.fuse_entry,Matrix.conjTranspose_apply,star_sum]
  rw [Finset.sum_comm]

variable {X : Type} {enc : X → Word} {F L : X → Type}
  [∀ x,Field (F x)] [∀ x,Field (L x)] [∀ x,Algebra (F x) (L x)]
  {e : Index F} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x)) (A B : X → Channel.Op (D × D))
  (P Pback Q Qback : ∀ x,Matrix (D × D) (D × D) (F x))
  (readP : MatRead enc e P) (readPback : MatRead enc e Pback)
  (readQ : MatRead enc e Q) (readQback : MatRead enc e Qback)
  (alongP : ∀ x,Along (place x) (A x) ((algebraMap (F x) (L x)).mapMatrix (P x)))
  (alongPback : ∀ x,Along (place x) (A x)ᴴ ((algebraMap (F x) (L x)).mapMatrix (Pback x)))
  (alongQ : ∀ x,Along (place x) (B x) ((algebraMap (F x) (L x)).mapMatrix (Q x)))
  (alongQback : ∀ x,Along (place x) (B x)ᴴ ((algebraMap (F x) (L x)).mapMatrix (Qback x)))

def numericalFuseGram (x : X) := fuse (P x ⊗ₖ Q x) * fuse (Pback x ⊗ₖ Qback x)

include ops readP readPback readQ readQback in
omit [DecidableEq D] in
theorem numericalFuseGram_read : MatRead enc e (numericalFuseGram P Pback Q Qback) :=
  MatRead.mul ops (read_fuse ops (MatRead.pair ops readP readQ))
    (read_fuse ops (MatRead.pair ops readPback readQback))

include alongP alongPback alongQ alongQback in
theorem numericalFuseGram_along (x : X) :
    Along (place x) (Pauli.Link.fuse (A x ⊗ₖ B x) * (Pauli.Link.fuse (A x ⊗ₖ B x))ᴴ)
      ((algebraMap (F x) (L x)).mapMatrix (numericalFuseGram P Pback Q Qback x)) := by
  have first := along_fuse (along_pair (alongP x) (alongQ x))
  have second := along_fuse (along_pair (alongPback x) (alongQback x))
  have dual : Along (place x) (Pauli.Link.fuse (A x ⊗ₖ B x))ᴴ
      (fuse (((algebraMap (F x) (L x)).mapMatrix (Pback x)) ⊗ₖ
        ((algebraMap (F x) (L x)).mapMatrix (Qback x)))) := by
    rw [← fuse_adjoint,Matrix.conjTranspose_kronecker]
    exact second
  have gram := first.mul dual
  change Along _ _ ((numericalFuseGram P Pback Q Qback x).map (algebraMap (F x) (L x)))
  rw [numericalFuseGram,Matrix.map_mul,fuse_map,fuse_map,pair_map,pair_map]
  exact gram

end Holant.Oracle.Chart.RegisteredArithmetic
