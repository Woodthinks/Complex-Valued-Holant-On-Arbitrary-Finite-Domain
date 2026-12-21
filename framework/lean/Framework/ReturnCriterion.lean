import Framework.ReturnCut

/-! The return criterion for every two-wire ordinary diagram, including an equivalent family of homogeneous scalar identities with a common exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.CapBasis
open Matrix Structure

variable {I D : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] [Nonempty I]
variable (B : CapBasis ℂ D I) {F : Alphabet D}

theorem returns (h : B.Exact F) :
    (∀ G : Cut.Open F Bool, Spectral.Periodic (Cut.transfer G)) ↔
    ∀ G : Cut.Open F Bool, B.returnBasis.periodic (Cut.transfer G) := by
  have p (A) (e : A ∈ Cut.ordinary F Bool) (n : ℕ) (a : 0<n) : A^n ∈ Cut.ordinary F Bool := by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa using e
      | succ n => rw [pow_succ]; exact Cut.mul (ih (Nat.succ_pos _)) e
  have k := B.returnBasis.test (S := Cut.ordinary F Bool)
    (by rintro _ ⟨G,rfl⟩; exact B.monomial h G) (fun A e => p A e _ (Nat.factorial_pos _))
  simpa only [Cut.ordinary, Set.forall_mem_range] using k

def diagonalReturn (G : Cut.Open F Bool) (i : I) := B.returnBasis.ret (Cut.transfer G) i

def equation (G : Cut.Open F Bool) (i j : I) :=
  B.diagonalReturn G i * B.diagonalReturn G j *
    (B.diagonalReturn G i^Cut.exponent F Bool-B.diagonalReturn G j^Cut.exponent F Bool)

theorem return_test (h : B.Exact F) :
    (∀ G : Cut.Open F Bool, Spectral.Periodic (Cut.transfer G)) ↔
    ∀ (G : Cut.Open F Bool) i j, B.equation G i j=0 := by
  rw [B.returns h]
  constructor
  · intro p G
    obtain ⟨M,e⟩ := Cut.from_field G
    exact B.returnBasis.zero M e (B.monomial h G) (p G)
  exact fun p G => B.returnBasis.of_identity _
    (Orders.exponent_pos (K := Coordinates.subfield F) _) (p G)

theorem traces (h : B.Exact F) :
    (∀ G : Cut.Open F Bool, Spectrum.traceGap (Cut.transfer G) (Cut.exponent F Bool)=0) ↔
    ∀ (G : Cut.Open F Bool) i j, B.equation G i j=0 :=
  (Cut.spectral_test F).symm.trans (B.return_test h)

end Holant.Framework.CapBasis
