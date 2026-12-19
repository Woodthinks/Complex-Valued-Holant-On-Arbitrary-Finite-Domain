import Holant.MachineStackEndpoint
import Holant.MachineStackResult

/-!
# The local certificate for line extraction

The first trace projection exists by the matched decomposition on
the joint bundle. The second algebra comes from the Pauli register.
After conjugation its matrix-unit blocks are exactly the projectors
onto the conjugated Pauli lines. Both tests use only the given ket.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport
open Matrix Channel Oracle.Chart Cook.Directed MatchedSpace
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z T C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {Base : Bundle C} {S₀ : Set (Gate Base D)}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
  [Nonempty X] [Nonempty Y]
  {P : Placement C D X} {P' : Placement C D Y} {P'' : Placement C D Z}
  {R : Op ((X × Y) × Z)} {F : Matrix ((X × Y) × Z) T ℂ}
  {U V : Op X} {S L : Op Y} {W W' : Op Z} {A A' : Op T}

set_option maxHeartbeats 1400000 in
theorem certificate (H : Physical S₀) (hr : R = F * Fᴴ)
    (h : ((P.pair P').pair P'').Allows S₀ R)
    {E : Op X} {G : Op Y} {K : Op Z} (hl : E.PosDef) (hm : G.PosDef)
    (he : P.Allows S₀ E) (ht : trace G = 1) (ht' : trace E = 1)
    (hp : left R = E ⊗ₖ G) (hi : Change.skip R = E ⊗ₖ K)
    (hs : Function.Surjective (contraction (Change.reassociate R)))
    (uv : U * V = 1) (vu : V * U = 1) (sl : S * L = 1) (ls : L * S = 1)
    (ww : W * W' = 1) (ww' : W' * W = 1) (aa : A * A' = 1) :
    ∃ (Q : Op ((X × Y) × (X × Y))) (N : Blocks (X × X) (Y × Y))
      (_ : AddCommGroup (Fin N.n)) (J : Projective X (Fin N.n)),
      let units := Pieces.relocate N.shared (Stack.action U V) (Stack.action V U)
      Projection (Pushed (((U ⊗ₖ S) ⊗ₖ W) * F * A)) Q ∧
      Pieces units N.b ∧
      (∀ M, M ∈ Space (Pieces.entries units) ↔ Pushed (Stack.stack Q) M) ∧
      (∀ i, Pieces.block units i =
        Stack.action U V * J.lineProjector i * Stack.action V U) ∧
      ((Physical.matrices P).pair (Physical.matrices P)).Allows S₀
        (Register.control J.lineProjector J.lineProjector) := by
  have pos : R.PosSemidef := by rw [hr]; exact Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨c,B,N,hc,hB,bf,nf,hj,group,J,idJ,hg⟩ := window H pos h hl hm ht hp hi hs
  have flat := H.flat ⟨N.n,group,J,(Fintype.card_fin _).symm.trans J.cardinality,hg⟩ he hl ht'
  have j : (V ⊗ₖ L) * (U ⊗ₖ S) = 1 := by
    rw [← Matrix.mul_kronecker_mul,vu,ls,Matrix.one_kronecker_one]
  let D₁ := Pieces.relocate B.shared (U ⊗ₖ S) (V ⊗ₖ L)
  let Q := Pieces.normalized D₁ B.b
  have q : Projection (Pushed (((U ⊗ₖ S) ⊗ₖ W) * F * A)) Q := by
    have eq : Pushed (((U ⊗ₖ S) ⊗ₖ W) * F * A) =
        (fun M => M ∈ Space (Pieces.entries D₁)) :=
      funext fun M => propext (first_test hc hB bf hr uv vu sl ls ww ww' aa M).symm
    rw [eq]
    exact ((pieces B).move j).projected
  refine ⟨Q,N,group,J,q,(pieces N).move (Stack.inv vu),
    next_test hc hB bf hr nf hl hm hp flat hj uv vu sl ls ww ww' aa q,?_,hg⟩
  intro i
  rw [Pieces.move_block,← idJ]
  simp only [Pieces.block,MatchedSpace.block_shared]

end Holant.Pauli.Transport
