import Holant.MachineStackFlat

/-!
# Physical data for the two push tests

A product marginal and the first dependent enlargement certify the
stacked push computation. The first matched density comes from the
original ket. The second one is on the two matrix positions and carries
the line basis at the original slot.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport
open Matrix Channel Oracle.Chart Cook.Directed MatchedSpace
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {A : Bundle C} {S : Set (Gate A D)}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Nonempty X] [Nonempty Y]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}
  {R : Op ((X × Y) × Z)} {L : Op X} {M : Op Y} {K : Op Z}

theorem window (H : Physical S) (hr : R.PosSemidef)
    (h : ((P.pair Q).pair T).Allows S R)
    (hl : L.PosDef) (hm : M.PosDef) (ht : trace M = 1)
    (hp : left R = L ⊗ₖ M) (hi : Change.skip R = L ⊗ₖ K)
    (hs : Function.Surjective (contraction (Change.reassociate R))) :
    ∃ (c : ℂ) (B : Blocks (X × Y) Z) (N : Blocks (X × X) (Y × Y)),
      c ≠ 0 ∧ B.rho = c • R ∧ (left B.rho).PosDef ∧ (left N.rho).PosDef ∧
      Change.Communicates R (root L) (root M) N.rho ∧
      ∃ (_ : AddCommGroup (Fin N.n)) (U : Projective X (Fin N.n)),
        block N = U.lineProjector ∧
        ((Physical.matrices P).pair (Physical.matrices P)).Allows S
          (Register.control U.lineProjector U.lineProjector) := by
  have unit : IsUnit (left R) := by
    rw [hp]
    exact Change.unit_filter _ _ hl.isUnit hm.isUnit
  have nz : R ≠ 0 := by
    intro e
    have z : left R = 0 := by ext; simp [e,left]
    exact unit.ne_zero z
  obtain ⟨c,hc,B,hB⟩ := H.positive _ _ h hr nz
  have ha := H.registered hr h hl hm hp
  have hx := (root_pd hl).isUnit
  have hy := (root_pd hm).isUnit
  have he : left R = (root L * root L) ⊗ₖ (root M * root M) := by
    rw [root_sq hl.posSemidef,root_sq hm.posSemidef,hp]
  obtain ⟨r,rne,rmat⟩ := H.positive _ _ ha (powerAt_pos (Change.positive_psd R _ _) 0)
    (Change.register_live R _ _ hx hy he)
  have hgate : ((Physical.matrices P).pair (Physical.matrices Q)).Allows S
      (r • Change.register R (root L) (root M)) := OpenCone.smul ha r
  obtain ⟨N,hN,hg⟩ := controlled H.adjoint hgate rmat
  have hk : Change.Communicates R (root L) (root M) N.rho := by
    rw [hN]
    exact Change.register_communicates R _ _ hx hy rne
  have full := Change.full_left N.rho_pos hk hx hy hs
  exact ⟨c,B,N,hc,hB,scaled_full hc hB unit,full,hk,registered H full hg
    (Change.contains_identity hk he)
    (Change.unique_left hk hx (by rw [root_sq hm.posSemidef,ht]) (D := K)
      (by rw [root_sq hl.posSemidef,hi]))⟩

end Holant.Pauli.Transport
