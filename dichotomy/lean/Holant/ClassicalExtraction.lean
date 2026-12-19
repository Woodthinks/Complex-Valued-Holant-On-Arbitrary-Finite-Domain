import Holant.ClassicalCross

/-!
# Automatic Pauli registration at an unpaired terminal position

The hypotheses concern the original physical cone and the visible
three-bundle marginal of a pure tensor. No supplied Pauli matrices,
incidence tests or changes of basis appear in the statement. The output
is a full projective unitary basis and its actual line equality gate.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {A : Bundle C} {S : Set (Gate A D)}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}

def Projective.lineProjector {I : Type} [Fintype I] [AddCommGroup I]
    (U : Projective X I) (i : I) := (Fintype.card X : ℂ)⁻¹ • outer (U.U i)

def Registered (S : Set (Gate A D)) (P : Placement C D X) : Prop :=
  ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (U : Projective X (Fin n)), n = Fintype.card X ^ 2 ∧
    ((Physical.matrices P).pair (Physical.matrices P)).Allows S
      (Register.control U.lineProjector U.lineProjector)

namespace Physical

open MatchedSpace

variable (H : Physical S)

include H in
theorem from_register [Nonempty X] [Nonempty Y]
    {J : Op ((X × X) × (Y × Y))}
    (hleft : (left J).PosDef)
    (ha : ((matrices P).pair (matrices Q)).Allows S J)
    (hm : Matched J)
    (he : Contains J (flatten (1 : Op X)) (flatten (1 : Op Y)))
    (hu : UniqueLeft J (flatten (1 : Op X)) (flatten (1 : Op Y))) :
    Registered S P := by
  obtain ⟨M,rfl,hg⟩ := controlled H.adjoint ha hm
  have hx : flatten (1 : Op X) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  have hy : flatten (1 : Op Y) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  obtain ⟨i,s,c,hi,hc⟩ := singleton_block M he hu hx hy
  let _ : Zero (Fin M.n) := ⟨i⟩
  have href (A : Op X) : matrixProject (block M 0) A =
      (trace A / (Fintype.card X : ℂ)) • (1 : Op X) := by
    change matrixProject (block M i) A = _
    rw [hi]
    exact projected_identity M.L s hc A
  let L := MatchedSpace.split M hleft href
  obtain ⟨G,U,hU⟩ := H.basis P (block M) (Reader.ofBlocks M hleft)
    (Reader.ofBlocksResolved M hleft) L (fun _ => rfl) hg
  refine ⟨M.n,G,U,(Fintype.card_fin M.n).symm.trans U.cardinality,?_⟩
  have hp : block M = U.lineProjector := funext hU
  rwa [hp] at hg

include H in
theorem at_change [Nonempty X] [Nonempty Y]
    {R : Op ((X × Y) × Z)} (hr : R.PosSemidef)
    (h : ((P.pair Q).pair T).Allows S R)
    {L : Op X} {M : Op Y} {N : Op Z}
    (hl : L.PosDef) (hm : M.PosDef) (ht : trace M = 1)
    (hp : left R = L ⊗ₖ M) (hi : Change.skip R = L ⊗ₖ N)
    (hs : Function.Surjective (contraction (Change.reassociate R))) :
    Registered S P := by
  have ha := H.registered hr h hl hm hp
  have hx := (root_pd hl).isUnit
  have hy := (root_pd hm).isUnit
  have he : left R = (root L * root L) ⊗ₖ (root M * root M) := by
    rw [root_sq hl.posSemidef,root_sq hm.posSemidef,hp]
  obtain ⟨c,hc,hmat⟩ := H.positive _ _ ha (powerAt_pos (Change.positive_psd R _ _) 0)
    (Change.register_live R _ _ hx hy he)
  have hgate : ((matrices P).pair (matrices Q)).Allows S
      (c • Change.register R (root L) (root M)) := OpenCone.smul ha c
  have hk := Change.register_communicates R _ _ hx hy hc
  have hpos : (c • Change.register R (root L) (root M)).PosSemidef := by
    obtain ⟨M',e⟩ := hmat
    rw [← e]
    exact M'.rho_pos
  exact H.from_register (Change.full_left hpos hk hx hy hs) hgate hmat
    (Change.contains_identity hk he)
    (Change.unique_left hk hx (by rw [root_sq hm.posSemidef,ht]) (D := N)
      (by rw [root_sq hl.posSemidef,hi]))

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
    {f : Change.Config B → ℂ} {h : Change.Ready f} {j : I}

include H in
theorem at_window (W : Change.Window h j)
    {P : Placement C D (B j)} {Q : Placement C D (Change.Slice B W.s)}
    {T : Placement C D (B W.i)} (gate : ((P.pair Q).pair T).Allows S W.density) :
    Registered S P :=
  H.at_change (Change.reduced_psd f W.three) gate (h.full j) W.full
    (Change.reduced_trace f _ h.normalized) W.old_product W.neighbour_product W.dependent

include H in
theorem unpaired {P : Placement C D (B j)} (h : Change.Ready f)
    (hd : 1 < h.ranks.dim j) (hn : ∀ i, i ≠ j → h.ranks.rank {i,j} ≠ 1)
    (gate : ∀ W : Change.Window h j, ∃ Q T, ((P.pair Q).pair T).Allows S W.density) :
    Registered S P := by
  obtain ⟨W⟩ := h.window j hd hn
  obtain ⟨Q,T,hg⟩ := gate W
  exact H.at_window W hg


end Physical

end Holant.Pauli

