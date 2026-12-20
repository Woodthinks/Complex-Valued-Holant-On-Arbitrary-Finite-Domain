import Holant.MachineFibreOrientedEntry

/-! The same coefficient table certifies both directions, with positions
transported through the two selected slot alphabets. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 140000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Matrix Oracle Oracle.Tour Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {D X U V Ω : Type} {a w : ℕ} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {L : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e L w) (x : X) (c : P.Coefficients)
  [Field Ω] [Algebra (K x) Ω] [Nonempty U] [Fintype U] [DecidableEq U]
  {letters : End (P.filled c x).n → Type}
  (number : ∀ s,letters s ≃ Fin ((P.filled c x).w s.1))

local notation "B" => (P.filled c x)

omit [Fintype D] in
theorem oriented_sample (i : (B).Order) (tile : Fibre.TerminalComparison B Ω i.1)
    (side : Bool) (M : Matrix U V (K x)) (align : U ≃ V) (N : Matrix U U (K x))
    (inv : M.submatrix id align * N = 1) (l : U → ℕ) (r : V → ℕ)
    (read : P.ColumnRead x i.1 c i.2 side M l r)
    (g : letters ((B).ports (i,side)) ≃ U)
    (h : letters (Pairing.flip ((B).ports (i,!side))) ≃ V)
    (hl : ∀ u,l (g u) = (number ((B).ports (i,side)) u).val)
    (hr : ∀ v,r (h v) = (number (Pairing.flip ((B).ports (i,!side))) v).val) :
    ∃ z : Ω,z ≠ 0 ∧ ∀ u v,(B).orientedEntry number i tile side u v =
      z * algebraMap (K x) Ω (M (g u) (h v)) := by
  have read' := read.reindex g h _ _ hl hr
  have live := column_submatrix_live M align N inv g h
  cases side
  · exact ColumnRead.projective (j:=i.2) tile
      (number ((B).ports (i,false))) (number (Pairing.flip ((B).ports (i,true)))) read' live
  · have transLive : (M.submatrix g h)ᵀ ≠ 0 := by
      intro zero
      exact live ((Matrix.transpose_transpose _).symm.trans (congrArg Matrix.transpose zero))
    obtain ⟨z,nz,eq⟩ := ColumnRead.projective (j:=i.2) tile
      (number (Pairing.flip ((B).ports (i,false)))) (number ((B).ports (i,true))) read'.flip transLive
    exact ⟨z,nz,fun u v => eq v u⟩

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
