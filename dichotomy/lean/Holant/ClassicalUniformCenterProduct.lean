import Holant.ClassicalUniformCenterPhysical
import Holant.MachineFuseControl

/-! Fuse two controlled center subspaces and take the support of the
product map. The construction works on every history branch at once. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

theorem fuse_sum {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (M : I → Op ((X × X) × (X × X))) :
    Link.fuse (∑ i,M i) = ∑ i,Link.fuse (M i) := by
  ext a b
  simp only [Link.fuse_entry,Matrix.sum_apply]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem fuse_outer_products {X I J : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype J] (A : I → Op X) (B : J → Op X) :
    Link.fuse ((∑ i,Channel.outer (A i)) ⊗ₖ (∑ j,Channel.outer (B j))) =
      ∑ i,∑ j,Channel.outer (A i * B j) := by
  have expand : ((∑ i,Channel.outer (A i)) ⊗ₖ (∑ j,Channel.outer (B j))) =
      ∑ i,∑ j,Channel.outer (A i) ⊗ₖ Channel.outer (B j) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [expand,fuse_sum]
  simp only [fuse_sum,Link.fuse_product]

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X)

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] in
theorem matrix_pair_fuse_order :
    Placement.Order ((Physical.matrices P).pair (Physical.matrices P))
      ((Physical.matrices P).pair (Physical.matrices P)) (Link.swap X) := by
  unfold Physical.matrices Link.swap
  exact ((interleave P P.dual P P.dual).seq
    ((same (P.pair P)).parallel (swap P.dual P.dual))).seq
      (interleave P P P.dual P.dual)

include H in
theorem controls_fuse (M : h.J → Op ((X × X) × (X × X)))
    (available : h.Controls ((Physical.matrices P).pair (Physical.matrices P)) M) :
    h.Controls (Physical.matrices P) (fun j => Link.fuse (M j)) := by
  let Q := Physical.matrices P
  have order : Placement.Order ((h.P.pair Q).pair Q) (h.P.pair (Q.pair Q))
      (Link.arrange h.A X) :=
    (assoc h.P Q Q).seq ((same h.P).parallel (matrix_pair_fuse_order P))
  have identity : (h.P.pair Q).Allows S 1 := Placement.allows_one H.identity H.ports
  have closed := ((order.move available).mul (identity.pair (H.wire P))).left
  rw [Link.apply_control] at closed
  exact closed

def productRange (A B : Op (X × X)) : Op (X × X) :=
  let F := Link.fuse (A ⊗ₖ B)
  powerAt (Matrix.posSemidef_self_mul_conjTranspose F) 0

include H in
theorem controls_productRange (A B : h.J → Op (X × X))
    (first : h.Controls (Physical.matrices P) A) (second : h.Controls (Physical.matrices P) B) :
    h.Controls (Physical.matrices P) (fun j => productRange (A j) (B j)) := by
  have product := controls_pair H h first second
  have fused := controls_fuse H h P (fun j => A j ⊗ₖ B j) product
  have gram := controls_mul h fused (controls_adjoint H h (Physical.matrices P) fused)
  exact controls_power H h (Physical.matrices P)
    (fun j => Link.fuse (A j ⊗ₖ B j) * (Link.fuse (A j ⊗ₖ B j))ᴴ)
    (fun j => Matrix.posSemidef_self_mul_conjTranspose _) gram 0

/-- The fixed prefix order is folded once; every history follows the
same sequence of physical fusion and support operations. -/
def productFold (A : h.J → Op (X × X)) : List (h.J → Op (X × X)) → h.J → Op (X × X)
  | [] => A
  | B :: rest => productFold (fun j => productRange (A j) (B j)) rest

include H in
theorem controls_productFold (A : h.J → Op (X × X))
    (stages : List (h.J → Op (X × X)))
    (initial : h.Controls (Physical.matrices P) A)
    (available : ∀ B ∈ stages,h.Controls (Physical.matrices P) B) :
    h.Controls (Physical.matrices P) (productFold h A stages) := by
  induction stages generalizing A with
  | nil => exact initial
  | cons B rest ih =>
    apply ih (fun j => productRange (A j) (B j))
    · exact controls_productRange H h P A B initial (available B (by simp))
    · intro C hc
      exact available C (by simp [hc])

end Holant.Pauli.History
