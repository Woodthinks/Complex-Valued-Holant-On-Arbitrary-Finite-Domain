import Holant.ClassicalUniformCenterPhysical
import Holant.ClassicalUniformCenterPauli

/-! The second, row-and-column weave turns the scalar center into the
identity matrix line while preserving a complete Pauli center. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed History
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

def lineWeave (P : Op (HH (X := X))) : Op (HH (X := X)) :=
  P.submatrix centerWeave centerWeave

omit [Fintype X] [DecidableEq X] in
theorem lineWeave_smul (c : ℂ) (P : Op (HH (X := X))) :
    lineWeave (c • P) = c • lineWeave P := by
  ext a b
  rfl

omit [Fintype X] [DecidableEq X] in
theorem lineWeave_sum {I : Type} [Fintype I] (P : I → Op (HH (X := X))) :
    lineWeave (∑ i,P i) = ∑ i,lineWeave (P i) := by
  ext a b
  simp [lineWeave,Matrix.sum_apply]

omit [Fintype X] in
theorem lineWeave_scalar :
    lineWeave (Channel.outer (1 : Op (H (X := X)))) =
      Channel.outer (Channel.outer (1 : Op X)) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  have diag (x y z t : X) : (1 : Op (H (X := X))) (x,z) (y,t) =
      (1 : Op X) x y * star ((1 : Op X) z t) := by
    by_cases hxy : x = y <;> by_cases hzt : z = t <;> simp [Matrix.one_apply,hxy,hzt]
  change (1 : Op (H (X := X))) (a,c) (b,d) * star ((1 : Op (H (X := X))) (e,g) (f,h)) =
    ((1 : Op X) a b * star ((1 : Op X) c d)) * star ((1 : Op X) e f * star ((1 : Op X) g h))
  rw [diag,diag]

omit [Fintype X] [DecidableEq X] in
theorem lineWeave_outer_outer (M : Op X) :
    lineWeave (Channel.outer (Channel.outer M)) = rearrange (Channel.outer (Channel.outer M)) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  change (M a c * star (M b d)) * star (M e g * star (M f h)) =
    (M a c * star (M e g)) * star (M b d * star (M f h))
  simp only [star_mul',star_star]
  ring

variable {G : Type} [Nonempty X] [Fintype G] [AddCommGroup G] (T : Projective X G)

theorem lineWeave_pauliSpan : lineWeave (pauliSpan T) = pauliSpan T := by
  have same (i : G) : lineWeave (Channel.outer (T.lineProjector i)) =
      rearrange (Channel.outer (T.lineProjector i)) := by
    simp only [Projective.lineProjector,outer_smul,lineWeave_smul,rearrange_smul,
      lineWeave_outer_outer]
  calc
    _ = ∑ i,lineWeave (Channel.outer (T.lineProjector i)) := by rw [pauliSpan,lineWeave_sum]
    _ = ∑ i,rearrange (Channel.outer (T.lineProjector i)) := by simp only [same]
    _ = rearrange (pauliSpan T) := by rw [pauliSpan,rearrange_sum]
    _ = _ := pauliSpan_rearrange_fixed T

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter
open scoped Classical

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X)

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] in
theorem controls_lineWeave (M : h.J → Op ((X × X) × (X × X)))
    (available : h.Controls (Physical.matrices (Physical.matrices P)) M) :
    h.Controls (Physical.matrices (Physical.matrices P)) (fun j => lineWeave (M j)) := by
  have weave : (centerWeave : Equiv.Perm ((X × X) × (X × X))) = Mixing.weave X X X X := by
    apply Equiv.ext
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    rfl
  have order := Physical.matrix_pair_center_order P
  rw [← weave] at order
  exact controls_move h order available

include H in
/-- Restrict the line weave to the represented matrix slot on both
legs. This retains its spectator normalization. -/
theorem controls_guarded_lineWeave (M : h.J → Op ((X × X) × (X × X)))
    (sector : h.J → Op (X × X))
    (center : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorRead : h.Controls (Physical.matrices P) sector)
    (hermitian : ∀ j,(sector j)ᴴ = sector j) :
    h.Controls (Physical.matrices (Physical.matrices P)) (fun j =>
      Channel.paired (sector j) (sector j) * lineWeave (M j) *
        Channel.paired (sector j) (sector j)) := by
  have guard := controls_coupled H h (Physical.matrices P) sectorRead hermitian
  have woven := controls_lineWeave h P M center
  exact controls_mul h (controls_mul h guard woven) guard

end Holant.Pauli.History
