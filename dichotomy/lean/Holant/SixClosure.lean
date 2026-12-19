import Holant.SixFinite
import Holant.SixPartition
import Holant.SixExtension

/-! The ordinary test survives scalar-saturated Zariski closure for a
family with supported positive powers. This applies to six-copy spans. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]

open Interpolation

open Cook.Directed
variable {C D : Type} {P : Placement C D X} {Q : Placement C D Y}
    {R : Rules C D} {M : Op (X × Y)}

theorem Rules.closed_test (h : R.tests) (hp : R.powers) (hs : R.scales)
    (hm : pack M ∈ cone (pack '' R.atPort (P.pair Q))) : Passes (M * Mᴴ) := by
  by_cases hz : M = 0
  · subst M
    intro x y i j
    simp
  obtain ⟨x,hx⟩ : ∃ x, pack M x ≠ 0 := by
    by_contra! h0
    apply hz
    exact Matrix.ext fun i j => h0 (i,j)
  have hb : Extends (R.atPort (P.pair Q)) M := by
    apply hull_mono _ hm
    rintro _ ⟨s,_,⟨G,hG,rfl⟩,rfl⟩
    exact ⟨s • G,hs hG s,map_smul _ _ _⟩
  obtain ⟨J,t,U,hU,hg⟩ := Rules.pieces h hp hs P Q
  obtain ⟨j,hj⟩ := locate (hull_restrict (Regular.var x) hb hx)
    (fun j => pack '' U j) (by
      rintro _ ⟨⟨G,hG,rfl⟩,hne⟩
      have h0 : G ≠ 0 := by rintro rfl; exact hne (by simp)
      obtain ⟨j,hj⟩ := hU G hG h0
      exact ⟨j,G,hj,rfl⟩)
  exact mixed_extend (U := U j) hj hj (hg j)

theorem Rules.mix_closed (h : R.tests)
    (hm : pack M ∈ cone (pack '' R.mix.atPort (P.pair Q))) : Passes (M * Mᴴ) :=
  Rules.closed_test (R.mix_tests h) R.mix_powers R.mix_scales hm

end Holant.Six
