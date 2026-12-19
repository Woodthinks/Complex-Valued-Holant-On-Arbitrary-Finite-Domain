import Holant.ChannelFlagScanInduced
import Holant.ChannelFlagProfiles

/-!
# Lifting a pair of opposite local arrays
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Cook.Directed Bundle Holant.Pauli Holant.Descent
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (W : C → View K D) (P : Placement C D X) (Q : Placement C D Y)


variable {I : Type} [Fintype I] [DecidableEq I] {g : Physical.Group K I D}
  {w : I → D → ℝ} {f d : Local.Data K I D}

def frames (g : Physical.Group K I D) (w : I → D → ℝ) (i : I) : View K D :=
  ⟨g i,w i⟩

theorem outer_stable (hp : Local.Safe (Local.action (Local.plain g) f) w)
    (hd : Local.Safe (Local.action (Local.opposite g) d) (-w)) :
    Stable (View.array (X := fun _ => D) (frames g w)) (vecMulVec f d) := by
  rw [stable,conj,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose]
  intro x y h
  have h₁ := hp x (left_ne_zero_of_mul h)
  have h₂ := hd y (right_ne_zero_of_mul h)
  change Local.value w x ≤ Local.value w y
  have he : Local.value (-w) y = -Local.value w y := by
    simp [Local.value]
  rw [he,neg_nonpos] at h₂
  exact h₁.trans h₂

def Models (v : Place K) (M : Op ℂ X) (A : Op K X) :=
  ∃ E : Op v.A X, v.A.subtype.mapMatrix E = M ∧ ∃ z : K, v.reduce.mapMatrix E = z • A

variable {v : Place K} {M : Op ℂ X} {N : Op K X} {G : View K X}

theorem Models.at_view (h : Models v M N) (hs : Stable G N) : At v G M := by
  obtain ⟨E,he,z,hz⟩ := h
  exact ⟨E,he,by rw [hz]; exact (layer _ _).smul_mem _ hs⟩

theorem Models.outer (q r : X → v.A) :
    Models v (vecMulVec (v.A.subtype ∘ q) (v.A.subtype ∘ r))
      (vecMulVec (v.reduce ∘ q) (v.reduce ∘ r)) := by
  refine ⟨vecMulVec q r,?_,1,?_⟩ <;> ext <;> simp [Matrix.vecMulVec_apply]

theorem Models.localAt {M : Op ℂ (I → D)} (h : Models v M (vecMulVec f d))
    (hp : Local.Safe (Local.action (Local.plain g) f) w)
    (hd : Local.Safe (Local.action (Local.opposite g) d) (-w)) :
    At v (View.array (X := fun _ => D) (frames g w)) M :=
  h.at_view (outer_stable hp hd)


end ReplayOp
end Holant.Channel.Filtration