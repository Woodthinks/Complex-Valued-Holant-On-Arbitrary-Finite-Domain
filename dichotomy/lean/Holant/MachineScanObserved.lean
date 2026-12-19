import Holant.MachineScanPush

/-! A cut observation depends only on the local primal matrix and
the known active projection. It is invariant under extensions of the
computing field and under changes of coordinates on the three sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Oracle.Chart
open Matrix Transfer Multiplicity
open scoped Kronecker

variable {X Y Z X' Y' Z' K : Type} [Fintype X] [Fintype Y]
  [Fintype X'] [Fintype Y'] [Fintype Z'] [Field K] [DecidableEq X] [DecidableEq Y]
  [DecidableEq X'] [DecidableEq Y'] {d : ℕ}
  {F : Matrix (X × Y) Z K} {P : Matrix X X K} {W : Matrix (X × X) (X × X) K}

def Observed (d : ℕ) (F : Matrix (X × Y) Z K) (P : Matrix X X K)
    (W : Matrix (X × X) (X × X) K) : Prop :=
  ∃ Q, Projection (Supported F P) Q ∧ recover d Q = W

namespace Observed

theorem unique {H : Matrix (X × X) (X × X) K} (h : Observed d F P W)
    (g : Observed d F P H) : W = H := by
  obtain ⟨Q,a,rfl⟩ := h
  obtain ⟨R,b,rfl⟩ := g
  rw [a.unique b]

theorem descend {L : Type} [Field L] [Algebra K L] {A : Matrix (X × X) (X × X) L}
    (h : Observed d (F.map (algebraMap K L)) (P.map (algebraMap K L)) A) :
    ∃ W, Observed d F P W ∧ W.map (algebraMap K L) = A := by
  obtain ⟨Q,a,rfl⟩ := h
  obtain ⟨R,b,rfl⟩ := a.descend
  exact ⟨_,⟨R,b,rfl⟩,map_recover _ _ _⟩

theorem move [Fintype Z] [DecidableEq Z] {U : Matrix X' X K} {V : Matrix X X' K}
    {S : Matrix Y' Y K} {T : Matrix Y Y' K} {A : Matrix Z Z' K} {B : Matrix Z' Z K}
    (h : Observed d F P W) (uv : U * V = 1) (vu : V * U = 1) (st : S * T = 1)
    (ts : T * S = 1) (ab : A * B = 1) :
    Observed d ((U ⊗ₖ S) * F * A) (U * P * V) ((U ⊗ₖ U) * W * (V ⊗ₖ V)) := by
  obtain ⟨Q,p,rfl⟩ := h
  refine ⟨_,pushed uv vu st ts ab p,recover_move ?_ _ _⟩
  rw [← Matrix.mul_kronecker_mul,vu,Matrix.one_kronecker_one]

theorem scale {c : K} (h : Observed d F P W) (hc : c ≠ 0) :
    Observed d (c • F) P W := by
  obtain ⟨Q,p,rfl⟩ := h
  refine ⟨Q,?_,rfl⟩
  have g : Supported (c • F) P = Supported F P := by
    funext D
    simp only [Supported,Pushed,Matrix.mul_smul,smul_right_inj hc]
  rwa [g]

section Machine
variable [Fintype Z]
variable {J : Type} {enc : J → Word} {k : J → Type} [∀ j, Field (k j)] {e : Index k}
    {A : ∀ j, Matrix (X × Y) Z (k j)} {B : ∀ j, Matrix X X (k j)}
    {G : ∀ j, Matrix (X × X) (X × X) (k j)}

theorem read (r : e.RingOps false (fun _ => True) enc)
    (a : MatRead enc e A) (b : MatRead enc e B)
    (h : ∀ j, Observed d (A j) (B j) (G j)) : MatRead enc e G := by
  unfold Observed at h
  choose Q p q using h
  rw [← show (fun j => recover d (Q j)) = G from funext q]
  exact Multiplicity.program r (Projection.compute r (Pushed.restricted r a b) p) d

end Machine
end Observed
end Holant.Oracle.Chart
