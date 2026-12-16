import Holant.ChannelWire
import Holant.ChannelObstruction

/-!
# Realization of the classical obstruction on ambient wires

One copy of each label suffices per edge. The two decoded labels multiply
the output indices of a power, and the adjoint power closes the trace.
The resulting bilinear contraction equals the squared corner norm used
in the strict contrast inequalities.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Corners
open scoped Kronecker

def wireEdge (M : Op (X × X)) (P Q : Op X) := trace (Mᴴ * (P ⊗ₖ Qᵀ) * M)

theorem edge_paired (M : Op (X × X)) (P Q : Op X) (hq : Qᴴ = Q) :
    wireEdge M P Q = trace (Mᴴ * paired P Q * M) := by
  rw [wireEdge,paired,hq]

omit [Fintype X] in
theorem paired_expansion (A : Matrix X Z ℂ) (P Q : Op Z) :
    paired (expand A P) (expand A Q) = expand (paired A A) (paired P Q) := by
  rw [expand,expand,expand,paired_star,paired_mul,paired_mul]

theorem edge_expansion [DecidableEq Z] {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (M : Op (Z × Z)) (P Q : Op Z) (hq : Qᴴ = Q) :
    wireEdge (expand (paired A A) M) (expand A P) (expand A Q) = wireEdge M P Q := by
  have hf := paired_isometry ha
  rw [edge_paired _ _ _ (by rw [expand_star,hq]),edge_paired _ _ _ hq,
    paired_expansion,expand_star,expand_mul hf,expand_mul hf,expand_trace hf]

variable [DecidableEq X]

theorem columns_matrixAt (T : Op X →ₗ[ℂ] Op X) (p : X × X) :
    (fun i => matrixAt pack T i p) = pack (T (Matrix.single p.1 p.2 1)) := by
  rw [← diagramMatrix_bend]
  rfl

theorem edge_score {F : SA X} {P Q : Op X} (hp : Projection F P) (hq : Projection F Q)
    (T : Op X →ₗ[ℂ] Op X) : wireEdge (matrixAt pack T) P Q = (score P Q T : ℂ) := by
  let M := matrixAt pack T
  let N := paired P Q
  have he : Nᴴ * N = N := by
    rw [show N = paired P Q from rfl,paired_star,paired_mul,hp.herm,hq.herm,hp.idem,hq.idem]
  have hcol (p : X × X) :
      (fun i => (N * M) i p) = pack (P * T (Matrix.single p.1 p.2 1) * Q) := by
    change paired P Q *ᵥ (fun i => matrixAt pack T i p) = _
    rw [columns_matrixAt,paired_action,hq.herm]
  have htr : trace (Mᴴ * N * M) = trace ((N * M)ᴴ * (N * M)) := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ Nᴴ,he]
  rw [edge_paired _ _ _ hq.herm,htr,score_contraction]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hc : (N * M) q p = (P * T (Matrix.single p.1 p.2 1) * Q) q.1 q.2 :=
    congrFun (hcol p) q
  change star ((N * M) q p) * ((N * M) q p) =
    (P * T (Matrix.single p.1 p.2 1) * Q) q.1 q.2 *
      star ((P * T (Matrix.single p.1 p.2 1) * Q) q.1 q.2)
  rw [hc,mul_comm]

variable [DecidableEq Z] [DecidableEq Y] [DecidableEq L]
variable {A : Matrix X Z ℂ} {B : Matrix Y L ℂ} {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

theorem Compression.ambient_edge (c : Compression V W A B) {I : Labels}
    (C : Chart (fixed c.active) (sigma W) I) {n : ℕ} (hn : 0 < n) (i j : I.Index) :
    wireEdge (returnMatrix V ^ n)
      (action (root (C.wireRegister A)) (C.wireTag A i))
      (action (root (C.wireRegister A)) (C.wireTag A j)) =
        (C.classicalMatrix n i j : ℂ) := by
  rw [C.wire_decode c.first,C.wire_decode c.first,c.positive_return hn,
    edge_expansion c.first _ _ _ (C.central_star j),
    edge_score (C.central_projection i) (C.central_projection j)]
  rfl

end Holant.Channel