import Holant.MachineTerminalJointFrame
import Holant.MachineTerminalProjectorPhysical
import Holant.MachineRegisteredDirectMarginal

/-! A projected identity has a rank-one line in every field frame.
The right entry is contragredient, so its row is a transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix JointFrame Oracle.Chart.Transfer Channel Channel.Filtration Pauli Descent
open scoped Classical MatrixOrder ComplexOrder

def pairedOuter {k D : Type} [CommRing k] (A B : Matrix D D k) : Matrix (D × D) (D × D) k :=
  vecMulVec (flat A) (flat B)

variable {K L D Y : Type} [Field K] [Field L] [Fintype D] [Fintype Y]

omit [Fintype Y] in
theorem pairedOuter_stack (U : Matrix Y D K) (V : Matrix D Y K) (A B : Matrix D D K) :
    stack U V * pairedOuter A B * stack V U = pairedOuter (U * A * V) (Vᵀ * B * Uᵀ) := by
  have dual : (stack V U)ᵀ = stack Vᵀ Uᵀ := by
    ext ⟨i,j⟩ ⟨a,b⟩
    rfl
  rw [pairedOuter,pairedOuter,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose,dual,← flat_stack,← flat_stack]

omit [Fintype D] in
theorem pairedOuter_along {ν : Place L} {A B : Matrix D D ℂ} {C F : Matrix D D L}
    (h : Along ν A C) (g : Along ν B F) :
    Along ν (pairedOuter A B) (pairedOuter C F) := by
  obtain ⟨M,rfl,rfl⟩ := h
  obtain ⟨N,rfl,rfl⟩ := g
  exact ⟨pairedOuter M N,by ext; simp [pairedOuter,Matrix.vecMulVec_apply,flat],
    by ext; simp [pairedOuter,Matrix.vecMulVec_apply,flat]⟩

def sectorLine (P : Matrix D D K) : Matrix (D × D) (D × D) K :=
  (trace P)⁻¹ • pairedOuter P Pᵀ

theorem sectorLine_map (φ : K →+* L) (P : Matrix D D K) :
    (sectorLine P).map φ = sectorLine (P.map φ) := by
  ext
  simp only [sectorLine,pairedOuter,Matrix.vecMulVec_apply,flat,Matrix.map_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply,trace_map_exchange,map_mul,map_inv₀]

theorem sectorLine_stack [DecidableEq D] (U : Matrix Y D K) (V : Matrix D Y K)
    (inverse : V * U = 1) (P : Matrix D D K) :
    stack U V * sectorLine P * stack V U = sectorLine (U * P * V) := by
  have tr : trace (U * P * V) = trace P := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,inverse,Matrix.one_mul]
  rw [sectorLine,Matrix.mul_smul,Matrix.smul_mul,pairedOuter_stack,
    sectorLine,tr,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc Vᵀ]

theorem sectorLine_identity [DecidableEq D] {I : Type} {E : I → Channel.Op D}
    (sectors : Conditional.Sectors E) (j : I) :
    Display.Code.matrixIdentity (E := E) j = sectorLine (E j) := by
  rw [Display.Code.matrixIdentity_formula sectors,sectorLine]
  have row : star (Channel.pack (E j)) = flat (E j)ᵀ := by
    funext ⟨x,y⟩
    exact congrArg (fun P : Matrix D D ℂ => P y x) (sectors.adj j)
  rw [Channel.outer,row]
  rfl

theorem sectorLine_along {ν : Place L} {A : Matrix D D ℂ} {C : Matrix D D L}
    (h : Along ν A C) (nz : trace C ≠ 0) :
    Along ν (sectorLine A) (sectorLine C) := by
  have t : Along ν Aᵀ Cᵀ := by
    obtain ⟨M,rfl,rfl⟩ := h
    exact ⟨Mᵀ,rfl,rfl⟩
  exact (pairedOuter_along h t).smul (h.trace_pair.inv nz)

end Holant.Oracle.Chart.Weyl
