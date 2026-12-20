import Holant.ResiduePhaseSlotTurn
import Holant.MachineRouteDoubleCorner

/-! Reading one matrix line commutes with a simultaneous change of the
ambient and the internal coordinates of its slot. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Field K]
  {P : Matrix X X K} {Pc : Matrix X X ℂ}
  {c : SlotLift Pc A} {s : SlotLift P A} {u : Coordinates X ℂ} {g : Coordinates X K}
  {ν : Descent.Place K} {F F' : Matrix A A ℂ}

private theorem same_reduction {Y Z k : Type} [Field k] {ν : Descent.Place k}
    {M : Matrix Y Z ℂ} {U V : Matrix Y Z k} (u : Along ν M U) (v : Along ν M V) : U = V := by
  obtain ⟨A,a,rfl⟩ := u
  obtain ⟨B,b,rfl⟩ := v
  have eq : A = B := by
    apply Matrix.ext
    intro y z
    exact ν.A.subtype_injective (congrArg (fun t : Matrix Y Z ℂ => t y z) (a.trans b.symm))
  rw [eq]


omit [DecidableEq X] in
theorem rescale_line (r : ℂ) (hr : r ≠ 0) (Q : Matrix (A × A) (A × A) ℂ) :
    (c.rescale r hr).U * Q * (c.rescale r hr).V = c.U * Q * c.V := by
  change r • c.U * Q * (r⁻¹ • c.V) = _
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem ReadsFrame.line [DecidableEq A] (h : ReadsFrame ν c s u g F F')
    (left : F' * F = 1)
    (Q : Matrix (A × A) (A × A) ℂ) (M : Matrix X X K) :
    Along ν (u.U * (c.U * Q * c.V) * u.V) (g.U * M * g.V) ↔
    ∃ R,Along ν (between F F' * Q * between F' F) R ∧ s.U * R * s.V = M := by
  have push (R) (r : Along ν (between F F' * Q * between F' F) R) :
      Along ν (u.U * (c.U * Q * c.V) * u.V) (g.U * (s.U * R * s.V) * g.V) := by
    have a := (h.1.mul r).mul h.2
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc (between F' F) (between F F'),
      between_reciprocal F F' left,Matrix.one_mul] using a
  constructor
  · intro hm
    have back := (h.2.mul hm).mul h.1
    have raw : Along ν (between F F' * Q * between F' F) (s.V * M * s.U) := by
      simp only [Matrix.mul_assoc] at back
      simp only [← Matrix.mul_assoc u.V u.U,u.vu,Matrix.one_mul,← Matrix.mul_assoc g.V g.U,g.vu,
        ← Matrix.mul_assoc c.V c.U,c.inverse] at back
      simpa only [Matrix.mul_assoc] using back
    refine ⟨_, raw, ?_⟩
    have same := same_reduction (push _ raw) hm
    have pulled := congrArg (fun N : Matrix X X K => g.V * N * g.U) same
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc g.V g.U,g.vu,Matrix.one_mul,Matrix.mul_one] using pulled
  · rintro ⟨R,r,rfl⟩
    exact push R r

end Holant.Oracle.Transfer.SlotLift
