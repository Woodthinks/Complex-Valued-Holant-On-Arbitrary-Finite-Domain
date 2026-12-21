import Framework.ReturnTest
import Framework.Glue
import Framework.Cuts
import Framework.Regular

/-! On two wires, applying an ordinary transfer to an ordinary binary is a literal wiring. Its value is computed in the given bilinear dual basis. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.CapBasis
open Matrix Structure

variable {I D : Type} [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
variable (B : CapBasis ℂ D I)

def vector (M : Matrix D D ℂ) (x : Bool → D) := M (x false) (x true)

def unvec (x : (Bool → D) → ℂ) := Matrix.of fun i j => x (fun c : Bool => if c then j else i)

omit [Fintype D] in
theorem inverse (x : (Bool → D) → ℂ) : vector (unvec x)=x := by
  funext z
  exact congrArg x ((Equiv.boolArrowEquivProd D).symm_apply_apply z)

def returnBasis : Returns.Coordinates (Bool → D) I where
  V i := vector (B.L i)
  read x := B.coeff (unvec x)
  rule c i j := B.coeff_line c i j
  expand x := by
    funext z
    have t := congrArg (fun M => vector M z) (B.expand (unvec x))
    rw [inverse] at t
    simpa only [vector,Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply] using t

def four : Bool × Bool ≃ Bool ⊕ Bool where
  toFun a := if a.2 then .inl a.1 else .inr a.1
  invFun := Sum.elim (fun b => (b,true)) (fun b => (b,false))
  left_inv := by rintro ⟨_,_|_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

variable [DecidableEq D] {F : Alphabet D}

def plug (G : Cut.Open F Bool) (H : Diagram F Bool) :=
  Glue.rename (Glue.join (Glue.rename G four) (Glue.rename H (Equiv.sumEmpty Bool Empty).symm))
    (Equiv.sumEmpty Bool Empty)

theorem plug_eval (G : Cut.Open F Bool) (H : Diagram F Bool) :
    vector (bend (plug G H))=Cut.transfer G *ᵥ vector (bend H) := by
  change vector (unvec (plug G H).eval)=_ *ᵥ vector (unvec H.eval)
  rw [inverse,inverse]
  funext x
  rw [plug,Glue.eval_rename,Glue.eval_join]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Glue.eval_rename,Glue.eval_rename]
  refine congrArg₂ (· * ·) (congrArg G.eval ?_) rfl
  funext p
  rcases p with ⟨i,_|_⟩ <;> rfl

def Exact (F : Alphabet D) :=
  B.Supplied (bend (F := F)) ∧ ∀ M ∈ ordinary F, ∃ (i : I) (c : ℂ), M=c • B.L i

theorem monomial (h : B.Exact F) (G : Cut.Open F Bool) : B.returnBasis.monomial (Cut.transfer G) := by
  intro i
  obtain ⟨H,c,a,s⟩ := h.1 i
  obtain ⟨j,b,t⟩ := h.2 _ ⟨plug G H,rfl⟩
  have e := plug_eval G H
  rw [s,t] at e
  change b • B.returnBasis.V j=Cut.transfer G *ᵥ (c • B.returnBasis.V i) at e
  refine ⟨j,c⁻¹*b,?_⟩
  rw [mulVec_smul] at e
  rw [mul_smul,e,inv_smul_smul₀ a]

end Holant.Framework.CapBasis
