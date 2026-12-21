import Framework.BundleInstances
import Framework.Ends

/-! For a transfer across unequal lists, an end has one wire for each element of its own list. The type of a port is determined by the incidence numbering. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
noncomputable section
namespace Holant.Framework.Rectangular
open Bond Matrix

variable {D L I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) {B : Bool → Type}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype L]
variable [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] {F : Alphabet D}

abbrev side (v : V) (j : Fin (r (G.label v))) := (ports G ⟨v,j⟩).2
abbrev Box (B : Bool → Type) (v : V) := Σ j, B (side G v j)
abbrev Ops (B : Bool → Type) (D L : Type) := (b : Bool) → Matrix (B b → D) L ℂ

def collect : (Σ e : E × Bool, B e.2) ≃ E × Sigma B where
  toFun p := (p.1.1,⟨p.1.2,p.2⟩)
  invFun p := ⟨(p.1,p.2.1),p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def layout (B : Bool → Type) : (Σ v, Box G B v) ≃ E × Sigma B :=
  (Equiv.sigmaAssoc (fun v j => B (side G v j))).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun e : E × Bool => B e.2) (ports G)).trans collect)

variable (H : (v : V) → Diagram F (Box G B v))

def openEnds := Glue.rename (Substitution.gather H) (layout G B)

def contract (U : Ops B D L) (v : V) (x : Fin (r (G.label v)) → L) :=
  ∑ y : Box G B v → D, (H v).eval y *
    ∏ j, U (side G v j) (fun b => y ⟨j,b⟩) (x j)

def split : (E × Sigma B → D) ≃ ((v : V) → Box G B v → D) :=
  ((layout G B).symm.arrowCongr (Equiv.refl D)).trans (Equiv.piCurry fun _ _ => D)

omit [Fintype E] [DecidableEq E] [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] in
theorem expanded (z : E × Sigma B → D) :
    (openEnds G H).eval z=∏ v, (H v).eval (split G z v) := by
  rw [openEnds,Glue.eval_rename,Substitution.gather_eval]
  rfl

end Holant.Framework.Rectangular
