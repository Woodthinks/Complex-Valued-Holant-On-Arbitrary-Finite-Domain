import Framework.ProfileInduction

/-! Equality of all closed values gives the unique boundary isomorphism sending each diagram to the same labelled diagram. At arity zero the empty graph fixes the numerical scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Framework.Observed.Model
open Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D L A : Type}
variable [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable (M : Model r D) (N : Model r L)

def Agrees := ∀ g : Pattern r Empty, M.read g Empty.elim=N.read g Empty.elim

variable [Fintype A] [DecidableEq A]

theorem common (h : M.Agrees N) : M.column (A := A)=N.column := by
  funext G H
  rw [column,column,← read_close,← read_close,h]

theorem matching (h : M.Agrees N) : M.connection A=N.connection A := by
  rw [connection,connection,common M N h]

def exchange (h : M.Agrees N) (A : Type) [Fintype A] [DecidableEq A] : M.Q A ≃ₗ[ℂ] N.Q A :=
  (M.identify A).trans ((LinearEquiv.ofEq _ _ (M.matching N h)).trans (N.identify A).symm)

theorem exchange_apply (h : M.Agrees N) (x : M.Q A) :
    (N.identify A (M.exchange N h A x)).val=(M.identify A x).val := by
  unfold exchange
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem exchange_state (h : M.Agrees N) (G : Pattern r A) :
    M.exchange N h A (M.state G)=N.state G := by
  apply (N.identify A).injective
  apply Subtype.ext
  rw [exchange_apply,generator,generator,common M N h]

theorem unique (h : M.Agrees N) (e : M.Q A ≃ₗ[ℂ] N.Q A)
    (k : ∀ G, e (M.state G)=N.state G) : e=M.exchange N h A :=
  LinearEquiv.toLinearMap_injective
    (M.ext _ _ (fun G => (k G).trans (M.exchange_state N h G).symm))

def blank (r : Fin k → ℕ) : Pattern r Empty :=
  Structure.inputDiagram (shape r) (fun u : Empty => Empty.elim u)
    (Equiv.equivOfIsEmpty _ _)

theorem empty_value : M.read (blank r)=1 := by
  let L : Empty → Fin M.labels.count := Empty.elim
  let e := Equiv.equivOfIsEmpty (Σ i, Fin (M.labels.arity (L i))) Empty
  have t : M.mark (blank r)=Structure.inputDiagram M.labels L e := by rfl'
  rw [read,t,Structure.inputDiagram_eval]
  funext x
  simp

theorem scalar_state (G : Pattern r Empty) :
    M.state G = M.read G Empty.elim • M.state (blank r) := by
  unfold state view
  rw [← map_smul]
  apply congrArg
  apply Subtype.ext
  funext x
  change M.read G x=M.read G Empty.elim * M.read (blank r) x
  rw [M.empty_value,Pi.one_apply,mul_one,Subsingleton.elim x Empty.elim]

theorem distinct : M.state (blank r)≠0 := by
  intro z
  have t := congrArg (fun x : M.Q Empty => (M.identify _ x).val (blank r)) z
  change test (M.read (blank r)) (M.read (blank r))=(M.identify _ 0).val (blank r) at t
  simp [empty_value,test] at t

end Holant.Framework.Observed.Model
