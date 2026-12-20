import Holant.SharedTheorem
import Holant.ExplicitApplication
import Holant.ScalarCoverNativePoint
import Holant.ScalarCoverBookedGeometry
import Holant.ScalarCoverPointPort

/-! A retained physical endpoint gives both the active head and the
numbered packet read at that head. The statement is local to the
vertex, before reindexing into the registered layout. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)
  (s : heads.BookedSector book choice live x)
  (v : Fin (G x).vertices)

local notation "u₀" => (((),v) : Unit × Fin (G x).vertices)
local notation "name₀" => (fun i => localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "labels₀" => (s.occupation () v).val
local notation "atBlock" => (fun i => heads.localBlockEquiv x v i ((labels₀) i))

private def endpointPoint {α : Type} {a b : α} (_ : a = b) := a

set_option maxHeartbeats 1100000 in
shared_theorem bookedEndpoint_contact (retained₀ : retained s.occupation (u₀)) :=
  let t := retained₀.val
  let j := (atBlock) t.1
  let head := (name₀) t.1
  let tag := heads.tag head j
  let cell := heads.portCell x v t.1 ((labels₀) t.1) t.2
  let native := apply_raw% (s.nativeHead_eq (u₀) retained₀) tag
    (heads.portTag_eq x v t.1 ((labels₀) t.1))
  apply_raw% (s.nativeHead_at (u₀) retained₀) (endpointPoint native) native cell
    (heads.portCell_heq x v t.1 ((labels₀) t.1) t.2)

end Holant.Oracle.Modular.TerminalProjectors
