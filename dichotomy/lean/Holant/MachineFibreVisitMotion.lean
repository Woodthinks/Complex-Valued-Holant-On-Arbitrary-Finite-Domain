import Holant.MachineFibreVisitDigits

/-! The two moving digits of a native pair at an oriented visit. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports₀" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports₀ q).entries.length)
local instance branchVisitMotionAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (Input heads joint t)
local notation "r" => (fun q : Y => q.val.val)
local notation "root" => (fun q : Y => q.val.val.val.origin)
local notation "site" => (fun q : Y => ((S (root q)).formalIncidence q.val.val.val.start).1)
local notation "source" => (fun q : Y => code q.val.val.val)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨root w.1,w.2⟩ : Data.HeadRequest S))


open Oracle.Chart.Weyl
attribute [local instance] letterNonempty
local notation "req" => (fun y : Y => y.val.val.val)
local notation "left" => (sourceAxis heads joint t)
local notation "right" => (targetAxis heads joint t)

omit [∀ x,Fintype (J x)] in
theorem visit_motion (first y : Y) (ne : left first ≠ right first)
    (col : PairRest (D:=Letter (D:=D) t) (left first) (right first)) :
    Data.PhysicalLayout.MovingDigits
      (fun a b => visitDigit heads joint t y
        ((pairWord (D:=Letter (D:=D) t) (left first) (right first) ne).symm ((a,b),col)))
      (req y).start (Data.formalFlip (req y).finish)
      (fun a : Letter (D:=D) t (left first) => a.val) (fun b : Letter (D:=D) t (right first) => b.val) := by
  let s := S (root y)
  have move {v w : s.W} (h : v = w) (i : s.I v) :
      (⟨v,i⟩ : Σ u,s.I u) = ⟨w,h ▸ i⟩ := by
    subst w
    rfl
  have target : s.formalIncidence (Data.formalFlip (req y).finish) =
      ⟨site y,heads.visitTargetPort y.val⟩ :=
    move y.val.property.1.1.symm (s.formalIncidence (Data.formalFlip (req y).finish)).2
  exact s.portDigit_moves (site y) (portEquiv heads joint t y)
    (x:=(req y).start) (y:=Data.formalFlip (req y).finish)
    (heads.visitSourcePort y.val) (heads.visitTargetPort y.val)
    rfl target (sourceAxis_constant heads joint t y first) (targetAxis_constant heads joint t y first)
    ne col (fun _ b => b.val)


end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
