import Holant.ResidueTerminalVisitBranchWord

/-! The two selected physical positions are different axes in the fixed
shape branch, even when their wire is a self-loop. -/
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
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace VisitBranch

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (Input heads joint t)
local notation "q" => (fun y : Y => y.val.val.val)
local notation "pb" => (fun y : Y => (S (q y).origin).pos (((S (q y).origin).formalIncidence (q y).start).1))

def sourceAxis (y : Y) : Axis (D := D) t :=
  (portIndex heads joint t y (heads.visitSourcePort y.val),
    (S (q y).origin).formalSlot (q y).start)

def targetAxis (y : Y) : Axis (D := D) t :=
  (portIndex heads joint t y (heads.visitTargetPort y.val),
    (S (q y).origin).formalSlot (q y).finish)

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem formal_end_ext (s : Data D) {n : ℕ} (u v : End (s.formalSize n))
    (incidence : s.formalIncidence u = s.formalIncidence v)
    (slot : s.formalSlot u = s.formalSlot v) : u = v := by
  have wireSide : (s.formalWire u,u.2) = (s.formalWire v,v.2) := by
    have e := congrArg s.pin incidence
    simpa only [Data.formalIncidence,Equiv.apply_symm_apply] using e
  have place : Data.PhysicalLayout.formalPlace s u.1 = Data.PhysicalLayout.formalPlace s v.1 :=
    by
      have h₁ := congrArg Prod.fst wireSide
      exact Prod.ext h₁ slot
  have h₂ := congrArg Prod.snd wireSide
  exact Prod.ext ((Data.PhysicalLayout.formalPlaceEquiv s n).injective place) h₂

omit [(x : X) → Fintype (J x)] in
theorem axes_ne (y : Y) : sourceAxis heads joint t y ≠ targetAxis heads joint t y := by
  intro same
  have port : heads.visitSourcePort y.val = heads.visitTargetPort y.val := by
    apply (pb y).order.injective
    apply Fin.ext
    have h := congrArg (fun a : Axis (D := D) t => a.1.val) same
    simpa [sourceAxis,targetAxis,portIndex_val] using h
  have slot : (S (q y).origin).formalSlot (q y).start =
      (S (q y).origin).formalSlot (Data.formalFlip (q y).finish) := by
    have h₂ := congrArg Prod.snd same
    exact h₂
  have incidence : (S (q y).origin).formalIncidence (q y).start =
      (S (q y).origin).formalIncidence (Data.formalFlip (q y).finish) := by
    have owner := y.val.property.1.1
    have move {I : Type} {J : I → Type} (a b : Σ i, J i) (e : a.1 = b.1)
        (eq : a.2 = (e.symm ▸ b.2 : J a.1)) : a = b := by
      rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      change a = b at e
      subst b
      exact congrArg (Sigma.mk a) eq
    exact move _ _ owner port
  exact y.val.property.1.2 (formal_end_ext _ _ _ incidence slot)

omit [(x : X) → Fintype (J x)] in
theorem sourceAxis_constant (y z : Y) : sourceAxis heads joint t y = sourceAxis heads joint t z := by
  apply Prod.ext <;> apply Fin.ext
  · have hy := congrArg (fun s => s.2.1) y.property
    have hz := congrArg (fun s => s.2.1) z.property
    simpa [visitFullShape,visitEndpointShape,sourceAxis,portIndex_val] using hy.trans hz.symm
  · have hy := congrArg (fun s => s.2.2.2.1) y.property
    have hz := congrArg (fun s => s.2.2.2.1) z.property
    simpa [visitFullShape,visitEndpointShape,sourceAxis] using hy.trans hz.symm

omit [(x : X) → Fintype (J x)] in
theorem targetAxis_constant (y z : Y) : targetAxis heads joint t y = targetAxis heads joint t z := by
  apply Prod.ext <;> apply Fin.ext
  · have hy := congrArg (fun s => s.2.2.1) y.property
    have hz := congrArg (fun s => s.2.2.1) z.property
    simpa [visitFullShape,visitEndpointShape,targetAxis,portIndex_val] using hy.trans hz.symm
  · have hy := congrArg (fun s => s.2.2.2.2) y.property
    have hz := congrArg (fun s => s.2.2.2.2) z.property
    simpa [visitFullShape,visitEndpointShape,targetAxis] using hy.trans hz.symm

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
