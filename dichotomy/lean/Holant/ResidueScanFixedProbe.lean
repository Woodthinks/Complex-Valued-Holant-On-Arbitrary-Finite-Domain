import Holant.ResidueScanInstance

/-! Finite control over the label, selected local port, and padded cut
address leaves only fixed-arity matrix computations in a probe. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular
open Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Book Matrix Pauli.Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {origin : ∀ x,Fin (G x).edges × Bool}
  {out : X → Word}

local notation "S" => (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x))

omit [Nonempty D] in
theorem with_fixed_probe (input : Computes enc (fun x => Encoding.input (G x)))
    (data : Data.InputData enc S)
    (address : (Data.scanEnds S).Item false (fun _ => True) enc origin)
    (run : ∀ {Y : Type} (r : Y → X) (l : F.Label) (j : Fin (F.degree l)),
      ∀ h : ∀ y,(G (r y)).graph.label (((S (r y)).pin.symm (origin (r y))).1) = l,
      (∀ y, origin (r y) = (S (r y)).pin
        ⟨((S (r y)).pin.symm (origin (r y))).1,
          finCongr (congrArg F.degree (h y)).symm j⟩) →
      Builds false (fun _ => True) (enc ∘ r) (out ∘ r)) :
    Builds false (fun _ => True) enc out := by
  let v x := ((S x).pin.symm (origin x)).1
  let i x := ((S x).pin.symm (origin x)).2
  obtain ⟨hv,hi⟩ := data.scan_read_address address
  have label := Header.labelAt (G := G) (v := v) input hv
  apply label.casesOn
  intro l
  let Y := {x : X // (G x).graph.label (v x) = l}
  let r : Y → X := Subtype.val
  let port (y : Y) : Fin (F.degree l) := finCongr (congrArg F.degree y.property) (i (r y))
  by_cases hz : F.degree l = 0
  · change Builds false (fun _ => True) (enc ∘ r) (out ∘ r)
    have he : out ∘ r = (fun _ : Y => []) := funext fun y =>
      False.elim ((Nat.not_lt_zero (port y).val) ((port y).isLt.trans_eq hz))
    rw [he]
    exact Builds.const _ _
  let _ : NeZero (F.degree l) := ⟨hz⟩
  have hP : Tests (enc ∘ r) port := by
    exact Unary.asFin (f := port) (hi.read r (.identity _))
  apply hP.casesOn
  intro j
  let Z := {y : Y // port y = j}
  let s : Z → X := fun y => y.val.val
  refine run s l j (fun y => y.val.property) ?_
  intro y
  let p := (S (s y)).pin.symm (origin (s y))
  have hj : finCongr (congrArg F.degree y.val.property).symm j = p.2 :=
    (finCongr (congrArg F.degree y.val.property)).symm_apply_eq.mpr y.property.symm
  rw [hj]
  exact ((S (s y)).pin.apply_symm_apply (origin (s y))).symm

end Holant.Oracle.Modular
