import Holant.ResidueScanMachineProbes

/-! Execute the ordered scan on the input tape for exactly the common
polynomial clock and certify the resulting pages. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace Holant.Oracle.Modular
open Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent Matrix
open Many.Restart Pauli Pauli.Sites.Scan EmpiricalScan.NormalModel.Playback
open scoped Classical Kronecker

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x))
local notation "d" => Fintype.card D
local notation "m" => Sites.budget (Fintype.card D) b

variable (model : ∀ x, EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
  (E := E) (z x).2)

omit [∀ x,IsAlgClosed (Ω x)] in
private theorem labels_at_ends (A : ∀ x,(Fin (G x).edges × Bool) → Matrix D D (K x))
    (q : ∀ x,(Fin (G x).edges × Bool) → Page d D (K x)) (x : X) :
    (model x).labelRows (A x) (q x) =
      (Page.ports (Data.scanEnds S) x).map (pageLabel model A q x) := by
  have h := Page.ports_rename (graphEndIndex (fun _ : Unit => G x))
    (fun _ : Unit => Many.ends (G x)) ()
  change (Page.ports (EvaluationModel.portsIndex (G := G x)) ()).map (Many.ends (G x)) =
    Page.ports (graphEndIndex (fun _ : Unit => G x)) () at h
  change _ = (Page.ports (graphEndIndex (fun _ : Unit => G x)) ()).map (pageLabel model A q x)
  rw [← h,List.map_map]
  simp [EvaluationModel.labelRows,EmpiricalScan.NormalModel.Playback.labelBatch,Page.labelAddresses,
    List.map_map,Function.comp_def,pageLabel]

omit [∀ x,IsAlgClosed (Ω x)] in
private theorem cuts_at_ends (A : ∀ x,(Fin (G x).edges × Bool) → Matrix D D (K x))
    (q : ∀ x,(Fin (G x).edges × Bool) → Page d D (K x)) (x : X) :
    (model x).cutRows (A x) (q x) =
      (Page.ports (Data.scanEnds S) x).flatMap
        (fun a => (List.ofFn (Fintype.equivFin (Page.CutAddress b d)).symm).map (pageCut model A q x a)) := by
  have h := Page.ports_rename (graphEndIndex (fun _ : Unit => G x))
    (fun _ : Unit => Many.ends (G x)) ()
  change (Page.ports (EvaluationModel.portsIndex (G := G x)) ()).map (Many.ends (G x)) =
    Page.ports (graphEndIndex (fun _ : Unit => G x)) () at h
  change _ = (Page.ports (graphEndIndex (fun _ : Unit => G x)) ()).flatMap _
  rw [← h,List.flatMap_map]
  simp only [EvaluationModel.cutRows,EmpiricalScan.NormalModel.Playback.cutBatch,Page.cutAddresses,
    List.map_map,List.map_flatMap,Function.comp_def]
  apply congrArg (fun f => (Page.ports (EvaluationModel.portsIndex (G := G x)) ()).flatMap f)
  funext a
  apply congrArg (fun f => (List.ofFn (Fintype.equivFin (Page.CutAddress b d)).symm).map f)
  funext i
  simp only [pageCut,Equiv.symm_apply_apply]
  rfl

structure TerminalScan where
  active : ∀ x,(Fin (G x).edges × Bool) → Matrix D D (K x)
  active_range : ∀ x a, let i := (S x).pin.symm a
    let j := (S x).pin.symm (a.1,!a.2)
    Images.Range (Physical.localFlatten (S x).table i.1 i.2) (active x a) ∧
      Images.Range (Physical.localFlatten (S x).table j.1 j.2) (active x a)ᵀ
  fieldPages : ∀ x,(Fin (G x).edges × Bool) → Page d D (K x)
  code : Tape enc (Page.stateName (Data.scanEnds S) e) fieldPages
  comparison : ∀ x, FramedRealizes (model x).model.place (algebraMap (K x) (Ω x))
    ((model x).playback.frame (model x).gauge) (model x).model.scan.terminal
    (EvaluationModel.numberedState (fieldPages x))

theorem scan_from_input (p : X → ℕ) [∀ x,Fact (p x).Prime] [∀ x,CharP (K x) (p x)]
    (input : Computes enc (fun x => Encoding.input (G x))) (data : Data.InputData enc S)
    (arity : ∀ l : F.Label,F.degree l ≤ b)
    (live : ∀ x,(S x).live) (closed : ∀ x,Packed.Closed (Physical.pack (S x).pin (S x).table)) :
    Nonempty (TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model) := by
  obtain ⟨A,initial,paired⟩ := data.scan_initial_paired d live closed
  let degree := (m).factorial
  let _ : NeZero degree := ⟨(Nat.factorial_pos m).ne'⟩
  let H x := FiniteField.Extension (K x) (p x) degree
  let _ (x : X) : Fintype (H x) := Fintype.ofFinite _
  have extDim (x : X) : Module.finrank (K x) (H x) = degree := FiniteField.finrank_extension _ _ _
  obtain ⟨l,readField⟩ := Extension.extend (K := K) (L := H) (e := e) p data.ops degree extDim
  let θ (x : X) : H x →ₐ[K x] Ω x := IsAlgClosed.lift
  have divides (x : X) : (m).factorial ∣ Module.finrank (K x) (H x) := by rw [extDim]
  let e₀ := Data.scanEnds S
  let count (x : X) := e₀.length x * Sites.scanLimit d
  have clock : Counts enc count := data.scanEnds_clock.mul (.const _ _)
  let lab (x : X) := (model x).labelRows (A x)
  let cut (x : X) := (model x).cutRows (A x)
  let start (x : X) := EvaluationModel.startPages (A x)
  have eq (x : X) (j : ℕ) : Page.priorityIterate lab cut start x j = (model x).pages (A x) j := by
    unfold Page.priorityIterate EvaluationModel.pages
    rfl
  have capacity (x : X) (j : ℕ) (_ : j ≤ count x) (a : Fin (G x).edges × Bool) :
      (Page.priorityIterate lab cut start x j a).count ≤ d := by
    rw [eq]
    obtain ⟨Y,_,hY⟩ := (model x).reachable (A x) (paired x) j
    have h := hY ((Many.ends (G x)).symm a)
    have count := h.count
    change ((model x).pages (A x) j (Many.ends (G x) ((Many.ends (G x)).symm a))).count = _ at count
    rw [(Many.ends (G x)).apply_symm_apply] at count
    exact count.le.trans (Y.slot _).U.capacity
  have labels {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ)
      (hr : Computes code (fun y => enc (r y)))
      (state : Tape code (fun y => Page.stateName e₀ e (r y))
        (fun y => (model (r y)).pages (A (r y)) (k y))) :
      Tape code (fun y => Tape.array (Page.Proposal.name e₀ e (r y)))
        (fun y => lab (r y) ((model (r y)).pages (A (r y)) (k y))) := by
    let Q y := (model (r y)).pages (A (r y)) (k y)
    have listed := Page.ports_tape (e₀.pull r) (data.scanEnds_clock.read r hr)
    refine (listed.map (f := fun y a => pageLabel (T := T) (G := G ∘ r) (ρ := fun y => ρ (r y)) (e := e.pull r) (i₀ := i₀) (z := fun y => z (r y)) (fun u₁ => model (r u₁)) (fun u₁ => A (r u₁)) Q y a)
      (fun {Z} {src} s a hs ha => ?_)).cong ?_
    · exact write_pageLabel (T := T) (G := G ∘ r ∘ s) (ρ := fun y => ρ (r (s y))) (e := e.pull (r ∘ s)) (i₀ := i₀) (z := fun y => z (r (s y)))
          (fun u₁ => model (r (s u₁))) (fun u₁ => A (r (s u₁))) (fun z => paired (r (s z)))
        ((readField.read r hr).read s hs) (fun u₁ => θ (r (s u₁))) (fun u₁ => divides (r (s u₁)))
        ((input.read r hr).read s hs) ((data.again r hr).again s hs)
        (fun u₁ => live (r (s u₁))) (fun u₁ => closed (r (s u₁))) (k ∘ s) ha.finite (state.read s hs)
    · exact fun y => (labels_at_ends model A (fun x => (model x).pages (A x) (k y)) (r y)).symm
  have cuts {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ)
      (hr : Computes code (fun y => enc (r y)))
      (state : Tape code (fun y => Page.stateName e₀ e (r y))
        (fun y => (model (r y)).pages (A (r y)) (k y)))
      (none : ∀ y, (lab (r y) ((model (r y)).pages (A (r y)) (k y))).find? Page.Proposal.enabled = none) :
      Tape code (fun y => Tape.array (Page.Proposal.name e₀ e (r y)))
        (fun y => cut (r y) ((model (r y)).pages (A (r y)) (k y))) := by
    let Q y := (model (r y)).pages (A (r y)) (k y)
    have listed := Page.ports_tape (e₀.pull r) (data.scanEnds_clock.read r hr)
    let roster := List.ofFn (Fintype.equivFin (Page.CutAddress b d)).symm
    refine (listed.flatMap (f := fun y a => roster.map (pageCut (T := T) (G := G ∘ r) (ρ := fun y => ρ (r y)) (e := e.pull r) (i₀ := i₀) (z := fun y => z (r y)) (fun u₁ => model (r u₁)) (fun u₁ => A (r u₁)) Q y a))
      (fun {Z} {src} s a hs ha => ?_)).cong ?_
    · have each (j : Page.CutAddress b d) :=
        write_pageCut (T := T) (G := G ∘ r ∘ s) (ρ := fun y => ρ (r (s y))) (e := e.pull (r ∘ s)) (i₀ := i₀) (z := fun y => z (r (s y)))
          (fun u₁ => model (r (s u₁))) (fun u₁ => A (r (s u₁))) (fun z => paired (r (s z)))
          ((input.read r hr).read s hs) ((data.again r hr).again s hs)
          (fun u₁ => live (r (s u₁))) (fun u₁ => closed (r (s u₁))) (k ∘ s) arity ha.finite j (state.read s hs) (fun u₁ => none (s u₁))
      have rows (l : List (Page.CutAddress b d)) : Tape src
          (fun z => Tape.array (Page.Proposal.name e₀ e (r (s z))))
          (fun w => l.map (pageCut (T := T) (G := G ∘ r) (ρ := fun y => ρ (r y)) (e := e.pull r) (i₀ := i₀) (z := fun y => z (r y)) (fun u₁ => model (r u₁)) (fun u₁ => A (r u₁)) Q (s w) (a w))) := by
        induction l with
        | nil => exact Tape.nil _ _
        | cons j l ih => exact (each j).cons ih
      exact rows roster
    · exact fun y => (cuts_at_ends model A (fun x => (model x).pages (A x) (k y)) (r y)).symm
  have liveRun := Page.state_priority_iterate_on_path lab cut initial data.scanEnds_clock
    data.ops.clock clock capacity
    (fun r k _ hr _ h => labels r k hr (h.cong (fun y => eq (r y) (k y))))
    (fun r k _ hr _ h none => cuts r k hr (h.cong (fun y => eq (r y) (k y))) (by
      intro y
      exact none y))
  refine ⟨⟨A,paired,fun x => (model x).pages (A x) (count x),
    liveRun.cong (fun x => eq x (count x)),fun x => ?_⟩⟩
  exact (model x).pages_terminal (A x) (paired x)

end Holant.Oracle.Modular
