import Holant.ResidueScanFixedProbe

/-! Arithmetic compilation of the label and cut probes on the same
physical addresses that occur in the graph's page tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section

namespace Holant.Oracle.Modular
open Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent Matrix
open Many.Restart Pauli Pauli.Sites.Scan
open scoped Classical Kronecker

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x))
local notation "d" => Fintype.card D
local notation "m" => Sites.budget (Fintype.card D) b

variable (model : ∀ x, EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
  (E := E) (z x).2)
variable (A : ∀ x,(Fin (G x).edges × Bool) → Matrix D D (K x))
  (paired : ∀ x a, let r := ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin.symm a
    let s := ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin.symm (a.1,!a.2)
    Images.Range (Physical.localFlatten ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).table r.1 r.2) (A x a) ∧
      Images.Range (Physical.localFlatten ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).table s.1 s.2) (A x a)ᵀ)

abbrev localPages (q : ∀ x,(Fin (G x).edges × Bool) → Page d D (K x)) (x : X) :=
  EvaluationModel.numberedState (q x)

def pageLabel (q : ∀ x,(Fin (G x).edges × Bool) → Page d D (K x)) (x : X) (o : Fin (G x).edges × Bool) :
    Page.Proposal (Fin (G x).edges × Bool) D (K x) d :=
  let r := (Many.ends (G x)).symm o
  (numericLabel (Ω := Ω x) (n := m) (model x).model.restart.sites.σ
    (localPages q x) (z x).2 (EvaluationModel.portActive (A x)) r).relabel (Many.ends (G x))

def pageCut (q : ∀ x,(Fin (G x).edges × Bool) → Page d D (K x)) (x : X) (o : Fin (G x).edges × Bool)
    (j : Page.CutAddress b d) : Page.Proposal (Fin (G x).edges × Bool) D (K x) d :=
  let r := (Many.ends (G x)).symm o
  (EmpiricalScan.NormalModel.Playback.cutQuery (n := (model x).model) (z x).2
    (EvaluationModel.portActive (A x)) (localPages q x) (r,Option.some j)).relabel (Many.ends (G x))

private theorem port_opposite (x : X) (a : Fin (G x).edges × Bool) :
    Many.ends (G x) ((model x).model.restart.sites.σ ((Many.ends (G x)).symm a)) =
      (a.1,!a.2) := by
  have h : Many.ends (G x) ((model x).model.restart.sites.σ ((Many.ends (G x)).symm a)) =
      ((Many.ends (G x) ((Many.ends (G x)).symm a)).1,
        !(Many.ends (G x) ((Many.ends (G x)).symm a)).2) :=
    Many.Local.apply_other (Many.ends (G x)) _
  simpa only [Equiv.apply_symm_apply] using h

private theorem label_transport {k l : Type} [Field k] [Field l] [Algebra k l]
    {n a : ℕ} (h : n = a) (j : Fin a)
    (f : (Fin n → D) → k) (Q : Fin n → Page d D k) (P : Matrix D D k)
    {C : Page.Copy D k}
    (cert : Nonempty (LabelData m (Change.readOne (fun _ : Fin n => D) (finCongr h.symm j)) l
      (BasisMap.vertexGate (fun i => (Q i).copy)) f P C)) :
    Nonempty (LabelData m (Change.readOne (fun _ : Fin a => D) j) l
      (BasisMap.vertexGate (fun i => (Q (finCongr h.symm i)).mask []))
      (fun v => f (v ∘ finCongr h)) P C) := by
  subst a
  have castEq : finCongr (Eq.refl n).symm j = j := by simp
  rw [castEq] at cert
  simpa only [finCongr_refl,Equiv.refl_apply,Equiv.refl_symm,Equiv.coe_refl,Function.comp_id,
    Page.mask,List.map_nil,List.prod_nil,Matrix.one_mul] using cert

private theorem cut_transport {k : Type} [Field k] {n a : ℕ} (h : n = a) (i : Fin a)
    (j : Fin d) (ms : Fin a → List (Fin d))
    (f : (Fin n → D) → k) (Q : Fin n → Page d D k) (P : Matrix D D k)
    {C : Page.Copy D k}
    (cert : Observed d (Purify.array (Change.readOne (fun _ : Fin n => D) (finCongr h.symm i))
      (BasisMap.vertexGate (fun k => (Q k).copy))
      (BasisMap.vertexGate fun k => (Q k).mask (if k = finCongr h.symm i then [j] else []))
      (BasisMap.vertexGate fun k => (Q k).mask (ms (finCongr h k))) f) P C) :
    Observed d (Purify.array (Change.readOne (fun _ : Fin a => D) i)
      (BasisMap.vertexGate (fun k => (Q (finCongr h.symm k)).mask []))
      (BasisMap.vertexGate fun k => (Q (finCongr h.symm k)).mask (if k = i then [j] else []))
      (BasisMap.vertexGate fun k => (Q (finCongr h.symm k)).mask (ms k))
      (fun word => f (word ∘ finCongr h))) P C := by
  subst a
  have castEq : finCongr (Eq.refl n).symm i = i := by simp
  rw [castEq] at cert
  simpa only [finCongr_refl,Equiv.refl_apply,Equiv.refl_symm,Equiv.coe_refl,Function.comp_id,
    Page.mask,List.map_nil,List.prod_nil,Matrix.one_mul] using cert

variable {J : X → Type} [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {jindex : Index J}
  (extension : Extension.Indexed enc e jindex) (θ : ∀ x,J x →ₐ[K x] Ω x)
  (degree : ∀ x,(Sites.budget (Fintype.card D) b).factorial ∣ Module.finrank (K x) (J x))
  (input : Computes enc (fun x => Encoding.input (G x))) (data : Data.InputData enc (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)))
  (live : ∀ x,((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).live) (closed : ∀ x,Packed.Closed (Physical.pack ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).table))
  (k : X → ℕ)

include extension θ degree input data live closed paired in
theorem write_pageLabel {origin : ∀ x,Fin (G x).edges × Bool}
    (address : (Data.scanEnds S).Item false (fun _ => True) enc origin)
    (pages : Tape enc (Page.stateName (Data.scanEnds S) e) (fun x => (model x).pages (A x) (k x))) :
    Tape enc (Page.Proposal.name (Data.scanEnds S) e)
      (fun x => pageLabel model A (fun x => (model x).pages (A x) (k x)) x (origin x)) := by
  let Q x := (model x).pages (A x) (k x)
  apply with_fixed_probe input data address
  intro Y r l j hl haddr
  let v y := ((S (r y)).pin.symm (origin (r y))).1
  let arity y := congrArg F.degree (hl y)
  let _ : Nonempty (Fin (F.degree l)) := ⟨j⟩
  have addr := address.read r (.identity _)
  have book := data.again r (.identity _)
  have vread := (book.scan_read_address addr).1
  let actual (y : Y) := (model (r y))
  let a y := origin (r y)
  let cand (y : Y) := Page.computedLabel (Ω := Ω (r y)) m
    (((S (r y)).pin.symm (a y)).2)
    (copyInput (localPages Q (r y)) (v y)) ((S (r y)).table (v y)) (A (r y) (a y))
  have cert (y : Y) : Nonempty (LabelData m (Change.readOne (fun _ : Fin (F.degree l) => D) j)
      (Ω (r y)) (probeArray (T := T) (G := G ∘ r) (ρ := fun y => ρ (r y)) (e := e.pull r) (i₀ := i₀) (z := fun y => z (r y)) (q := fun y => Q (r y)) arity (fun _ => []) y) (probeKet (T := T) (G := G ∘ r) (ρ := fun y => ρ (r y)) (e := e.pull r) (i₀ := i₀) (z := fun y => z (r y)) arity y)
      (A (r y) (a y)) (cand y)) := by
    let x := r y
    let s := (Many.ends (G x)).symm (origin x)
    let mm := model x
    let active := EvaluationModel.portActive (A x)
    obtain ⟨W,checked,hW⟩ := mm.reachable (A x) (paired x) (k x)
    obtain ⟨R,hR,eq⟩ := mm.playback.label_cert (K := K x) mm.gauge (z x).2 mm.scaleLive mm.input active
      (mm.initial_reads (A x) (paired x)) checked hW s
    have eqM := Page.computedLabel_spec hR
    have hi : s.2 = finCongr (arity y).symm j := by
      apply eq_of_heq
      exact (Sigma.mk.inj ((Many.ends (G x)).injective
        (((Many.ends (G x)).apply_symm_apply _).trans (haddr y)))).2
    have ha : active s = A x (a y) := congrArg (A x) ((Many.ends (G x)).apply_symm_apply _)
    rw [ha] at hR eqM
    have hc : cand y = R.copy := eqM
    rw [← hc,hi] at hR
    exact label_transport (D := D) (k := K x) (l := Ω x) (b := b) (C := cand y)
      (arity y) j ((S x).table (v y)) (fun t => localPages Q x ⟨v y,t⟩) (A x (a y)) hR
  have result := compile_label_at («m» := m) (M := cand) (T := T) (G := G ∘ r) (ρ := fun y => ρ (r y)) (e := e.pull r) (i₀ := i₀) (z := fun y => z (r y)) (q := fun y => Q (r y)) book vread arity j haddr (pages.read r (.identity _)) addr
    (fun y => A (r y)) (fun u₁ => live (r u₁)) (fun u₁ => closed (r u₁)) (fun y => paired (r y))
    (extension.read r (.identity _)) (fun u₁ => θ (r u₁)) (fun u₁ => degree (r u₁)) cert
  refine result.cong (fun y => ?_)
  simp only [Page.labelProposal,pageLabel,numericLabel,Page.Proposal.relabel,
    EvaluationModel.portActive,localPages,EvaluationModel.numberedState,Function.comp_apply,
    Equiv.apply_symm_apply,port_opposite model]
  rfl

private theorem mask_cast {x y : ℕ} (h : x = y) (hx : Fintype.card (Fin x) ≤ b)
    (hy : Fintype.card (Fin y) ≤ b) (i : Fin x) :
    Fin.castLEEmb hx (Fintype.equivFin (Fin x) i) =
      Fin.castLEEmb hy (Fintype.equivFin (Fin y) (finCongr h i)) := by
  subst y
  rfl

include input data live closed paired in
theorem write_pageCut (arityBound : ∀ l : F.Label,F.degree l ≤ b) {origin : ∀ x,Fin (G x).edges × Bool}
    (address : (Data.scanEnds S).Item false (fun _ => True) enc origin)
    (j : Page.CutAddress b d)
    (pages : Tape enc (Page.stateName (Data.scanEnds S) e) (fun x => (model x).pages (A x) (k x)))
    (none : ∀ x, ((model x).labelRows (A x) ((model x).pages (A x) (k x))).find?
      Page.Proposal.enabled = none) :
    Tape enc (Page.Proposal.name (Data.scanEnds S) e)
      (fun x => pageCut model A (fun x => (model x).pages (A x) (k x)) x (origin x) j) := by
  let Q x := (model x).pages (A x) (k x)
  apply with_fixed_probe input data address
  intro Y r l i hl haddr
  let v y := ((S (r y)).pin.symm (origin (r y))).1
  let arity y := congrArg F.degree (hl y)
  let _ : Nonempty (Fin (F.degree l)) := ⟨i⟩
  let p₀ : Fin (F.degree l) ↪ Fin b := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_fin] using arityBound l))
  let mask (i : Fin (F.degree l)) := (List.finRange d).filter fun k => decide ((p₀ i,k) ∈ j.2)
  let point (x : X) := (Many.ends (G x)).symm (origin x)
  let port x := ((model x).model.restart.scanLayout (model x).model.scan.arity).port
  have names (y : Y) (t : Fin (F.degree l)) :
      port (r y) (v y) (finCongr (arity y).symm t) = p₀ t :=
    (mask_cast (arity y).symm (by simpa only [Fintype.card_fin] using arityBound l)
      (by simpa only [Fintype.card_fin] using arityBound ((G (r y)).graph.label (v y))) t).symm
  have selected (y : Y) : (point (r y)).2 = finCongr (arity y).symm i :=
    eq_of_heq (Sigma.mk.inj ((Many.ends (G (r y))).injective
      (((Many.ends (G (r y))).apply_symm_apply _).trans (haddr y)))).2
  have addr := address.read r (.identity _)
  have book := data.again r (.identity _)
  have vread := (book.scan_read_address addr).1
  have table := pages.read r (.identity _)
  have present := Page.state_entry (e := e.pull r) (q := fun y => Q (r y)) table addr
  let good (y : Y) := j.1.val < (Q (r y) (origin (r y))).count ∧ (p₀ i,j.1) ∉ j.2
  have hg : Tests (enc ∘ r) good :=
    ((Unary.const _ j.1.val).lt (Page.read_count present)).and (Known.const _ _)
  have guard (y : Y) : validCut (port (r y)) (localPages Q (r y)) (point (r y)) j.1 j.2 ↔ good y := by
    unfold validCut good
    rw [selected y]
    have name : port (r y) (point (r y)).1 (finCongr (arity y).symm i) = p₀ i := names y i
    rw [name]
    simp only [localPages,EvaluationModel.numberedState,Function.comp_apply,point,Equiv.apply_symm_apply]
  apply hg.casesOn
  intro h
  let Z := {y : Y // good y = h}
  let s : Z → Y := Subtype.val
  let u : Z → X := r ∘ s
  have aZ := addr.read s (.identity _)
  have tZ := table.read s (.identity _)
  by_cases on : h
  · have goodZ (x : Z) : good (s x) := x.property.symm ▸ on
    let a x := origin (u x)
    let trial (x : Z) :=
      let g := u x
      let p := point g
      Page.computedCut d p.2 (copyInput (localPages Q g) p.1)
        (singleInput (localPages Q g) p j.1) (maskInput (port g) (localPages Q g) p.1 j.2)
        ((S g).table p.1) (A g (a x))
    have cert (x : Z) :
        Observed d (Purify.array (Change.readOne (fun _ : Fin (F.degree l) => D) i)
          (probeArray (T := T) (G := G ∘ u) (ρ := fun y => ρ (u y)) (e := e.pull u) (i₀ := i₀) (z := fun y => z (u y)) (q := fun x => Q (u x)) (fun u₁ => arity (s u₁)) (fun _ => []) x)
          (probeArray (T := T) (G := G ∘ u) (ρ := fun y => ρ (u y)) (e := e.pull u) (i₀ := i₀) (z := fun y => z (u y)) (q := fun x => Q (u x)) (fun u₁ => arity (s u₁)) (fun g => if g = i then [j.1] else []) x)
          (probeArray (T := T) (G := G ∘ u) (ρ := fun y => ρ (u y)) (e := e.pull u) (i₀ := i₀) (z := fun y => z (u y)) (q := fun x => Q (u x)) (fun u₁ => arity (s u₁)) mask x) (probeKet (T := T) (G := G ∘ u) (ρ := fun y => ρ (u y)) (e := e.pull u) (i₀ := i₀) (z := fun y => z (u y)) (fun u₁ => arity (s u₁)) x))
          (A (u x) (a x)) (trial x) := by
      let g := u x
      let mm := model g
      let active := EvaluationModel.portActive (A g)
      obtain ⟨W,checked,hW⟩ := mm.reachable (A g) (paired g) (k g)
      have hn := none g
      unfold EvaluationModel.labelRows at hn
      rw [List.find?_map,Option.map_eq_none_iff] at hn
      have full := mm.playback.full_of_absent_labels (K := K g) mm.gauge (z g).2 mm.scaleLive mm.input active
        (mm.initial_reads (A g) (paired g)) (EvaluationModel.portsIndex (G := G g)) checked hW hn
      let ha := Sites.Observes.gather mm.model.restart.sites
        (Sites.Selection.filteredAt mm.model.scan.r mm.model.scan.w) m (spectra D b) (ReplayOp.position D)
      obtain ⟨L₀⟩ := Sites.Scan.ledger mm.model.restart.valid mm.model.scan.prepared ha checked full
      have read := mm.playback.cut_observed (K := K g) mm.gauge (z g).2 mm.scaleLive mm.input active
        (mm.initial_reads (A g) (paired g)) (EvaluationModel.portsIndex (G := G g)) checked hW full L₀
        (point g) j.1 j.2 ((guard (s x)).mpr (goodZ x))
      have mask_eq (k : Fin (F.degree ((G g).graph.label (v (s x))))) :
          ((List.finRange d).filter fun r => decide ((port g (v (s x)) k,r) ∈ j.2)) =
          mask (finCongr (arity (s x)) k) := by
        have hport := names (s x) (finCongr (arity (s x)) k)
        have inv : finCongr (arity (s x)).symm (finCongr (arity (s x)) k) = k :=
          Fin.ext rfl
        rw [inv] at hport
        unfold mask
        rw [show port g (v (s x)) k = _ from hport]
      have picked : active (point g) = A g (a x) :=
        congrArg (A g) ((Many.ends (G g)).apply_symm_apply (origin g))
      dsimp only at read
      rw [picked] at read
      change Observed d (Purify.array
        (Change.readOne (fun _ : Fin (F.degree ((G g).graph.label (v (s x)))) => D) (point g).2)
        (copyInput (localPages Q g) (v (s x)))
        (singleInput (localPages Q g) (point g) j.1)
        (maskInput (port g) (localPages Q g) (v (s x)) j.2)
        ((S g).table (v (s x)))) (A g (a x)) (trial x) at read
      have hpoint : (point g).2 = finCongr (arity (s x)).symm i := selected (s x)
      let cells (t : Fin (F.degree ((G g).graph.label (v (s x))))) := localPages Q g ⟨v (s x),t⟩
      have one : singleInput (localPages Q g) (point g) j.1 =
          BasisMap.vertexGate (fun t => (cells t).mask
            (if t = finCongr (arity (s x)).symm i then [j.1] else [])) := by
        unfold singleInput
        apply congrArg
        funext t
        rw [hpoint]
        split <;> first | rfl | (split <;> first | rfl | contradiction)
      have multiple : maskInput (port g) (localPages Q g) (v (s x)) j.2 =
          BasisMap.vertexGate (fun t => (cells t).mask (mask (finCongr (arity (s x)) t))) := by
        unfold maskInput
        apply congrArg
        funext t
        exact congrArg (cells t).mask (mask_eq t)
      rw [one,multiple,hpoint] at read
      exact cut_transport (D := D) (k := K g) (C := trial x)
        (arity (s x)) i j.1 mask ((S g).table (v (s x))) cells (A g (a x)) read
    have code := compile_cut_at (M := trial) (T := T) (G := G ∘ u) (ρ := fun y => ρ (u y)) (e := e.pull u) (i₀ := i₀) (z := fun y => z (u y)) (q := fun y => Q (u y)) (book.again s (.identity _)) (vread.read s (.identity _))
      (fun u₁ => arity (s u₁)) i (fun x => haddr (s x)) tZ aZ (fun x => A (u x)) (fun u₁ => live (u u₁))
      (fun u₁ => closed (u u₁)) (fun x => paired (u x)) j.1 mask cert
    refine code.cong (fun x => ?_)
    simp only [pageCut,EmpiricalScan.NormalModel.Playback.cutQuery,numericCut]
    split
    · simp only [Page.cutProposal,Page.Proposal.relabel,port_opposite model,
        localPages,EvaluationModel.numberedState,Function.comp_apply,EvaluationModel.portActive,
        Equiv.apply_symm_apply]
      rfl
    · rename_i hn
      exact (hn ((guard (s x)).mpr (goodZ x))).elim
  · have badZ (x : Z) : ¬ good (s x) := x.property.symm ▸ on
    have code := Page.Proposal.encode
      (fun x : Z => ⟨false,origin (u x),((origin (u x)).1,!(origin (u x)).2),Q (u x) (origin (u x))⟩)
      (Known.const _ false) aZ (Data.InputData.scan_opposite aZ) (Page.state_entry (e := e.pull u) (q := fun y => Q (u y)) tZ aZ)
    refine code.cong (fun x => ?_)
    simp only [pageCut,EmpiricalScan.NormalModel.Playback.cutQuery,numericCut]
    split
    · rename_i hh
      exact (badZ x ((guard (s x)).mp hh)).elim
    · simp only [Page.Proposal.relabel,port_opposite model,localPages,
        EvaluationModel.numberedState,Function.comp_apply,Equiv.apply_symm_apply]
      rfl

end Holant.Oracle.Modular
