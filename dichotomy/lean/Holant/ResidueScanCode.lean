import Holant.ResidueScanRun
import Holant.MachineScanInputTape
import Holant.MachineObserve

/-! Compile a probe at a fixed degree and a fixed local port. The outer
sweep only supplies these finite branch values after reading the graph. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular
open Integral Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Book Matrix Pauli.Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K H Ω : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (H x)] [∀ x,Fintype (H x)] [∀ x,Algebra (K x) (H x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  {ρ : ∀ x, AdjoinRoot T.poly →+* K x} {e : Index K} {l : Index H} {i₀ : D}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word}
  {a d b m : ℕ} {v : ∀ x,Fin (G x).vertices}
  {origin : ∀ x,Fin (G x).edges × Bool}

local notation "S" => (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x))

variable (data : Data.InputData enc (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)))
  (hv : Read enc (fun x => ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).nodes) v)
  (arity : ∀ x,F.degree ((G x).graph.label (v x)) = a)
  (focus : Fin a)
  (orig : ∀ x, origin x = ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin ⟨v x,(finCongr (arity x).symm) focus⟩)
  {q : ∀ x, (((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).C × Bool) → Page d D (K x)}
  (pages : Tape enc (Page.stateName (Data.scanEnds (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x))) e) q)
  (where_ : (Data.scanEnds (fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x))).Item false (fun _ => True) enc origin)
  (P : ∀ x, (((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).C × Bool) → Matrix D D (K x))
  (live : ∀ x,((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).live) (closed : ∀ x,Packed.Closed (Physical.pack ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).table))
  (paired : ∀ x a, let r := ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin.symm a
    let s := ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).pin.symm (a.1,!a.2)
    Images.Range (Physical.localFlatten ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).table r.1 r.2) (P x a) ∧
      Images.Range (Physical.localFlatten ((fun x : X => Data.loadState (start T (ρ x) (Oracle.Index.slot e x) i₀ (G x)) (z x)) x).table s.1 s.2) (P x a)ᵀ)

omit [Fintype D] [Nonempty D] in
private theorem read_fixed_port (j : Fin a) :
    Read enc (fun x => (S x).pos (v x)) (fun x => (finCongr (arity x).symm) j) := by
  change Computes enc (fun _ => Encoding.unary j.val)
  exact .const _ _

abbrev probeKet (x : X) : (Fin a → D) → K x :=
  fun t => (S x).table (v x) (t ∘ (finCongr (arity x).symm).symm)

abbrev probeArray (ls : Fin a → List (Fin d)) (x : X) : Page.Copy (Fin a → D) (K x) :=
  BasisMap.vertexGate fun j : Fin a => (q x ((S x).pin ⟨v x,finCongr (arity x).symm j⟩)).mask (ls j)

private theorem read_mask_chosen {Y E : Type} [Fintype E] [de : DecidableEq E]
    {L : Y → Type} [∀ y,Field (L y)] {c : Y → Word} {ix : Index L}
    {s : ∀ y,Page d E (L y)} (read : Tape c (Page.name ix) s)
    (ops : ix.RingOps false (fun _ => True) c) (ls : List (Fin d)) :
    MatRead c ix (fun y => (s y).mask ls) := by
  have eq : de = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst de
  exact Page.read_mask read ops ls

include data hv where_ orig pages live closed paired in
theorem compile_label_at [Nonempty (Fin a)] (ext : Extension.Indexed enc e l)
    (θ : ∀ x,H x →ₐ[K x] Ω x) (degree : ∀ x,m.factorial ∣ Module.finrank (K x) (H x))
    {M : ∀ x, Page.Copy D (K x)}
    (cert : ∀ x, Nonempty (LabelData m (readOne (fun _ : Fin a => D) focus) (Ω x)
      (probeArray (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity (q := q) (fun _ => []) x)
      (probeKet (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity x) (P x (origin x)) (M x))) :
    Tape enc (Page.Proposal.name (Data.scanEnds S) e)
      (Page.labelProposal (fun x => q x (origin x)) origin (fun x => ((origin x).1,!(origin x).2)) M) := by
  have port := read_fixed_port (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (enc:=enc) arity
  have hP := data.scan_active_at live closed paired hv (port focus)
  have active : MatRead enc e (fun x => P x (origin x)) := fun i j =>
    (hP i j).cong (fun x => congrArg (fun p => P x p i j) (orig x).symm)
  have copy : MatRead enc e (probeArray (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity (q := q) (fun _ => [])) :=
    Page.read_vertexGate data.ops (fun i => read_mask_chosen (data.scan_page_at pages hv (port i)) data.ops [])
  have ket := data.scan_vertex_ket hv (fun x => finCongr (arity x).symm) port
  change ∀ j, e.Val enc (fun x => probeKet (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity x j) at ket
  exact Page.compile_label (readOne (fun _ : Fin a => D) focus) (Page.state_entry pages where_) where_
    (Data.InputData.scan_opposite where_) ext θ degree copy ket active cert

include data hv where_ orig pages live closed paired in
theorem compile_cut_at [Nonempty (Fin a)] (j : Fin d) (mask : Fin a → List (Fin d))
    {M : ∀ x,Page.Copy D (K x)}
    (cert : ∀ x, Observed d (Purify.array (readOne (fun _ : Fin a => D) focus)
      (probeArray (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity (q := q) (fun _ => []) x)
      (probeArray (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity (q := q) (fun i => if i = focus then [j] else []) x)
      (probeArray (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity (q := q) mask x) (probeKet (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity x)) (P x (origin x)) (M x)) :
    Tape enc (Page.Proposal.name (Data.scanEnds S) e)
      (Page.cutProposal (fun x => q x (origin x)) origin (fun x => ((origin x).1,!(origin x).2))
        (fun _ => j) M) := by
  have port := read_fixed_port (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (enc:=enc) arity
  have hP := data.scan_active_at live closed paired hv (port focus)
  have active : MatRead enc e (fun x => P x (origin x)) := fun i j =>
    (hP i j).cong (fun x => congrArg (fun p => P x p i j) (orig x).symm)
  let W := readOne (fun _ : Fin a => D) focus
  have read : ∀ ls : Fin a → List (Fin d), MatRead enc e (probeArray (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity (q := q) ls) :=
    fun ls => Page.read_vertexGate data.ops (fun i => read_mask_chosen (data.scan_page_at pages hv (port i)) data.ops (ls i))
  have ket := data.scan_vertex_ket hv (fun x => finCongr (arity x).symm) port
  change ∀ j, e.Val enc (fun x => probeKet (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) arity x j) at ket
  exact Page.compile_cut W (Page.state_entry pages where_) where_ (Data.InputData.scan_opposite where_)
    data.ops (read fun _ => []) (read fun i => if i = focus then [j] else []) (read mask) ket active cert (.const _ j.val)

end Holant.Oracle.Modular
