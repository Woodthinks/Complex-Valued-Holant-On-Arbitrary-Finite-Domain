import Holant.ResidueTerminalSectorMask
import Holant.ResidueTerminalTraceMap
import Holant.ResidueTerminalRelabelled

/-! Recover the scalar residue in the numbered terminal basis. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer Descent
open Integral Many.Restart Pauli Pauli.Sites.Selection
open Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

def selectedTag (a : Head) :
    Fin (Data.TerminalAlphabet.labels heads.P a).length ≃ (terminalHead model a).U.J :=
  (Equiv.ofBijective (fun i : Fin (Data.TerminalAlphabet.labels heads.P a).length =>
    (⟨Data.TerminalAlphabet.select heads.P a i,Data.TerminalAlphabet.select_live heads.P a i⟩ : Cut.Used (heads.P a)))
    ⟨fun _ _ h => (Data.TerminalAlphabet.select heads.P a).injective (congrArg Subtype.val h),
      fun j => by
        obtain ⟨i,h⟩ := List.mem_iff_get.mp ((Data.TerminalAlphabet.mem_labels heads.P a j.val).mpr j.property)
        exact ⟨i,Subtype.ext h⟩⟩).trans (heads.tag a)

omit [(x : X) → Fintype (J x)] in
theorem sector_at_head (a : Head) (j : Cut.Used (heads.P a)) :
    let m := model a.1
    let g := m.gauge a.2
    (heads.P a j.val).map (θ a.1).toRingHom =
      g.val * Matrix.diagonal (fun x => if m.model.placement.plan.mask a.2 (heads.tag a j) x
        then 1 else 0) * g.inv := by
  let m := model a.1
  let ν := m.model.place
  let tag := heads.tag a j
  let mask := m.model.placement.plan.mask a.2 tag
  let Z : Matrix D D ν.A := Matrix.diagonal (fun x => if mask x then 1 else 0)
  obtain ⟨P,hP,eq⟩ := heads.scalar a j
  erw [m.playback.sector_mask a.2 tag] at hP
  have standard : Along ν (Matrix.diagonal (fun x => if mask x then 1 else 0))
      (Matrix.diagonal (fun x => if mask x then 1 else 0)) := by
    refine ⟨Z,?_,?_⟩
    · ext u v
      by_cases e : u = v
      · subst v
        by_cases h : mask u <;> simp [Z,h]
      · simp [Z,e]
    · ext u v
      by_cases e : u = v
      · subst v
        by_cases h : mask u <;> simp [Z,h]
      · simp [Z,e]
  rw [eq,Images.same_value hP standard]
  let r := headAt (Many.ends (G a.1)) a.2
  have hr : Physical.atVertex (Many.ends (G a.1)) m.gauge r.1 r.2 = m.gauge a.2 := by
    change (if ((Many.ends (G a.1)) r).2 then
      Triangular.flip ((m.gauge ((Many.ends (G a.1)) r).1)⁻¹) else
      m.gauge ((Many.ends (G a.1)) r).1) = m.gauge a.2
    rw [show Many.ends (G a.1) r = (a.2,false) from (Many.ends (G a.1)).apply_symm_apply _]
    rfl
  change (BasisMap.fromUnit (Physical.atVertex (Many.ends (G a.1)) m.gauge r.1 r.2)).push
    (Matrix.diagonal (fun x => if mask x then 1 else 0)) = _
  rw [hr]
  rfl

private theorem trace_from_input {D J Ω : Type} [Fintype D] [DecidableEq D] [Field J] [Field Ω]
    (s : Data D) {R : s.C → Type} {B : ∀ e,R e → Type} [∀ e j,Fintype (B e j)]
    (U : ∀ e j,Matrix D (B e j) J) (V : ∀ e j,Matrix (B e j) D J) (q : ∀ e,R e)
    {A : s.C → Type} (M : ∀ e,A e → D → Prop) (v : ∀ e,A e)
    (φ : s.K →+* J) (ψ : J →+* Ω) (ι : s.K →+* Ω)
    (comm : ∀ t,ψ (φ t) = ι t) (g : Physical.Group Ω s.C D)
    (h : Physical.Input Ω D s.I) {de : DecidableEq s.C}
    (orbit : Packed.lift ι (Physical.pack s.pin s.table) =
      @Packed.act Ω s.C D _ _ de _ _ g (Physical.pack s.pin h))
    (mask : ∀ c,(g c).inv * ((U c (q c) * V c (q c)).map ψ) * (g c).val =
      Matrix.diagonal (fun i => if M c (v c) i then 1 else 0)) :
    ψ (s.terminalSectorValue φ U V q) = Many.Local.labelledSum s.pin A M v h := by
  rw [s.terminalSectorValue_trace]
  have : de = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst de
  exact Packed.sectorTrace_in_gauge s.pin M v φ ψ ι comm _ g s.table h
    (de := fun a b => Classical.propDecidable (a = b)) orbit mask

omit [(x : X) → Fintype (J x)] in
theorem terminalSectorValue_book (orbit : ∀ x,(model x).BookOrbit)
    (frames : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P)
    (x : X) (q : ∀ a : (S x).C,Fin (Data.TerminalAlphabet.labels heads.P ⟨x,a⟩).length) :
    θ x ((S x).terminalSectorValue (algebraMap (K x) (J x))
      (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩) (fun a => Data.TerminalAlphabet.select heads.P ⟨x,a⟩ (q a))) =
    Many.Local.labelledSum (Many.ends (G x)) ((model x).model.scan.Selection.J ∘ headAt (Many.ends (G x)))
      (model x).model.placement.plan.mask (fun a => heads.selectedTag ⟨x,a⟩ (q a)) (model x).output := by
  let m := model x
  let label (a : (S x).C) : Cut.Used (heads.P ⟨x,a⟩) :=
    ⟨Data.TerminalAlphabet.select heads.P ⟨x,a⟩ (q a),Data.TerminalAlphabet.select_live heads.P ⟨x,a⟩ (q a)⟩
  refine trace_from_input (S x) (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩)
    (fun a => Data.TerminalAlphabet.select heads.P ⟨x,a⟩ (q a))
    (A := m.model.scan.Selection.J ∘ headAt (Many.ends (G x)))
    m.model.placement.plan.mask (fun a => heads.selectedTag ⟨x,a⟩ (q a))
    (algebraMap (K x) (J x)) (θ x).toRingHom (algebraMap (K x) (Ω x))
    (θ x).commutes m.gauge m.output
    (de := inferInstanceAs (DecidableEq (Fin (G x).edges))) (orbit x) ?_
  intro a
  have h := heads.sector_at_head ⟨x,a⟩ (label a)
  rw [frames.projection]
  change (m.gauge a).inv * ((heads.P ⟨x,a⟩ (label a).val).map (θ x).toRingHom) * (m.gauge a).val =
    Matrix.diagonal (fun i => if m.model.placement.plan.mask a (heads.tag ⟨x,a⟩ (label a)) i then 1 else 0)
  have e : (heads.P ⟨x,a⟩ (label a).val).map (θ x).toRingHom =
      (m.gauge a).val * Matrix.diagonal (fun i =>
        if m.model.placement.plan.mask a (heads.tag ⟨x,a⟩ (label a)) i then 1 else 0) * (m.gauge a).inv := h
  rw [e,Matrix.mul_assoc _ _ (m.gauge a).val,Matrix.mul_assoc _ _ (m.gauge a).val,
    (m.gauge a).inv_val,Matrix.mul_one,← Matrix.mul_assoc,(m.gauge a).inv_val,Matrix.one_mul]

omit [(x : X) → Fintype (J x)] in
theorem scalar_residue (orbit : ∀ x,(model x).BookOrbit)
    (frames : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P)
    (x : X) :
    let m := (model x).model
    let catalog := m.scan.Selection.catalog.relabel (headAt (Many.ends (G x)))
      (fun a => heads.selectedTag ⟨x,a⟩)
    ((catalog.family m.restart.valid).withPins.family).residue m.place.A.subtype m.place.reduce id
      (fun q => θ x ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩)
        (fun a => Data.TerminalAlphabet.select heads.P ⟨x,a⟩ (q a)))) := by
  have eq := funext fun q => heads.terminalSectorValue_book orbit frames x q
  dsimp only
  erw [eq]
  exact (model x).model.scalar_residue_relabelled (fun a => heads.selectedTag ⟨x,a⟩)

end Holant.Oracle.Modular.TerminalProjectors

namespace Holant.Oracle.Modular.TerminalProjectors
open Channel.Filtration Oracle.Chart Integral Many.Restart Pauli Pauli.Sites.Selection
open Oracle.Routing ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

def physicalCatalog :=
  (model x).model.scan.Selection.catalog.relabel (headAt (Many.ends (G x)))
    (fun a => heads.selectedTag ⟨x,a⟩)

variable {w n r : ℕ} {Q : Type} [Field Q] [DecidableEq Q] (bound : Fintype.card D ≤ w)
  (site : Oracle.Transfer.Site (Data.TerminalAlphabet.sort heads.P bound x) n (Fintype.card D) r Q)
  (lines : Oracle.Sorted (Routing.Alphabet w)) (guide : Oracle.Tour.Guide n (Fintype.card D))
  (π : Equiv.Perm (Fin r × Fin r)) (limited : site.Limited guide w)

local notation "Panel" => Oracle.Transfer.Site.panelRegrouped site lines guide π limited

omit [(x : X) → Fintype (J x)] in
theorem scalar_residue_on_panel (orbit : ∀ x,(model x).BookOrbit)
    (frames : SectorFrames ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst) heads.P)
    (line : Display.Catalog (model x).model.restart.pool (Panel).lineLetters)
    (preCatalog : Display.Catalog (model x).model.restart.pool (Panel).prefixLetters)
    {d a : ℕ} (j : Q →+* Ω x) (B : (Panel).choice → Option (Block (Panel).wire Q d a))
    (eval : ∀ q : (Panel).choice, j (Block.contraction (B q)) =
      θ x ((S x).terminalSectorValue (algebraMap (K x) (J x))
        (fun a => frames.U ⟨x,a⟩) (fun a => frames.V ⟨x,a⟩)
        (fun a => Data.TerminalAlphabet.select heads.P ⟨x,a⟩ (q a)))) :
    let m := (model x).model
    ((Panel).sharedFamily (heads.physicalCatalog x) line preCatalog m.restart.valid).residue
      m.place.A.subtype m.place.reduce (Layout.sorts (Panel).U.sort (Panel).V.sort (Panel).W.sort)
      (fun y => j (Block.contraction (B (Layout.physical y)))) := by
  let m := (model x).model
  refine (Panel).physical_residue (heads.physicalCatalog x) line preCatalog m.restart.valid
    m.place.A.subtype m.place.reduce (f := fun q => j (Block.contraction (B q))) ?_
  have eq := funext eval
  rw [eq]
  exact heads.scalar_residue orbit frames x

end Holant.Oracle.Modular.TerminalProjectors
