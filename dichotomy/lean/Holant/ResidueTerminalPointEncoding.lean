import Holant.ResidueTerminalRouteNames
import Holant.ResidueTerminalPointQuery
import Holant.MachineFibrePortEnds
import Holant.MachineFuseTransport

/-! The physical selection points use the same incidence, sector and
slot numbers as the executable terminal-point graph. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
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
  (heads : TerminalProjectors (l := l) model scan θ) (x : X)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "W" => (model x).model.scan.Selection

theorem routeFormalEnd_injective : Function.Injective (routeFormalEnd (model := model) x) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ same
  have port := congrArg (S x).formalIncidence same
  rw [routeFormalEnd_incidence,routeFormalEnd_incidence] at port
  change p = q at port
  subst q
  have slot := congrArg (S x).formalSlot same
  simp only [routeFormalEnd_slot] at slot
  have axis := (terminalHead model ⟨x,(Many.ends (G x) p).1⟩).distinct (congrArg Fin.val slot)
  have equal := ((model x).model.placement.viewed.rename p).axis.injective axis
  exact congrArg (Sigma.mk p) equal

def encodePoint (u : (W).Point) : Data.TerminalPoint S d d x :=
  (routeFormalEnd (model := model) x ⟨u.1,u.2.2⟩,
    heads.routeBlockNames x ⟨u.1,u.2.2⟩ u.2.1)

omit [(x : X) → Fintype (J x)] in
theorem encodePoint_injective : Function.Injective (heads.encodePoint x) := by
  rintro ⟨p,j,i⟩ ⟨q,k,h⟩ same
  have formal := routeFormalEnd_injective (model := model) x (congrArg Prod.fst same)
  have port := congrArg Sigma.fst formal
  change p = q at port
  subst q
  have slot : i = h := eq_of_heq (Sigma.mk.inj_iff.mp formal).2
  subst h
  have label := (heads.routeBlockNames x ⟨p,i⟩).injective (congrArg Prod.snd same)
  change j = k at label
  subst k
  rfl

omit [(x : X) → Fintype (J x)] in
theorem encodePoint_present (u : (W).Point) : heads.pointPresent x (heads.encodePoint x u) := by
  let formal : (W).Formal := ⟨u.1,u.2.2⟩
  let pin := Many.ends (G x)
  let head : Data.HeadRequest S := ⟨x,(pin formal.1).1⟩
  let rename := (model x).model.placement.viewed.rename formal.1
  let j : Cut.Used (heads.P head) := (heads.tag head).symm (rename.block u.2.1)
  have name : heads.routeBlockNames x formal u.2.1 = j.val := by
    change heads.blockNumber head (rename.block u.2.1) = j.val
    rw [← heads.blockNumber_tag head j]
    exact congrArg (heads.blockNumber head) ((heads.tag head).apply_symm_apply _).symm
  constructor
  · change heads.P ⟨x,(S x).formalWire (routeFormalEnd (model := model) x formal)⟩
      (heads.routeBlockNames x formal u.2.1) ≠ 0
    rw [routeFormalEnd_wire,name]
    exact j.property
  · let index := Pauli.Sites.Selection.matrixAlphabet D
    have live := heads.routeTable_live head j (rename.axis formal.2)
      (routeFormalEnd (model := model) x formal).2
    have matrix : heads.pointProjector x (heads.encodePoint x u) =
        (Oracle.Chart.oriented (routeFormalEnd (model := model) x formal).2
          (heads.routeTable x head.2 j.val (slotNumber (model := model) head (rename.axis formal.2)))).submatrix
            index index := by
      unfold pointProjector Data.routeProjector Data.formalSlotProjector encodePoint
      rw [routeFormalEnd_wire,routeFormalEnd_slot,name]
    intro zero
    apply live
    ext a b
    have entry := congrFun (congrFun zero (index.symm a)) (index.symm b)
    rw [matrix] at entry
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,Matrix.zero_apply] using entry

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private theorem formalEnd_ext (s : Data D) {n : ℕ} (u v : End (s.formalSize n))
    (incidence : s.formalIncidence u = s.formalIncidence v)
    (slot : s.formalSlot u = s.formalSlot v) : u = v := by
  have wireSide : (s.formalWire u,u.2) = (s.formalWire v,v.2) := by
    have e := congrArg s.pin incidence
    simpa only [Data.formalIncidence,Equiv.apply_symm_apply] using e
  have hw : s.formalWire u = s.formalWire v := congrArg Prod.fst wireSide
  have hs := congrArg Prod.snd wireSide
  have place : Data.PhysicalLayout.formalPlace s u.1 = Data.PhysicalLayout.formalPlace s v.1 :=
    Prod.ext hw slot
  exact Prod.ext ((Data.PhysicalLayout.formalPlaceEquiv s n).injective place) hs

omit [(x : X) → Fintype (J x)] in
/-- Every present numerical point comes from one actual physical slot
and its terminal block label. -/
theorem encodePoint_onto_present (p : Data.TerminalPoint S d d x) (present : heads.pointPresent x p) :
    ∃ u : (W).Point,heads.encodePoint x u = p := by
  let port := (S x).formalIncidence p.1
  let pin := Many.ends (G x)
  have pinEq : pin port = ((S x).formalWire p.1,p.1.2) := by
    exact (S x).pin.apply_symm_apply _
  have wire : (pin port).1 = (S x).formalWire p.1 := congrArg Prod.fst pinEq
  let head : Data.HeadRequest S := ⟨x,(pin port).1⟩
  have sector : heads.P head p.2 ≠ 0 := by
    change heads.P ⟨x,(pin port).1⟩ p.2 ≠ 0
    erw [wire]
    exact present.1
  let j : Cut.Used (heads.P head) := ⟨p.2,sector⟩
  have found : ∃ k : (terminalHead model head).U.L.I,
      slotNumber (model := model) head k = (S x).formalSlot p.1 := by
    by_contra absent
    have missing : ∀ k : (terminalHead model head).U.L.I,
        slotNumber (model := model) head k ≠ (S x).formalSlot p.1 := by simpa using absent
    have zero := heads.routeTable_absent head p.2 ((S x).formalSlot p.1) missing p.1.2
    apply present.2
    unfold pointProjector Data.routeProjector Data.formalSlotProjector
    rw [← wire,zero]
    rfl
  obtain ⟨k,number⟩ := found
  let rename := (model x).model.placement.viewed.rename port
  let slot := rename.axis.symm k
  let label := rename.block.symm (heads.tag head j)
  let formal : (W).Formal := ⟨port,slot⟩
  refine ⟨⟨port,label,slot⟩,Prod.ext ?_ ?_⟩
  · apply formalEnd_ext (S x)
    · exact routeFormalEnd_incidence (model := model) x formal
    · change (S x).formalSlot (routeFormalEnd (model := model) x formal) = _
      rw [routeFormalEnd_slot]
      change slotNumber (model := model) head (rename.axis (rename.axis.symm k)) = _
      exact (congrArg (slotNumber (model := model) head) (rename.axis.apply_symm_apply k)).trans number
  · change heads.blockNumber head (rename.block (rename.block.symm (heads.tag head j))) = p.2
    exact (congrArg (heads.blockNumber head) (rename.block.apply_symm_apply _)).trans (heads.blockNumber_tag head j)

omit [(x : X) → Fintype (J x)] in
theorem encodePoint_range (p : Data.TerminalPoint S d d x) :
    p ∈ Set.range (heads.encodePoint x) ↔ heads.pointPresent x p := by
  constructor
  · rintro ⟨u,rfl⟩
    exact heads.encodePoint_present x u
  · exact heads.encodePoint_onto_present x p

def presentPoints : (W).Point ≃ {p : Data.TerminalPoint S d d x // heads.pointPresent x p} :=
  Equiv.ofBijective (fun u => ⟨heads.encodePoint x u,heads.encodePoint_present x u⟩)
    ⟨fun u v h => heads.encodePoint_injective x (congrArg Subtype.val h),fun p => by
      obtain ⟨u,hu⟩ := heads.encodePoint_onto_present x p.val p.property
      exact ⟨u,Subtype.ext hu⟩⟩

omit [(x : X) → Fintype (J x)] in
/-- Once the numerical seed and edge tests have been identified with
the physical ones, reachability agrees on every actual point. -/
theorem point_closure_numbered
    (seed : Data.TerminalPoint S d d x → Prop)
    (step : Data.TerminalPoint S d d x → Data.TerminalPoint S d d x → Prop)
    (physicalSeed : (W).Point → Prop) (physicalStep : (W).Point → (W).Point → Prop)
    (start : ∀ u,seed (heads.encodePoint x u) ↔ physicalSeed u)
    (edge : ∀ u v,step (heads.encodePoint x u) (heads.encodePoint x v) ↔ physicalStep u v)
    (startPresent : ∀ p,seed p → heads.pointPresent x p)
    (targetPresent : ∀ p q,step p q → heads.pointPresent x q) (u : (W).Point) :
    Oracle.Propagation.closure seed step (heads.encodePoint x u) ↔
      Oracle.Propagation.closure physicalSeed physicalStep u := by
  let number : (W).Point ↪ Data.TerminalPoint S d d x := ⟨heads.encodePoint x,heads.encodePoint_injective x⟩
  apply Oracle.Propagation.closure_numbered number physicalSeed physicalStep seed step start edge
  · intro p hp
    exact (heads.encodePoint_range x p).mpr (startPresent p hp)
  · intro p q hpq
    exact (heads.encodePoint_range x q).mpr (targetPresent p q hpq)

end Holant.Oracle.Modular.TerminalProjectors
