import Holant.LocalPairedImage
import Holant.MachinePortProduct
import Holant.MachineScanCompute

/-! Uniform readout of the paired active projection on a live closed
network, starting with its actual computed local tables. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Oracle.Chart.Images Physical Matrix
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable {X : Type} {enc : X → Word} {S : X → Data D} {N : ℕ}

def portIndex (d : Data D) (v : d.W) (h : Fintype.card (d.I v) ≤ N) : d.I v ↪ Fin N where
  toFun j := ⟨((d.pos v).order j).val, ((d.pos v).order j).isLt.trans_le
    ((Book.length (fun _ : Unit => d.pos v) ()).le.trans h)⟩
  inj' := fun _ _ h => (d.pos v).order.injective (Fin.ext (congrArg (fun j : Fin N => j.val) h))

def fixedFlatten (d : Data D) (v : d.W) (i : d.I v) (h : Fintype.card (d.I v) ≤ N) :
    Matrix D (Fin N → D) d.K :=
  (localFlatten d.table v i).submatrix id fun t => t ∘ d.portIndex v h

omit [DecidableEq D] in
theorem fixedFlatten_range (d : Data D) (v : d.W) (i : d.I v)
    (h : Fintype.card (d.I v) ≤ N) :
    (d.fixedFlatten v i h).mulVecLin.range = (localFlatten d.table v i).mulVecLin.range := by
  have hs := (d.portIndex v h).injective.surjective_comp_right (γ := D)
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  congr 1
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t ∘ d.portIndex v h,rfl⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨z,hz⟩ := hs t
    exact ⟨z, congrArg (localFlatten d.table v i).col hz⟩

omit [DecidableEq D] [Nonempty D] in
private theorem fixedFlatten_read [NeZero N] (h : InputData enc S) {v : ∀ x, (S x).W}
    {i : ∀ x, (S x).I (v x)} (hv : Read enc (fun x => (S x).nodes) v)
    (hi : Read enc (fun x => (S x).pos (v x)) i) (b : ∀ x, Fintype.card ((S x).I (v x)) ≤ N) :
    MatRead enc (order S) (fun x => (S x).fixedFlatten (v x) (i x) (b x)) := by
  intro z t
  have ports := h.pos id v (.identity _) hv
  have ht : Read enc (fun x => (S x).localTable (v x))
      (fun x => t ∘ (S x).portIndex (v x) (b x)) := by
    apply Book.tabulate ports
    intro Y code r j hr hj
    have hj' := Book.listed (ports.read r hr) hj
    refine Book.fixed_read ((Unary.asFin (b := N) (f := fun y =>
      (S (r y)).portIndex (v (r y)) (b (r y)) (j y)) hj').map t)
  exact h.entries id v _ (.identity _) hv (update_read h hv hi (Builds.const _ ((Book.fixed D).name z)) ht)

/-- The square active projection is recovered on a requested wire by a
bounded search over field matrices, even when its ends lie at the same vertex. -/
theorem InputData.activeProjection (h : InputData enc S) {e : ∀ x, (S x).C}
    (he : Read enc (fun x => (S x).wires) e) {b : X → Bool} (hb : Tests enc b)
    (hl : ∀ x, (S x).live) (hc : ∀ x, Packed.Closed (Physical.pack (S x).pin (S x).table)) :
    ∃ P : ∀ x, Matrix D D (S x).K, MatRead enc (order S) P ∧ ∀ x,
      let a := (S x).pin.symm (e x,b x)
      let a' := (S x).pin.symm (e x,!(b x))
      Range (localFlatten (S x).table a.1 a.2) (P x) ∧
        Range (localFlatten (S x).table a'.1 a'.2) (P x)ᵀ := by
  obtain ⟨n,hn⟩ := h.bound
  have hN (x : X) (v : (S x).W) : Fintype.card ((S x).I v) ≤ n + 1 := (hn x v).trans (Nat.le_succ n)
  let a := fun x => (S x).pin.symm (e x,b x)
  let a' := fun x => (S x).pin.symm (e x,!(b x))
  let F := fun x => (S x).fixedFlatten (a x).1 (a x).2 (hN x (a x).1)
  let G := fun x => (S x).fixedFlatten (a' x).1 (a' x).2 (hN x (a' x).1)
  have hF : MatRead enc (order S) F :=
    fixedFlatten_read h (Book.first (h.readEnd he hb)) (Book.second (h.readEnd he hb)) _
  have hG : MatRead enc (order S) G :=
    fixedFlatten_read h (Book.first (h.readEnd he (hb.map (!·))))
      (Book.second (h.readEnd he (hb.map (!·)))) _
  have hloc (x : X) (s : Bool) :
      let q := (S x).pin.symm (e x,s)
      (localFlatten (S x).table q.1 q.2).mulVecLin.range =
        (Packed.flatten (e x,s) (Physical.pack (S x).pin (S x).table)).mulVecLin.range := by
    let q := (S x).pin.symm (e x,s)
    have r := (flatten_pack_range (S x).pin (hl x) q.1 q.2).symm
    rwa [Sigma.eta, Equiv.apply_symm_apply] at r
  have eF x : (F x).mulVecLin.range =
      (Packed.flatten (e x,b x) (Physical.pack (S x).pin (S x).table)).mulVecLin.range :=
    (fixedFlatten_range ..).trans (hloc x (b x))
  have eG x : (G x).mulVecLin.range =
      (Packed.flatten (e x,!(b x)) (Physical.pack (S x).pin (S x).table)).mulVecLin.range :=
    (fixedFlatten_range ..).trans (hloc x (!(b x)))
  have hpair (x : X) : ∃ P, Range (F x) P ∧ Range (G x) Pᵀ := by
    apply range_of_nondegenerate
    · intro v hv hz
      rw [eF x] at hv
      rw [vecMul_zero_iff, eG x, ← vecMul_zero_iff] at hz
      exact (hc x).paired_support _ _ hv hz
    · intro v hv hz
      rw [eG x] at hv
      rw [vecMul_zero_iff, eF x, ← vecMul_zero_iff] at hz
      revert hv hz
      generalize b x = s
      cases s <;> intro hv hz <;> exact (hc x).paired_support (e x) _ hv hz
  choose V hV using hpair
  obtain ⟨P,hP,hPV⟩ := Images.active_align h.ops hF hG
    (fun x => ⟨V x, (hV x).1.spans, (hV x).2.acts⟩)
  refine ⟨P,hP,fun x => ?_⟩
  have hp : P x = V x := align_unique (hV x).1 (hV x).2 (hPV x)
  rw [hp]
  exact ⟨Range.congr_image (hV x).1 (fixedFlatten_range ..),
    Range.congr_image (hV x).2 (fixedFlatten_range ..)⟩

end Holant.Channel.Filtration.Data
