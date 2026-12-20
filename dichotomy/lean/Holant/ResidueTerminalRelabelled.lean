import Holant.ResidueBookedEvaluation
import Holant.PackedTerminalTrace
import Holant.ScalarEmpiricalResidue
import Holant.ResidueTerminalAlphabet
import Holant.ClassicalRouteCatalogTransport
import Holant.MachineRouteRegroupedSupport

/-! Scalar residues are preserved by labelling the wire sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open ClassicalSum Many.Local
open Matrix Channel Cook.Directed Conditional Change Assembly
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {C D O k V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [CommRing O] [Field k] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] [DecidableEq V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (pin : (Σ v,I v) ≃ C × Bool) (s : C → Σ v,I v) {J : C → Type} [∀ c,Fintype (J c)]
  (name : ∀ c,J c ≃ W.J (s c)) (φ : O →+* ℂ) (ρ : O →+* k)

theorem labelled_residue_relabelled (H : Physical S) (Q : ∀ v,I v → Placement C D D)
    (ht : Tied pin (fun c => N.position (s c)) Q)
    (f : ∀ v,(I v → D) → ℂ) (hf : ∀ v,Available (Q v) S (f v))
    (U : Many.Group C D) (M : ∀ c,W.J (s c) → D → Prop)
    [∀ c j x, Decidable (M c j x)]
    (hu : ∀ c j,(U c).val * (W.item (s c)).E j * (U c).inv =
      Matrix.diagonal (fun x => if M c j x then 1 else 0))
    (a : ∀ v,(I v → D) → O) (ha : ∀ v x,φ (a v x) = act pin U f v x) :
    ((((W.catalog.relabel s name).family H).withPins.family)).residue φ ρ id
      (fun y => labelledSum pin (W.J ∘ s) M (fun c => name c (y c)) (fun v x => ρ (a v x))) := by
  refine ⟨fun y => labelledSum pin (W.J ∘ s) M (fun c => name c (y c)) a,?_,?_⟩
  · have pair := W.spectral_paired pin s Q f H ht hf
    let zz : C ⊕ C → C := Sum.elim id id
    let split (v : Tuple W.J (s ∘ zz)) : Tuple W.J (Sum.elim s s) := fun i =>
      match i with
      | .inl c => v (.inl c)
      | .inr c => v (.inr c)
    have arranged := (W.catalog.family H).toTables.wired pair id split
      (fun i => by cases i <;> rfl) (fun _ i => by cases i <;> rfl)
    have trial := W.catalog.relabel_family s name H (u := zz) arranged
    have phase : ∀ y : (∀ c,J c),φ (labelledSum pin (W.J ∘ s) M (fun c => name c (y c)) a) =
        W.spectral pin s f (fun c => name c (y c)) := by
      intro y
      rw [labelledSum_map,show (fun v x => φ (a v x)) = act pin U f from funext fun v => funext (ha v)]
      exact (trace_labelled pin U _ M _ f hu).symm
    change ((W.catalog.relabel s name).family H).withPins.family.has id
      (fun y => φ (labelledSum pin (W.J ∘ s) M (fun c => name c (y c)) a))
    simp only [phase]
    apply ((W.catalog.relabel s name).family H).pinned_of_paired
    exact trial
  · funext y
    exact (labelledSum_map pin ρ M (fun c => name c (y c)) a).symm

end Holant.Pauli.Sites.Selection

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Channel Cook.Directed ClassicalSum Assembly Change
open Channel.Filtration Descent
open Pauli.Sites.Selection (headAt)
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} (n : NormalModel pin b M L E y)
  {J : C → Type} [∀ c,Fintype (J c)]
  (name : ∀ c,J c ≃ n.scan.Selection.J (headAt pin c))

theorem scalar_residue_relabelled :
    (((n.scan.Selection.catalog.relabel (headAt pin) name).family n.restart.valid).withPins.family).residue
      n.place.A.subtype n.place.reduce id
      (fun a => Many.Local.labelledSum pin (n.scan.Selection.J ∘ headAt pin) n.placement.plan.mask
        (fun c => name c (a c)) y) := by
  let _ : CharP k n.p := n.characteristic
  let W' := n.scan.Selection
  let w := n.fitted.normalizedDirections n.prime
  let f := n.scan.r.updated w 0
  obtain ⟨a,h,_,hy,hc⟩ := n.fitted.entry_toral_lift n.prime n.rational n.conditions.admissible
  obtain ⟨U,hU,hf⟩ := n.placement.plan.deformed_frames_with_gauge rfl (fun _ => rfl) n.gauge w 0
  have available (v : W) : Available (n.restart.sites.P v) n.restart.pool
      (fun x => (a v : ℂ) * f v x) :=
    ((n.scan.r.phased_available (w v) 0 n.restart.valid).source).scale (a v : ℂ)
  have ht := Sites.Selection.Plan.Viewed.tied_sites (pin := pin)
    n.restart.aligned (fun _ => rfl)
  have hl (v : W) (x : I v → D) :
      n.place.A.subtype (h v x) = Many.Local.act pin U (fun v x => (a v : ℂ) * f v x) v x := by
    change complexify n.place h v x = _
    rw [hc,Sites.local_kron]
    change _ = (kron (fun i => Sites.primal (U (pin ⟨v,i⟩).1) (pin ⟨v,i⟩).2) *ᵥ
      ((a v : ℂ) • f v)) x
    rw [Matrix.mulVec_smul,← Sites.local_kron,hf,Pi.smul_apply,smul_eq_mul]
    unfold Fitted.normalizedTable
    cases hg : n.gauge <;> simp only [fitted,Placed.fittedWithGauge,Placed.frames,hg] <;> rfl
  have hr := W'.labelled_residue_relabelled pin (headAt pin) name n.place.A.subtype n.place.reduce
    n.restart.valid n.restart.sites.P ht _ available U n.placement.plan.mask hU h hl
  have eq := congrArg (fun f (a : ∀ c,J c) => Many.Local.labelledSum pin (W'.J ∘ headAt pin) n.placement.plan.mask
    (fun c => name c (a c)) f) (hy.trans n.output.symm)
  exact eq ▸ hr

end Holant.Many.Restart.EmpiricalScan.NormalModel
