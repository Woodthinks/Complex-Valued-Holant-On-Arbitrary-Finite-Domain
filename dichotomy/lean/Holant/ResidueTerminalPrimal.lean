import Holant.ResidueTerminalProjectors
import Holant.ChannelFlagSaturatedAct

/-! For evaluation the same paired playback frame carries an integral
lift of the actual ket. Its local toral factors are absorbed into the
ket, leaving only the common invertible change at each physical wire. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Channel.Filtration.Physical (Input kind)
open Channel.Filtration.ReplayOp
open Change
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L E y)

def actualPrimal : Input n.place.A D I :=
  fun v x => (∏ i, n.scanIncidenceUnit v i (n.scan.r.refined pin (Physical.edge pin v i) (x i))) *
    n.empiricalPrimal v x

theorem actualPrimal_reduce (v : W) :
    reduce n.place n.actualPrimal v =
      Local.action (Local.plain (n.empiricalGauge v)) (reduce n.place n.empiricalPrimal v) := by
  funext x
  rw [show reduce n.place n.actualPrimal v x =
      (∏ i,n.place.reduce (n.scanIncidenceUnit v i (n.scan.r.refined pin (Physical.edge pin v i) (x i)))) *
        reduce n.place n.empiricalPrimal v x from by simp [actualPrimal,reduce,map_prod]]
  change _ = Local.action (fun i => Matrix.diagonal (fun z =>
    n.place.reduce (n.scanIncidenceUnit v i (n.scan.r.refined pin (Physical.edge pin v i) z))))
      (reduce n.place n.empiricalPrimal v) x
  exact (Local.diagonal_action (fun i z =>
    n.place.reduce (n.scanIncidenceUnit v i (n.scan.r.refined pin (Physical.edge pin v i) z)))
    (reduce n.place n.empiricalPrimal v) x).symm

theorem actualPrimal_complex :
    let _ : CharP k n.p := n.characteristic
    complexify n.place n.actualPrimal = n.fitted.normalizedTable n.prime := by
  let _ : CharP k n.p := n.characteristic
  funext v x
  let s := kind pin (n.scan.r.refined pin) v x
  let a := n.fitted.r.multiplier (n.fitted.normalizedDirections n.prime v) 0 s
  let b₀ := n.fitted.r.multiplier (n.scan.adjusted v) (n.phase v) s
  let c := n.fitted.c v / n.fitted.r.c v
  have hc : c ≠ 0 := div_ne_zero (n.fitted.nonzero v) (n.fitted.r.hc v)
  have source := n.fitted.represents v x
  have target := n.fitted.r.paired_chart (n.fitted.normalizedDirections n.prime) 0
    n.fitted.c n.restart.aligned n.fitted.preserves v x
  change _ = (c / b₀) * n.fitted.table v x at source
  change _ = (c / a) * n.fitted.normalizedTable n.prime v x at target
  have eval : a / b₀ * n.fitted.table v x = n.fitted.normalizedTable n.prime v x := by
    calc
      _ = (a / c) * ((c / b₀) * n.fitted.table v x) := by rw [← mul_assoc,div_mul_div_cancel₀ hc]
      _ = (a / c) * ((c / a) * n.fitted.normalizedTable n.prime v x) := by
        rw [← source]
        exact congrArg (fun t : ℂ => a / c * t) target
      _ = _ := by
        rw [← mul_assoc,div_mul_div_cancel₀ hc,div_self (n.fitted.r.multiplier_ne _ _ _),one_mul]
  have factor := n.scanIncidenceFactor_prod v s
  change ((∏ i,n.scanIncidenceFactor v i (s i)) *
    n.scan.r.quarterFactor n.scan.z (spectra D b) v s) = a / b₀ at factor
  change (↑(∏ i,n.scanIncidenceUnit v i (s i)) : ℂ) *
    (n.scan.r.quarterFactor n.scan.z (spectra D b) v s * n.fitted.table v x) = _
  rw [show ((∏ i,n.scanIncidenceUnit v i (s i) : n.place.A) : ℂ) = ∏ i,n.scanIncidenceFactor v i (s i)
      from map_prod n.place.A.subtype _ _,← mul_assoc,factor]
  exact eval

namespace Playback
variable {n} (P : n.Playback)

theorem on_directions (w t : ∀ v,Local.Directions (n.scan.r.localDirections v)) (v : W) :
    Spin.M P.U v *ᵥ n.scan.r.updated w t v =
      Many.Local.act pin n.fitted.u (n.restart.sites.pad (n.scan.r.coordinatesAt w t)) v := by
  have h : n.scan.r.updated w t v =
      kron (fun i : I v => n.restart.sites.rotated n.scan.r.Q ⟨v,i⟩) *ᵥ n.scan.r.coordinatesAt w t v :=
    n.scan.r.in_axes (n.scan.r.phased (w v) (t v))
  rw [h,Spin.M,Matrix.mulVec_mulVec,kron_mul]
  simp only [P.columns]
  rw [← kron_mul,← Matrix.mulVec_mulVec,n.restart.sites.code_pad]
  exact (Sites.local_kron pin n.fitted.u _ v).symm

theorem actual_in_playback :
    let _ : CharP k n.p := n.characteristic
    ∀ v, Spin.M P.U v *ᵥ n.scan.r.updated (n.fitted.normalizedDirections n.prime) 0 v =
      complexify n.place n.actualPrimal v := by
  let _ : CharP k n.p := n.characteristic
  dsimp only
  intro v
  have e : complexify n.place n.actualPrimal = n.fitted.normalizedTable n.prime := n.actualPrimal_complex
  exact (P.on_directions (n.fitted.normalizedDirections n.prime) 0 v).trans (congrFun e.symm v)

end Playback
end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Oracle.Modular.EvaluationModel
open Matrix Channel.Filtration Descent
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {k K : Type} [Field k] [Field K] [Fintype K] [Algebra K k]
  {b : ℕ} {M : Pauli.FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {t : Physical.Input K D (ports G)}
  (m : EvaluationModel (G := G) (Ω := k) (b := b) (M := M) (L := L) (E := E) t)

omit [Fintype K] in
theorem native_input (v : Fin G.vertices) :
    algebraMap K k ∘ t v = m.scale v •
      Local.action (Local.plain (Physical.atVertex (Many.ends G) m.gauge v))
        (Descent.reduce m.model.place m.model.actualPrimal v) := by
  rw [m.input v,m.model.actualPrimal_reduce,← Local.action_plain]

end Holant.Oracle.Modular.EvaluationModel
