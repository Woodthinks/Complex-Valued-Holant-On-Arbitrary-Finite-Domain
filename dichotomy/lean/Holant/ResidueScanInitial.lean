import Holant.ResidueScanProbes
import Holant.MachineScanPairedInitial

/-! The paired active projections computed from the input initialize the
ordered empirical scan in its fixed playback chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Images
open Matrix Pauli Change Channel.Filtration.Physical
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Nonempty D] [Field K]

omit [DecidableEq D] in
theorem readOne_flatten_range (f : (I → D) → K) (i : I) :
    (flat (readOne (fun _ : I => D) i) f).mulVecLin.range =
      (localFlatten (I := fun _ : Unit => I) (fun _ => f) () i).mulVecLin.range := by
  let e := readOne (fun _ : I => D) i
  let col (z : I → D) : Other i → D := fun j => z j.val
  have eq (a : D) (z : I → D) : e.symm (a,col z) = Function.update z i a := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · exact (Function.update_self i a z).symm
    · funext j
      exact (Function.update_of_ne (Finset.mem_compl.mp j.property |> Finset.notMem_singleton.mp) a z).symm
  have sur : Function.Surjective col := by
    intro z
    obtain ⟨a⟩ := ‹Nonempty D›
    exact ⟨e.symm (a,z),congrArg Prod.snd (e.apply_symm_apply (a,z))⟩
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  congr 1
  ext c
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨x,rfl⟩ := sur j
    exact ⟨x,funext fun a => congrArg f (eq a x).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨col j,funext fun a => congrArg f (eq a j)⟩

end Holant.Oracle.Chart.Images

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.Images
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input localFlatten)
open Pauli.Sites.Selection (filteredAt)
open Pauli.Sites.Scan Conditional Replay Slot Change Assembly Slot.Array
open scoped Classical Kronecker

variable {C D W k K : Type} {I : W → Type} [Field k] [Field K] [Algebra K k]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} {n : NormalModel pin b M L extra y}
  (P : n.Playback) (u : Physical.Group k C D) {t : Input K D I}


variable {a : W → k} (live : ∀ w,a w ≠ 0)
  (actual : ∀ w, algebraMap K k ∘ t w = a w •
    Local.action (Local.plain (Physical.atVertex pin u w * n.empiricalGauge w))
      (reduce n.place n.empiricalPrimal w))

theorem physical_edge (r : Σ v,I v) : n.restart.sites.e r = Equiv.refl D := rfl

theorem active_at_opposite (r : Σ v,I v) : n.restart.sites.active (n.restart.sites.σ r) = (n.restart.sites.active r)ᵀ := by
  by_cases h : n.restart.sites.source r
  · have e := n.restart.sites.active_dual ⟨r,h⟩
    rw [(physical_edge (n := n)) r] at e
    exact e.symm
  · let s : n.restart.sites.Sources := ⟨n.restart.sites.σ r,(n.restart.sites.opposite r).mpr h⟩
    have e := n.restart.sites.active_dual s
    change mirror (n.restart.sites.e (n.restart.sites.σ r)) (n.restart.sites.active (n.restart.sites.σ r)) = n.restart.sites.active (n.restart.sites.σ (n.restart.sites.σ r)) at e
    rw [(physical_edge (n := n)) _,n.restart.sites.invol] at e
    have eq : (n.restart.sites.active (n.restart.sites.σ r))ᵀ = n.restart.sites.active r := e
    exact (Matrix.transpose_transpose _).symm.trans (congrArg Matrix.transpose eq)

include live actual in
theorem active_chart_range (r : Σ v,I v) :
    ∃ S : Matrix D D k, Along n.place (Controlled.conj (P.src r).g (n.restart.sites.active r)) S ∧
      Range ((localFlatten t r.1 r.2).map (algebraMap K k)) ((P.basis u r).push S) := by
  obtain ⟨Q⟩ := P.exists_probe r
  let V := View.portProduct Q.view
  let e := readOne (Local I (fun _ => D) r.1) r.2
  have o : Controlled.conj V.g 1 = 1 := by rw [Controlled.conj,Matrix.mul_one,V.g.val_inv]
  have oneRead : Along n.place (Controlled.conj V.g 1) (1 : Matrix (I r.1 → D) (I r.1 → D) k) :=
    ⟨1,by rw [o,Matrix.map_one _ (map_zero _) (map_one _)],Matrix.map_one _ (map_zero _) (map_one _)⟩
  have reg := (n.scan.prepared.spectra r.1 r.2).regular (fun z hz => n.conditions.spectral z (.inl (.inl hz)))
  have support := n.scan.prepared.supports r.1 r.2
  let input := filteredAt n.scan.r n.scan.w r.1
  have gram : Images.flat e ((1 : Channel.Op (I r.1 → D)) *ᵥ (Q.phase • input)) *
      (Images.flat e ((1 : Channel.Op (I r.1 → D)) *ᵥ (Q.phase • input)))ᴴ =
      reduced input (Change.Bundle.one (Local I (fun _ => D) r.1) r.2) := by
    rw [Matrix.one_mulVec,show Images.flat e (Q.phase • input) = Q.phase • Images.flat e input from rfl,
      Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm Q.phase,
      Q.unitPhase,one_smul]
    rfl
  obtain ⟨S,hS,rangeS⟩ := Images.project_range_in_view (f := n.empiricalPrimal r.1)
    (g := n.empiricalDual r.1) (x := Q.phase • input) e Matrix.conjTranspose_one V
    (Q.view r.2) (View.portProduct fun j : Other r.2 => Q.view j.val)
    (View.portProduct_isometry _ Q.unitary) (Q.unitary r.2)
    (View.portProduct_isometry _ fun j => Q.unitary j.val) (View.portProduct_split Q.view r.2)
    oneRead Q.primal.symm ((n.empiricalDual_eq r.1).trans (congrArg star Q.primal.symm))
    (gram.symm ▸ reg) (gram.symm ▸ support)
  rw [Q.target] at hS
  let g := P.probeLocal u live actual Q
  have moved := BasisMap.flat_range g.split g.live rangeS
  have push_ident {X : Type} [Fintype X] [DecidableEq X] (a : BasisMap X X k) : a.push 1 = 1 := by
    rw [BasisMap.push,Matrix.mul_one,a.uv]
  rw [push_ident,Matrix.one_mulVec,show n.empiricalPrimal r.1 = g.primal from rfl,← g.value] at moved
  have change : (Q.localFrame u r.2).numeric.push S = (P.basis u r).push S :=
    (P.basis u r).after_push _ (P.active_commutes r (n.scan.initial.slot r).U S hS)
  have e₀ : (Q.localFrame u r.2).numeric.push S = _ := change
  refine ⟨S,hS,?_⟩
  rw [← e₀]
  have align : (Images.flat e (algebraMap K k ∘ t r.1)).mulVecLin.range =
      ((localFlatten t r.1 r.2).map (algebraMap K k)).mulVecLin.range :=
    readOne_flatten_range (algebraMap K k ∘ t r.1) r.2
  exact moved.congr_image align

include live actual in
theorem initial_active {B : (Σ v,I v) → Matrix D D K}
    (reads : ∀ r, Range (localFlatten t r.1 r.2) (B r) ∧
      Range (localFlatten t (n.restart.sites.σ r).1 (n.restart.sites.σ r).2) (B r)ᵀ) :
    ∀ r, (P.frame u r).numeric.Holds n.place (algebraMap K k)
      (Controlled.conj (P.src r).g (n.restart.sites.active r)) (B r) := by
  intro r
  obtain ⟨S,hS,one⟩ := P.active_chart_range u live actual r
  obtain ⟨T,hT,two⟩ := P.active_chart_range u live actual (n.restart.sites.σ r)
  have opp : P.src (n.restart.sites.σ r) = (P.src r).dual := P.src_paired r _ (Many.Local.apply_other pin r)
  have opp_basis : P.basis u (n.restart.sites.σ r) = (P.basis u r).dual :=
    P.basis_paired u r _ (Many.Local.apply_other pin r)
  rw [opp,(active_at_opposite (n := n)),View.adjoint] at hT
  have eq : T = Sᵀ := by
    apply Images.same_value hT
    obtain ⟨A,ha,hb⟩ := hS
    exact ⟨Aᵀ,congrArg Matrix.transpose ha,congrArg Matrix.transpose hb⟩
  rw [eq,opp_basis] at two
  have ht : (P.basis u r).dual.push Sᵀ = ((P.basis u r).push S)ᵀ := by
    simp [BasisMap.dual,BasisMap.push,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [ht] at two
  exact BasisMap.holds_of_paired_range hS (reads r).1 (reads r).2 ⟨one.spans,two.acts⟩

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
