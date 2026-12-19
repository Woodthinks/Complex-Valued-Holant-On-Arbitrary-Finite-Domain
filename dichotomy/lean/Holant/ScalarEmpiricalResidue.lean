import Holant.ScalarSectorRead
import Holant.ScalarSectorSupport
import Holant.ScalarBookBranches
import Holant.ChannelFlagNormalModel
import Holant.ResidueToralLift

/-! The physical register projectors become exact coordinate masks in
the placement, including when a sector has many internal coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan
open Matrix Channel Conditional Slot Change Assembly Cook.Directed
open Channel.Filtration.Controlled
open Channel.Filtration.Physical (Input)
open Channel.Filtration.Local (Directions)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v,I v) ≃ C × Bool} (P : Plan pin A F)

def mask (c : C) (j : W.J (headAt pin c)) (x : D) : Prop :=
  ∃ a, x = P.loc c ⟨j,a⟩

theorem mask_unique (c : C) (x : D) (j j' : W.J (headAt pin c)) :
    P.mask c j x → P.mask c j' x → j = j' := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  exact congrArg Sigma.fst ((P.loc c).injective (ha.symm.trans hb))

theorem mask_of_frame (c : C) (U : (Matrix D D ℂ)ˣ)
    (hi : U.inv = U.valᴴ)
    (h : U.val * Profile.basis (F (headAt pin c)) = inc ℂ (P.loc c))
    (j : W.J (headAt pin c)) :
    U.val * (W.item (headAt pin c)).E j * U.inv =
      Matrix.diagonal (fun x => if P.mask c j x then 1 else 0) := by
  let K := W.item (headAt pin c)
  let T : Matrix D (Config (K.L.T j)) ℂ := K.L.V j * (Profile.gate (F (headAt pin c)) j)ᴴ
  let e : Config (K.L.T j) ↪ D := ⟨fun x => P.loc c ⟨j,x⟩,
    fun x y he => Sigma.mk.inj_iff.mp ((P.loc c).injective he) |>.2.eq⟩
  have hT : T * Tᴴ = K.E j := by
    rw [show T = K.L.V j * (Profile.gate (F (headAt pin c)) j)ᴴ from rfl,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Profile.gate (F (headAt pin c)) j)ᴴ,
      Profile.gate_iso,Matrix.one_mul,K.L.supp]
  have hU : U.val * T = inc ℂ e := by
    ext x y
    exact congrArg (fun Z : Matrix D K.Index ℂ => Z x ⟨j,y⟩) h
  rw [← hT,hi,show U.val * (T * Tᴴ) * U.valᴴ = (U.val * T) * (U.val * T)ᴴ from
    by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc],hU,inc_star]
  ext x y
  by_cases hx : P.mask c j x
  · obtain ⟨z,rfl⟩ := hx
    change (inc ℂ e * (inc ℂ e)ᵀ) (e z) y =
      Matrix.diagonal (fun x => if P.mask c j x then 1 else 0) (e z) y
    rw [inc_at]
    by_cases hy : e z = y
    · subst y
      rw [Matrix.diagonal_apply_eq,ite_eq_left ⟨z,rfl⟩]
      simp [inc]
    · rw [Matrix.diagonal_apply_ne _ hy]
      simp [inc,Ne.symm hy]
  · rw [inc_out _ _ x (fun ⟨z,hz⟩ => hx ⟨z,hz.symm⟩)]
    by_cases he : x = y
    · subst y
      simp [hx]
    · exact (Matrix.diagonal_apply_ne _ he).symm

theorem deformed_frames
    (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D)
    (w t : ∀ v, Directions (r.localDirections v)) :
    ∃ U : Many.Group C D,
      (∀ c j, (U c).val * (W.item (headAt pin c)).E j * (U c).inv =
        Matrix.diagonal (fun x => if P.mask c j x then 1 else 0)) ∧
      ∀ v, Many.Local.act pin U (r.updated w t) v =
        Many.Local.act pin P.u (N.pad (r.coordinatesAt w t)) v := by
  obtain ⟨U,hi,ho,hcols,hact⟩ := r.spin_chart pin w t hσ he P.u P.unitary
  let g : Many.Group C D := fun c => ⟨U (headAt pin c),(U (headAt pin c))ᴴ,
    mul_eq_one_comm.mp (hi _),hi _⟩
  refine ⟨g,fun c => P.mask_of_frame c (g c) rfl ?_,fun v => ?_⟩
  · change U (headAt pin c) * Profile.basis (F (headAt pin c)) = _
    have hh := P.shows c
    change (matrixAtPort pin P.u (headAt pin c) * N.codeMatrix (headAt pin c) *
      (N.rotated r.Q (headAt pin c))ᴴ) * Profile.basis (F (headAt pin c)) = _ at hh
    rw [← hcols,Matrix.mul_assoc (U (headAt pin c)),Profile.active_rotated,
      ← Profile.basis_proj (F (headAt pin c))] at hh
    simp only [Matrix.mul_assoc,Profile.basis_iso,Matrix.mul_one] at hh
    exact hh
  · rw [← hact v,local_kron]
    apply congrArg (fun Z => Z *ᵥ r.updated w t v)
    apply congrArg kron
    funext i
    let p := Sigma.mk v i
    rcases hc : pin p with ⟨c,_ | _⟩
    · have hp : headAt pin c = p := pin.injective ((pin.apply_symm_apply (c,false)).trans hc.symm)
      change U (headAt pin c) = U p
      exact congrArg U hp
    · have hp : pin p = ((pin (headAt pin c)).1, !(pin (headAt pin c)).2) := by
        rw [hc,show pin (headAt pin c) = (c,false) from pin.apply_symm_apply _]
        rfl
      change (U (headAt pin c))ᴴᵀ = U p
      exact (ho _ _ hp).symm

theorem deformed_frames_with_gauge
    (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D)
    (a : Option (∀ c,W.J (headAt pin c) → ℝ))
    (w t : ∀ v, Directions (r.localDirections v)) :
    let g := match a with
      | none => P.u
      | some a => Channel.Filtration.Physical.angleGauge (P.sectorAngle a) * P.u
    ∃ U : Many.Group C D,
      (∀ c j, (U c).val * (W.item (headAt pin c)).E j * (U c).inv =
        Matrix.diagonal (fun x => if P.mask c j x then 1 else 0)) ∧
      ∀ v, Many.Local.act pin U (r.updated w t) v =
        Many.Local.act pin g (N.pad (r.coordinatesAt w t)) v := by
  obtain ⟨U,hU,hf⟩ := P.deformed_frames hσ he w t
  cases a with
  | none => exact ⟨U,hU,hf⟩
  | some a =>
    let B := Channel.Filtration.Physical.angleGauge (P.sectorAngle a)
    refine ⟨B*U,fun c j => Channel.Filtration.Physical.angleDiagonal_conjugates _ _ _ _ (hU c j),?_⟩
    intro v
    change Many.Local.act pin (B*U) (r.updated w t) v =
      Many.Local.act pin (B*P.u) (N.pad (r.coordinatesAt w t)) v
    rw [Channel.Filtration.Physical.act_mul,Channel.Filtration.Physical.act_mul]
    exact congrArg (fun Y => Many.Local.act pin B Y v) (funext hf)

end Holant.Pauli.Sites.Selection.Plan

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Channel Cook.Directed ClassicalSum Assembly Change
open Channel.Filtration Descent
open Pauli.Sites.Selection (headAt)
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Physical.Input k D I}
  (n : NormalModel pin b M L extra y)

theorem scalar_residue :
    (((n.scan.Selection.catalog.family n.restart.valid).withPins.family)).residue
      n.place.A.subtype n.place.reduce (headAt pin)
      (fun a => Many.Local.labelledSum pin (n.scan.Selection.J ∘ headAt pin) n.placement.plan.mask a y) := by
  let _ : CharP k n.p := n.characteristic
  let W' := n.scan.Selection
  let w := n.fitted.normalizedDirections n.prime
  let f := n.scan.r.updated w 0
  obtain ⟨a,h,ha,hy,hc⟩ := n.fitted.entry_toral_lift n.prime n.rational n.conditions.admissible
  obtain ⟨U,hU,hf⟩ := n.placement.plan.deformed_frames_with_gauge rfl (fun _ => rfl) n.gauge w 0
  have available (v : W) : Available (n.restart.sites.P v) n.restart.pool
      (fun x => (a v : ℂ) * f v x) := by
    have hs : Available (n.restart.sites.P v) n.restart.pool (f v) :=
      (n.scan.r.phased_available (w v) 0 n.restart.valid).source
    exact hs.scale (a v : ℂ)
  have ht := Sites.Selection.Plan.Viewed.tied_sites (pin := pin)
    n.restart.aligned (fun _ => rfl)
  have hl (v : W) (x : I v → D) :
      n.place.A.subtype (h v x) = Many.Local.act pin U (fun v x => (a v : ℂ) * f v x) v x := by
    change complexify n.place h v x = _
    rw [hc]
    rw [Sites.local_kron]
    change _ = (kron (fun i => Sites.primal (U (pin ⟨v,i⟩).1) (pin ⟨v,i⟩).2) *ᵥ
      ((a v : ℂ) • f v)) x
    rw [Matrix.mulVec_smul,← Sites.local_kron,hf,Pi.smul_apply,smul_eq_mul]
    unfold Fitted.normalizedTable
    cases hg : n.gauge <;> simp only [fitted,Placed.fittedWithGauge,Placed.frames,hg] <;> rfl
  have hr := W'.labelled_residue pin (headAt pin) n.place.A.subtype n.place.reduce
    n.restart.valid n.restart.sites.P ht _ available U n.placement.plan.mask hU h hl
  have eq : (fun a => Many.Local.labelledSum pin (W'.J ∘ headAt pin) n.placement.plan.mask a
      (fun v x => n.place.reduce (h v x))) =
      (fun a => Many.Local.labelledSum pin (W'.J ∘ headAt pin) n.placement.plan.mask a y) :=
    congrArg (fun f a => Many.Local.labelledSum pin (W'.J ∘ headAt pin) n.placement.plan.mask a f)
      (hy.trans n.output.symm)
  exact eq ▸ hr

theorem placed_support (v : W) (x : I v → D) (hx : y v x ≠ 0) (i : I v) :
    x i ∈ Set.range (n.placement.plan.loc (pin ⟨v,i⟩).1) := by
  obtain ⟨a,H,_,_,h⟩ := n.local_factors
  have hy := right_ne_zero_of_mul (h v x ▸ hx)
  have ht : n.placement.gaugedTable n.gauge n.phase v x ≠ 0 := by
    intro hz
    apply hy
    have hv : n.entry.h v x = 0 := Subtype.ext hz
    change n.place.reduce (n.entry.h v x) = 0
    rw [hv,map_zero]
  have h₀ : n.placement.table n.phase v x ≠ 0 := by
    cases h : n.gauge with
    | none => rwa [h] at ht
    | some a =>
      rw [h,n.placement.gaugedTable_entry] at ht
      exact right_ne_zero_of_mul ht
  exact n.placement.viewed.placed_coordinate n.restart.aligned _ v x h₀ i

theorem sum_scalar_sectors :
    (∑ a : Tuple n.scan.Selection.J (headAt pin),
      Many.Local.labelledSum pin (n.scan.Selection.J ∘ headAt pin) n.placement.plan.mask a y) =
      ∑ x : C → D, ∏ v, y v (Many.Local.layout pin (x,x) v) := by
  apply Many.Local.sum_labelled (B := n.scan.Selection.J ∘ headAt pin) pin _ n.placement.plan.mask_unique
  intro x hx c
  let q := headAt pin c
  have he : pin q = (c,false) := pin.apply_symm_apply (c,false)
  have hn := Finset.prod_ne_zero_iff.mp hx q.1 (Finset.mem_univ _)
  obtain ⟨z,hz⟩ := n.placed_support q.1 (Many.Local.layout pin (x,x) q.1) hn q.2
  have hh : Many.Local.layout pin (x,x) q.1 q.2 = x c := by
    change (if (pin q).2 then x (pin q).1 else x (pin q).1) = x c
    rw [he]
    rfl
  change n.placement.plan.loc (pin q).1 z = _ at hz
  revert z
  rw [show (pin q).1 = c from congrArg Prod.fst he]
  intro z hz
  exact ⟨z.1,z.2,hh.symm.trans hz.symm⟩

end Holant.Many.Restart.EmpiricalScan.NormalModel
