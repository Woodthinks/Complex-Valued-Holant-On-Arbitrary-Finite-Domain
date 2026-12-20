import Holant.ResidueNativeRatios

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open Channel.Filtration.ReplayOp Change Slot.Array
open Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)

local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

def nativeSlotPart (v : Fin G.vertices) (a : Occupied W f v)
    (i : (W).Positions v) (l : (W).Row v a.val i) : ℂ :=
  let p : Σ v,ports G v := ⟨v,i.1⟩
  let d := (n.nativeMagnitude p).val ∘ n.scan.r.a p
  let t := (-(n.phase v i.1).val) ∘ n.scan.r.a p
  (Real.exp (directionAt (A := n.scan.diagonal) a.val i d l) : ℂ) *
    angleUnit (directionAt (A := n.scan.diagonal) a.val i t l)

/-- Retain the common reference letter and the explicit local ratios;
the unnormalized local factor depends on the incidence and its sector. -/
theorem native_slot_factors_details (v : Fin G.vertices) (a : Occupied W f v) :
    ∃ (c : n.place.Aˣ) (h : ∀ i,(W).Row v a.val i → n.place.Aˣ)
      (ref : Config ((W).Row v a.val)),
      (∀ x : Config ((W).Row v a.val),
        complexify n.place n.actualPrimal v ((B).word v a.val x) =
          (n.place.A.subtype c.val * ∏ i,n.place.A.subtype (h i (x i)).val) * (book.table v).g a x) ∧
      (∀ i ∈ (W).retainedAt f v a.val, ∀ u,h i u = 1) ∧
      ∀ i u,n.place.A.subtype (h i u).val =
        book.nativeSlotPart v a i u / book.nativeSlotPart v a i (ref i) := by
  let w (x : Config ((W).Row v a.val)) :=
    ∏ i,n.nativeFactor ⟨v,i⟩ (n.scan.r.refined (Many.ends G)
      (Physical.edge (Many.ends G) v i) ((B).word v a.val x i))
  let p (i : ports G v) : Σ v,ports G v := ⟨v,i⟩
  let d (i : ports G v) := (n.nativeMagnitude (p i)).val ∘ n.scan.r.a (p i)
  let t (i : ports G v) := (-(n.phase v i).val) ∘ n.scan.r.a (p i)
  have hd (i : ports G v) : d i ∈ toral (n.restart.sites.returnSet (p i)) (n.scan.r.Q (p i)) :=
    (n.nativeMagnitude (p i)).property
  have ht (i : ports G v) : t i ∈ toral (n.restart.sites.returnSet (p i)) (n.scan.r.Q (p i)) :=
    (-n.phase v i).property
  choose C hC using fun i => (n.scan.diagonal (p i)).decompose (a.val i) n.restart.valid (hd i)
  choose P hP using fun i => (n.scan.diagonal (p i)).decompose (a.val i) n.restart.valid (ht i)
  let part := book.nativeSlotPart v a
  let c := ∏ i : ports G v,(Real.exp (C i) : ℂ) * angleUnit (P i)
  have factors (x : Config ((W).Row v a.val)) : w x = c * ∏ i,part i (x i) := by
    unfold w
    conv_rhs => rw [show (∏ i,part i (x i)) = ∏ j : ports G v, ∏ s, part ⟨j,s⟩ (x ⟨j,s⟩) by
      rw [Fintype.prod_sigma]]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    let row := group ((W).grids v) a.val x i
    have dm := (B).loc_weight n.restart.valid n.restart.aligned n.placement.reads (p i) (a.val i) row (hd i)
    have tm := (B).loc_weight n.restart.valid n.restart.aligned n.placement.reads (p i) (a.val i) row (ht i)
    rw [n.nativeFactor_formula]
    refine (congrArg₂ (fun u v => (Real.exp u : ℂ) * angleUnit v)
      (dm.trans (hC i row)) (tm.trans (hP i row))).trans ?_
    rw [Real.exp_add,Complex.ofReal_mul,Real.exp_sum,
      Complex.ofReal_prod,Channel.Saturation.angle_add,Channel.Saturation.angle_sum,
      mul_mul_mul_comm,← Finset.prod_mul_distrib]
    rfl
  have good (x : Config ((W).Row v a.val)) : Good n.place (w x) := by
    unfold Good w
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => n.nativeFactor_good _ _
  let ref : Config ((W).Row v a.val) := Classical.arbitrary _
  obtain ⟨g,h,expr,ratio,constant⟩ := native_ratio_factors w good c part
    (by intro i l; simp [part,nativeSlotPart,angleUnit]) factors ref
  obtain ⟨phase,hphase⟩ := book.phaseUnit v
  refine ⟨g * n.place.unitLift (phase a).phase.2,h,ref,?_,?_,?_⟩
  · intro x
    rw [n.actualPrimal_factors,hphase]
    change w x * _ = _
    rw [← expr]
    simp only [Units.val_mul,map_mul]
    have phaseRead : n.place.A.subtype (n.place.unitLift (phase a).phase.2).val =
        (phase a).read := rfl
    rw [phaseRead]
    ring
  · intro i keep
    apply constant i
    intro u
    have kinds := (B).word_kind_of_retained («f» := f) n.restart.valid (n.scan.flat book.original).available v a.val
      (Function.update ref i u) ref (fun j hj => Function.update_of_ne (fun (e : j = i) => hj (by rw [e]; exact keep)) u ref)
    exact congrArg (fun z : ports G v → D => ∏ i,n.nativeFactor ⟨v,i⟩ (z i)) kinds
  · exact ratio

theorem native_slot_factors (v : Fin G.vertices) (a : Occupied W f v) :
    ∃ (c : n.place.Aˣ) (h : ∀ i,(W).Row v a.val i → n.place.Aˣ),
      (∀ x : Config ((W).Row v a.val),
        complexify n.place n.actualPrimal v ((B).word v a.val x) =
          (n.place.A.subtype c.val * ∏ i,n.place.A.subtype (h i (x i)).val) * (book.table v).g a x) ∧
      ∀ i ∈ (W).retainedAt f v a.val, ∀ u,h i u = 1 := by
  obtain ⟨c,h,_,factor,retained,_⟩ := book.native_slot_factors_details v a
  exact ⟨c,h,factor,retained⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
