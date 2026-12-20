import Holant.MachineFibreGuideCompare

/-! Encode a potentially different sector at each occurrence of a
physical formal end. Only its formal successor is determined. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed ClassicalSum.Cycle Change Route Assembly
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ u,Config (Local I (fun _ => D) u) → ℂ)


open Oracle.Tour
variable {n b : ℕ} (name : W.Point → Station n b)

def physicalRule (x y : Station n b) : Prop :=
  ∃ u v,W.localBond f u v ∧ name u = x ∧ name (W.peer v) = y

variable {W f name} (H : Pauli.Physical S) (hf : W.Flat f)
  (he : ∀ p,N.e p = Equiv.refl D)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
  (inj : Function.Injective name)
  (formal : ∀ u v,(name u).1 = (name v).1 ↔ W.guideFormal u = W.guideFormal v)
  (opposite : ∀ u v,(name (W.peer u)).1 = (name (W.peer v)).1 ↔ (name u).1 = (name v).1)

include H hf he inj formal opposite in
theorem safe_histories {s x y : Station n b} {k : ℕ}
    (start : ∃ t,W.physicalRule f name s t)
    (hist : Guide.Aligned (W.physicalRule f name) s k x y) :
    ∃ u v,name u = x ∧ name v = y ∧ ¬W.guideConflict u v := by
  induction hist with
  | here =>
    obtain ⟨_,u,_,bond,h,_⟩ := start
    exact ⟨u,u,h,h,guide_consistent H bond⟩
  | step hist left right endSame ih =>
    obtain ⟨x,y,ex,ey,agree⟩ := ih
    obtain ⟨u,z,h,e,rfl⟩ := left
    obtain ⟨v,w,g,t,rfl⟩ := right
    have xu := inj (ex.trans e.symm)
    have yv := inj (ey.trans t.symm)
    subst u
    subst v
    have first := (formal x y).mp ((congrArg Prod.fst ex).trans
      (hist.same.trans (congrArg Prod.fst ey).symm))
    have last := (formal z w).mp ((opposite z w).mp endSame)
    exact ⟨_,_,rfl,rfl,fun a => agree (guide_back H hf he first last h g a)⟩

include H hf he hs inj formal opposite in
theorem physical_predictable :
    Guide.Predictable (W.physicalRule f name) (fun s => ∃ t,W.physicalRule f name s t) := by
  apply Guide.Compare.predictable
  intro s start k x y hist z left
  obtain ⟨u,v,ex,ey,agree⟩ := safe_histories H hf he inj formal opposite start hist
  obtain ⟨u',w,bond,eq,rfl⟩ := left
  have uu := inj (ex.trans eq.symm)
  subst u'
  have first := (formal u v).mp ((congrArg Prod.fst ex).trans
    (hist.same.trans (congrArg Prod.fst ey).symm))
  obtain ⟨a,ha,b⟩ := guide_follow H hf he hs first bond agree
  refine ⟨⟨_,v,a,ha,ey,rfl⟩,?_⟩
  rintro _ ⟨v',c,hc,ec,rfl⟩
  have vv := inj (ey.trans ec.symm)
  subst v'
  exact (opposite c w).mpr ((formal c w).mpr
    ((W.localBond_formal_unique H hf hc ha).trans b.symm))

end Holant.Pauli.Sites.Selection
