import Holant.ClassicalRouteCut
import Holant.MachineFuseSpots
import Holant.ClassicalRouteSeedPoint
import Holant.ClassicalRouteLocalDeterminacy

/-! A local propagation bond can be described using the source point's
own vertex, slot and sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)]
  {N : Sites S I B} (W : N.Selection)
  (f : ∀ v,Config (Local I B v) → ℂ)

def localBond (u v : W.Point) : Prop :=
  ∃ (w : V) (a : W.LabelsAt w) (c : ℂ) (ready : Ready (c • W.ketAt f w a))
    (i j : W.Positions w), ready.Bond i j ∧ u = W.point w a i ∧ v = W.point w a j

theorem localBond_at_point (u v : W.Point) : W.localBond f u v ↔
    ∃ (a : W.LabelsAt u.1.1), a u.1.2 = u.2.1 ∧
      ∃ (c : ℂ) (ready : Ready (c • W.ketAt f u.1.1 a)) (j : W.Positions u.1.1),
        ready.Bond ⟨u.1.2,u.2.2⟩ j ∧ W.point u.1.1 a j = v := by
  constructor
  · rintro ⟨w,a,c,ready,⟨i,k⟩,j,bond,rfl,rfl⟩
    exact ⟨a,rfl,c,ready,j,bond,rfl⟩
  · rintro ⟨a,label,c,ready,j,bond,target⟩
    refine ⟨u.1.1,a,c,ready,⟨u.1.2,u.2.2⟩,j,bond,?_,target.symm⟩
    rcases u with ⟨⟨w,i⟩,k,s⟩
    exact congrArg (fun k => (⟨⟨w,i⟩,k,s⟩ : W.Point)) label.symm

theorem link_iff_localBond (u v : W.Point) :
    W.link f u v ↔ W.acrossEdge u v ∨ W.acrossEdge v u ∨ W.localBond f u v := Iff.rfl

theorem localBond.flip {u v : W.Point} (h : W.localBond f u v) : W.localBond f v u := by
  obtain ⟨w,a,c,ready,i,j,bond,hu,hv⟩ := h
  exact ⟨w,a,c,ready,j,i,bond.flip,hv,hu⟩

theorem localBond.same_vertex {u v : W.Point} (h : W.localBond f u v) : u.1.1 = v.1.1 := by
  obtain ⟨a,ha,c,ready,j,bond,target⟩ := (W.localBond_at_point f u v).mp h
  have eq := congrArg (fun p : W.Point => p.1.1) target
  exact eq

theorem localBond.formal_ne {u v : W.Point} (h : W.localBond f u v) :
    (⟨u.1,u.2.2⟩ : Σ p, (W.item p).L.I) ≠ (⟨v.1,v.2.2⟩ : Σ p, (W.item p).L.I) := by
  obtain ⟨a,ha,c,ready,j,bond,target⟩ := (W.localBond_at_point f u v).mp h
  intro equal
  rw [← target] at equal
  have same : j = (⟨u.1.2,u.2.2⟩ : W.Positions u.1.1) := by
    rcases u with ⟨⟨w,i⟩,k,s⟩
    rcases j with ⟨j,t⟩
    dsimp only [point] at equal ⊢
    cases equal
    rfl
  exact bond.2.1 same

theorem localBond.hit {u v : W.Point} (h : W.localBond f u v) : W.hit f u ↔ W.hit f v := by
  constructor
  · intro reached
    exact (Oracle.Propagation.closed (W.starts f) (W.link f)).2 _ _ reached (.inr (.inr h))
  · intro reached
    exact (Oracle.Propagation.closed (W.starts f) (W.link f)).2 _ _ reached (.inr (.inr h.flip))

/-- An occupied, unregistered point cannot be free, since every free
point is a propagation seed. -/
theorem unhit_has_localBond (u : W.Point) (notHit : ¬W.hit f u)
    (occupied : ∃ (a : W.LabelsAt u.1.1),a u.1.2 = u.2.1 ∧
      ∃ c : ℂ,Nonempty (Ready (c • W.ketAt f u.1.1 a))) :
    ∃ v,W.localBond f u v := by
  obtain ⟨a,label,c,⟨ready⟩⟩ := occupied
  have notFree : ¬ready.Free ⟨u.1.2,u.2.2⟩ := by
    intro free
    apply notHit
    apply (Oracle.Propagation.closed (W.starts f) (W.link f)).1
    apply (W.starts_at_point f u).mpr
    exact ⟨a,label,c,ready,free⟩
  have existsBond : ∃ j,ready.Bond ⟨u.1.2,u.2.2⟩ j := by
    classical
    simpa [Ready.Free] using notFree
  obtain ⟨j,bond⟩ := existsBond
  refine ⟨W.point u.1.1 a j,?_⟩
  exact (W.localBond_at_point f u _).mpr ⟨a,label,c,ready,j,bond,rfl⟩

theorem localBond_formal_unique [DecidableEq D] [Nonempty D]
    {N : Sites S I (fun _ => D)} (W : N.Selection)
    {f : ∀ v,Config (Local I (fun _ => D) v) → ℂ} (H : Pauli.Physical S) (hf : W.Flat f)
    {u v w : W.Point} (hv : W.localBond f u v) (hw : W.localBond f u w) :
    (⟨v.1,v.2.2⟩ : W.Formal) = (⟨w.1,w.2.2⟩ : W.Formal) := by
  obtain ⟨a,ha,c,ra,j,hj,targetJ⟩ := (W.localBond_at_point f u v).mp hv
  obtain ⟨b,hb,d,rb,k,hk,targetK⟩ := (W.localBond_at_point f u w).mp hw
  have same : j = k := bond_formal_partner H hf ra rb (ha.trans hb.symm) hj hk
  subst k
  rw [← targetJ,← targetK]
  rfl

end Holant.Pauli.Sites.Selection
