import Holant.MachineCycleGuide

/-!
# Completeness of the representative walks

Local choices along a history are independent. Actual choices give a
second trajectory in the same relation. At each visit predictability
couples their formal positions, so one representative per start and
start block is enough.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
namespace Guide
variable {n b : ℕ}
variable {S : Type}

inductive History (R : S → S → Prop) (s : S) : ℕ → S → Prop where
  | here : History R s 0 s
  | step {k x y} : History R s k x → R x y → History R s (k+1) y

abbrev Rule (n b : ℕ) := Station n b → Station n b → Prop
variable (R : Rule n b) (active : Station n b → Prop)

def Predictable : Prop :=
  ∀ s, active s → ∀ k x y, History R s k x → History R s k y →
    ∀ z, R x z → (∃ w, R y w) ∧ ∀ w, R y w → w.1 = z.1

def Supported (p : Path n) :=
  ∃ l : Fin (p.steps+1) → Station n b, active (l 0) ∧
    (∀ i, (l i).1 = p.position i) ∧ ∀ i, R (l i) (l (finRotate _ i))

variable (G : Guide n b)
def Representative : Prop :=
  (∀ s t, G.go s = some t → R s t) ∧
    ∀ s, (∃ t, R s t) → (G.go s).isSome

variable {R active}
variable (g : G.Representative R) (h : Predictable R active)

theorem histories {p : Path n} (l : Fin (p.steps+1) → Station n b)
    (hl : ∀ i, R (l i) (l (finRotate _ i))) (i : Fin (p.steps+1)) : History R (l 0) i.val (l i) := by
  induction i using Fin.induction with
  | zero => exact History.here
  | succ i ih =>
    have a := hl i.castSucc
    rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt] at a
    exact ih.step a

include g h

theorem step_eq {s x u v : Station n b} {k : ℕ} (a : active s) (hu : History R s k u)
    (hv : History R s k v) (e : R u x) (q : G.visit s k = some v) :
    ∃ w, G.visit s (k+1) = some w ∧ History R s (k+1) w ∧ w.1 = x.1 := by
  obtain ⟨r,t⟩ := h s a k u v hu hv x e
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (g.2 v r)
  exact ⟨w,by rw [visit_succ,q]; exact hw,hv.step (g.1 v w hw),t w (g.1 v w hw)⟩

theorem coupled {p : Path n} (l : Fin (p.steps+1) → Station n b)
    (a : active (l 0)) (hl : ∀ i, R (l i) (l (finRotate _ i))) (i : Fin (p.steps+1)) :
    ∃ w, G.visit (l 0) i.val = some w ∧ History R (l 0) i.val w ∧ w.1 = (l i).1 := by
  induction i using Fin.induction with
  | zero => exact ⟨_,rfl,History.here,rfl⟩
  | succ i ih =>
    obtain ⟨v,q,hv,_⟩ := ih
    have t := hl i.castSucc
    rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt] at t
    exact G.step_eq g h a (histories (p := p) l hl i.castSucc) hv t q

theorem cover {p : Path n} (u : Supported R active p) (r : p.Proper) (d : p.steps < n) :
    ∃ t, G.Good t ∧ G.proposal t = p := by
  obtain ⟨l,a,e,hl⟩ := u
  let t : Ticket n b := ((l 0).1.1,(l 0).2,⟨p.steps,d⟩)
  have o : origin t = l 0 := Prod.ext (Prod.ext rfl ((congrArg Prod.snd (e 0)).trans r.1).symm) rfl
  have f (i : Fin (p.steps+1)) : G.place t i.val = p.position i := by
    obtain ⟨w,q,_,v⟩ := G.coupled (p := p) g h l a hl i
    unfold place
    rw [o,q]
    exact v.trans (e i)
  have z : G.proposal t = p := by
    change Path.mk p.steps (fun i => G.place t i.val) = Path.mk p.steps p.position
    exact congrArg (Path.mk p.steps) (funext f)
  refine ⟨t,⟨?_,z.symm ▸ r⟩,z⟩
  obtain ⟨v,q,hv,_⟩ := G.coupled (p := p) g h l a hl (Fin.last _)
  have y := hl (Fin.last _)
  rw [finRotate_last] at y
  obtain ⟨u,v0,_,u0⟩ := G.step_eq g h a (histories (p := p) l hl (Fin.last _)) hv y q
  change (G.visit (origin t) (p.steps+1)).map Prod.fst = some ((origin t).1)
  rw [o,show G.visit (l 0) (p.steps+1) = some u from v0]
  exact congrArg some u0

end Guide

variable {n : ℕ}
theorem Pairing.track_length (P : Pairing n) (j) : (P.track j).steps < n := by
  have a := Finset.card_le_univ (Orbit.cycle P.cycleMap (seed P.cycleMap j))
  rw [cycle_card,← size_eq,Fintype.card_fin] at a
  exact a

end Holant.Oracle.Tour
