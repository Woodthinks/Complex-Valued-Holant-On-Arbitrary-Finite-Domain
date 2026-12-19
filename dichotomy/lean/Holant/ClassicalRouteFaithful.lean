import Holant.ClassicalRouteDetect
import Holant.ClassicalRouteSchedule
import Holant.MachineTransitionRelabel

/-!
# Faithfulness of residue keys

The local input data need only be related at individual visits.
An arbitrary reachable word is compared with any second word using
the trace pairing. Its reduction separates the two words whenever
their complex maps differ.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {α D X Y O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)} [CommRing O] [Field K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}

def StepAt (P Q : Matrix (Fin d) (Fin d) K) (T : Box d K) : Prop :=
  ∃ (M : Matrix (Fin d) (Fin d) K) (p : Prop), Step P Q M T p

structure Model (B : Oracle.Transfer.Visits Y b d K n) where
  E : Fin (n+2) → Fin b → Matrix (Fin d) (Fin d) K
  initial : ∀ v ∈ B.initial, StepAt (E 0 v.1) (E 0 v.2.1) v.2.2
  entry : ∀ i v, v ∈ B.options i →
    StepAt (E i.castSucc v.1) (E i.succ v.2.1) v.2.2

theorem Model.product (T : Model B) {i : Fin (B.schedule.steps+1)} {v : Key b d K}
    (h : B.schedule.Reaches i v) : StepAt (T.E 0 v.1) (T.E i v.2.1) v.2.2 := by
  induction h with
  | start g => exact T.initial _ g
  | @next j u v _ g e ih =>
    obtain ⟨M,p,h⟩ := ih
    obtain ⟨N,q,k⟩ := T.entry j v g
    rw [e] at h
    exact ⟨M*N,p ∧ q,h.comp k⟩

structure Comparison (φ : O →+* ℂ) (ρ : O →+* K) (d : ℕ) where
  Pos : Type
  reads : Pos → Pos → Map (Fin d) (Fin d) → Box d K → Prop
  functional : ∀ {s t M R T}, reads s t M R → reads s t M T → R = T
  multiply : ∀ {s t u M N R T},
    reads s t M R → reads t u N T → reads s u (M * N) (R * T)
  zero : ∀ {s t M N R T},
    reads s t M R → reads s t N T → pairing M N = 0 → pairing R T = 0
  moment : ∀ {s M R}, reads s s M R → ∀ m : ℕ,∃ z : O,φ z = gate m M ∧ ρ z = gate m R

def Comparison.ofFrames (φ : O →+* ℂ) (ρ : O →+* K) (h : Function.Injective φ) :
    Comparison φ ρ d where
  Pos := Coordinates (Fin d) ℂ
  reads := Rel φ ρ
  functional t s := t.functional h s
  multiply t s := t.mul s
  zero t s := t.zero h s
  moment t m := t.moment_lift m

structure Passage (S : Set (Gate G D)) (φ : O →+* ℂ) (ρ : O →+* K)
    (A : Oracle.Transfer.Visits X b d ℂ n) (B : Oracle.Transfer.Visits Y b d K n) where
  cert : Lists S A.schedule
  model : Model B
  hermitian : ∀ k, (cert.E 0 k)ᴴ = cert.E 0 k
  comparison : Comparison φ ρ d
  frame : Fin (n+2) → comparison.Pos

namespace Passage

variable {φ : O →+* ℂ} {ρ : O →+* K} (L : Passage S φ ρ A B)

def rel (i : Fin (n+2)) (u : Key b d ℂ) (v : Key b d K) : Prop :=
  A.schedule.Reaches i u ∧ B.schedule.Reaches i v ∧
    Transferred (L.comparison.reads (L.frame 0) (L.frame i)) u v

def localRel (i : Fin (n+1)) : Key b d ℂ → Key b d K → Prop :=
  Transferred (L.comparison.reads (L.frame i.castSucc) (L.frame i.succ))

omit [DecidableEq D] [Nonempty D] in
theorem functional {i u v w} (h : L.rel i u v) (g : L.rel i u w) : v = w := by
  obtain ⟨_,_,ha,hb,hc⟩ := h
  obtain ⟨_,_,ga,gb,gc⟩ := g
  exact Prod.ext (ha.symm.trans ga) (Prod.ext (hb.symm.trans gb) (L.comparison.functional hc gc))

theorem reflects (H : Physical S) {i u v w} (h : L.rel i u v) (g : L.rel i w v) : u = w := by
  obtain ⟨hu,hv,ha,hb,hc⟩ := h
  obtain ⟨hw,_,ga,gb,gc⟩ := g
  have e := ha.trans ga.symm
  have f := hb.trans gb.symm
  obtain ⟨_,_,h₁⟩ := L.cert.product hu
  obtain ⟨_,_,h₂⟩ := L.cert.product hw
  obtain ⟨_,_,h₃⟩ := L.model.product hv
  rw [e,f] at h₁
  refine Prod.ext e (Prod.ext f ?_)
  by_contra hne
  have hz := Both.separates H (L.cert.pair H i hu hw) (L.hermitian _) h₁ h₂ hne
  exact self_ne h₃ (L.comparison.zero hc gc hz)

omit [DecidableEq D] [Nonempty D] in
theorem append {i : Fin (n+1)} {u v x y}
    (h : L.rel i.castSucc u v) (hx : x ∈ A.options i) (hy : y ∈ B.options i)
    (q : L.localRel i x y) (e : u.2.1 = x.1) :
    L.rel i.succ (multiply u x) (multiply v y) := by
  obtain ⟨hu,hv,ha,hb,hc⟩ := h
  exact ⟨hu.next hx e,hv.next hy (hb.symm.trans (e.trans q.1)),ha,q.2.1,L.comparison.multiply hc q.2.2⟩

end Passage

end Route

end Holant.Pauli

