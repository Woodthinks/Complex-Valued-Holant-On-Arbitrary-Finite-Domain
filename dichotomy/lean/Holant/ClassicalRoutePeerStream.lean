import Holant.ClassicalRoutePrimitive
import Holant.ClassicalRouteReverse

/-! The stream of the actual opposite endpoint is the reversed formal
word. Thus phase insertions read on the opposite incidence belong to
the reversed cycle, even when the period changes the sector label. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Unregistered

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

def peerState (a : W.Unregistered f) : W.Unregistered f := by
  refine ⟨W.peer a.val,?_⟩
  obtain ⟨M,g⟩ := to_peer a.val
  exact mt (g.hit f).mpr a.property

variable (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))

theorem reverseAt_peer (a : W.Unregistered f) {q : ℕ} (hq : 0 < q)
    (hp : ∀ a k, trace hf hs a (k+q) = trace hf hs a k) :
    reverseAt (he := he) hf hs H hq hp (⟨trace hf hs a,a,rfl⟩ : Lists hf hs) =
      (⟨trace hf hs (peerState a),peerState a,rfl⟩ : Lists hf hs) := by
  let z := (next hf hs)^[q] a
  have hz : trace hf hs (peerState z) = trace hf hs (peerState a) := by
    obtain ⟨M,hM⟩ := trace_path hf hs a q
    obtain ⟨P,hP⟩ := hM.reversed_points
    have hshift := hP.trace_shift (he := he) H hf hs (peerState z).property (peerState a).property
    funext n
    exact (hp (peerState z) n).symm.trans (congrFun hshift n).symm
  apply Subtype.ext
  funext n
  change W.oppositeFormal he (trace hf hs a (q-n%q)) = trace hf hs (peerState a) n
  let m := n%q
  let b := (next hf hs)^[q-m] a
  have hiter : (next hf hs)^[m] b = z := by
    change (next hf hs)^[m] ((next hf hs)^[q-m] a) = _
    rw [← Function.iterate_add_apply,show m+(q-m)=q by have := Nat.mod_lt n hq; omega]
  have h := trace_path hf hs b m
  rw [hiter] at h
  obtain ⟨M,hM⟩ := h
  obtain ⟨P,hP⟩ := hM.reversed_points
  have heq := hP.trace_endpoint (he := he) H hf hs (peerState z).property
  have hformal : trace hf hs (peerState z) m = W.oppositeFormal he (trace hf hs a (q-m)) :=
    heq.trans (formal_peer (he := he) b.val)
  have hm (j : ℕ) : trace hf hs (peerState a) (m+q*j) = trace hf hs (peerState a) m := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,hp,ih]
  have hn : trace hf hs (peerState a) n = trace hf hs (peerState a) m := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact hm _
  exact hformal.symm.trans ((congrFun hz m).trans hn.symm)

end Holant.Pauli.Sites.Selection.Unregistered
