import Holant.MachineFuseJoin
import Holant.MachineFuseEndpoint

/-!
# Simultaneous tests of independently propagated registers

The history carrying the ket is extended by independent copies of
all the finite registration witnesses. This yields a single joint
test even when the line systems were recovered at different sites.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Physical Change Slot Slot.Hilbert
open scoped Kronecker
open Oracle.Chart.Weyl

variable {C D X Y I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {P : Placement C D X} {Q : Placement C D Y} {h : History S} {R : Op Y}
  (H : Physical S)

include H in
theorem combine_all [Fintype I] (M : I → Op X)
    (h0 : h.Has Q R) (h1 : ∀ i, ∃ k : History S, k.Has P (M i)) :
    ∃ L : History S, L.Has Q R ∧ ∀ i, L.Has P (M i) := by
  classical
  have a (s : Finset I) : ∃ L : History S, L.Has Q R ∧ ∀ i ∈ s, L.Has P (M i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨h,h0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨L,hl,hh⟩ := ih
      obtain ⟨k,hk⟩ := h1 i
      refine ⟨L.join k,hl.append H k,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hk.prepend H L
      exact (hh _ hj).append H k
  obtain ⟨L,hl,hh⟩ := a Finset.univ
  exact ⟨L,hl,fun i => hh i (Finset.mem_univ _)⟩

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
  {s : Finset I} {f : Config B → ℂ} {V : Matrix X (Config B) ℂ}
  {G : s → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i : s, Projective (B i) (G i))
  (hv : Vᴴ * V = 1)
  (hf : h.Has P (expand V (vecMulVec f (star f))))
  (hg : ∀ i : s, ∃ k : History S, k.Copies P (fun j => action (chart V i.val) ((T i).U j)))

include H hv hf hg in
theorem joint_test {e : Ready f} (r : e.Retained s) (W : e.Family)
    {z : Config B} (hz : f z ≠ 0) :
    ProductTest (D := fun i : s => B i) (fun i => (T i).lineProjector)
      (r.registered W z) (r.mass W • star (r.registered W z)) := by
  let M := fun i : s => expand (lift (chart V i.val) ⊗ₖ lift (chart V i.val))
    (Register.control (T i).lineProjector (T i).lineProjector)
  have h1 (i : s) : ∃ k : History S,
      k.Has ((matrices P).pair (matrices P)) (M i) := by
    obtain ⟨k,hk⟩ := hg i
    exact ⟨k,(copied_iff _ _).mpr hk⟩
  obtain ⟨_,h0,h2⟩ := combine_all H M hf h1
  exact product_test T H hv h0 h2 r W hz

end Holant.Pauli.History
