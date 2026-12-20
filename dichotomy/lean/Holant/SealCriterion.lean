import Holant.ConnectedMatched
import Holant.SealBouquet
import Holant.SealGadget
import Holant.SealShape

/-! The two-loop and connected-base criteria are equivalent. Sealing
a failed gadget yields a base with the same ordered vertices. A cut
then localizes failure, and hence hardness, to a connected base. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

/-- A single failing four-port gadget forces every algebraic minimum
of its sealed base to be nonzero and to fail the trace-one test. -/
theorem failed_seal (g : Gadget F) (hf : ¬ Directed.PassesBase g.eval) :
    ∃ G : Instance F, G.vertices = g.vertices ∧ G.edges = g.edges + 2 ∧
      ∀ R : Representative G, R.val ≠ 0 ∧ ¬ R.Matched := by
  obtain ⟨G,e,hv,he,h⟩ := seal_gadget g
  refine ⟨G,hv,he,fun R => ?_⟩
  obtain ⟨M,hm,hz,hb⟩ := h R
  have bad := mt (Invariant.passes_of_values hb).mp hf
  constructor
  · intro hr
    apply bad
    rw [hz hr]
    change Directed.PassesBase (0 : Four D)
    exact Directed.passes_iff_exists.mpr ⟨0,Gauge.mem_closure _,
      Directed.reflected_balanced (by intro i j k l; simp),.inl rfl⟩
  · exact fun hr => bad (Seal.passes_of_starters (physical_of_sealed e (R.matched_iff.mp hr) hm))

/-- The hard connected base needs no more vertices than the gadget.
This counts the vertices, including explicit identity vertices, in
the same incidence model on both sides. -/
theorem connected_obstruction (g : Gadget F) (hf : ¬ Directed.PassesBase g.eval) :
    ∃ H : Instance F, H.vertices ≤ g.vertices ∧ Connected H ∧ 0 < H.edges ∧
      CoverHard H ∧ ∃ R : Representative H, R.val ≠ 0 ∧ ¬ R.Matched := by
  obtain ⟨G,hv,_,h⟩ := failed_seal g hf
  obtain ⟨T⟩ := representative_exists G
  by_contra missing
  refine (h T).2 (matched_up_to g.vertices ?_ G hv.le T (h T).1)
  intro H hn hc he R hr
  by_contra failed
  exact missing ⟨H,hn,hc,he,R.hard_on_failure failed,R,hr,failed⟩

theorem directed_iff_matched : Directed.Passes F ↔ MatchedOnCovers F := by
  refine ⟨matched_of_directed,fun h g => ?_⟩
  by_contra hf
  obtain ⟨G,_,_,bad⟩ := failed_seal g hf
  obtain ⟨R⟩ := representative_exists G
  exact (bad R).2 (h G R (bad R).1)

theorem directed_iff_connected : Directed.Passes F ↔ ConnectedMatched F :=
  directed_iff_matched.trans connected_iff_matched.symm

end Holant.Many
