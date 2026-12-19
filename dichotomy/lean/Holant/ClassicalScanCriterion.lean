import Holant.ClassicalGridCriterion
import Holant.ClassicalScanSupport
import Holant.ClassicalScanGrid

/-!
# Local alternatives for one controlled test

A cut returns the displayed center and the displayed exchange.
After a strict register growth the old tensor factors can be reset.
If the registers agree, the slot change either strictly lowers the
cost or provides a terminal certificate for every occupied label.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open MatchedSpace Conditional Replay

variable {X Y Z I J α C D : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D X} {Q : Placement C D Y} {V : Placement C D Z}
  {A : Audience α D} {R : Placement α D X}
  {E : J → Op X} {F : I → Op Z} {K : Op X} {L : Grid E}
  {p : I → J} {i : L.I} {U : I → Type} [∀ a, Fintype (U a)] [∀ a, DecidableEq (U a)]
  {M : I → Op (X × Y)} {T : ∀ a, Op (L.T (p a) i × U a)}

def Outcome (A : Audience α D) (R : Placement α D X) (S : Set (Gate G D))
    (P : Placement C D X) (K : Op X) (L : Grid E) (i : L.I)
    (F : I → Op Z) (M : I → Op (X × Y)) (done : Prop) : Prop :=
  ∃ (N : Blocks X (Z × Y)) (c : ℂ), c ≠ 0 ∧ N.rho = c • Center.retain F M ∧
    (P.pair P).Allows S (Center.exchangeGate N) ∧ A.double R (Center.exchangeGate N) ∧
    RegisterAt A R S P K (block N) ∧
    (Fintype.card J < N.n ∨ ∃ e : Fin N.n ≃ J, (∀ j, E (e j) = block N j) ∧
      ∃ U : ∀ j, Split (L.position i j) N (e.symm j),
        (splitter i N e U).nextGrid.Ready (allowed P S A R) ∧
        ((splitter i N e U).nextGrid.cost < L.cost ∨ done))

theorem probe (H : Physical S) (h : RegisterAt A R S P K E)
    (k : L.Ready (allowed P S A R))
    (hf : Sectors F) (hc : (V.pair V).Allows S (Register.control F F))
    (hg : (V.pair (P.pair Q)).Allows S (Register.control F M))
    (hr : Recoverable A R (Center.retain F M))
    (hm : Covers K (fun a => left (M a))) (hn : K ≠ 0)
    (hp : ∀ a, E (p a) * left (M a) = left (M a))
    (hs : ∀ a, M a ≠ 0 → (T a).PosSemidef ∧ trace (T a) = 1 ∧
      Nonempty (Presentation (L.position i (p a)) (T a) (M a))) :
    Outcome A R S P K L i F M (∀ a, M a ≠ 0 → Terminal (T a)) := by
  have pos (a : I) : (M a).PosSemidef := by
    by_cases he : M a = 0
    · rw [he]; exact Matrix.PosSemidef.zero
    exact (Classical.choice (hs a he).2.2).positive (hs a he).1
  obtain ⟨N,c,hnc,hrho,hw,hq,hreg,hchoice⟩ := h.split_joint H hf pos hp hg hm hn hr
  refine ⟨N,c,hnc,hrho,hw,hq,hreg,?_⟩
  rcases hchoice with strict | ⟨e,he⟩
  · exact .inl strict
  refine .inr ⟨e,he,?_⟩
  have phys (a : I) (ha : M a ≠ 0) :
      Center.slices (M a) = Center.sector N (e.symm (p a)) := by
    apply Center.common_space hf hnc hrho a _ (pos a)
    · rw [← he,Equiv.apply_symm_apply,hp]
    intro hz
    apply ha
    apply (pos a).trace_eq_zero_iff.mp
    rw [← left_trace,hz,Matrix.trace_zero]
  have inside (j : J) : Center.sector N (e.symm j) ≤
      LinearMap.range (action (L.position i j)) := by
    obtain ⟨a,rfl,ha⟩ := covered h.sectors h.total hm hp j
    have ha' : M a ≠ 0 := by
      intro hz
      apply ha
      rw [hz]
      ext
      simp [Channel.left]
    obtain ⟨ht,_,⟨W⟩⟩ := hs a ha'
    rw [← phys a ha',W.slices ht]
    rintro _ ⟨D,_,rfl⟩
    exact ⟨D,rfl⟩
  obtain ⟨W,hg',hW⟩ := step i N e k (allowed_test h) ⟨hw,hq⟩ he inside
  refine ⟨W,hg',hW.imp_right ?_⟩
  intro hW a ha
  obtain ⟨ht,ht',⟨B⟩⟩ := hs a ha
  apply B.terminal (W (p a)) ht (chart_iso (L.iso _) i) _ ht'
    (selected H hf hc hg a) (phys a ha) (hW _)
  rw [position,chart_support,L.supp,← he,Equiv.apply_symm_apply]

end Slot.Grid


end Holant.Pauli

