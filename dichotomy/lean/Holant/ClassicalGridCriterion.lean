import Holant.ClassicalPresentation

/-!
# The controlled slot criterion

Use one physical cut and one arithmetic replay for all local labels.
The common physical splitter has scalar or full intrinsic action.
Consequently the normalized virtual cut at every nonzero local
tuple is terminal.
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

theorem covered {M : I → Op X} (h : Sectors E) (k : ∑ j, E j = K)
    (hp : Covers K M) (hl : ∀ a, E (p a) * M a = M a) (j : J) :
    ∃ a, p a = j ∧ M a ≠ 0 := by
  by_contra! hg
  have he (a : I) : E j * M a = 0 := by
    by_cases ht : p a = j
    · rw [hg a ht,Matrix.mul_zero]
    rw [← hl a,← Matrix.mul_assoc,h.orth _ _ (Ne.symm ht),Matrix.zero_mul]
  have hs := hp.span (1 + E j) (fun a => by rw [Matrix.add_mul,Matrix.one_mul,he,add_zero])
  rw [Matrix.add_mul,Matrix.one_mul,add_eq_left,← k,h.fix_sum] at hs
  exact h.live j hs

theorem criterion (H : Physical S) (h : Licensed A R S P K E)
    (k : L.Minimal (allowed P S A R))
    (hf : Sectors F) (hc : (V.pair V).Allows S (Register.control F F))
    (hg : (V.pair (P.pair Q)).Allows S (Register.control F M))
    (hr : Recoverable A R (Center.retain F M))
    (hm : Covers K (fun a => left (M a))) (hn : K ≠ 0)
    (hp : ∀ a, E (p a) * left (M a) = left (M a))
    (hs : ∀ a, M a ≠ 0 → (T a).PosSemidef ∧ trace (T a) = 1 ∧
      Nonempty (Presentation (L.position i (p a)) (T a) (M a))) :
    ∀ a, M a ≠ 0 → Terminal (T a) := by
  have pos (a : I) : (M a).PosSemidef := by
    by_cases he : M a = 0
    · rw [he]; exact Matrix.PosSemidef.zero
    exact (Classical.choice (hs a he).2.2).positive (hs a he).1
  obtain ⟨N,c,hnc,hrho,hw,hq,e,he⟩ := h.joint H hf pos hp hg hm hn hr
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
  obtain ⟨W,hW⟩ := terminal i N e k (allowed_test h.toRegisterAt) ⟨hw,hq⟩ he inside
  intro a ha
  obtain ⟨ht,ht',⟨B⟩⟩ := hs a ha
  apply B.terminal (W (p a)) ht (chart_iso (L.iso _) i) _ ht'
    (selected H hf hc hg a) (phys a ha) (hW _)
  rw [position,chart_support,L.supp,← he,Equiv.apply_symm_apply]

end Slot.Grid

end Holant.Pauli

