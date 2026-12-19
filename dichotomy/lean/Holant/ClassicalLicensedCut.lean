import Holant.ClassicalLicensedSupport

/-!
# Simultaneous admissible splitting of a controlled cut

All live labels on the right are retained for a single matched
test. The resulting center and exchange use the same summands.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay

open Conditional Center MatchedSpace

variable {α C D X Y I J B : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {A : Audience α D}
  [Fintype X] [DecidableEq X] [Fintype Y] [Fintype I] [Fintype J]
  {P : Placement C D X} {Q : Placement C D Y} {K : Op X}
  {R : Placement α D X} {T : Placement α D Y} {e : X ≃ Y}
  [DecidableEq Y] [Fintype B] [DecidableEq B] [DecidableEq D]
  {U : Placement C D B} {E : I → Op B} {F : J → Op X}


/-- Contexts used at one incidence after scalar normalization. -/
def Recoverable (A : Audience α D) (R : Placement α D X) {Z : Type}
    [Fintype Z] (L : Op (X × Z)) : Prop :=
  ∀ (M : Blocks X Z) (c : ℂ), c ≠ 0 → M.rho = c • L →
  ∀ W ∈ A.ctx R, ∃ (T : System α D) (V : Placement α D Z),
    Audience.agrees R T W ∧ cut T.Good M ∧ T.Has (R.pair V) M.rho

theorem Licensed.joint (H : Physical S) (h : Sectors E) (k : Licensed A R S P K F)
    {L : I → Op (X × Y)} {parent : I → J} (hp : ∀ i, (L i).PosSemidef)
    (hs : ∀ i, F (parent i) * Channel.left (L i) = Channel.left (L i))
    (hv : (U.pair (P.pair Q)).Allows S (Register.control E L))
    (hm : Covers K (fun i => Channel.left (L i))) (hn : K ≠ 0)
    (he : Recoverable A R (retain E L)) :
    ∃ (M : Blocks X (B × Y)) (c : ℂ), c ≠ 0 ∧ M.rho = c • retain E L ∧
      (P.pair P).Allows S (exchangeGate M) ∧ A.double R (exchangeGate M) ∧
      ∃ e : Fin M.n ≃ J, ∀ i, F (e i) = block M i := by
  have hc : SupportOf (Channel.left (retain E L)) K := by
    rw [left_retain]
    exact weighted hm (fun i => left_pos (hp i)) h.strict
  have hl : retain E L ≠ 0 := by
    intro hz
    have hf := hc.kernel 1 (by rw [hz,Matrix.mul_one]; ext; simp [Channel.left])
    exact hn (by rwa [Matrix.mul_one] at hf)
  have hg : (P.pair (U.pair Q)).Allows S (retain E L) := (order U P Q).move hv
  obtain ⟨c,hm',hM⟩ := H.positive _ _ hg (positive_retain h hp) hl
  have hq : (P.pair (U.pair Q)).Allows S (c • retain E L) := OpenCone.smul hg c
  obtain ⟨M,hc',hg',hv'⟩ := Center.realized H.adjoint hq hM
  have ha (j : Fin M.n) : A.single R (block M j) := by
    intro W hw
    obtain ⟨T,V,ht,hcut,hr⟩ := he M c hm' hc' W hw
    exact ht.1 _ (T.center hcut hr j)
  refine ⟨M,c,hm',hc',hv',?_,?_⟩
  · intro W hw
    obtain ⟨T,V,ht,hcut,hr⟩ := he M c hm' hc' W hw
    exact ht.2 _ (T.exchange hcut hr)
  exact k.same_center (by rw [hc',left_smul]; exact scale_support hc hm')
    (fun j => by rw [hc']; exact scale_compatible (compatible h k.sectors hp hs j) c) hg' ha

end Replay

end Holant.Pauli

