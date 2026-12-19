import Holant.ClassicalLicensedCut

/-!
# Local tests for strict register refinements

A simultaneous test gives a new register and a map to the old sectors.
The two possibilities are strict growth or equality in every occupied block.
The comparison uses only the current register.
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
  {E : I → Op X} {F : J → Op X}


theorem RegisterAt.split_support (h : RegisterAt A R S P K F) {M : I → Op X}
    (hp : ∀ i, (M i).PosSemidef) (hc : Covers K M) (hg : Copied S P (supports hp))
    (ha : ∀ i, A.single R (supports hp i)) (parent : I → J)
    (hs : ∀ i, F (parent i) * M i = M i) :
    RegisterAt A R S P K (named (supports hp)) ∧
      (Fintype.card J < Fintype.card (Name (supports hp)) ∨
      ∀ i, M i ≠ 0 → supports hp i = F (parent i)) := by
  have hk : RegisterAt A R S P K (named (supports hp)) := by
    refine ⟨⟨hg.sectors,hc.total hp hg.sectors,hg.equality⟩,fun p => ?_⟩
    obtain ⟨t,ht⟩ := named_exists p
    rw [← ht]
    exact ha t
  have hu (p : Name (supports hp)) : ∃ j, F j * named (supports hp) p = named (supports hp) p := by
    obtain ⟨t,ht⟩ := named_exists p
    rw [← ht]
    exact ⟨parent t,support_fixed (hp t) (hs t)⟩
  refine ⟨hk,or_iff_not_imp_left.mpr ?_⟩
  intro he i hi
  have hn : supports hp i ≠ 0 := by
    intro hz
    have he := (powerAt_support (hp i)).fixed
    change supports hp i * M i = M i at he
    rw [hz,Matrix.zero_mul] at he
    exact hi he.symm
  let q : Name (supports hp) := ⟨Set.rangeFactorization _ i,hn⟩
  choose f hf using hu
  have hb := h.sectors.same (h.total.trans hk.total.symm) f hf (not_lt.mp he)
  have hq : F (parent i) * named (supports hp) q = named (supports hp) q :=
    support_fixed (hp i) (hs i)
  rw [h.sectors.under_unique (hk.sectors.live q) hq (hf q),hb.2]
  rfl

theorem RegisterAt.split_center [DecidableEq Y] (h : RegisterAt A R S P K E) {M : Blocks X Y}
    (hs : SupportOf (Channel.left M.rho) K)
    (hp : ∀ j, Compatible M.rho (E j))
    (hg : (P.pair P).Allows S (Register.control (block M) (block M)))
    (ha : ∀ j, A.single R (block M j)) :
    RegisterAt A R S P K (block M) ∧
      (Fintype.card I < M.n ∨ ∃ e : Fin M.n ≃ I, ∀ i, E (e i) = block M i) := by
  have hc : RegisterAt A R S P K (block M) := ⟨⟨sector_list M,total hs,hg⟩,ha⟩
  refine ⟨hc,or_iff_not_imp_left.mpr ?_⟩
  intro hle
  choose f hf using parents h.sectors h.total hs hp
  obtain ⟨hb,he⟩ := h.sectors.same (h.total.trans hc.total.symm) f hf (by simpa using not_lt.mp hle)
  exact ⟨Equiv.ofBijective f hb,he⟩



theorem RegisterAt.split_joint [DecidableEq Y] [Fintype B] [DecidableEq B] [DecidableEq D]
    {U : Placement C D B} {E : I → Op B} (H : Physical S) (h : Sectors E) (k : RegisterAt A R S P K F)
    {L : I → Op (X × Y)} {parent : I → J} (hp : ∀ i, (L i).PosSemidef)
    (hs : ∀ i, F (parent i) * Channel.left (L i) = Channel.left (L i))
    (hv : (U.pair (P.pair Q)).Allows S (Register.control E L))
    (hm : Covers K (fun i => Channel.left (L i))) (hn : K ≠ 0)
    (he : Recoverable A R (retain E L)) :
    ∃ (M : Blocks X (B × Y)) (c : ℂ), c ≠ 0 ∧ M.rho = c • retain E L ∧
      (P.pair P).Allows S (exchangeGate M) ∧ A.double R (exchangeGate M) ∧
      RegisterAt A R S P K (block M) ∧
      (Fintype.card J < M.n ∨ ∃ e : Fin M.n ≃ J, ∀ i, F (e i) = block M i) := by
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
  exact k.split_center (by rw [hc',left_smul]; exact scale_support hc hm')
    (fun j => by rw [hc']; exact scale_compatible (compatible h k.sectors hp hs j) c) hg' ha

end Replay


end Holant.Pauli

