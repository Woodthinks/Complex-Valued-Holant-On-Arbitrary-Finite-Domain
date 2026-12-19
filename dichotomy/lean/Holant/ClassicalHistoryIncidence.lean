import Holant.ClassicalHistoryTriangle
import Holant.ClassicalHilbertTriangle
import Holant.ClassicalHistoryGram

/-!
# Incidence and commutation tests on a virtual position

The triangle test on the ambient wires computes a positive multiple
of the incidence on the chosen factor. Compressing its positive tests
also accounts for the comparison of the two orders of multiplication.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Mixing Physical Triangle Slot.Hilbert

variable {C D X A B I Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Zero I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype Y] [DecidableEq Y]
  (h : History S) (H : Physical S) (P : Placement C D X)
  {U : Matrix X (A × B) ℂ} {E : I → Op (A × A)}

include H in
omit [DecidableEq I] [Nonempty A] in
theorem incidence (hu : Uᴴ * U = 1)
    (e : Register.Resolution E) (L : Splitting A I) (he : ∀ i, L.proj i = matrixProject (E i))
    (hg : h.Has ((matrices P).pair (matrices P))
      (expand (lift U ⊗ₖ lift U) (Register.control E E))) :
    Reader.Pass (Reader.cube E L.weight) ∧ Reader.Pass
      (Reader.controlled E E (Reader.comparison E L.weight)) := by
  let F := fun i => expand (lift U) (E i)
  rw [← MatchedSpace.control_expand] at hg
  have ht := h.triangle H P F hg
  have hc : Reader.cube F (fun i j k => trace (cell F i j k * state X)) =
      (factor B * factor B) • Reader.cube F L.weight := by
    unfold F
    simp only [Reader.cube,Reader.controlled,trace_cell hu,Triangle.weight e L he,
      Finset.smul_sum,smul_smul]
  rw [hc] at ht
  have hn : factor B * factor B ≠ 0 := mul_ne_zero pos.ne' pos.ne'
  have hf := ht.smul (factor B * factor B)⁻¹
  rw [inv_smul_smul₀ hn] at hf
  exact h.comparisons H (matrices P) (iso hu) e L.weight hf

include H in
theorem basis (hu : Uᴴ * U = 1) (R : Reader E Y)
    (e : Register.Resolution E) (L : Splitting A I) (he : ∀ i, L.proj i = matrixProject (E i))
    (hg : h.Has ((matrices P).pair (matrices P))
      (expand (lift U ⊗ₖ lift U) (Register.control E E))) :
    ∃ (_ : AddCommGroup I) (T : Projective A I),
      ∀ i, E i = T.lineProjector i := by
  obtain ⟨ht,hc⟩ := h.incidence H P hu e L he hg
  obtain ⟨M,hM,hm⟩ := (R.pair R).support R (fun p => L.weight p.1 p.2)
    (fun _ _ => L.weight_nonnegative _ _ _) ht
  have hp : L.Positive := ⟨M,hM,fun i j k => (hm (i,j) k).trans (L.weight_hits i j k)⟩
  let T := L.lines hp
  have htest : T.CommutationTest := by
    obtain ⟨N,hN,hn⟩ := R.support R (Reader.comparison E L.weight)
      (Reader.comparison_nonnegative e L.weight_nonnegative) hc
    have hit (s u t : I) : L.weight s u t ≠ 0 ↔ u = T.op s t :=
      (L.weight_hits s u t).trans (T.hit_iff_product s t u)
    refine ⟨N,hN,?_⟩
    intro s t
    rw [hn]
    change Reader.comparison E L.weight s t ≠ 0 ↔ T.op s t = T.op t s
    rw [Reader.comparison,Finset.sum_eq_single (T.op s t)]
    · rw [mul_ne_zero_iff,mul_ne_zero_iff,hit,hit,eq_self,true_and,and_iff_right (e.trace_ne _)]
    · intro u _ hne
      have hz := not_not.mp (mt (hit s u t).mp hne)
      rw [hz,zero_mul,mul_zero]
    exact fun hf => (hf (Finset.mem_univ _)).elim
  exact ⟨T.group htest,T.projective htest,fun i => project_formula T i (E i) (he i) (e.adj i)⟩

open MatchedSpace

def Registered (h : History S) (P : Placement C D X) (U : Matrix X (A × B) ℂ) : Prop :=
  ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective A (Fin n)),
    n = Fintype.card A ^ 2 ∧ h.Has ((matrices P).pair (matrices P))
      (expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector))

variable {Z K : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
  [Fintype K] [DecidableEq K] [Nonempty K] {V : Matrix Y (Z × K) ℂ}
  {Q : Placement C D Y}

include H in
theorem from_register (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {J : Op ((A × A) × (Z × Z))}
    (hg : h.Has ((matrices P).pair (matrices Q)) (expand (lift U ⊗ₖ lift V) J))
    (hp : J.PosSemidef) (hn : J ≠ 0)
    (hleft : ∀ c : ℂ, c ≠ 0 → (c • J).PosSemidef → (left (c • J)).PosDef)
    (he : ∀ c : ℂ, c ≠ 0 → Contains (c • J) (flatten (1 : Op A)) (flatten (1 : Op Z)))
    (hs : ∀ c : ℂ, c ≠ 0 → UniqueLeft (c • J) (flatten (1 : Op A)) (flatten (1 : Op Z))) :
    h.Registered P U := by
  obtain ⟨c,M,hc,hm,gate⟩ := hg.blocks H (iso hu) (iso hv) hp hn
  have hpos := M.rho_pos
  rw [hm] at hpos
  have hl := hleft c hc hpos
  have ht := he c hc
  have hk := hs c hc
  rw [← hm] at hl ht hk
  have hx : flatten (1 : Op A) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  have hy : flatten (1 : Op Z) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  obtain ⟨i,s,z,hi,hz⟩ := singleton_block M ht hk hx hy
  let _ : Zero (Fin M.n) := ⟨i⟩
  have href (T : Op A) : matrixProject (block M 0) T =
      (trace T / (Fintype.card A : ℂ)) • (1 : Op A) := by
    change matrixProject (block M i) T = _
    rw [hi]
    exact projected_identity M.L s hz T
  let L := MatchedSpace.split M hl href
  obtain ⟨F,T,hT⟩ := h.basis H P hu (Reader.ofBlocks M hl)
    (Reader.ofBlocksResolved M hl) L (fun _ => rfl) gate
  refine ⟨M.n,F,T,(Fintype.card_fin M.n).symm.trans T.cardinality,?_⟩
  have hq : block M = T.lineProjector := funext hT
  rwa [hq] at gate

end History

end Holant.Pauli

