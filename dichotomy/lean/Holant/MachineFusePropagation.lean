import Holant.MachineFuseProject

/-!
# Sending a line register into a second slot

One multiplication by the physical density and one exchange suffice.
The input at the transmitting slot and the density at the receiving
slot may be obtained at different histories.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Slot
open scoped Kronecker
variable {C D X A B I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {h k : History S} {P : Placement C D X}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [Fintype J] (H : Physical S) {U : Matrix X (A × B) ℂ}

omit [DecidableEq X] in
theorem transmitted {R : Op (X × X)} {M N : Op X} {c : ℂ}
    (e : R *ᵥ pack M = c • pack N) :
    Channel.expand R (outer M) = (c * star c) • outer N := by
  rw [outer,Channel.expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,e,star_smul]
  ext
  simp only [outer,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring

include H in
theorem Copies.linear {R : Op (X × X)} {M N : I → Op X} {c : ℂ}
    (hg : h.Copies P M) (hr : h.Has (matrices P) R)
    (hc : c ≠ 0) (e : ∀ i, R *ᵥ pack (M i) = c • pack (N i)) :
    h.Copies P N := by
  have h2 := hr.pair H hr
  have h0 : h.Has ((matrices P).pair (matrices P))
      (Channel.expand (R ⊗ₖ R) (Register.control (outer ∘ M) (outer ∘ M))) :=
    (h2.mul hg).mul (h2.adjoint H)
  simp only [Register.control,expand_sum,expand_pair,Function.comp_apply,
    transmitted (e _)] at h0
  exact Copies.from_scalar (mul_ne_zero hc (star_ne_zero.mpr hc)) h0

include H in
theorem Copies.propagate {W : Op X} {M : I → Op X} {N : I → Op A} {c : ℂ}
    (hg : h.Copies P M) (hw : k.Has P W)
    (he : k.Has (P.pair P) (Channel.expand (U ⊗ₖ U) (flipGate (swapLeft A B))))
    (hc : c ≠ 0)
    (e : ∀ i Y, trace (Slot.action U Y * (W * M i)) = trace (Y * (c • N i))) :
    (h.join k).Copies P (fun i => Slot.action U (N i)) := by
  have hr := ((k.constant H (Grid.flip_physical H P)).mul he).reverse
  have ht := hr.mul (hw.pair H (k.one H P.dual))
  refine (hg.append H k).linear H (ht.prepend H h) hc ?_
  intro i
  rw [← Matrix.mulVec_mulVec,multiply_left]
  change readExchange _ *ᵥ pack (W * M i) = _
  rw [read_slot U _ _ (e i),map_smul,map_smul]

include H in
theorem selected {E : J → Op X} (L : Grid E) (a : J) (hs : Conditional.Sectors E)
    (hp : h.Has P (E a)) (i : L.I)
    (hg : (P.pair P).Allows S (L.gate {i})) :
    h.Has (P.pair P)
      (Channel.expand (Slot.chart (L.V a) i ⊗ₖ Slot.chart (L.V a) i)
        (flipGate (swapLeft (L.T a i) (rest (L.T a) i)))) := by
  rw [← exchange_chart]
  have he : (E a ⊗ₖ E a) * L.gate {i} = exchange (L.V a) {i} := by
    rw [Grid.gate,Matrix.mul_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
      (L.fixed a _).1]
    intro j _ hj
    rw [← L.supp,← exchange_empty]
    exact L.apart hs hj.symm _ _
  rw [← he]
  exact (hp.pair H hp).mul (h.constant H hg)

end Holant.Pauli.History
