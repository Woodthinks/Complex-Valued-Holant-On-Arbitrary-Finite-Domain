import Holant.MachineFuseTriangle

/-!
# The mixed overlap test on one sector
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Triangle Slot.Hilbert
open scoped Kronecker ComplexOrder
variable {C D X A B I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [Fintype J] (H : Physical S) {U : Matrix X (A × B) ℂ}

include H in
theorem mixed (E : I → Op (X × X)) (F : J → Op (X × X))
    (he : h.Has ((matrices P).pair (matrices P)) (Register.control E E))
    (hf : h.Has ((matrices P).pair (matrices P)) (Register.control F F)) :
    h.Has (((matrices P).pair (matrices P)).pair (matrices P))
      (Reader.controlled (together E F) E (fun p k =>
        trace (((F p.2 ⊗ₖ (E p.1)ᵀ) ⊗ₖ E k) * state X))) := by
  let Γ := h.returns H P
  let a := operator X
  have hw : wire X ∈ Γ.gates a := h.constant H (H.wire P)
  have hp : Register.control E E ∈ Γ.gates (a.pair a) := he
  have hq : Register.control F F ∈ Γ.gates (a.pair a) := hf
  have ht := dual_control (wire_pair hw (wire_reverse hw)) hp
  have hc := close_control (pair_control (pair_control hq ht) hp) (state_mem hw)
  let M := ∑ p : (J × I) × I, trace (((F p.1.1 ⊗ₖ (E p.1.2)ᵀ) ⊗ₖ E p.2) * state X) •
    ((F p.1.1 ⊗ₖ E p.1.2) ⊗ₖ E p.2)
  have eq : Reader.controlled (together E F) E (fun p k =>
      trace (((F p.2 ⊗ₖ (E p.1)ᵀ) ⊗ₖ E k) * state X)) =
        M.submatrix (Reader.swap12 (X × X)) (Reader.swap12 (X × X)) := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
    change _ = M ((y,x),z) ((v,u),w)
    simp only [M,Reader.controlled,together,Fintype.sum_prod_type,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact Γ.order (.parallel (.swap a a) (.same a)) M hc

omit [Nonempty A] in
theorem mixed_restrict (hu : Uᴴ * U = 1) (E F K : Op (A × A)) :
    trace (((expand (lift U) E ⊗ₖ (expand (lift U) F)ᵀ) ⊗ₖ expand (lift U) K) * state X) =
      factor B * factor B * trace (((E ⊗ₖ Fᵀ) ⊗ₖ K) * state A) := by
  have he : (expand (lift U) E ⊗ₖ (expand (lift U) F)ᵀ) ⊗ₖ expand (lift U) K =
      expand (Slot.Hilbert.triple (lift U)) ((E ⊗ₖ Fᵀ) ⊗ₖ K) := by
    rw [middle,Slot.Hilbert.triple,expand_pair,expand_pair]
  rw [he,Channel.expand,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc ((E ⊗ₖ Fᵀ) ⊗ₖ K)]
  have ht := restriction hu
  rw [Channel.expand,Matrix.conjTranspose_conjTranspose] at ht
  rw [ht,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

variable [AddCommGroup I] [AddCommGroup J] (T : Projective A I) (V : Projective A J)

include H in
theorem coherent (hu : Uᴴ * U = 1)
    (hg : h.Copies P (fun i => Slot.action U (T.U i)))
    (hh : h.Copies P (fun i => Slot.action U (V.U i))) :
    ∃ e : J ≃ I, ∀ t, ∃ c : ℂ, c ≠ 0 ∧ V.U t = c • T.U (e t) := by
  classical
  let E := fun i => expand (lift U) (T.lineProjector i)
  let F := fun j => expand (lift U) (V.lineProjector j)
  have hp : h.Has ((matrices P).pair (matrices P)) (Register.control E E) := by
    simp only [E,line_formula]
    exact hg.scale _
  have hq : h.Has ((matrices P).pair (matrices P)) (Register.control F F) := by
    simp only [F,line_formula]
    exact hh.scale _
  have ht := mixed H E F hp hq
  let c := factor B * factor B * (Fintype.card A : ℂ)⁻¹ ^ 3
  have hn : c ≠ 0 := mul_ne_zero (mul_ne_zero pos.ne' pos.ne')
    (pow_ne_zero _ (inv_ne_zero Splitting.card_ne))
  have hi : h.Has (((matrices P).pair (matrices P)).pair (matrices P))
      (c • Reader.controlled (together E F) E (fun p k => (T.comparison V p k : ℂ))) := by
    simp only [c,E,F,Reader.controlled,Finset.smul_sum,smul_smul,Fintype.sum_prod_type,
      mixed_restrict hu,mixed_value,mul_assoc] at ht ⊢
    exact ht
  have htest := hi.smul c⁻¹
  rw [inv_smul_smul₀ hn] at htest
  apply T.permute V
  apply (T.lineReader.pair V.lineReader).tested T.lineReader (fun _ => rfl) (fun _ => rfl)
    _ (fun _ _ => Complex.normSq_nonneg _)
  have hi' : (lift U ⊗ₖ lift U)ᴴ * (lift U ⊗ₖ lift U) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,iso hu,
      Matrix.one_kronecker_one]
  apply Conditional.corner_pass hi' (iso hu)
  simp only [Reader.controlled,expand_sum,expand_scalar,expand_pair]
  exact htest.pass H

end Holant.Pauli.History
