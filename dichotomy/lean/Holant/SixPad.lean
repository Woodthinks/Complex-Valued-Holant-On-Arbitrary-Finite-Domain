import Holant.SixMaximal

/-! Pad a smaller bundle by identity wires and trace them back.
Every state alphabet is nonempty, so this produces a nonzero scalar. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Cook.Directed Matrix Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
    {A B : Bundle C} {S : Set (Gate A D)}

open Cook.Directed.Bundle
variable [DecidableEq D] [Nonempty D]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem undo (f : Match B A) (M : Gate B D) :
    Bundle.relabel (fun c => (f c).symm) (fun c => (f c).symm) (Bundle.relabel f f M) = M := by
  ext x y
  change M (fun c p => x c ((f c).symm (f c p))) (fun c p => y c ((f c).symm (f c p))) = _
  simp

omit [Nonempty D] in
theorem unpad (E : Bundle C) (M : Gate B D) :
    Bundle.close E (Bundle.together M 1) = (Fintype.card (State E D) : ℂ) • M := by
  ext x y
  change (∑ z : State E D, M x y * (1 : Gate E D) z z) = (Fintype.card (State E D) : ℂ) * M x y
  simp

theorem Complete.pad (h : Complete S) (H : Pauli.Physical S)
    (hb : ∀ c, Fintype.card (B.port c) ≤ Fintype.card (A.port c))
    {M : Gate B D} (hm : Has {N | OpenCone S B N} M) : OpenCone S B M := by
  let E := reserve A B 1
  let f : Match (B.join E) A := fun c => Fintype.equivOfCardEq
    (by
      change Fintype.card (B.port c ⊕ Fin (1 * Fintype.card (A.port c) -
        Fintype.card (B.port c))) = Fintype.card (A.port c)
      rw [Fintype.card_sum,Fintype.card_fin,one_mul,Nat.add_sub_of_le (hb c)])
  let L : Gate B D →ₗ[ℂ] Gate A D :=
    { toFun := fun N => Bundle.relabel f f (Bundle.together N (1 : Gate E D))
      map_add' := by
        intros
        ext
        simp [Bundle.relabel,Bundle.together,add_mul]
      map_smul' := by
        intros
        ext
        simp [Bundle.relabel,Bundle.together,mul_assoc] }
  obtain ⟨z,hz,hh⟩ := realized_one E H.identity H.ports
  have he := OpenCone.of_scaled hh hz
  have hg : L M ∈ S := h _ (hm.linear L (fun _ ha => has
    ((OpenCone.together ha he).relabel f f)))
  have hc := (one_shape hg).openCone.relabel (B := A) (H := B.join E)
    (fun c => (f c).symm) (fun c => (f c).symm)
  dsimp only [L,LinearMap.coe_mk,AddHom.coe_mk] at hc
  rw [undo] at hc
  have hd := hc.close
  rw [unpad] at hd
  have hn : (Fintype.card (State E D) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using hd.smul ((Fintype.card (State E D) : ℂ)⁻¹)

end Holant.Six
