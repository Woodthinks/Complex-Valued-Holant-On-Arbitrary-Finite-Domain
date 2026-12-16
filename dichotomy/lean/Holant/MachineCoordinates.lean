import Holant.MachineOrder

/-! Exact conversion of rational-coordinate oracle answers to the chosen
arithmetic representation. The presentation may also contain any fixed
finite list of auxiliary algebraic values. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {D X : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

namespace Presentation

omit [DecidableEq D] in
theorem for_output (F : Alphabet D) {I : Type} [Fintype I] (w : I → ℂ)
    (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    ∃ P : Presentation ℂ, (∀ i, Fractional P.map (w i)) ∧
      ∀ i : Fin (Coordinates.dim F),
        Fractional P.map (((Coordinates.powers F).gen : ℂ)^i.val) := by
  let f : I ⊕ Fin (Coordinates.dim F) → ℂ :=
    Sum.elim w (fun i => ((Coordinates.powers F).gen : ℂ)^i.val)
  have h : ∀ i, IsAlgebraic ℚ (f i) := by
    rintro (i|i)
    · exact hw i
    · have hβ : IsAlgebraic ℚ ((Coordinates.powers F).gen : ℂ) :=
        IsAlgebraic.algHom (Coordinates.subfield F).val
          (Algebra.IsAlgebraic.isAlgebraic (Coordinates.powers F).gen)
      exact hβ.pow _
  obtain ⟨P,p⟩ := of_algebraic f h
  exact ⟨P,fun i => p (.inl i),fun i => p (.inr i)⟩

end Presentation

namespace Exact
variable (P : Presentation ℂ)

theorem rational {q : X → ℚ} (h : Builds ε ok enc (fun x => Encoding.rational (q x))) :
    Exact ε ok enc P.basis P.map (fun x => (q x : ℂ)) := by
  have num : Signed ε ok enc (fun x => (q x).num) := Signed.integer_read h.fst
  have den : Binary ε ok enc (fun x => (q x).den) := h.snd
  apply ((ofInt P.basis P.map num).div (natural P.basis P.map den) ?_).cong
  · intro x
    exact (Rat.cast_def _).symm
  · intro x
    exact Nat.cast_ne_zero.mpr (q x).den_nz

omit [DecidableEq D] in
theorem coordinates {u : X → Fin (Coordinates.dim F) → ℚ}
    (hP : ∀ i : Fin (Coordinates.dim F),
      Fractional P.map (((Coordinates.powers F).gen : ℂ)^i.val))
    (h : Builds ε ok enc (fun x => Encoding.answer (u x))) :
    Exact ε ok enc P.basis P.map (fun x => Coordinates.decode F (u x)) := by
  let z := fun i : Fin (Coordinates.dim F) => ((Coordinates.powers F).gen : ℂ)^i.val
  have coeff (i) : Exact ε ok enc P.basis P.map (fun x => (u x i : ℂ)) :=
    rational P (h.component (fun x j => Encoding.rational (u x j)) i)
  exact (sum_fixed (u := fun x i => (u x i : ℂ) * z i)
    (fun i => (coeff i).mul (constant _ _ (hP i)))).cong
    (fun x => (Coordinates.decode_eq_sum F (u x)).symm)

theorem decode {g : X → Instance F}
    (hP : ∀ i : Fin (Coordinates.dim F),
      Fractional P.map (((Coordinates.powers F).gen : ℂ)^i.val))
    (h : Builds ε ok enc (fun x => Encoding.target (g x))) :
    Exact ε ok enc P.basis P.map (fun x => partition (g x)) :=
  (coordinates P (u := fun x => Coordinates.output (g x)) hP h).cong
    (fun _ => Coordinates.decode_output _)

end Exact
end Holant.Oracle
