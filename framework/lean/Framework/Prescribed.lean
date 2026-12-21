import Framework.LightPair

/-! The first exceptional boundary can be any prescribed even number at least four, at full binary span in every dimension at least three. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace Holant.Framework.Late
open Structure

variable {D : Type} [DecidableEq D] [Fintype D]

structure Pair (F G : Alphabet D) (n : ℕ) : Prop where
  full_left : Spaces.on F (Fin 2)=⊤
  full_right : Spaces.on G (Fin 2)=⊤
  below : ∀ (B : Type) [Fintype B], Fintype.card B<n → Axis.Outputs G B=Axis.Outputs F B
  old : First F none
  level : First G (some n)
  label : ∃ i, G.arity i=n ∧ Indecomposable (G.entry i)
  passes_left : Directed.Passes F
  passes_right : Directed.Passes G

theorem prescribed (k : 3 ≤ Fintype.card D) {n : ℕ} (s : 4 ≤ n) (e : Even n) :
    ∃ F G : Alphabet D, Pair F G n := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card D by simpa using k)
  let _ : Nonempty D := ⟨j 0⟩
  have p : j 0 ≠ j 1 := j.injective.ne (by decide)
  have q : j 2 ≠ j 0 := j.injective.ne (by decide)
  have r : j 2 ≠ j 1 := j.injective.ne (by decide)
  let a := polar q r p
  let ok := integral p
  have h : a.Anchors := anchors p q r
  refine ⟨a.lang ok n false,a.lang ok n true,a.span ok n _,a.span ok n _,
    fun B _ => a.below ok n B,a.background ok n,a.level ok n h s e,?_,
    a.old_pass ok n,a.new_pass ok s⟩
  let j0 : Axis.Tag D := .inr none
  let w := Fintype.equivFin (Axis.Tag D)
  refine ⟨w j0,?_⟩
  change Axis.width n (w.symm (w j0))=n ∧ Indecomposable (a.value n true (w.symm (w j0)))
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,a.connected n h (by omega)⟩

theorem beyond (k : 3 ≤ Fintype.card D) (m : ℕ) :
    ∃ (F G : Alphabet D) (n : ℕ), m<n ∧ Pair F G n := by
  obtain ⟨F,G,h⟩ := prescribed k (n := 2*(m+2)) (by omega) (even_two_mul _)
  exact ⟨F,G,_,by omega,h⟩

end Holant.Framework.Late
