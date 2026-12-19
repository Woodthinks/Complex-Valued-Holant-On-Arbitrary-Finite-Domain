import Holant.ScalarFactor
import Holant.ClassicalSignal
import Holant.PlacementCone

/-! Recover a physical register from a labelled scalar table. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Display
open Matrix Finset Channel Cook.Directed ClassicalSum Interpolation
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D σ I J X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)] [Fintype I] [Fintype J]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P : Placement C D X} {Q : Placement C D Y} {E : I → Op X} {F : J → Op Y}

omit [DecidableEq D] [Nonempty D] [DecidableEq X] in
theorem display_closure {M : Set (I → ℂ)} (h : ∀ g ∈ M, P.Allows S (diag E g))
    {f : I → ℂ} (hf : f ∈ cone M) : P.Allows S (diag E f) := by
  apply P.closed
  apply cone_substitution (f := fun g => tab (diag E g)) _ _ _ hf
  · intro j
    simp only [tab,diag,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Regular.sum fun i => (Regular.var i).mul (Regular.const (E i j.1 j.2))
  · intro g _ a
    refine ⟨a,?_⟩
    funext j
    simp only [tab,diag,Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
      mul_sum,mul_assoc]
  · intro g hg
    exact subset_cone _ ⟨_,h g hg,rfl⟩

theorem Reads.push_sum (H : Physical S) (h : Code S P E) (k : Code S Q F)
    {r : I → J} (hr : Reads S P E Q F r)
    {g : I → ℂ} (hg : P.Allows S (diag E g)) :
    Q.Allows S (diag F (fun j => ∑ i with j = r i, g i)) := by
  have ht := Display.link H k id r k.copy hr
  have he := apply_relation H k h _ g ht hg
  simpa [Finset.sum_filter,ite_mul] using he

theorem Reads.push (H : Physical S) (h : Code S P E) (k : Code S Q F)
    {r : I → J} (hr : Reads S P E Q F r) (hs : Function.Surjective r)
    {g : J → ℂ} (hg : P.Allows S (diag E (fun i => g (r i)))) :
    Q.Allows S (diag F g) := by
  let n (j : J) := ((univ.filter (fun i => j = r i)).card : ℂ)
  have hn (j : J) : 0 < n j := by
    obtain ⟨i,he⟩ := hs j
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,by simp [he]⟩)
  have ho : Q.Allows S (diag F n) := by
    simpa [n] using hr.push_sum H h k (h.one H)
  have he : Q.Allows S (diag F (fun j => n j * g j)) := by
    have hi (j : J) : ∑ i with j = r i, g (r i) = n j * g j := by
      rw [Finset.sum_congr rfl (g := fun _ => g j) (fun _ hi => congrArg g
        (mem_filter.mp hi).2.symm)]
      simp [n]
    simpa only [hi] using hr.push_sum H h k hg
  have hi := H.supported_power (diag_pos k.sectors (fun j => (hn j).le)) ho (-1)
  rw [diag_inv k.sectors hn] at hi
  have hd := hi.mul he
  rw [diag_mul k.sectors] at hd
  have hi' (j : J) : (n j)⁻¹ * (n j * g j) = g j := inv_mul_cancel_left₀ (hn j).ne' _
  simpa only [hi'] using hd

end Holant.Pauli.Display
