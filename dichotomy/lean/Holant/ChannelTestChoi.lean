import Holant.ChannelPinTest

/-!
# Availability of the Choi matrix of an ordinary test

The boundary is regrouped with the three arbitrary bijections in the
definition of the ordinary test. Tracing the first group identifies its
two assignments and gives exactly the ordered marginal Gram matrix.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Pins

open Matrix Cook.Directed Cook.Directed.Bundle
open scoped Kronecker

variable {D I J F X Y : Type}

def ordered [Fintype I] [DecidableEq I] (p : I → Port) (u : X ≃ (I → D)) :
    Placement Bool D X :=
  ⟨(site D p).bundle,(site D p).sign,(read p).trans u.symm⟩

theorem ordered_basis [Fintype I] [DecidableEq I] (p : I → Port) (u : X ≃ (I → D)) :
    Placement.Order (ordered p u) (site D p) u := by
  refine ⟨fun _ => Equiv.refl _,fun x y => ?_⟩
  exact (u.apply_symm_apply ((site D p).view x y)).symm

end Holant.Channel.Pins

namespace Holant.Channel

open Cook.Directed Pins

variable {D K X Y : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype K]
variable {T : Four D} {a b c : ℕ}

theorem test_choi (hb : Directed.Balanced T) (g : Directed.Test a b c)
    (u : K ≃ (Fin a → D)) (v : X ≃ (Fin b → D)) (w : Y ≃ (Fin c → D)) :
    ∃ P : Placement Bool D X, ∃ Q : Placement Bool D Y,
      (P.pair Q).Allows (start T) (choi (ofTensor (Directed.output g T u v w))) := by
  let p := fun i => outside g (.inl i)
  let q := fun i => outside g (.inr (.inl i))
  let r := fun i => outside g (.inr (.inr i))
  have ht : Allowed T (Sum.elim p (Sum.elim q r)) (g.graph.eval (Directed.weight T)) := by
    have he : Sum.elim p (Sum.elim q r) = outside g := by
      funext i
      rcases i with _|_|_ <;> rfl
    rw [he]
    exact test_value g hb
  have h₁ := ((ordered_basis q v).parallel (ordered_basis r w)).seq (sum_order D q r)
  have h₂ := ((ordered_basis p u).parallel h₁).seq (sum_order D p (Sum.elim q r))
  have h₃ := h₂.move (M := gram (g.graph.eval (Directed.weight T))) (S := start T) ht
  have h₄ := allows_right (P := ordered p u) (Q := (ordered q v).pair (ordered r w))
    (S := start T) (M := gram (fun t : K × X × Y => Directed.output g T u v w t.1 t.2.1 t.2.2)) h₃
  exact ⟨ordered q v,ordered r w,h₄⟩

end Holant.Channel
