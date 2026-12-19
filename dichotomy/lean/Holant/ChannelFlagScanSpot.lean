import Holant.ChannelFlagScanInduced
import Holant.ManyPort

/-!
# Frames on individual colors and their incidence products
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Cook.Directed Bundle Holant.Pauli Holant.Descent
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (W : C → View K D) (P : Placement C D X) (Q : Placement C D Y)


theorem induced_spot (c : C) : induced W (Many.spot D (c,false)) = W c := by
  let P := Many.spot D (c,false)
  let j : P.bundle.port c := ⟨(),rfl⟩
  have he (i : P.bundle.port c) : i = j := Subtype.ext (Subsingleton.elim _ _)
  have hf (a : C) (ha : a ≠ c) : IsEmpty (P.bundle.port a) := ⟨fun i => ha i.property.symm⟩
  apply View.ext
  · intro x y
    rw [induced_val,prod_eq_single_of_mem c (mem_univ c)]
    · rw [prod_eq_single_of_mem j (mem_univ _)]
      · rfl
      exact fun i _ h => (h (he i)).elim
    intro a _ ha
    let _ := hf a ha
    exact Fintype.prod_empty _
  intro x
  rw [induced_weight,sum_eq_single_of_mem c (mem_univ c)]
  · rw [sum_eq_single_of_mem j (mem_univ _)]
    · rfl
    exact fun i _ h => (h (he i)).elim
  intro a _ ha
  let _ := hf a ha
  exact Fintype.sum_empty _

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  (R : ∀ i, Placement C D (B i))

theorem induced_arena :
    induced W (Assembly.arena R) = View.array (fun i => induced W (R i)) := by
  apply View.ext
  · intro x y
    change _ = ∏ i, (induced W (R i)).g.val (x i) (y i)
    simp only [induced_val]
    rw [Finset.prod_comm (f := fun i c =>
      ∏ j, Fiber.entry (W c).g ((R i).sign c j)
        ((R i).basis.symm (x i) c j) ((R i).basis.symm (y i) c j))]
    refine prod_congr rfl fun c _ => ?_
    let f (i : I) (j : (R i).bundle.port c) := Fiber.entry (W c).g
      ((R i).sign c j) ((R i).basis.symm (x i) c j) ((R i).basis.symm (y i) c j)
    exact (Fintype.prod_sigma (fun a : Σ i : (univ : Finset I), (R i).bundle.port c =>
      f a.1 a.2)).trans (prod_coe_sort _ fun i => ∏ j, f i j)
  intro x
  change _ = ∑ i, (induced W (R i)).w (x i)
  simp only [induced_weight]
  rw [Finset.sum_comm (f := fun i c =>
    ∑ j, signed ((R i).sign c j) ((W c).w ((R i).basis.symm (x i) c j)))]
  refine sum_congr rfl fun c _ => ?_
  let f (i : I) (j : (R i).bundle.port c) := signed
    ((R i).sign c j) ((W c).w ((R i).basis.symm (x i) c j))
  exact (Fintype.sum_sigma (fun a : Σ i : (univ : Finset I), (R i).bundle.port c =>
    f a.1 a.2)).trans (sum_coe_sort _ fun i => ∑ j, f i j)


end ReplayOp
end Holant.Channel.Filtration