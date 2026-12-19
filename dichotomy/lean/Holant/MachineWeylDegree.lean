import Holant.MachineWeylChoice

/-!
# One extension bound for all register shapes

The finite list of systems includes every positive slot dimension at
most the width bound. The power of the Frobenius required by each
system is taken before the input graph is chosen.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl

variable {X Y : Type} {K Ω : X → Type} [∀ x, Field (K x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (Ω x)] {d n : ℕ}

def Adequate (d : ℕ) (K Ω : X → Type) [∀ x, Field (K x)]
    [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] (n : ℕ) : Prop :=
  ∀ j : Fin d, ∀ s : Choice (j.val+1),
    (systems (Fin (j.val+1)) (Fin ((j.val+1)^2)) s).Sufficient K Ω n

theorem adequate (d : ℕ) (K Ω : X → Type) [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] [∀ x, IsAlgClosed (Ω x)] :
    ∃ n : ℕ, 0 < n ∧ Adequate d K Ω n := by
  choose a ha h using (fun j : Fin d =>
    uniform (j.val+1) (Fin (j.val+1)) (Fin ((j.val+1)^2)) K Ω)
  refine ⟨∏ j, a j,Finset.prod_pos (fun j _ => ha j),?_⟩
  intro j s x u hw L _ _ _ hd
  exact h j s x u hw L (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) hd)

theorem Adequate.read (h : Adequate d K Ω n) (t : Y → X) :
    Adequate d (fun y => K (t y)) (fun y => Ω (t y)) n :=
  fun j s y => h j s (t y)

end Holant.Oracle.Chart.Weyl
