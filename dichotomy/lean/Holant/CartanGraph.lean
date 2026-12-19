import Holant.CartanWires

/-! A simultaneous choice on the direct sum over all incidences. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan.Network
open LinearMap Module Brackets
open scoped Classical
variable {W J : Type} {I : W → Type} {A : ∀ v, I v → Type}
    [∀ v i, AddCommGroup (A v i)] [∀ v i, Module ℝ (A v i)]
    {B : ∀ v i, Brackets (A v i)} {Q : ∀ v i, Form (A v i)}

variable {s : J ⊕ J ≃ (Σ v, I v)} [Fintype W] [∀ v, Fintype (I v)]
  (P : Pairing s B Q) (R : ∀ v, Flow (B v) (Q v))

@[instance_reducible] def form (Q : ∀ v i, Form (A v i)) :=
  productForm fun v => productForm (Q v)

def spread (R : ∀ v, Flow (B v) (Q v)) : Ports A →ₗ[ℝ] Ports A where
  toFun x v := (R v).spread (x v)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

omit [Fintype W] in
theorem local_reversal : (lie B).Reversal (spread R) :=
  ⟨fun x y => funext fun v => (R v).spread_anti (x v) (y v),
    fun x y => funext fun v => (R v).spread_square (x v) (y v)⟩

theorem spread_symm (x y : Ports A) :
    (form Q).inner (spread R x) y = (form Q).inner x (spread R y) :=
  Finset.sum_congr rfl fun v _ => (R v).spread_symm (x v) (y v)

variable [Fintype J]

theorem regroup (s : J ⊕ J ≃ (Σ v, I v)) (f : (Σ v, I v) → ℝ) :
    (∑ v, ∑ i, f ⟨v,i⟩) = ∑ j, (f (src s j) + f (dst s j)) := by
  rw [← Fintype.sum_sigma,← s.sum_comp f,Fintype.sum_sum_type,Finset.sum_add_distrib]

theorem turn_symm (x y : Ports A) :
    (form Q).inner (P.turn x) y = (form Q).inner x (P.turn y) := by
  let f (x y : Ports A) (p : Σ v, I v) := (Q p.1 p.2).inner (entry x p) (entry y p)
  change (∑ v, ∑ i, f (P.switch x) y ⟨v,i⟩) = ∑ v, ∑ i, f x (P.switch y) ⟨v,i⟩
  rw [regroup s,regroup s]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [P.at_src,P.at_dst,P.at_src,P.at_dst,P.adj,add_comm]
  congr 1
  rw [Form.symm (Q (src s j).1 (src s j).2),Form.symm (Q (dst s j).1 (dst s j).2),P.adj]

variable [∀ v i, FiniteDimensional ℝ (A v i)]

theorem joint :
    ∃ L : Submodule ℝ (Ports A), (lie B).centralizer L = L ∧
      Stable P.turn L ∧ Stable (spread R) L :=
  simultaneous (form Q) P.reversal (local_reversal R) (turn_symm P) (spread_symm R) P.invol

end Holant.Cartan.Network
