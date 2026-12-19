import Holant.ChannelFlagPure
import Holant.ChannelFlagMixture
import Holant.ChannelFlagOperator

/-!
# Local ranks along degeneration

Contraction of a split tensor gives its flattening times its adjoint.
A tensor product change of coordinates acts on the two sides of that
flattening, and a nonzero minor at the limit was already nonzero on
the orbit. Hence ranks can only drop.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration

theorem rank_limit {X : Type} [TopologicalSpace X] (f : X → M D) (hf : Continuous f)
    {A : Set X} {x : X} (hx : x ∈ closure A) (n : ℕ) (h : ∀ y ∈ A, (f y).rank ≤ n) :
    (f x).rank ≤ n := by
  obtain ⟨P,Q,e,_,_,he⟩ := (f x).exists_rank_normal_form
  let j (i : Fin (f x).rank) := e.symm (.inl i)
  let g (z : X) := (P * f z * Q).submatrix j j
  have hx' : g x = 1 := by
    ext i k
    simp [g,j,he,Matrix.one_apply]
  have hc : Continuous (fun z => (g z).det) :=
    (((continuous_const.mul hf).mul continuous_const).matrix_submatrix j j).matrix_det
  by_contra! hn
  have h₀ : A ⊆ {z | (g z).det = 0} := by
    intro y hy
    change (g y).det = 0
    by_contra hp
    have hr : (g y).rank ≤ (f y).rank :=
      (Matrix.rank_submatrix_le _ j j).trans
        ((Matrix.rank_mul_le_left _ Q).trans (Matrix.rank_mul_le_right P _))
    rw [Matrix.rank_of_det_ne_zero hp,Fintype.card_fin] at hr
    exact hn.not_ge (hr.trans (h y hy))
  have hz : (g x).det = 0 := closure_minimal h₀ (isClosed_eq hc continuous_const) hx
  rw [hx',Matrix.det_one] at hz
  exact one_ne_zero hz

variable [Nonempty D]

theorem rho_cont (a : C × Bool) :
    Continuous (fun T : Many.Op C D => Select.rho (flat T) a) := by
  apply continuous_matrix
  intro x y
  simp only [Select.one_formula]
  refine continuous_finsetSum _ fun z _ => ?_
  by_cases h : z a = x
  · simp only [ite_eq_left h,flat]
    exact (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _).star
  simp only [ite_eq_right h]
  exact continuous_const

omit [DecidableEq D] in
theorem rho_rank (a : C × Bool) (T : Many.Op C D) :
    (Select.rho (flat T) a).rank = (Positive.matricize (flat T) a).rank :=
  Matrix.rank_self_mul_conjTranspose _

theorem rho_rank_act (a : C × Bool) (T : Many.Op C D) (g : Many.Group C D) :
    (Select.rho (flat (Many.act g T)) a).rank ≤ (Select.rho (flat T) a).rank := by
  let E (b : C × Bool) (_ : Unit) : M D := Matrix.of (Fiber.entry (g b.1) b.2)
  let s : C × Bool → Unit := fun _ => ()
  have he : flat (Many.act g T) = Conditional.project (B := fun _ => D)
      (J := fun _ => Unit) E (flat T) s := Packed.ofOperator_act g T
  rw [rho_rank,rho_rank,he,Positive.projected_matrix]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rho_rank_limit (a : C × Bool) (h : U ∈ closure (orbit T)) :
    (Select.rho (flat U) a).rank ≤ (Select.rho (flat T) a).rank := by
  refine rank_limit _ (rho_cont a) h _ ?_
  rintro _ ⟨g,rfl⟩
  exact rho_rank_act _ _ _

end Holant.Many.Restart