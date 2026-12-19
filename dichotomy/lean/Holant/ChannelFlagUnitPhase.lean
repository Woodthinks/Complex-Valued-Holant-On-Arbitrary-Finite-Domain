import Holant.ChannelFlagPhases

/-!
# Diagonal changes on the incidence labels

A diagonal change may assign different phases to coordinates in the
same total weight space. The primal and the dual use inverse factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Matrix Finset
open scoped Classical

variable {K I D : Type} [Field K] [Fintype I] [Fintype D] [DecidableEq D]
    {p : I → D → D}

def phaseProduct {R : Type} [CommRing R] (a : I → D → R) (x : I → D) := ∏ i,a i (x i)

variable [DecidableEq I]
omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem phaseProduct_pair {a b : I → D → K} (h : ∀ i j,a i j * b i j = 1) (x : I → D) :
    phaseProduct a x * phaseProduct b x = 1 := by
  simp only [phaseProduct,← prod_mul_distrib,h,prod_const_one]

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem phaseProduct_conj (a : I → D → ℂ) (x : I → D) :
    star (phaseProduct a x) = phaseProduct (fun i j => star (a i j)) x := by
  simp [phaseProduct]

theorem act_phase (a : I → D → K) (f : Data K I D) :
    action (fun i => diagonal (a i)) f = phaseProduct a * f := by
  funext x
  rw [action,sum_eq_single_of_mem x (mem_univ _),Pi.mul_apply]
  · simp [kernel,phaseProduct]
  intro y _ hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  apply mul_eq_zero_of_left
  apply prod_eq_zero (mem_univ i)
  exact diagonal_apply_ne _ (Ne.symm hi)

theorem Anchor.diagonal {f d : Data K I D} (h : Anchor p f d)
    {a b : I → D → K} (he : ∀ i j,a i j * b i j = 1) :
    Anchor p (phaseProduct a * f) (phaseProduct b * d) := by
  let g : Physical.Group K I D := fun i =>
    ⟨Matrix.diagonal (a i),Matrix.diagonal (b i),
      by rw [diagonal_mul_diagonal,← diagonal_one]; congr 1; exact funext (he i),
      by rw [diagonal_mul_diagonal,← diagonal_one]; congr 1
         exact funext fun j => (mul_comm _ _).trans (he i j)⟩
  have ht (v : D → K) (i : I) : Fiber.Stays (p i) (Matrix.diagonal v) :=
    fun x y hn => congrArg (p i) (Classical.byContradiction fun hxy => hn (diagonal_apply_ne _ hxy))
  have hg : Physical.Respects p g := fun i => ⟨ht _ i,ht _ i⟩
  have hb : opposite g = fun i => Matrix.diagonal (b i) :=
    funext fun i => diagonal_transpose _
  rw [← act_phase,← act_phase,← hb]
  exact h.transport hg

theorem Anchor.undiagonal {f d : Data K I D} {a b : I → D → K}
    (he : ∀ i j,a i j * b i j = 1)
    (h : Anchor p (phaseProduct a * f) (phaseProduct b * d)) :
    Anchor p f d := by
  have hx := h.diagonal (a := b) (b := a) fun i j => (mul_comm _ _).trans (he i j)
  have ht : phaseProduct a * phaseProduct b = 1 :=
    funext fun x => phaseProduct_pair he x
  rwa [← mul_assoc,← mul_assoc (phaseProduct a),mul_comm (phaseProduct b) (phaseProduct a),
    ht,one_mul,one_mul] at hx

end Holant.Channel.Filtration.Local
