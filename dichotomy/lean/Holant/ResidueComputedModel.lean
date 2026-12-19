import Holant.ChannelFlagNormalModel
import Holant.ResidueLocalOrbit

/-! The computed closed tensor is obtained from the integral normalized
tables by a common wire change and invertible diagonal changes at the
individual incidences. All changes here are in the residue field. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Local
open Matrix
open scoped Classical

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem diagonal_action (H : I → D → K) (f : Data K I D) (x : I → D) :
    action (fun i => Matrix.diagonal (H i)) f x = (∏ i, H i (x i)) * f x := by
  rw [action,Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · simp only [kernel,Matrix.diagonal_apply_eq]
  · intro y _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
      (show Matrix.diagonal (H i) (x i) (y i) = 0 from
        Matrix.diagonal_apply_ne _ hi.symm)) _

end Holant.Channel.Filtration.Local

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Channel.Filtration Descent
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : Pauli.FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I}

theorem incidence_frames (n : NormalModel pin b M L extra y) :
    ∃ (a : W → k) (H : ∀ w, Physical.Group k (I w) D), (∀ w, a w ≠ 0) ∧
      (∀ w i, ∃ q : D → kˣ, H w i = Smith.diagUnit q) ∧
      ∀ w, y w = a w • Local.action (Local.plain (H w)) (reduce n.place n.entry.h w) := by
  obtain ⟨a,H,ha,hH,he⟩ := n.local_factors
  let q (w : W) (i : I w) (j : D) : kˣ := Units.mk0
    (H w i (n.scan.r.refined pin (Physical.edge pin w i) j)) (hH w i _)
  refine ⟨a,fun w i => Smith.diagUnit (q w i),ha,fun w i => ⟨q w i,rfl⟩,?_⟩
  intro w
  funext x
  change y w x = a w * Local.action (fun i => Matrix.diagonal (fun j => (q w i j : k)))
    (reduce n.place n.entry.h w) x
  rw [Local.diagonal_action,← mul_assoc]
  exact he w x

end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Oracle.Modular
open Channel.Filtration Descent Many.Restart

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
  {G : Instance F} {k : Type} [Field k] {p b : ℕ} {M : Pauli.FiniteForm.Menu}
  {P : Finset ℂ} {E : Set ℂ} {t : Physical.Input k D (ports G)}

theorem Normalizes.input_coordinates
    (h : Normalizes (fun _L [_] w =>
      Nonempty (EmpiricalScan.NormalModel (Many.ends G) b M P E w)) t p)
    (hn : Physical.pack (Many.ends G) t ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (w : Physical.Input L D (ports G))
      (n : EmpiricalScan.NormalModel (Many.ends G) b M P E w)
      (u : Physical.Group L (Many.Color G) D)
      (a : Fin G.vertices → L) (H : ∀ v, Physical.Group L (ports G v) D),
      (∀ v, a v ≠ 0) ∧ (∀ v i, ∃ q : D → Lˣ, H v i = Smith.diagUnit q) ∧
      ∀ v, (fun z => j (t v z)) = a v •
        Local.action (Local.plain (Physical.atVertex (Many.ends G) u v * H v))
          (Descent.reduce n.place n.entry.h v) := by
  obtain ⟨L,field,closed,char,j,w,⟨n⟩,u,c,hc,_,he⟩ := h.local_frames hn
  obtain ⟨a,H,ha,hH,hx⟩ := n.incidence_frames
  refine ⟨L,field,closed,char,j,w,n,u,fun v => c v * a v,H,
    fun v => mul_ne_zero (hc v) (ha v),hH,?_⟩
  intro v
  funext z
  rw [he,← Physical.at_action,hx v,Local.action_smul,← Local.action_plain]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

end Holant.Oracle.Modular
