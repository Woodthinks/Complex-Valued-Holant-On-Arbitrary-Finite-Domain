import Holant.ChannelFlagScanAt

/-!
# Renaming a moving frame
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

def View.pull (e : Y ≃ X) (G : View K X) : View K Y where
  g := ⟨G.g.val.submatrix e e,G.g.inv.submatrix e e,by
    rw [Matrix.submatrix_mul_equiv,G.g.val_inv,Matrix.submatrix_one _ e.injective],by
    rw [Matrix.submatrix_mul_equiv,G.g.inv_val,Matrix.submatrix_one _ e.injective]⟩
  w i := G.w (e i)

theorem View.pull_val (e : Y ≃ X) (G : View K X) (i j : Y) :
    (G.pull e).g.val i j = G.g.val (e i) (e j) := rfl

theorem View.pull_w (e : Y ≃ X) (G : View K X) (i : Y) :
    (G.pull e).w i = G.w (e i) := rfl

@[ext]
theorem View.ext {G I : View K X} (h : ∀ i j, G.g.val i j = I.g.val i j)
    (e : ∀ i, G.w i = I.w i) : G = I := by
  have hg : G.g = I.g := Units.ext (Matrix.ext h)
  have hw := funext e
  cases G; cases I; congr

theorem View.id_pull (G : View K X) : G.pull (Equiv.refl _) = G := by
  exact View.ext (fun _ _ => rfl) (fun _ => rfl)

theorem View.pull_comp (e : Y ≃ X) (t : Z ≃ Y) (G : View K X) :
    (G.pull e).pull t = G.pull (t.trans e) := by
  exact View.ext (fun _ _ => rfl) (fun _ => rfl)

theorem Stable.pull {M : Op K X} (e : Y ≃ X) (h : Stable G M) :
    Stable (G.pull e) (M.submatrix e e) := by
  rw [stable]
  have he : conj (G.pull e).g (M.submatrix e e) = (conj G.g M).submatrix e e := by
    simp only [conj,View.pull,Matrix.submatrix_mul_equiv]
  rw [he]
  exact fun i j hi => stable.mp h (e i) (e j) hi

theorem At.pull (e : Y ≃ X) (h : At v G A) :
    At v (G.pull e) (A.submatrix e e) := by
  obtain ⟨M,rfl,hm⟩ := h
  exact ⟨M.submatrix e e,rfl,hm.pull e⟩

theorem At.trivial [Subsingleton Y] (e : Y ≃ X) (h : At v G A) :
    At v H (A.submatrix e e) := by
  obtain ⟨M,rfl,_⟩ := h
  exact ⟨M.submatrix e e,rfl,stable.mpr (fun i j _ => by rw [Subsingleton.elim i j])⟩

end ReplayOp
end Holant.Channel.Filtration