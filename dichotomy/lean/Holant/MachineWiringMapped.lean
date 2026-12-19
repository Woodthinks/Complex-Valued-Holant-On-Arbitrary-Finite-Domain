import Holant.MachineWeylReorder
import Holant.MachineWiringRegister

/-!
# Compatibility of the numbered local tests

The same incidence map preserves both the global contraction and the
hypotheses used by the local quadratic solver. A zero-padded list of
projectors on an oriented endpoint is permitted.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.Matching
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite
variable {V E k : Type} {I : V → Type} {A L : ∀ v, I v → Type} {D : E → Type}
  (p : (Σ v, I v) ≃ (Σ _ : E, Bool))
  (u : ∀ v i, A v i ≃ D (p ⟨v,i⟩).1) {v n : ℕ} {r : Fin v → ℕ}
  (a : Fin v ≃ V) (j : ∀ t, Fin (r t) ≃ I (a t)) (w : E ≃ Fin n)
  {F : Fin n → Type} (s : ∀ e, D e ≃ F (w e))

def symbol (t : Fin v) (i : Fin (r t)) :
    A (a t) (j t i) ≃ Port (number p a j w) F t i :=
  (u (a t) (j t i)).trans (s (p ⟨a t,j t i⟩).1)

variable [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  [∀ x i, Fintype (A x i)] [∀ i, Fintype (F i)] [Field k]
  {f g : ∀ x, (∀ i, A x i) → k}

theorem norm (h : ∀ x, g x ⬝ᵥ f x = 1) (t : Fin v) :
    ordered p u a j w s g t ⬝ᵥ ordered p u a j w s f t = 1 :=
  (reindexed_dot (view p u a j w s t) (f (a t)) (g (a t))).trans (h _)

def CompatibleLines {J : Fin n → Type}
    (Q : ∀ x i, L x i → Matrix (A x i × A x i) (A x i × A x i) k)
    (P : ∀ e, J e → Matrix (F e × F e) (F e × F e) k) :=
  ∀ t i b, let T := WeylNetwork.resolution (number p a j w) P t i b
            let σ := symbol p u a j w s t i
            T = 0 ∨ ∃ l, Q (a t) (j t i) l = T.submatrix (σ.prodCongr σ) (σ.prodCongr σ)

theorem test {J : Fin n → Type}
    {Q : ∀ x i, L x i → Matrix (A x i × A x i) (A x i × A x i) k}
    {P : ∀ e, J e → Matrix (F e × F e) (F e × F e) k}
    (h : ∀ x, ProductTest (Q x) (f x) (g x))
    (hP : CompatibleLines p u a j w s Q P) (t : Fin v) :
    ProductTest (WeylNetwork.resolution (number p a j w) P t)
      (ordered p u a j w s f t) (ordered p u a j w s g t) :=
  (h (a t)).pad (j t) (symbol p u a j w s t) (hP t)

end Holant.Quadratic.Mixed.Matching
