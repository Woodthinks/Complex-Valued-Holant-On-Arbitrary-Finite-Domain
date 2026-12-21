import Mathlib.LinearAlgebra.Complex.Module
import Framework.Twin
import Holant.BinaryRowTransfer
import Mathlib.RingTheory.Algebraic.Integral

/-! Exact synchronization as a change of alphabet. The free equality
label is handled as well as all explicitly listed input tensors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Twin
open Structure Matrix
open scoped ComplexConjugate
variable {D B : Type} (F : Alphabet D)

theorem algebraic {x : ℂ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (conj x) :=
  (h.isIntegral.map (Complex.conjAe.restrictScalars ℚ)).isAlgebraic

def doubled : Alphabet (D × D) where
  count := F.count
  arity := F.arity
  entry := sharp F.entry
  algebraic _ _ := (F.algebraic _ _).mul (algebraic (F.algebraic _ _))

def regrade {I V E : Type} {r s : I → ℕ} (h : r=s) :
    Wiring r V E B ≃ Wiring s V E B := by subst s;exact Equiv.refl _

def relabel {I J : Type} {r s : I → ℕ} (h : r=s)
    (f : (i : I) → (Fin (r i) → J) → ℂ) : (i : I) → (Fin (s i) → J) → ℂ :=
  fun i x => f i (x ∘ Fin.cast (congrFun h i))

theorem regrade_eval {I V E J : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype J]
    {r s : I → ℕ} (h : r=s) (G : Wiring r V E B) (f : (i : I) → (Fin (r i) → J) → ℂ) :
    (regrade h G).eval (relabel h f) = G.eval f := by subst s;rfl

theorem deg : F.degree=(doubled F).degree := by
  funext i
  cases i <;> rfl

def duplicate (G : Diagram F B) : Diagram (doubled F) B :=
  ⟨G.vertices,G.edges,regrade (deg F) G.graph⟩

def recover (G : Diagram (doubled F) B) : Diagram F B :=
  ⟨G.vertices,G.edges,(regrade (deg F)).symm G.graph⟩

theorem retrace (G : Diagram (doubled F) B) : duplicate F (recover F G) = G := by
  exact congrArg (Diagram.mk G.vertices G.edges)
    ((regrade (deg F)).apply_symm_apply G.graph)

variable [DecidableEq D]

theorem label_eq : (doubled F).table = relabel (deg F) (sharp F.table) := by
  funext i x
  cases i
  · change Fin 2 → D × D at x
    change (if x 0=x 1 then (1:ℂ) else 0)=
      (if (x 0).1=(x 1).1 then 1 else 0)*conj (if (x 0).2=(x 1).2 then 1 else 0)
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  · rfl

variable [Fintype D]

theorem duplicate_eval (G : Diagram F B) (x : B → D × D) :
    (duplicate F G).eval x = G.eval (fun b => (x b).1) * conj (G.eval (fun b => (x b).2)) := by
  unfold Diagram.eval
  rw [label_eq]
  change ((regrade (deg F)) G.graph).eval _ x = _
  exact (congrFun (regrade_eval (deg F) G.graph (sharp F.table)) x).trans
    (sharp_eval G.graph F.table x)

theorem bend_eq (G : Diagram F Bool) : bend (duplicate F G) = Framework.sharp (bend G) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [bend,Matrix.of_apply,duplicate_eval,Framework.sharp,kronecker_apply,Matrix.map_apply]
  congr 3 <;> funext c <;> cases c <;> rfl

theorem ordinary_eq : ordinary (doubled F) = Framework.sharp '' ordinary F := by
  ext M
  constructor
  · rintro ⟨G,rfl⟩
    refine ⟨_,⟨recover F G,rfl⟩,?_⟩
    rw [← bend_eq,retrace]
  · rintro ⟨N,⟨G,rfl⟩,rfl⟩
    exact ⟨duplicate F G,bend_eq F G⟩

end Holant.Framework.Twin
