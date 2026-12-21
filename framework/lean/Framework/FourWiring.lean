import Framework.FourStates

/-! Reindexing the finite menu. Every numbered diagram factors as
two evaluations on the same wiring, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure
variable {B : Type} {r : Row} {c : Kind} {v e : ℕ}

abbrev Graph (c : Kind) (v e : ℕ) (B : Type) := Wiring (ar c) (Fin v) (Fin e) B

theorem degree (r : Row) (c : Kind) : ar c=(lang r c).degree := by
  funext i;cases i <;> rfl

theorem tables (r : Row) (c : Kind) :
    (lang r c).table = Twin.relabel (degree r c) (data r c) := by
  funext i x
  cases i
  · change Fin 2 → D at x
    change (if x 0=x 1 then (1:ℂ) else 0)=
      (↑(equal2 (fun j => (x j).1)):ℂ)*↑(equal2 (fun j => (x j).2))
    simp only [equal2,Prod.ext_iff]
    split_ifs <;> simp_all
  · rfl

def actual (r : Row) (G : Graph c v e B) : Diagram (lang r c) B :=
  ⟨v,e,Twin.regrade (degree r c) G⟩

def graph (G : Diagram (lang r c) B) : Graph c G.vertices G.edges B :=
  (Twin.regrade (degree r c)).symm G.graph

theorem recovered (G : Diagram (lang r c) B) : actual r (graph G) = G :=
  congrArg (Diagram.mk G.vertices G.edges) ((Twin.regrade (degree r c)).apply_symm_apply _)

theorem values_eq (r : Row) (G : Graph c v e B) :
    (actual r G).eval = G.eval (data r c) := by
  unfold Diagram.eval
  rw [tables]
  exact Twin.regrade_eval (degree r c) G _

def eval (r : Row) (G : Graph c v e B) : (B → D) → ℂ := G.eval (data r c)

theorem original (G : Diagram (lang r c) B) : G.eval=eval r (graph G) := by
  exact (congrArg Diagram.eval (recovered G).symm).trans (values_eq r _)

theorem x_eval (r : Row) (G : Graph c v e B) (y : B → K) :
    G.eval (Xc r c) y=((G.eval (X r c) y:ℕ):ℂ) := by
  simp [Wiring.eval,Wiring.term,Xc]

theorem factor (r : Row) (G : Graph c v e B) (x : B → D) :
    eval r G x = ((G.eval (X r c) (Prod.fst ∘ x):ℕ):ℂ) * G.eval (Y c) (Prod.snd ∘ x) := by
  rw [eval,data,Twin.synchronized,x_eval]
  rfl

def both (x y : B → K) : B → D := fun b => (x b,y b)

theorem factor_xy (r : Row) (G : Graph c v e B) (x y : B → K) :
    eval r G (both x y)=((G.eval (X r c) x:ℕ):ℂ)*G.eval (Y c) y := factor _ _ _

theorem left_nonzero (r : Row) (G : Graph c v e B) (n : eval r G ≠ 0) :
    G.eval (X r c) ≠ 0 := by
  intro k
  exact n (by funext x;rw [factor,k];simp)

theorem right_nonzero (r : Row) (G : Graph c v e B) (n : eval r G ≠ 0) :
    G.eval (Y c) ≠ 0 := by
  intro k
  exact n (by funext x;rw [factor,k];simp)

end Holant.Framework.Examples
