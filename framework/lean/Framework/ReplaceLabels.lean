import Holant.BinaryColumns

/-! Independent replacement of labels on an actual wiring. Different occurrences may select different replacements and port orders. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Slots


variable {D I B V E : Type} {r : I → ℕ} {m : ℕ} [DecidableEq D]

def Available (F : Alphabet D) (f : (Fin m → D) → ℂ) :=
  ∃ i : F.Label, ∃ e : Fin (F.degree i) ≃ Fin m, ∀ x, F.table i (x ∘ e)=f x

theorem present (F : Alphabet D) (i : F.Label) : Available F (F.table i) :=
  ⟨i,Equiv.refl _,fun _ => rfl⟩

def relabel (G : Wiring r V E B) (F : Alphabet D)
    (j : V → F.Label) (e : (v : V) → Fin (F.degree (j v)) ≃ Fin (r (G.label v))) :
    Wiring F.degree V E B where
  label := j
  pin := (Equiv.sigmaCongrRight e).trans G.pin

def separate (G : Wiring r V E B) : Wiring (fun v => r (G.label v)) V E B where
  label := id
  pin := G.pin

variable [Fintype D] [Fintype V] [Fintype E] [DecidableEq E]

theorem instance_of (G : Wiring r V E B) (F : Alphabet D)
    (f : (v : V) → (Fin (r (G.label v)) → D) → ℂ) (h : ∀ v, Available F (f v)) :
    ∃ T : Diagram F B, T.eval = (separate G).eval f := by
  choose j e k using h
  let W := relabel G F j e
  refine ⟨Diagram.ofWiring W,?_⟩
  funext x
  rw [Diagram.eval_ofWiring]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.prod_congr rfl fun v _ => k v (G.port u x v)

theorem rewrite (G : Wiring r V E B) (F : Alphabet D)
    (f : (i : I) → (Fin (r i) → D) → ℂ) (h : ∀ i, Available F (f i)) :
    ∃ T : Diagram F B, T.eval = G.eval f :=
  instance_of G F (fun v => f (G.label v)) (fun _ => h _)

end Holant.Framework.Slots
