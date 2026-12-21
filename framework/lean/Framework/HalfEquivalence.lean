import Framework.OrdinaryHalves

/-! One paired basis works before the graph and the label gadgets are chosen. It gives a uniform four-color query formula in one direction and two sign propagations per connected nonempty input in the other. -/
set_option autoImplicit false
set_option maxHeartbeats 1320000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Incidence Realification

variable {A D B L : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable [Fintype A] [Fintype L] [DecidableEq L]
variable {F : Alphabet D} (f : A → Cut.Open F B)
variable {X Y : Matrix (B → D) L ℂ} {C R : Op D B}

theorem two_terms {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {r : I → ℕ} (G : Wiring r V E Empty) (H : (i : I) → Diagram F (Fin (r i) × B))
    {M : Op D B} (q : M*M=M) (u : M*Mᵀ=0) (w : Mᵀ*M=0)
    (n : 2*M.rank=Fintype.card (B → D))
    (p : Template r) (h : Covers (labels H) X Y p) (c : Connected G) (v : V)
    {P : Matrix L L ℂ} (e : (X*P)*(Y*P⁻¹ᵀ)ᵀ=M) (i : IsUnit P) :
    G.eval (labels H) Empty.elim=
      ∑ a ∈ candidates G p v, piece G (labels H) (X*P) (Y*P⁻¹ᵀ) a := by
  apply propagate _ _ _ _ _ _ q u w n e c
  intro j z a
  exact h j z (fun b => a ((paired _ X Y P i z).mpr b))

end Holant.Framework.BundledEdges
