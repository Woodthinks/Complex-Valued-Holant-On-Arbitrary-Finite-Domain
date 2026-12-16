import Holant.CookRetraction

/-! Compressed-bundle representations of directed two-wire gates. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire
open Oracle Transfer
open scoped Kronecker

variable {X Y L : Type} [Fintype X]
variable (i : Matrix Y X ℂ) (j : Matrix X Y ℂ)

def embed (M : Gate X) : Gate Y := (i ⊗ₖ i) * M * (j ⊗ₖ j)

theorem embed_apply (M : Gate X) (x y : Y × Y) :
    embed i j M x y = ∑ a : X × X, ∑ b : X × X,
      (i ⊗ₖ i) x a * M a b * (j ⊗ₖ j) b y := by
  simp only [embed, Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_comm

variable (G : TwoWire L)

def layer (T : L → Gate X) (x y : Fin G.n × Bool → X) :=
  ∏ v, T (G.label v) (x (v,false),x (v,true)) (y (v,false),y (v,true))

theorem expanded_layer (T : L → Gate X) (x y : Fin G.n × Bool → Y) :
    G.layer (fun l => embed i j (T l)) x y = Transfer.lift i j (G.layer T) x y := by
  simp only [layer,embed_apply,Transfer.lift]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (unpair G.n X) _ _ ?_
  intro a
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (unpair G.n X) _ _ ?_
  intro b
  have ki (p : Y × Y) (q : X × X) :
      (i ⊗ₖ i) p q = i p.1 q.1 * i p.2 q.2 := rfl
  have kj (p : X × X) (q : Y × Y) :
      (j ⊗ₖ j) p q = j p.1 q.1 * j p.2 q.2 := rfl
  simp only [Transfer.kernel,ki,kj,Prod.mk.eta,unpair,Equiv.coe_fn_mk,ite_true,
    Bool.false_eq_true,ite_false,Fintype.prod_prod_type,Fintype.prod_bool,Finset.prod_mul_distrib]
  ac_rfl

variable [Fintype Y] [DecidableEq X]

theorem embed_value (e : j*i = 1) (T : L → Gate X) :
    G.value (fun l => embed i j (T l)) = G.value T := by
  change (∑ y, G.layer (fun l => embed i j (T l)) y (y ∘ G.wire)) = _
  simp only [expanded_layer]
  exact Transfer.closed i j e G.wire (G.layer T)

variable {ε : Bool} {ok : Answer → Prop} {R : Presentation ℂ}
variable {i j}

theorem Solver.retract {T : L → Gate X}
    (s : Solver ε ok R (fun l => embed i j (T l))) (e : j*i = 1) :
    Solver ε ok R T := by
  intro Z enc H p
  exact (s H p).cong (fun z => (H z).embed_value i j e T)

end Holant.Cook.TwoWire
