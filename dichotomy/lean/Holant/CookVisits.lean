import Holant.CookExpansion
import Holant.CookRouting

/-!
# A rectangular schedule for graph homomorphisms

For each ordered vertex pair, allocate one more slot than the total
number of edges. The first slots receive the graph interaction and
the unused slots an identity. Every vertex visits a full row of first
ports and a full column of second ports. A loop visits the same cycle
twice. An isolated vertex still supplies exactly one trace.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.MultiGraph
open Channel Channel.Mixing
open scoped Classical

variable (G : MultiGraph)

def depth := G.total+1
def row := G.n*G.depth
def gates := G.n*G.row
def visits := 2*G.row

abbrev Site := Fin G.n × Fin G.n × Fin G.depth
abbrev Position := Bool × Fin G.n × Fin G.depth

def number : G.Site ≃ Fin G.gates :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def slot : G.Position ≃ Fin G.visits :=
  (Equiv.prodCongr Diagram.loopNo finProdFinEquiv).trans finProdFinEquiv

def rearrange : G.Site × Bool ≃ Fin G.n × G.Position where
  toFun
    | ((i,j,k),false) => (i,false,j,k)
    | ((i,j,k),true) => (j,true,i,k)
  invFun
    | (i,false,j,k) => ((i,j,k),false)
    | (i,true,j,k) => ((j,i,k),true)
  left_inv := by rintro ⟨⟨i,j,k⟩,_|_⟩ <;> rfl
  right_inv := by rintro ⟨i,_|_,j,k⟩ <;> rfl

def ports : Fin G.gates × Bool ≃ Fin G.n × Fin G.visits :=
  ((G.number.symm.prodCongr (Equiv.refl _)).trans G.rearrange).trans
    ((Equiv.refl _).prodCongr G.slot)

def rotate : Equiv.Perm (Fin G.gates × Bool) :=
  (G.ports.trans ((Equiv.refl _).prodCongr (finRotate G.visits))).trans G.ports.symm

theorem straight (i) :
    G.ports (G.rotate i) = ((G.ports i).1,finRotate G.visits (G.ports i).2) := by
  simp only [rotate,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def used (s : G.Site) : Bool := decide (s.2.2.val < G.edge s.1 s.2.1)

abbrev schedule : TwoWire Bool where
  n := G.gates
  label i := G.used (G.number.symm i)
  wire := G.rotate

def start (i : Fin G.n) : Fin G.visits :=
  G.slot (false,i,⟨0,Nat.succ_pos _⟩)

theorem bound (i j : Fin G.n) : G.edge i j ≤ G.depth := by
  apply Nat.le_succ_of_le
  exact Finset.single_le_sum (f := fun e : Fin G.n × Fin G.n => G.edge e.1 e.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))

variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I]
variable {P : I → Op D} {W : Matrix I I ℝ}

omit [Fintype I] in
theorem segment (W : Matrix I I ℝ) (i j : Fin G.n) (a b : I) :
    (∏ k, TwoWire.coefficient W (G.used (i,j,k)) a b) =
      (W a b : ℂ) ^ G.edge i j := by
  let p := fun k : Fin G.depth => k.val < G.edge i j
  let e : {k // p k} ≃ Fin (G.edge i j) :=
    { toFun := fun k => ⟨k.val.val,k.property⟩
      invFun := fun k => ⟨⟨k.val,k.isLt.trans_le (G.bound i j)⟩,k.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have size : (Finset.univ.filter p).card = G.edge i j := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  simp only [TwoWire.coefficient,used,decide_eq_true_eq,Finset.prod_ite,
    Finset.prod_const,one_pow,mul_one]
  exact congrArg ((W a b : ℂ) ^ ·) size

omit [Fintype I] in
theorem interaction_weight (W : Matrix I I ℝ) (a : Fin G.n → I) :
    G.schedule.product W (fun j => a (G.ports j).1) =
      (energy W a (fun e => G.edge e.1 e.2) : ℂ) := by
  unfold TwoWire.product
  rw [← G.number.prod_comp]
  simp only [energy,Complex.ofReal_prod,Complex.ofReal_pow,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  refine Eq.trans ?_ (G.segment W i j (a i) (a j))
  apply Finset.prod_congr rfl
  intro k _
  simp [ports,rearrange]

theorem simulation (h : Sector.Family P W) :
    G.schedule.value (TwoWire.withId (graphArray P W)) =
      G.weighted W (fun i => Sector.size (P i)) := by
  rw [G.schedule.interaction h G.ports G.start G.straight]
  apply Finset.sum_congr rfl
  intro a _
  rw [G.interaction_weight W a, mul_comm,Nat.cast_prod]

end Holant.Cook.MultiGraph
