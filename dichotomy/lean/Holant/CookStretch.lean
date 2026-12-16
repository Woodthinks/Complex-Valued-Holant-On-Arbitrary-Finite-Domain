import Holant.CookDirected
import Holant.CookTrace

/-!
# Simultaneous stretching

Each gate is replaced by a path with k identical internal factors and a
possibly different terminal factor. A path has a single first state and
k internal states, giving exactly the matrix power times the terminal
matrix. The same construction works on every self-loop.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle

variable {C L H D X : Type} {A : Bundle C}

theorem chain_pow [Fintype X] [DecidableEq X] (M V : Matrix X X ℂ) (k : ℕ) (u v : X) :
    Sector.chain (fun i : Fin (k+1) => if i.val < k then M else V) u v =
      (M^k * V) u v := by
  induction k generalizing u with
  | zero => simp [Sector.chain,Fin.snoc_zero]
  | succ k ih =>
    rw [Sector.chain_step,pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [ih]

namespace Net

def layer (n k : ℕ) : Fin n × Fin (k+1) ≃ Fin (n*(k+1)) := finProdFinEquiv

def turn {n k : ℕ} {U : Type} (w : Equiv.Perm (Fin n × U)) :
    Equiv.Perm ((Fin n × Fin (k+1)) × U) where
  toFun z := let r := finRotate _ z.1.2
             let y := if r = 0 then w (z.1.1,z.2) else (z.1.1,z.2)
             ((y.1,r),y.2)
  invFun z := let y := if z.1.2 = 0 then w.symm (z.1.1,z.2) else (z.1.1,z.2)
              ((y.1,(finRotate _).symm z.1.2),y.2)
  left_inv := by
    rintro ⟨⟨i,j⟩,p⟩
    by_cases h : finRotate _ j = 0
    · simp only [ite_eq_left h,Prod.mk.eta,Equiv.symm_apply_apply]
    · simp only [ite_eq_right h,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨i,j⟩,p⟩
    by_cases h : j = 0 <;> simp only [h,ite_true,ite_false,
      Prod.mk.eta,Equiv.apply_symm_apply]

theorem turn_spec {n k : ℕ} {U : Type} (w : Equiv.Perm (Fin n × U))
    (i : Fin n) (j : Fin (k+1)) (p : U) :
    turn w ((i,j),p) =
      if j.val < k then ((i,finRotate _ j),p)
      else (((w (i,p)).1,0),(w (i,p)).2) := by
  by_cases e : j.val < k
  · have nz : finRotate _ j ≠ 0 := by rw [finRotate_of_lt e]; simp
    simp only [turn,Equiv.coe_fn_mk,ite_eq_left e,ite_eq_right nz]
  · obtain rfl : j = Fin.last k := Fin.ext (by simp; omega)
    simp [turn]

variable (G : Net A L) (k : ℕ) (a b : L → H)

abbrev stretch : Net A H where
  n := G.n*(k+1)
  label x := let y := (layer G.n k).symm x
             if y.2.val < k then a (G.label y.1) else b (G.label y.1)
  wire c :=
    let e := (layer G.n k).prodCongr (Equiv.refl (A.port c))
    (e.symm.trans (turn (G.wire c))).trans e

theorem wire_stretch (c : C) (i : Fin G.n) (j : Fin (k+1)) (p : A.port c) :
    (G.stretch k a b).wire c (layer G.n k (i,j),p) =
      if j.val < k then (layer G.n k (i,finRotate _ j),p)
      else (layer G.n k ((G.wire c (i,p)).1,0),(G.wire c (i,p)).2) := by
  simp only [stretch,Equiv.trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
    Equiv.refl_symm,Prod.map_apply,Equiv.refl_apply,Equiv.symm_apply_apply,turn_spec]
  split <;> rfl

def expandState (X : Type) :
    ((Fin G.n → X) × (Fin G.n → Fin k → X)) ≃ (Fin (G.n*(k+1)) → X) where
  toFun z t :=
    let y := (layer G.n k).symm t
    Fin.cons (α := fun _ => X) (z.1 y.1) (z.2 y.1) y.2
  invFun u := (fun i => u (layer G.n k (i,0)),fun i j => u (layer G.n k (i,j.succ)))
  left_inv z := by simp
  right_inv u := by
    funext t
    obtain ⟨⟨i,j⟩,rfl⟩ := (layer G.n k).surjective t
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem inner_state (x : Fin G.n → State A D) (y : Fin G.n → Fin k → State A D)
    (i : Fin G.n) (j : Fin (k+1)) :
    (G.stretch k a b).output (G.expandState k _ (x,y)) (layer G.n k (i,j)) =
      Fin.snoc (α := fun _ => State A D) (y i) (G.output x i) j := by
  funext c p
  unfold output
  rw [wire_stretch]
  by_cases e : j.val < k
  · simp only [ite_eq_left e,expandState,Equiv.coe_fn_mk,Equiv.symm_apply_apply,
      Fin.snoc_eq_cons_rotate,finRotate_of_lt e]
    rfl
  · obtain rfl : j = Fin.last k := Fin.ext (by simp; omega)
    simp [expandState,Fin.snoc_last]

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem value_stretch (T : H → Gate A D) :
    (G.stretch k a b).value T = G.value (fun i => T (a i)^k * T (b i)) := by
  unfold value
  rw [← (G.expandState k (State A D)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [← chain_pow,Sector.chain]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← (layer G.n k).prod_comp,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [inner_state]
  simp only [expandState,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  split <;> rfl

end Net
end Holant.Cook.Directed
