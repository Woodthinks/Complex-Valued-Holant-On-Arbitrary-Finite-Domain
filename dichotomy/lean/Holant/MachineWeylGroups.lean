import Holant.MachineWeylProgram
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TransferInstance

/-!
# A finite catalogue of all local additive groups

At a fixed site dimension an additive table on a labelled finite set
determines the entire group law. Transport of the law and character
table by a bijection preserves every chart equation. The compiler can
therefore test a finite list of types even when the original group
labels depend on the input.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

def Catalogue (d : ℕ) := Σ n : Fin (d+1), AddCommGroup (Fin n.val)

namespace Catalogue
variable {d : ℕ}

theorem finite_laws (n : ℕ) : Finite (AddCommGroup (Fin n)) := by
  let add := fun m : AddCommGroup (Fin n) => (@Add.add (Fin n) m.toAdd)
  exact Finite.of_injective add (fun p q h => @AddCommGroup.ext (Fin n) p q h)

instance : Fintype (Catalogue d) := by
  classical
  letI : ∀ n, Finite (AddCommGroup (Fin n)) := finite_laws
  unfold Catalogue
  exact Fintype.ofFinite _

def T (c : Catalogue d) := Fin c.1.val

instance (c : Catalogue d) : Fintype c.T := inferInstanceAs (Fintype (Fin c.1.val))
instance (c : Catalogue d) : DecidableEq c.T := inferInstanceAs (DecidableEq (Fin c.1.val))
instance (c : Catalogue d) : AddCommGroup c.T := c.2

theorem bound (c : Catalogue d) : Fintype.card c.T ≤ d := by
  change Fintype.card (Fin c.1.val) ≤ d
  rw [Fintype.card_fin]
  exact Nat.le_of_lt_succ c.1.isLt

theorem all (G : Type) [Fintype G] [AddCommGroup G] (h : Fintype.card G ≤ d) :
    ∃ c : Catalogue d, Nonempty (c.T ≃+ G) := by
  let n : Fin (d+1) := ⟨Fintype.card G,Nat.lt_succ_of_le h⟩
  let e : Fin n.val ≃ G := (Fintype.equivFin G).symm
  exact ⟨⟨n,e.addCommGroup⟩,⟨e.addEquiv⟩⟩

end Catalogue

variable {G B G' B' D I k : Type}
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup B] [AddCommGroup B']
  [Field k] {P : Characters G B k}

def rename (P : Characters G B k) (e : G' ≃+ G) (f : B' ≃+ B) : Characters G' B' k where
  val b x := P.val (f b) (e x)
  nz _ _ := P.nz _ _
  add b x y := by rw [map_add,P.add]
  left b c x := by rw [map_add,P.left]
  separates x hx := by
    have ne : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
    obtain ⟨b,hb⟩ := P.separates (e x) ne
    exact ⟨f.symm b,by rwa [f.apply_symm_apply]⟩

variable [DecidableEq G] [DecidableEq G'] [Fintype G] [Fintype G']
  [Fintype D] [DecidableEq D] {U : Matrix D G k} {V : Matrix G D k}
  {Q : I → Matrix (D × D) (D × D) k}

omit [Fintype G] [Fintype G'] in
theorem action_rename (P : Characters G B k) (e : G' ≃+ G) (f : B' ≃+ B) (a : G') (b : B') :
    (rename P e f).action a b = (P.action (e a) (f b)).submatrix e e := by
  ext i j
  simp [Characters.action,Characters.line,rename,← map_add]

theorem Coordinates.rename_types (h : Coordinates Q U V P) (e : G' ≃+ G) (f : B' ≃+ B) :
    Coordinates Q (U.submatrix id e) (V.submatrix e id) (rename P e f) := by
  have middle {A Z : Type} (M : Matrix A G k) (N : Matrix G Z k) :
      M.submatrix id e * N.submatrix e id = M * N := by
    ext i j
    exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  constructor
  · rw [middle,h.forward]
  · ext i j
    change (V * U) (e i) (e j) = _
    simp [h.inverse,Matrix.one_apply]
  intro a b
  have t : U.submatrix id e * (rename P e f).action a b =
      (U * P.action (e a) (f b)).submatrix id e := by
    rw [action_rename]
    ext i j
    exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  rw [t,middle]
  exact h.line (e a) (f b)

end Holant.Oracle.Chart.Weyl
