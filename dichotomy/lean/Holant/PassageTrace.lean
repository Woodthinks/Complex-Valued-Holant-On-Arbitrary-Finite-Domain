import Holant.CartanDual
import Holant.ClassicalConditionalGate

/-! Physical composition of two Choi operators by tracing the common position. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Passage
open Matrix Channel Cook.Directed Conditional
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]
    {V : K → Matrix X Y ℂ} {W : L → Matrix Y Z ℂ}

def across [DecidableEq Z] (R : Op (X × Y)) : Op ((X × Z) × Y) :=
  Matrix.of fun a b => R (a.1.1,b.2) (b.1.1,a.2) * (1 : Op Z) a.1.2 b.1.2

def near [DecidableEq X] (R : Op (Y × Z)) : Op ((X × Z) × Y) :=
  Matrix.of fun a b => (1 : Op X) a.1.1 b.1.1 * R (a.2,a.1.2) (b.2,b.1.2)

theorem entry [DecidableEq Z] [DecidableEq X] (R : Op (X × Y)) (S : Op (Y × Z))
    (x u : X) (z v : Z) :
    left (across R * near S) (x,z) (u,v) =
      ∑ y, ∑ w, R (x,w) (u,y) * S (w,z) (y,v) := by
  simp [left,across,near,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

set_option maxHeartbeats 600000 in
theorem join_choi [DecidableEq Z] [DecidableEq X] :
    left (across (choi V) * near (choi W)) = choi (compose V W) := by
  ext ⟨x,z⟩ ⟨u,v⟩
  rw [entry]
  simp only [choi,Matrix.of_apply,compose,Fintype.sum_prod_type,Matrix.mul_apply,star_sum,star_mul]
  simp only [Finset.sum_mul,Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  let e : (Y × Y × L × K) ≃ (K × L × Y × Y) :=
    ⟨fun (a,b,c,d) => (d,c,a,b),fun (d,c,a,b) => (a,b,c,d),fun _ => rfl,fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rcases t with ⟨a,b,c,d⟩
  dsimp [e]
  ring

def shift (X Y Z : Type) : ((X × Z) × Y) ≃ X × (Y × Z) :=
  (Equiv.prodAssoc X Z Y).trans ((Equiv.refl X).prodCongr (Equiv.prodComm Z Y))

def fold (X Y Z : Type) : ((X × Z) × Y) ≃ (X × Y) × Z :=
  (shift X Y Z).trans (Equiv.prodAssoc X Y Z).symm

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem across_eq [DecidableEq Z] (R : Op (X × Y)) : across R =
    (Register.reverseLast R ⊗ₖ (1 : Op Z)).submatrix (fold X Y Z) (fold X Y Z) := by
  ext; rfl

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem near_eq [DecidableEq X] (R : Op (Y × Z)) : near R =
    ((1 : Op X) ⊗ₖ R).submatrix (shift X Y Z) (shift X Y Z) := by
  ext; rfl

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] {base : Bundle C} {S : Set (Gate base D)}
    {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}

set_option maxHeartbeats 1300000 in
theorem compose_allowed [DecidableEq X] [DecidableEq Z] (H : Physical S)
    (ha : (P.pair Q.dual).Allows S (choi V)) (hb : (Q.pair T).Allows S (choi W)) :
    (P.pair T).Allows S (choi (compose V W)) := by
  have h : (P.pair Q).Allows S (Register.reverseLast (choi V)) := by
    simpa only [double_dual] using ha.reverse
  have hz : T.Allows S 1 := Placement.allows_one H.identity H.ports
  have hx : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have er : Placement.Order ((P.pair T).pair Q) (P.pair (Q.pair T)) (shift X Y Z) :=
    (assoc P T Q).seq ((same P).parallel (swap T Q))
  have el : Placement.Order ((P.pair T).pair Q) ((P.pair Q).pair T) (fold X Y Z) :=
    er.seq (assoc P Q T).inverse
  rw [← join_choi,across_eq,near_eq]
  exact ((el.move (h.pair hz)).mul (er.move (hx.pair hb))).left

end Holant.Pauli.Passage
